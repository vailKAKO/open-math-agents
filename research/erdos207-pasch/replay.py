#!/usr/bin/env python3
"""Replay the Erdős 207 universal-spreading counterexample in a private directory for this invocation."""

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import time
from uuid import uuid4

PACKAGE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AXIOMS = re.compile(r"^'([^']+)' depends on axioms: \[([^\]\n]*)\]$", re.MULTILINE)


def now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def receipt(path, state):
    temp = path.with_suffix(".next")
    temp.write_text(json.dumps(state, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    temp.replace(path)


def verify_file(path, expected):
    actual = digest(path)
    if actual != expected:
        raise ValueError(f"SHA-256 mismatch for {path}: expected {expected}, got {actual}")


def environment(fc, spec):
    for name, expected in spec["host_file_sha256"].items():
        verify_file(fc / name, expected)
    if not (fc / ".lake/build/lib/lean/FormalConjecturesUtil.olean").is_file():
        raise FileNotFoundError("Build the Formal Conjectures dependency cache first.")
    env = os.environ.copy()
    if not shutil.which("lake", path=env.get("PATH")):
        env["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + env.get("PATH", "")
    lake = shutil.which("lake", path=env["PATH"])
    if not lake:
        raise FileNotFoundError("Lake is unavailable. Install the pinned toolchain and add Lake to PATH.")
    command = [lake, "env", sys.executable, "-c", "import os,json;print(json.dumps(dict(os.environ)))"]
    # Lake supplies platform-specific compiler and dynamic library paths.
    env = json.loads(subprocess.check_output(command, cwd=fc, env=env, text=True))
    lean = shutil.which("lean", path=env["PATH"])
    if not lean:
        raise FileNotFoundError("The Lake environment did not expose lean.")
    version = subprocess.check_output([lean, "--version"], cwd=fc, env=env, text=True).strip()
    if spec["lean_commit"] not in version:
        raise ValueError(f"Unexpected compiler at the pinned checkout: {version}")
    return lean, env, version


def parse_axioms(output, names):
    reports = AXIOMS.findall(output)
    reports += [(name, "") for name in re.findall(r"^'([^']+)' does not depend on any axioms$", output, re.MULTILINE)]
    parsed = {name: raw.split(", ") if raw else [] for name, raw in reports}
    if len(parsed) != len(reports) or set(parsed) != set(names):
        raise ValueError(f"Expected {len(names)} distinct named axiom audits, got {sorted(parsed)}")
    for name, axioms in parsed.items():
        if len(axioms) != len(set(axioms)) or not set(axioms) <= ALLOWED:
            raise ValueError(f"Unexpected axioms for {name}: {axioms}")
    return parsed


def private_imports(lean, fc, env, src, build, expected):
    if not expected:
        return []
    deps = subprocess.check_output([lean, "--deps", str(src)], cwd=fc, env=env, text=True).splitlines()
    found = {Path(line).resolve() for line in deps}
    for name in expected:
        obj = build / (name.replace(".", "/") + ".olean")
        if not obj.is_file() or obj not in found:
            raise ValueError(f"{src.name} did not resolve its fresh {name} module")
    return expected


def check_warnings(output, expected):
    actual = [line.split("warning: ", 1)[1] for line in output.splitlines() if "warning: " in line]
    if actual != expected:
        raise ValueError(f"Expected catalogue warnings {expected}, got {actual}")
    return actual


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fc", type=Path, required=True, help="pinned Formal Conjectures checkout with built dependencies")
    parser.add_argument("--out", type=Path, required=True, help="parent of a new private run directory")
    args = parser.parse_args()
    fc = args.fc.expanduser().resolve()
    run_id = uuid4().hex
    run = args.out.expanduser().resolve() / run_id
    run.mkdir(parents=True, exist_ok=False)
    report = run / "receipt.json"
    state = dict(run_id=run_id, status="running", started_utc=now(), current_stage="integrity",
                 stages=[], platform=platform.platform(), threads=2)
    receipt(report, state)
    print(f"Receipt for this invocation: {report}", flush=True)
    start = time.monotonic()

    def portable(value):
        for path, replacement in ((PACKAGE,"<package>"), (run,"<run>"), (fc,"<fc>")):
            value = value.replace(str(path), replacement)
        return value

    def begin(stage):
        state["current_stage"] = stage
        receipt(report, state)
        print(f"Checking {stage}", flush=True)

    def execute(stage, command, env, source):
        began = time.monotonic()
        proc = subprocess.run(command, cwd=fc, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        output = portable(proc.stdout)
        log = run / (stage + ".log")
        log.write_text(output, encoding="utf-8")
        row = dict(stage=stage, exit=proc.returncode, seconds=round(time.monotonic()-began, 3), log=log.name,
                   output_sha256=digest(log), source_sha256=source["sha256"])
        state["stages"].append(row)
        if proc.returncode:
            print(output, file=sys.stderr)
            raise RuntimeError(f"{stage} exited {proc.returncode}. See {log.name}.")
        return row, output

    try:
        state["driver_sha256"] = digest(Path(__file__))
        state["provenance_sha256"] = digest(PACKAGE / "provenance.json")
        spec = json.loads((PACKAGE / "provenance.json").read_text(encoding="utf-8"))
        sources = spec["modules"]
        control = spec["finite_control"]
        for item in [*sources, control]:
            verify_file(PACKAGE / item["file"], item["sha256"])
        reducer = next(row for row in sources if row["module"] == "OMAReductions.R_Erdos207_erdos_207_R1")
        body = spec["reducer"]["H2_source_slice"]
        reduced = (PACKAGE / reducer["file"]).read_bytes()
        if hashlib.sha256(reduced[body["offset"]:body["offset"] + body["bytes"]]).hexdigest() != body["sha256"]:
            raise ValueError("The pinned slice of the actual registered H2 definition differs")
        state.update(proof_sha256=next(s["sha256"] for s in sources if s["module"] == "Erdos207Pasch"),
                     reducer_sha256=reducer["sha256"], H2_source_sha256=body["sha256"])
        begin("environment")
        lean, env, state["lean"] = environment(fc, spec)
        state.update(formal_conjectures_source_pin=spec["formal_conjectures_commit"],
                     mathlib_manifest_pin=spec["mathlib_commit"], open_math_agents_source_pin=spec["open_math_agents_commit"])
        build = run / "lib"
        env["LEAN_PATH"] = str(build) + os.pathsep + env["LEAN_PATH"]
        for item in sources:
            name = item["module"]
            begin(name)
            src = PACKAGE / item["file"]
            obj = build / (name.replace(".", "/") + ".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            imports = private_imports(lean, fc, env, src, build, item["private_imports"])
            flags = [] if item["expected_warnings"] else ["-DwarningAsError=true"]
            cmd = [lean, "-j2", "--root=" + str(PACKAGE / "src"), *flags, "-o", str(obj), str(src)]
            row, output = execute(name, cmd, env, item)
            if not obj.is_file():
                raise RuntimeError(f"Lean returned without creating {name}.olean")
            row.update(private_imports=imports, warnings=check_warnings(output, item["expected_warnings"]),
                       axioms=parse_axioms(output, item["audits"]))
            receipt(report, state)
        begin("binary_designs_7_15")
        row, output = execute("binary_designs_7_15", [sys.executable, "-I", "-B", str(PACKAGE / control["file"])], env, control)
        data = [json.loads(line) for line in output.splitlines()]
        if data != control["expected"]:
            raise ValueError(f"Unexpected block, pair or Pasch counts: {data}")
        row["enumeration"] = data
        state.update(status="passed", current_stage="complete")
    except (Exception, KeyboardInterrupt) as exc:
        state.update(status="failed", error={"type": type(exc).__name__, "message": portable(str(exc))})
    state.update(finished_utc=now(), seconds=round(time.monotonic()-start, 3))
    receipt(report, state)
    print(f"{state['status']} at {state['current_stage']} in {state['seconds']:.3f}s", flush=True)
    if state["status"] == "failed":
        print(state["error"]["message"], file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
