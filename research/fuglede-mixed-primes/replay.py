#!/usr/bin/env python3
"""Replay the mixed-prime Fuglede package in a private directory for this invocation."""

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


def check_dependency_report(output, expected):
    closures = {}
    for root, module, name in re.findall(r"^REACH (\S+) (\S+) (\S+)$", output, re.MULTILINE):
        constants = closures.setdefault(root, set())
        if (module, name) in constants:
            raise ValueError(f"Duplicate dependency entry for {root}: {name}")
        constants.add((module, name))
    counts = {}
    for root, constants in closures.items():
        counts[root] = dict(modules=len({module for module, _ in constants}), tracked_constants=len(constants),
                            donor_constants=sum(module.startswith("FugledeAudit.") for module, _ in constants))
    if counts != expected:
        raise ValueError(f"Expected the pinned five proof closures, got {counts}")
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fc", type=Path, required=True, help="pinned Formal Conjectures checkout and built dependencies")
    parser.add_argument("--out", type=Path, required=True, help="parent for a new, unique run directory")
    args = parser.parse_args()
    run_id = uuid4().hex
    run = args.out.expanduser().resolve() / run_id
    run.mkdir(parents=True, exist_ok=False)
    report = run / "receipt.json"
    state = dict(run_id=run_id, status="running", started_utc=now(), current_stage="integrity",
                 stages=[], platform=platform.platform(), threads=2)
    receipt(report, state)
    print(f"Receipt for this invocation: {report}", flush=True)
    fc = args.fc.expanduser().resolve()
    start = time.monotonic()

    def portable(value):
        for path, label in ((PACKAGE, "<package>"), (run, "<run>"), (fc, "<fc>")):
            value = value.replace(str(path), label)
        return value

    def check(stage, command, env):
        state["current_stage"] = stage
        receipt(report, state)
        began = time.monotonic()
        process = subprocess.run(command, cwd=fc, env=env, text=True, capture_output=True)
        output = portable(process.stdout + process.stderr)
        log = f"{stage}.log"
        (run / log).write_text(output, encoding="utf-8")
        row = dict(stage=stage, exit=process.returncode, seconds=round(time.monotonic()-began, 3), log=log,
                   output_sha256=digest(run / log))
        state["stages"].append(row)
        if process.returncode:
            print(output, file=sys.stderr)
            raise RuntimeError(f"{stage} exited {process.returncode}; see {log}")
        return row, output

    try:
        state["driver_sha256"] = digest(Path(__file__))
        state["provenance_sha256"] = digest(PACKAGE / "provenance.json")
        spec = json.loads((PACKAGE / "provenance.json").read_text(encoding="utf-8"))
        sources = spec["modules"]
        for item in [*sources, spec["python_control"]]:
            verify_file(PACKAGE / item["file"], item["sha256"])
        verify_file(PACKAGE / spec["donor"]["license_file"], spec["donor"]["license_sha256"])
        state["proof_sha256"] = next(m["sha256"] for m in sources if m["module"] == "MixedPrimeFuglede")
        state["prime_power_sha256"] = spec["prime_power_base"]["proof_sha256"]
        state["donor_commit"] = spec["donor"]["commit"]
        state["donor_module_sha256"] = spec["donor"]["module_sha256"]
        state["current_stage"] = "environment"
        receipt(report, state)
        lean, env, state["lean"] = environment(fc, spec)
        state["formal_conjectures_commit"] = spec["formal_conjectures_commit"]
        state["mathlib_commit"] = spec["mathlib_commit"]
        build = run / "lib"
        env["LEAN_PATH"] = str(build) + os.pathsep + env["LEAN_PATH"]
        for item in sources:
            name = item["module"]
            print(f"Compiling {name}", flush=True)
            obj = build / (name.replace(".", "/") + ".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            is_original = name == "FormalConjectures.Wikipedia.Fuglede"
            opts = [] if is_original else ["-DwarningAsError=true"]
            cmd = [lean, "-j2", "--root=" + str(PACKAGE / "src"), *opts, "-o", str(obj), str(PACKAGE / item["file"])]
            row, output = check(name, cmd, env)
            if not obj.is_file():
                raise RuntimeError(f"{name} returned without creating its .olean")
            row["source_sha256"] = item["sha256"]
            row["axioms"] = parse_axioms(output, item["audits"])
            if is_original:
                warnings = [line for line in output.splitlines() if "warning:" in line]
                if len(warnings) != 3 or any("warning: declaration uses `sorry`" not in w for w in warnings):
                    raise ValueError(f"Unexpected original-catalogue warnings: {warnings}")
                row["catalogue_placeholder_warnings"] = len(warnings)
            if name == "ReviewDependencies":
                row["dependency_closures"] = check_dependency_report(output, spec["dependency_controls"])
            receipt(report, state)
        control = spec["python_control"]
        row, output = check("small_cyclic_groups", [sys.executable, "-B", str(PACKAGE / control["file"])], env)
        counts = json.loads(output)
        row.update(source_sha256=control["sha256"],
                   decompositions=[[r["N"], r["base"], r["removed"], r["bounded_sizes"]] for r in counts],
                   spectra=sum(r["spectra"] for r in counts), eligible_pairs=sum(r["eligible_pairs"] for r in counts),
                   colliding_spectra=sum(r["colliding_projected_spectra_without_tile"] for r in counts))
        for key in ("decompositions", "spectra", "eligible_pairs", "colliding_spectra"):
            if row[key] != control[key]:
                raise ValueError(f"Unexpected independent enumeration result for {key}: {row[key]}")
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
