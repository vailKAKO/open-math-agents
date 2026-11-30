#!/usr/bin/env python3
"""Rebuild the two-prime-power cyclic Fuglede proof, registered consumers and controls."""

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
from tempfile import NamedTemporaryFile, mkdtemp
import time

PACKAGE = Path(__file__).resolve().parent
ORIGINAL = "FormalConjectures.Wikipedia.Fuglede"
PROOF = "TwoPrimePowerFuglede"
PROOF_SHA = "feb32523a47bc1b52c15537f53a6088818595164bbe0a44604e2a90ca4c36ebd"
WORKER_MANIFEST_SHA = "438a888c8a6a7b00650329bf3657a2e0e46d94499eb24666225efe3750d056e7"
PARENT = "OMAReductions.R_Fuglede_FugledeConjecture_variants_dim_1_R1"
MODULES = {ORIGINAL, PARENT, PARENT + "_H4_R1", PARENT + "_H4_R1_H2_R1", "FugledePrimePower",
           "ModularFourier", "RepeatedPrimeControls", "TwoPrimePowerAlgebra", PROOF, "Audit", "RegisteredConsumer",
           "Independent36", "IndependentConsumer", "DependencyAudit"}
CONTROL_RESULTS = {"modular_controls": "modular-controls.json", "repeated_cyclotomic": "repeated-cyclotomic.json"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def utc():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def save(path, data):
    with NamedTemporaryFile(dir=path.parent, mode="w", encoding="utf-8", delete=False) as handle:
        temporary = Path(handle.name)
        try:
            json.dump(data, handle, indent=2, ensure_ascii=False)
            handle.write("\n")
            handle.flush()
            os.fsync(handle.fileno())
        except BaseException:
            temporary.unlink(missing_ok=True)
            raise
    temporary.replace(path)


def validate(spec):
    modules = spec["modules"]
    names = {m["module"] for m in modules}
    known = set()
    paths = {p.relative_to(PACKAGE).as_posix() for p in (PACKAGE / "src").rglob("*.lean")}
    if len(modules) != len(names) or names != MODULES or {m["file"] for m in modules} != paths:
        raise ValueError("Expected the 14 complete, distinct packaged source modules")
    for row in modules:
        name = row["module"]
        file = "src/" + name.replace(".", "/") + ".lean"
        if not re.fullmatch(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*", name) or row["file"] != file:
            raise ValueError(f"Invalid module path for {name}")
        raw = (PACKAGE / file).read_bytes()
        if len(raw) != row["bytes"] or digest(raw) != row["sha256"] or (name == PROOF and row["sha256"] != PROOF_SHA):
            raise ValueError(f"Source identity mismatch for {file}")
        declarations = re.findall(r"(?m)^#print axioms (\S+)$", raw.decode())
        if sorted(declarations) != sorted(row["axioms"]) or any(not set(a) <= ALLOWED for a in row["axioms"].values()):
            raise ValueError(f"Invalid axiom-audit inventory in {name}")
        imports = re.findall(r"(?m)^\s*(?:public\s+)?import\s+([^\r\n]+)$", raw.decode())
        direct = {m for line in imports for m in line.split() if m in names}
        if set(row["imports"]) != direct or not direct <= known:
            raise ValueError(f"Incorrect local import order for {name}")
        known.add(name)
    if sum(len(r["axioms"]) for r in modules) != 46:
        raise ValueError("Incomplete named export-audit inventory")
    worker = spec["worker_manifest"]
    worker_file = PACKAGE / "verification/worker-source-manifest.json"
    if worker["file"] != "verification/worker-source-manifest.json" or digest(worker_file.read_bytes()) != WORKER_MANIFEST_SHA or worker["sha256"] != WORKER_MANIFEST_SHA:
        raise ValueError("The frozen worker manifest differs from its reviewed identity")
    frozen = json.loads(worker_file.read_bytes())
    supplied = {r["module"]: r for r in modules}
    for r in frozen["reused_frozen_sources"] + frozen["new_sources"]:
        name = r["module"] or Path(r["path"]).stem
        if (r["sha256"], r["bytes"]) != (supplied[name]["sha256"], supplied[name]["bytes"]):
            raise ValueError(f"The source for {name} differs from the frozen worker inventory")
    for row in spec["registered_declaration_slices"].values():
        raw = (PACKAGE / ("src/" + row["module"].replace(".", "/") + ".lean")).read_bytes()
        start = raw.index(f"def {row['name']} : Prop :=\n".encode())
        stop = raw.index(b"\n\n", start) + 1
        if (start, stop-start, digest(raw[start:stop])) != (row["offset"], row["bytes"], row["sha256"]):
            raise ValueError(f"Different actual declaration for {row['name']}")
    if {c["stage"]: c["result"] for c in spec["python_controls"]} != CONTROL_RESULTS or len(spec["python_controls"]) != 2:
        raise ValueError("The independent arithmetic control inventory differs")
    for control in spec["python_controls"]:
        file = "verification/" + control["stage"] + ".py"
        if control["file"] != file or digest((PACKAGE / file).read_bytes()) != control["sha256"]:
            raise ValueError(f"Source identity mismatch for {file}")
    independent = spec["independent_receipt"]
    path = PACKAGE / "verification/independent-review.json"
    if independent["file"] != "verification/independent-review.json" or digest(path.read_bytes()) != independent["sha256"]:
        raise ValueError("The archived independent source comparison differs")


def environment(fc, spec):
    for file, expected in spec["host_file_sha256"].items():
        if digest((fc / file).read_bytes()) != expected:
            raise ValueError(f"The checkout differs from the pinned source at {file}")
    if not (fc / ".lake/build/lib/lean/FormalConjecturesUtil.olean").is_file():
        raise FileNotFoundError("Build the specified Formal Conjectures dependencies first")
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    if not shutil.which("lake", path=env.get("PATH")):
        env["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + env.get("PATH", "")
    lake = shutil.which("lake", path=env["PATH"])
    if not lake:
        raise FileNotFoundError("Install the pinned Lean toolchain and add Lake to PATH")
    env = json.loads(subprocess.check_output(
        [lake, "env", sys.executable, "-c", "import json, os; print(json.dumps(dict(os.environ)))"],
        cwd=fc, env=env, text=True))
    lean = shutil.which("lean", path=env["PATH"])
    if not lean:
        raise FileNotFoundError("Lake did not expose a Lean executable")
    version = subprocess.check_output([lean, "--version"], cwd=fc, env=env, text=True).strip()
    if spec["lean_commit"] not in version:
        raise ValueError(f"Unexpected Lean compiler: {version}")
    return lean, env, version


def parse_axioms(output, expected):
    claims = re.findall(r"(?m)^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", output)
    if len(claims) != len(expected) or {name for name, _ in claims} != set(expected):
        raise ValueError("The named Lean axiom reports are missing, duplicated or unexpected")
    observations = {}
    for name, raw in claims:
        values = [v.strip() for v in raw.split(",")] if raw else []
        if len(set(values)) != len(values) or set(values) != set(expected[name]) or not set(values) <= ALLOWED:
            raise ValueError(f"Unexpected axiom set for {name}: {values}")
        observations[name] = values
    return observations


def graph_identity(output, expected):
    rows = [line for line in output.splitlines() if line.startswith(("CONST ", "MODULE "))]
    result = digest(("\n".join(sorted(rows)) + "\n").encode())
    if len(rows) != len(set(rows)) or len(rows) != expected["entries"] or result != expected["sha256"]:
        raise ValueError("The checked dependency graph differs from the independent source replay")
    return result


def private_imports(lean, fc, env, row, lib):
    proc = subprocess.run([lean, "--deps", str(PACKAGE / row["file"])], cwd=fc, env=env, capture_output=True, text=True)
    if proc.returncode:
        raise RuntimeError(f"{row['module']} import resolution failed: {proc.stderr.strip()}")
    paths = [(fc / p).resolve() for p in proc.stdout.splitlines()]
    pinned = {p.relative_to(lib).with_suffix("").as_posix().replace("/", ".") for p in paths if p.is_relative_to(lib)}
    if pinned != set(row["imports"]) or not all(p.is_file() for p in paths):
        raise ValueError(f"Unexpected private import resolution for {row['module']}")
    return sorted(pinned)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fc", type=Path, required=True, help="pinned Formal Conjectures checkout and dependency cache")
    parser.add_argument("--out", type=Path, required=True, help="parent directory for fresh per-invocation results")
    args = parser.parse_args()
    fc = args.fc.expanduser().resolve()
    out = args.out.expanduser().resolve()
    out.mkdir(parents=True, exist_ok=True)
    run = Path(mkdtemp(prefix="run-", dir=out))
    report = run / "receipt.json"
    started = time.monotonic()
    state = {"status": "running", "run_id": run.name, "started_utc": utc(), "current_stage": "integrity",
             "mode": "all packaged sources fresh", "platform": platform.platform(), "stages": []}
    save(report, state)
    print(f"Receipt: {report}", flush=True)

    def portable(value):
        for path, alias in ((run, "<run>"), (PACKAGE, "<package>"), (fc, "<fc>"), (Path.home(), "<home>")):
            value = value.replace(str(path), alias)
        return value

    def enter(stage):
        state["current_stage"] = stage
        save(report, state)

    def execute(stage, command, env):
        start = time.monotonic()
        proc = subprocess.run(command, cwd=fc, env=env, capture_output=True, text=True)
        data = portable(proc.stdout + proc.stderr).encode()
        filename = stage + ".log"
        (run / filename).write_bytes(data)
        row = {"stage": stage, "seconds": round(time.monotonic()-start, 3), "exit": proc.returncode,
               "log": filename, "output_sha256": digest(data)}
        state["stages"].append(row)
        if proc.returncode:
            raise RuntimeError(f"{stage} exited {proc.returncode}; see {filename}")
        return row, data.decode()

    try:
        state["driver_sha256"] = digest(Path(__file__).read_bytes())
        raw = (PACKAGE / "provenance.json").read_bytes()
        state["provenance_sha256"] = digest(raw)
        spec = json.loads(raw)
        validate(spec)
        state.update(proof_sha256=PROOF_SHA, frozen_worker_manifest_sha256=WORKER_MANIFEST_SHA,
                     formal_conjectures_commit=spec["formal_conjectures_commit"], mathlib_commit=spec["mathlib_commit"])
        enter("environment")
        lean, env, state["lean"] = environment(fc, spec)
        lib = run / "lib"
        env["LEAN_PATH"] = str(lib) + os.pathsep + env["LEAN_PATH"]
        for module in spec["modules"]:
            name = module["module"]
            enter(name)
            obj = lib / (name.replace(".", "/") + ".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            resolved = private_imports(lean, fc, env, module, lib)
            options = [] if name == ORIGINAL else ["-DwarningAsError=true"]
            row, output = execute(name, [lean, "-j2", "--root=" + str(PACKAGE / "src"), *options,
                                        "-o", str(obj), str(PACKAGE / module["file"])], env)
            if not obj.is_file():
                raise RuntimeError(f"Missing compiled object for {name}")
            row.update(source_sha256=module["sha256"], private_imports=resolved, axioms=parse_axioms(output, module["axioms"]))
            if name == ORIGINAL:
                warnings = [line for line in output.splitlines() if "warning:" in line]
                if len(warnings) != 3 or any("warning: declaration uses `sorry`" not in line for line in warnings):
                    raise ValueError("Unexpected catalogue diagnostics")
                row["catalogue_placeholder_warnings"] = len(warnings)
            if name == "DependencyAudit":
                row["checked_graph_sha256"] = graph_identity(output, spec["checked_graph"])
            print(f"{name} {row['seconds']}s", flush=True)
        for control in spec["python_controls"]:
            name = control["stage"]
            enter(name)
            # The reviewed scripts save their JSON beside themselves. Run a byte-identical private copy.
            work = run / "control-sources"
            work.mkdir(exist_ok=True)
            script = work / (name + ".py")
            shutil.copyfile(PACKAGE / control["file"], script)
            row, _ = execute(name, [sys.executable, "-B", str(script)], env)
            result = work / control["result"]
            expected = control["expected_json_sha256"]
            if digest(result.read_bytes()) != expected:
                raise ValueError(f"The exact arithmetic in {name} differs from the independent result")
            result.replace(run / result.name)
            row.update(source_sha256=control["sha256"], result=result.name, result_sha256=expected,
                       counts=control["counts"])
        state.update(status="passed", current_stage="complete")
    except (Exception, KeyboardInterrupt) as exc:
        state.update(status="failed", error={"type": type(exc).__name__, "message": portable(str(exc))})
    state.update(finished_utc=utc(), seconds=round(time.monotonic()-started, 3))
    save(report, state)
    print(f"{state['status']} at {state['current_stage']} after {state['seconds']}s", flush=True)
    if state["status"] != "passed":
        print(state["error"]["message"], file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
