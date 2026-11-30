#!/usr/bin/env python3
"""Rebuild the Erdős 101 peeling counterexample and its controls in a fresh directory."""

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
from tempfile import NamedTemporaryFile, TemporaryDirectory, mkdtemp
import time


PACKAGE = Path(__file__).resolve().parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ORIGINAL = "FormalConjectures.ErdosProblems.101"
REDUCTION = "OMAReductions.R_Erdos101_erdos_101_R37"
PARENT = REDUCTION + "_H2_R2"
STEP = PARENT + "_H2_R1"
PROOF = "PeelingCounterexample"
AUDIT = "ScopeAudit"
BOUNDARY = "BoundaryControl"
IMPORTS = {ORIGINAL: (), REDUCTION: (ORIGINAL,), PARENT: (REDUCTION,), STEP: (PARENT,),
           PROOF: (STEP,), AUDIT: (PROOF,), BOUNDARY: (PROOF,)}
AUDITED = {AUDIT: {"Erdos101Peeling." + name for name in ("mergedConsumer", "contradiction_of_private_points",
                  "parts_ordered", "witness_has_five_collinear", "exact_counterexample")},
           BOUNDARY: {"IndependentPeeling.at_degree_one"}}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def timestamp():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def validate_sources(provenance):
    modules = provenance["modules"]
    if [row["module"] for row in modules] != list(IMPORTS):
        raise ValueError("Expected all seven pinned modules in dependency order")
    for row in modules:
        file = "src/" + row["module"].replace(".", "/") + ".lean"
        path = PACKAGE / file
        if row["file"] != file or path.stat().st_size != row["bytes"] or digest(path) != row["sha256"]:
            raise ValueError(f"Package source differs from its recorded identity: {file}")
    definition = provenance["literal_h1"]
    module = (PACKAGE / modules[3]["file"]).read_bytes()
    literal = module[definition["start_zero_based"]:definition["end_exclusive"]]
    if len(literal) != 767 or hashlib.sha256(literal).hexdigest() != definition["sha256"]:
        raise ValueError("The defining reducer differs at the registered H1 declaration")
    for part in provenance["included_fragments"].values():
        data = (PACKAGE / part["artifact_file"]).read_bytes()
        region = data[part["offset"]:part["offset"] + part["bytes"]]
        if hashlib.sha256(region).hexdigest() != part["sha256"]:
            raise ValueError(f"The retained proof fragment differs in {part['artifact_file']}")
    fixture = provenance["coordinate_fixture"]
    if (fixture["file"] != "check_witness.py" or fixture["expected_file"] != "verification/incidences.json" or
            digest(PACKAGE / fixture["file"]) != fixture["sha256"] or
            digest(PACKAGE / fixture["expected_file"]) != fixture["expected_sha256"]):
        raise ValueError("The incidence fixture or its reference result differs from its pinned source")


def check_environment(fc, provenance):
    for name, expected in provenance["host_file_sha256"].items():
        if digest(fc / name) != expected:
            raise ValueError(f"Formal Conjectures input differs from the pinned source: {name}")
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    lake = shutil.which("lake")
    if lake is None:
        env["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + env.get("PATH", "")
        lake = shutil.which("lake", path=env["PATH"])
    if lake is None:
        raise FileNotFoundError("Install the pinned Lean toolchain and put Lake on PATH.")
    command = [lake, "env", sys.executable, "-c",
               "import json, os; print(json.dumps(dict(os.environ)))"]
    env = json.loads(subprocess.check_output(command, cwd=fc, env=env, text=True))
    lean = shutil.which("lean", path=env["PATH"])
    if lean is None:
        raise FileNotFoundError("Lake did not expose its Lean compiler.")
    version = subprocess.check_output([lean, "--version"], cwd=fc, env=env, text=True).strip()
    if provenance["lean_commit"] not in version:
        raise ValueError(f"Unexpected Lean compiler: {version}")
    cache = fc / ".lake/build/lib/lean"
    if not (cache / "FormalConjecturesUtil.olean").is_file():
        raise FileNotFoundError("The Formal Conjectures dependency cache is missing FormalConjecturesUtil.olean.")
    return lean, env, version


def save(receipt, result):
    # Each invocation owns its directory, including after a failed or interrupted run.
    with NamedTemporaryFile(dir=receipt.parent, mode="w", encoding="utf-8", delete=False) as tmp:
        temporary = Path(tmp.name)
        try:
            json.dump(result, tmp, indent=2, ensure_ascii=False)
            tmp.write("\n")
            tmp.flush()
            os.fsync(tmp.fileno())
        except BaseException:
            tmp.close()
            temporary.unlink(missing_ok=True)
            raise
    try:
        temporary.replace(receipt)
    finally:
        temporary.unlink(missing_ok=True)


def check_fixture():
    output = subprocess.check_output([sys.executable, "-I", "-B", str(PACKAGE / "check_witness.py")], text=True)
    observed = json.loads(output)
    expected = json.loads((PACKAGE / "verification/incidences.json").read_text(encoding="utf-8"))
    if observed != expected:
        raise ValueError("The independently enumerated point and line incidences differ from the reference")
    return observed


def check_module(module, build, fc, lean, env):
    name = module["module"]
    path = PACKAGE / module["file"]
    target = (build / path.relative_to(PACKAGE / "src")).with_suffix(".olean")
    target.parent.mkdir(parents=True, exist_ok=True)
    start = time.monotonic()
    deps = subprocess.check_output([lean, "--deps", str(path)], cwd=fc, env=env, text=True)
    actual = set(deps.splitlines())
    for item in IMPORTS[name]:
        if str(build.joinpath(*item.split(".")).with_suffix(".olean")) not in actual:
            raise RuntimeError(f"{name} did not import this run's newly built {item}")
    command = [lean, "-j2", "--root=" + str(PACKAGE / "src")]
    if name != ORIGINAL:
        command.append("-DwarningAsError=true")
    command.extend(["-o", str(target), str(path)])
    proc = subprocess.run(command, cwd=fc, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output = proc.stdout.replace(str(PACKAGE), "<package>").replace(str(build), "<build>").replace(str(fc), "<fc>")
    audits = {decl: [axiom.strip() for axiom in raw.split(",")] for decl, raw in
              re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)}
    warnings = re.findall(r":(\d+):\d+: warning:", output)
    errors = []
    if proc.returncode or not target.is_file():
        errors.append("Lean did not complete this module")
    if name == ORIGINAL:
        if warnings != ["47"] or output.count("warning: declaration uses `sorry`") != 1:
            errors.append("Original source differs from its single inherited placeholder diagnostic")
    elif warnings:
        errors.append("Unexpected Lean warning")
    if set(audits) != AUDITED.get(name, set()) or any(set(xs) != ALLOWED_AXIOMS for xs in audits.values()):
        errors.append("Unexpected theorem list or axiom dependency")
    return {"module": name, "source_sha256": module["sha256"], "fresh_bundled_imports": list(IMPORTS[name]),
            "seconds": round(time.monotonic() - start, 3), "exit": proc.returncode, "audits": audits,
            "warnings": len(warnings), "output": output, "checks": errors}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fc", required=True, type=Path, help="pinned Formal Conjectures checkout with built external libraries")
    parser.add_argument("--output", type=Path, default=Path("erdos101-peeling-runs"),
                        help="base directory under which every invocation keeps a unique JSON receipt")
    args = parser.parse_args()
    start = time.monotonic()
    base = args.output.expanduser().resolve()
    base.mkdir(parents=True, exist_ok=True)
    run = Path(mkdtemp(prefix=datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ-"), dir=base))
    receipt = run / "replay.json"
    result = {"run_id": run.name, "status": "running", "started_utc": timestamp(), "mode": "all bundled sources",
              "current_stage": "provenance", "driver_sha256": None, "provenance_sha256": None,
              "threads": 2, "stages": []}
    save(receipt, result)
    print(f"Receipt {receipt}", flush=True)
    fc = args.fc
    build = None
    try:
        fc = fc.expanduser().resolve()
        result["driver_sha256"] = digest(Path(__file__))
        source = (PACKAGE / "provenance.json").read_bytes()
        result["provenance_sha256"] = hashlib.sha256(source).hexdigest()
        provenance = json.loads(source)
        validate_sources(provenance)
        result["current_stage"] = "coordinate fixture"
        save(receipt, result)
        result["coordinate_fixture"] = check_fixture()
        result["current_stage"] = "environment"
        save(receipt, result)
        lean, env, version = check_environment(fc, provenance)
        result.update(lean=version, platform=platform.platform(), current_stage="build directory")
        save(receipt, result)
        print(version, flush=True)
        with TemporaryDirectory(prefix="erdos101-peeling-") as tmp:
            build = Path(tmp).resolve()
            env["LEAN_PATH"] = str(build) + os.pathsep + env["LEAN_PATH"]
            for module in provenance["modules"]:
                result["current_stage"] = module["module"]
                save(receipt, result)
                print(f"Checking {module['module']}  {module['sha256']}", flush=True)
                row = check_module(module, build, fc, lean, env)
                result["stages"].append(row)
                if row["checks"]:
                    print(row["output"], file=sys.stderr)
                    raise RuntimeError(", ".join(row["checks"]))
                print(f"Passed in {row['seconds']:.3f} s", flush=True)
        result.update(status="passed", current_stage="complete")
    except (Exception, KeyboardInterrupt) as exc:
        detail = str(exc).replace(str(PACKAGE), "<package>").replace(str(fc), "<fc>")
        if build is not None:
            detail = detail.replace(str(build), "<build>")
        result.update(status="failed", error={"type": type(exc).__name__, "message": detail})
        print(f"Failed at {result['current_stage']}: {type(exc).__name__} {detail}", file=sys.stderr)
    result.update(finished_utc=timestamp(), seconds=round(time.monotonic() - start, 3))
    save(receipt, result)
    if result["status"] == "failed":
        return 1
    print(f"All bundled sources passed in {result['seconds']:.3f} s", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
