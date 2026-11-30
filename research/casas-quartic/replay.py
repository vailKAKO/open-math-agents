#!/usr/bin/env python3
"""Rebuild the Casas–Alvero quartic family and its independent controls in a fresh directory."""

import argparse
from contextlib import contextmanager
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
from tempfile import NamedTemporaryFile, TemporaryDirectory
import time
from uuid import uuid4


PACKAGE = Path(__file__).resolve().parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ORIGINAL = "FormalConjectures.Paper.CasasAlvero"
REDUCTION = "OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R2"
DONOR = "PublishedDoublePrimePower"
QUARTIC = "ReviewedQuartic"
CONTROLS = "IndependentQuarticAudit"
# --deps must resolve each bundled import to the object built in this run.
IMPORTS = {ORIGINAL: (), REDUCTION: (ORIGINAL,), DONOR: (ORIGINAL,),
           QUARTIC: (REDUCTION, ORIGINAL), CONTROLS: (QUARTIC, DONOR)}
SHARED_AUDITS = {"CasasAlveroGoodPrime." + name for name in (
    "contract_normalized", "lift_good_degree", "four_mul_prime_power", "large_degree_from_complement")}
EXPECTED_AUDITS = {
    QUARTIC: SHARED_AUDITS | {"CasasAlveroQuartic.no_normalized_quartic",
                             "_private.ReviewedQuartic.0.CasasAlveroDoublePrimePower.exists_reduction_mod_p"},
    CONTROLS: SHARED_AUDITS | {"IndependentQuartic." + name for name in (
        "originalWithRemainingDegrees", "fortyFour", "exponentZero", "badThree", "badFive", "badSeven", "goodTwo")}}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def timestamp():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def validate_sources(provenance):
    modules = provenance["modules"]
    if [row["module"] for row in modules] != list(IMPORTS):
        raise ValueError("Expected the five pinned modules in dependency order")
    for row in modules:
        file = "src/" + row["module"].replace(".", "/") + ".lean"
        path = PACKAGE / file
        if row["file"] != file or path.stat().st_size != row["bytes"] or digest(path) != row["sha256"]:
            raise ValueError(f"Package source differs from its recorded identity: {file}")
    donor = (PACKAGE / "src/PublishedDoublePrimePower.lean").read_bytes()
    proof = (PACKAGE / "src/ReviewedQuartic.lean").read_bytes()
    prefix = provenance["valuation_prefix"]
    length, offset = prefix["bytes"], prefix["quartic_byte_offset"]
    if (length, offset, prefix["donor_byte_offset"]) != (11412, 62, 0) or (
            donor[:length] != proof[offset:offset + length] or
            hashlib.sha256(donor[:length]).hexdigest() != prefix["sha256"]):
        raise ValueError("Retained valuation normalization differs from its donor")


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


@contextmanager
def report_lock(path):
    if os.name == "nt":
        import msvcrt
        with path.with_name(path.name + ".lock").open("a+b") as lock:
            if lock.tell() == 0:
                lock.write(b"\0")
                lock.flush()
            lock.seek(0)
            msvcrt.locking(lock.fileno(), msvcrt.LK_LOCK, 1)
            try:
                yield
            finally:
                lock.seek(0)
                msvcrt.locking(lock.fileno(), msvcrt.LK_UNLCK, 1)
    else:
        import fcntl
        directory = os.open(path.parent, os.O_RDONLY)
        try:
            fcntl.flock(directory, fcntl.LOCK_EX)
            yield
        finally:
            os.close(directory)


def archive(result, path, *, start=False):
    if path is None:
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    with report_lock(path):
        # A later invocation owns the shared report until another one starts.
        if not start and path.is_file():
            current = json.loads(path.read_text(encoding="utf-8"))
            if current.get("run_id") != result["run_id"]:
                return
        with NamedTemporaryFile(dir=path.parent, prefix=".quartic-report-", delete=False) as tmp:
            tmp_path = Path(tmp.name)
        try:
            tmp_path.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
            tmp_path.replace(path)
        finally:
            tmp_path.unlink(missing_ok=True)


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
    if name not in (ORIGINAL, REDUCTION):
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
        if sorted(warnings) != ["124", "135", "146", "162"] or output.count("warning: declaration uses `sorry`") != 4:
            errors.append("Original statement warnings differ from the four pinned placeholders")
    elif name == REDUCTION:
        if warnings != ["41"] or "`have` is preferred over `haveI`" not in output:
            errors.append("Reducer warning differs from the inherited style diagnostic")
    elif warnings:
        errors.append("Unexpected Lean warning")
    if set(audits) != EXPECTED_AUDITS.get(name, set()) or any(set(xs) != ALLOWED_AXIOMS for xs in audits.values()):
        errors.append("Unexpected theorem list or axiom dependency")
    if name == CONTROLS and "Matched 7 reachable donor declarations and their direct dependencies" not in output:
        errors.append("Missing elaborated comparison of the normalization against its donor")
    return {"module": name, "source_sha256": module["sha256"], "fresh_bundled_imports": list(IMPORTS[name]),
            "seconds": round(time.monotonic() - start, 3), "exit": proc.returncode, "audits": audits,
            "warnings": len(warnings), "output": output, "checks": errors}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fc", type=Path, required=True, help="pinned Formal Conjectures checkout with its built dependency cache")
    parser.add_argument("--report", type=Path, help="write a JSON report with timings, source hashes and axiom audits")
    args = parser.parse_args()
    start = time.monotonic()
    result = {"run_id": uuid4().hex, "status": "running", "mode": "all bundled sources",
              "started_utc": timestamp(), "current_stage": "provenance", "provenance_sha256": None,
              "driver_sha256": None, "threads": 2, "stages": []}
    archive(result, args.report, start=True)
    print(f"Run {result['run_id']}", flush=True)
    fc = args.fc
    build = None
    try:
        result["driver_sha256"] = digest(Path(__file__))
        source = (PACKAGE / "provenance.json").read_bytes()
        result["provenance_sha256"] = hashlib.sha256(source).hexdigest()
        provenance = json.loads(source)
        validate_sources(provenance)
        result["current_stage"] = "environment"
        archive(result, args.report)
        fc = args.fc.expanduser().resolve()
        lean, env, version = check_environment(fc, provenance)
        result.update(lean=version, platform=platform.platform(), current_stage="build directory")
        modules = provenance["modules"]
        print(version, flush=True)
        archive(result, args.report)
        with TemporaryDirectory(prefix="casas-quartic-") as tmp:
            build = Path(tmp).resolve()
            env["LEAN_PATH"] = str(build) + os.pathsep + env["LEAN_PATH"]
            for module in modules:
                result["current_stage"] = module["module"]
                archive(result, args.report)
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
    archive(result, args.report)
    if result["status"] == "failed":
        return 1
    print(f"{result['mode']} replay passed in {result['seconds']:.3f} s", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
