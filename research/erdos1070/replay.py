#!/usr/bin/env python3
"""Rebuild the exact Erdős 1070 research result in a fresh directory."""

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
GRAPH = Path("FormalConjecturesForMathlib/Combinatorics/SimpleGraph/UnitDistancePlaneGraph")
ORIGINAL = "FormalConjectures.ErdosProblems.1070"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def timestamp():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def check_environment(fc, provenance):
    for name, expected in provenance["host_file_sha256"].items():
        if digest(fc / name) != expected:
            raise ValueError(f"Formal Conjectures input differs from the pinned source: {name}")
    for module in provenance["modules"]:
        p = PACKAGE / module["file"]
        if p.stat().st_size != module["bytes"] or digest(p) != module["sha256"]:
            raise ValueError(f"Package source differs from its recorded identity: {module['file']}")
    env = os.environ.copy()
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
    return lean, env, version, cache


def share_cache_entry(source, target):
    try:
        target.symlink_to(source, target_is_directory=source.is_dir())
    except OSError:
        if source.is_dir():
            shutil.copytree(source, target)
        else:
            shutil.copy2(source, target)


def expose_graph_dependencies(cache, build):
    # A fresh graph object shadows the entire first component in Lean's search path.
    # Expose cached siblings, leaving the graph and all its own outputs private.
    parts = GRAPH.parts
    for i in range(1, len(parts)):
        source = cache.joinpath(*parts[:i])
        target = build.joinpath(*parts[:i])
        target.mkdir(parents=True, exist_ok=True)
        for sibling in source.iterdir():
            if sibling.name.split(".", 1)[0] != parts[i]:
                share_cache_entry(sibling, target / sibling.name)
    for sibling in cache.glob(parts[0] + ".*"):
        share_cache_entry(sibling, build / sibling.name)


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
        with NamedTemporaryFile(dir=path.parent, prefix=".erdos1070-report-", delete=False) as tmp:
            tmp_path = Path(tmp.name)
        try:
            tmp_path.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
            tmp_path.replace(path)
        finally:
            tmp_path.unlink(missing_ok=True)


def peak_rss():
    if sys.platform not in ("darwin", "linux"):
        return None
    import resource
    size = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    return size if sys.platform == "darwin" else size * 1024


def check_module(module, build, fc, lean, env):
    path = PACKAGE / module["file"]
    target = (build / path.relative_to(PACKAGE / "src")).with_suffix(".olean")
    target.parent.mkdir(parents=True, exist_ok=True)
    command = [lean, "-j2", "--root=" + str(PACKAGE / "src")]
    if module["module"] != ORIGINAL:
        command.append("-DwarningAsError=true")
    command.extend(["-o", str(target), str(path)])
    start = time.monotonic()
    proc = subprocess.run(command, cwd=fc, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    elapsed = round(time.monotonic() - start, 3)
    output = proc.stdout.replace(str(PACKAGE), "<package>").replace(str(build), "<build>").replace(str(fc), "<fc>")
    audits = {name: [a.strip() for a in raw.split(",") if a.strip()] for name, raw in
              re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)}
    row = {"module": module["module"], "source_sha256": module["sha256"], "seconds": elapsed,
           "exit": proc.returncode, "audits": audits, "output": output}
    errors = []
    if proc.returncode != 0 or not target.is_file():
        errors.append("Lean did not complete this module")
    for name in module["audits"]:
        if set(audits.get(name, [])) != ALLOWED_AXIOMS:
            errors.append(f"Missing or unexpected axiom report for {name}")
    if module["module"] == "CoverageAudit" and "1111 local declarations. Verified 237 names" not in output:
        errors.append("Missing certificate dependency audit")
    row["checks"] = errors
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fc", type=Path, required=True, help="pinned Formal Conjectures checkout with its built dependency cache")
    parser.add_argument("--core-only", action="store_true", help="stop after the conditional transfer and its boundary controls")
    parser.add_argument("--report", type=Path, help="write a JSON report with timings, source hashes and axiom audits")
    args = parser.parse_args()
    start = time.monotonic()
    result = {"run_id": uuid4().hex, "status": "running", "mode": "core" if args.core_only else "full",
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
        result["current_stage"] = "environment"
        archive(result, args.report)
        fc = args.fc.expanduser().resolve()
        lean, env, version, cache = check_environment(fc, provenance)
        result.update(lean=version, platform=platform.platform(), current_stage="build directory")
        modules = [m for m in provenance["modules"] if m["stage"] == "core"]
        if not args.core_only:
            modules.extend(m for m in provenance["modules"] if m["stage"] == "full")
        print(version, flush=True)
        archive(result, args.report)
        with TemporaryDirectory(prefix="erdos1070-") as tmp:
            build = Path(tmp).resolve()
            expose_graph_dependencies(cache, build)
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
        result.update(status="passed", current_stage="complete", largest_child_peak_rss_bytes=peak_rss())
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
