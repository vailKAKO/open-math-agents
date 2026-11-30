#!/usr/bin/env python3
"""Rebuild the Erdős 912 first-moment proof, native controls and extracted prime number theorem in a fresh directory."""

import argparse
from datetime import datetime, timezone
import gzip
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
ORIGINAL = "FormalConjectures.ErdosProblems.912"
PARENT = "OMAReductions.R_Erdos912_erdos_912_R2"
WINDOWS = PARENT + "_H2_R1"
FROZEN = "FrozenWindowMoments"
PNT = "PrimeNumberTheoremDonor"
PROOF = "FirstMoments"
AUDIT = "IndependentAudit"
GRAPH = "GraphExtracted"
IMPORTS = {ORIGINAL: (), PARENT: (ORIGINAL,), WINDOWS: (PARENT,), FROZEN: (WINDOWS,), PNT: (),
           PROOF: (FROZEN, PNT), AUDIT: (PROOF,), GRAPH: (PNT,)}
AUDITED = {GRAPH: {"OMAPNT.tendsto_primeCounting_div"}, AUDIT: {
    "E912Endpoint.tendsto_primeCounting_endpoint_div_y", "Erdos912PrimeFirstMoment.first_moment_raw_eq",
    "Erdos912PrimeFirstMoment.tendsto_first_moment_between", "Erdos912PrimeFirstMoment.tendsto_lower_first_moment",
    "Erdos912PrimeFirstMoment.tendsto_upper_first_moment", "Erdos912PrimeFirstMoment.lower_second_moment_eventually",
    "Erdos912WindowMoments.window_of_moments", "Erdos912WindowMoments.parent_of_moments", "Independent912.nativeLower",
    "Independent912.nativeUpper", "Independent912.one_both_windows", "Independent912.collision",
    "Independent912.strict_square", "Independent912.m2_excludes_vanishing"}}
NORMALIZED_GRAPH = "87085c1649bbefed68419600317616d28c6c7795254a2e30ccd0964eaa51f805"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def timestamp():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def validate_sources(provenance):
    modules = provenance["modules"]
    if [row["module"] for row in modules] != list(IMPORTS):
        raise ValueError("Expected all eight pinned modules in dependency order")
    for row in modules:
        file = "src/" + row["module"].replace(".", "/") + ".lean"
        path = PACKAGE / file
        if row["file"] != file or path.stat().st_size != row["bytes"] or digest(path) != row["sha256"]:
            raise ValueError(f"Package source differs from its recorded identity: {file}")
    donor = provenance["donor"]
    region = donor["region"]
    data = (PACKAGE / "src/PrimeNumberTheoremDonor.lean").read_bytes()[152:]
    if len(data) != 61868 or hashlib.sha256(data).hexdigest() != region["sha256"]:
        raise ValueError("The byte-preserved PNT section differs from the pinned donor")
    summary = PACKAGE / "verification/donor-comparison.json"
    graph = PACKAGE / "verification/donor-graph.json.gz"
    if digest(summary) != donor["comparison_file_sha256"] or digest(graph) != donor["normalized_graph_gzip_sha256"]:
        raise ValueError("Archived full-donor comparison evidence differs")
    if hashlib.sha256(gzip.decompress(graph.read_bytes())).hexdigest() != NORMALIZED_GRAPH:
        raise ValueError("The normalized full-donor graph differs")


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


def check_graph(output):
    rows = {}
    for line in output.splitlines():
        if line.startswith("PNT_DEP "):
            row = json.loads(line[len("PNT_DEP "):])
            if row["decl"] in rows:
                raise ValueError("Duplicate PNT declaration in the elaborated graph")
            rows[row["decl"]] = sorted(row["uses"])
    canonical = json.dumps(rows, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()
    reference = gzip.decompress((PACKAGE / "verification/donor-graph.json.gz").read_bytes())
    if canonical != reference or hashlib.sha256(canonical).hexdigest() != NORMALIZED_GRAPH:
        raise ValueError("The freshly elaborated PNT graph differs from the complete donor reference")
    return {"declarations": len(rows), "direct_edges": sum(map(len, rows.values())), "sha256": NORMALIZED_GRAPH}


def check_module(module, build, fc, lean, env, run):
    name = module["module"]
    path = PACKAGE / module["file"]
    target = (build / path.relative_to(PACKAGE / "src")).with_suffix(".olean")
    target.parent.mkdir(parents=True, exist_ok=True)
    start = time.monotonic()
    flags = dict(cwd=fc, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    deps = subprocess.run([lean, "--deps", str(path)], **flags)
    fresh = []
    for item in IMPORTS[name]:
        if str(build.joinpath(*item.split(".")).with_suffix(".olean")) in deps.stdout.splitlines():
            fresh.append(item)
    errors = []
    code = deps.returncode
    if code or len(fresh) != len(IMPORTS[name]):
        output = deps.stdout
        errors.append("Lean did not resolve the required freshly compiled imports")
    else:
        command = [lean, "-j1", "--root=" + str(PACKAGE / "src")]
        if name != ORIGINAL:
            command.append("-DwarningAsError=true")
        result = subprocess.run(command + ["-o", str(target), str(path)], **flags)
        code, output = result.returncode, result.stdout
        if code or not target.is_file():
            errors.append("Lean did not complete the module")
    output = output.replace(str(PACKAGE), "<package>").replace(str(build), "<build>").replace(str(fc), "<fc>")
    data = output.encode()
    filename = "logs/" + name + (".log.gz" if name == GRAPH else ".log")
    log = run / filename
    log.write_bytes(gzip.compress(data, mtime=0) if name == GRAPH else data)
    warnings = re.findall(r":(\d+):\d+: warning:", output)
    if name == ORIGINAL:
        if sorted(warnings) != ["41", "50", "57"] or output.count("warning: declaration uses `sorry`") != 3:
            errors.append("Original diagnostics differ from the three inherited placeholders")
    elif warnings:
        errors.append("Unexpected compiler warning")
    audits = {decl: [a.strip() for a in args.split(",")] for decl, args in
              re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)}
    if set(audits) != AUDITED.get(name, set()) or any(set(xs) != ALLOWED_AXIOMS for xs in audits.values()):
        errors.append("Unexpected axiom dependency or missing exported theorem")
    row = {"module": name, "source_sha256": module["sha256"], "fresh_bundled_imports": fresh,
           "seconds": round(time.monotonic() - start, 3), "exit": code, "audits": audits, "warnings": len(warnings),
           "log": filename, "log_sha256": digest(log), "checks": errors}
    if name == GRAPH and not errors:
        try:
            row["donor_graph"] = check_graph(output)
        except ValueError as exc:
            errors.append(str(exc))
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fc", required=True, type=Path, help="pinned Formal Conjectures checkout with built external libraries")
    parser.add_argument("--output", type=Path, default=Path("erdos912-first-moment-runs"),
                        help="base directory under which every invocation keeps a unique JSON receipt")
    args = parser.parse_args()
    start = time.monotonic()
    base = args.output.expanduser().resolve()
    base.mkdir(parents=True, exist_ok=True)
    run = Path(mkdtemp(prefix=datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ-"), dir=base))
    (run / "logs").mkdir()
    receipt = run / "replay.json"
    result = {"run_id": run.name, "status": "running", "started_utc": timestamp(), "mode": "all bundled sources",
              "current_stage": "provenance", "driver_sha256": None, "provenance_sha256": None,
              "threads": 1, "stages": []}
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
        result["current_stage"] = "environment"
        save(receipt, result)
        lean, env, version = check_environment(fc, provenance)
        result.update(lean=version, platform=platform.platform(), current_stage="build directory")
        save(receipt, result)
        print(version, flush=True)
        with TemporaryDirectory(prefix="erdos912-first-moments-") as tmp:
            build = Path(tmp).resolve()
            env["LEAN_PATH"] = str(build) + os.pathsep + env["LEAN_PATH"]
            for module in provenance["modules"]:
                result["current_stage"] = module["module"]
                save(receipt, result)
                print(f"Checking {module['module']}  {module['sha256']}", flush=True)
                row = check_module(module, build, fc, lean, env, run)
                result["stages"].append(row)
                if row["checks"]:
                    print(f"See {run / row['log']}", file=sys.stderr)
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
