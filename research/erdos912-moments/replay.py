#!/usr/bin/env python3
"""Rebuild the five packaged Lean sources against a prepared pinned FC checkout."""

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
import tempfile
import time

PACKAGE = Path(__file__).resolve().parent


def stamp():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_hash(path, expected, label):
    if not path.is_file() or digest(path) != expected:
        raise ValueError(f"{label} is missing or differs from its pinned SHA-256")


def capture(command, **kwargs):
    result = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, **kwargs)
    if result.returncode:
        raise RuntimeError(result.stdout.strip() or f"Command exited {result.returncode}")
    return result.stdout.strip()


def environment(fc, pin, compiler):
    mathlib = fc / ".lake/packages/mathlib"
    for path, head, label in [
        (fc, pin["formal_conjectures_commit"], "Formal Conjectures"),
        (mathlib, pin["mathlib_commit"], "Mathlib"),
    ]:
        actual = capture(["git", "-C", path, "rev-parse", "HEAD"])
        if actual != head:
            raise ValueError(f"{label} expected commit {head}, found {actual}")
    for name, expected in pin["host_file_sha256"].items():
        check_hash(fc / name, expected, name)
    cache = fc / ".lake/build/lib/lean"
    if not (cache / "FormalConjecturesUtil.olean").is_file():
        raise FileNotFoundError("Prepare the pinned Formal Conjectures build cache first.")
    elan = Path(os.environ.get("ELAN_HOME", str(Path.home() / ".elan")))
    toolchain = pin["lean_toolchain"].replace("/", "--").replace(":", "---")
    installed = elan / "toolchains" / toolchain / "bin/lean"
    if compiler is None:
        candidate = shutil.which("lean")
        if installed.is_file():
            compiler = installed
        elif candidate and not (
            (elan / "bin/elan").is_file() and Path(candidate).samefile(elan / "bin/elan")
        ):
            compiler = Path(candidate)
        else:
            raise FileNotFoundError("Use --lean to select an installed Lean 4.33.1 binary.")
    compiler = compiler.resolve()
    version = capture([compiler, "--version"])
    if pin["lean_commit"] not in version:
        raise ValueError(f"Unexpected Lean binary: {version}")
    return compiler, version, [cache, *sorted((fc / ".lake/packages").glob("*/.lake/build/lib/lean"))]


def write_json(path, data):
    with path.open("x", encoding="utf-8") as stream:
        json.dump(data, stream, indent=2, ensure_ascii=False)
        stream.write("\n")


def replay(fc, compiler, run, record):
    record["current_stage"] = "package integrity"
    sums = PACKAGE / "SHA256SUMS"
    for row in sums.read_text().splitlines():
        value, name = row.split("  ", 1)
        check_hash(PACKAGE / name, value, name)
    provenance = PACKAGE / "provenance.json"
    pin = json.loads(provenance.read_text())
    record["provenance_sha256"] = digest(provenance)
    record["driver_sha256"] = digest(Path(__file__))
    record["current_stage"] = "pinned environment"
    lean, version, libraries = environment(fc, pin, compiler)
    record["lean"] = version
    record["formal_conjectures_commit"] = pin["formal_conjectures_commit"]
    record["mathlib_commit"] = pin["mathlib_commit"]

    with tempfile.TemporaryDirectory(prefix="build-", dir=run) as tmp:
        build = Path(tmp)
        sources, library = build / "src", build / "lib"
        env = dict(os.environ)
        env["LEAN_PATH"] = os.pathsep.join(map(str, [library, *libraries]))
        env.pop("LEAN_SRC_PATH", None)
        env["PATH"] = os.pathsep.join((str(lean.parent), env.get("PATH", "")))
        reports = {}
        for module in pin["modules"]:
            name = module["module"]
            record["current_stage"] = name
            original = PACKAGE / module["file"]
            source = sources / (name + ".lean")
            target = library / (name + ".olean")
            source.parent.mkdir(parents=True, exist_ok=True)
            target.parent.mkdir(parents=True, exist_ok=True)
            source.write_bytes(original.read_bytes())
            check_hash(source, module["sha256"], module["file"])
            args = dict(cwd=build, env=env)
            deps = capture([lean, "--deps", source], **args)
            predecessor = module.get("expected_import")
            if predecessor and str(library / (predecessor + ".olean")) not in deps.splitlines():
                raise RuntimeError(f"{name} did not import the freshly compiled {predecessor}")
            warning_flags = [] if name == "FormalConjectures/ErdosProblems/912" else [
                "-DwarningAsError=true"]
            started = time.monotonic()
            result = subprocess.run(
                [lean, "-j1", f"--root={sources}", *warning_flags, "-o", target, source],
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, **args,
            )
            output = result.stdout.replace(str(sources), "<package>/src").replace(str(fc), "<fc>")
            filename = f"{source.stem}.log"
            (run / filename).write_text(output)
            record["stages"].append(dict(module=name, source_sha256=module["sha256"],
                seconds=round(time.monotonic()-started, 3), exit=result.returncode, output=output))
            if result.returncode:
                raise RuntimeError(f"{name} exited {result.returncode}. See {filename}")
            for theorem, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output):
                reports[theorem] = sorted(axiom.strip() for axiom in axioms.split(",") if axiom.strip())

        record["current_stage"] = "axiom audit"
        allowed = sorted(pin["allowed_axioms"])
        record["axioms"] = reports
        if set(reports) != set(pin["audit_targets"]) or any(a != allowed for a in reports.values()):
            raise RuntimeError("The compiled declarations did not match the expected axiom audit.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fc", type=Path, required=True)
    parser.add_argument("--lean", type=Path, help="installed Lean binary if absent from the usual path")
    parser.add_argument("--out", type=Path, default=Path("runs"), help="root for unique replay directories")
    args = parser.parse_args()
    output = args.out.resolve()
    output.mkdir(parents=True, exist_ok=True)
    run = Path(tempfile.mkdtemp(prefix="erdos912-", dir=output))
    start = time.monotonic()
    record = dict(run_id=run.name, status="running", started_utc=stamp(), current_stage="start",
                  machine=platform.machine(), system=platform.system(), stages=[])
    write_json(run / "started.json", record)
    code = 0
    try:
        replay(args.fc.resolve(), args.lean, run, record)
        record.update(status="passed", current_stage="complete")
    except KeyboardInterrupt:
        record.update(status="interrupted", error="Interrupted by the caller")
        code = 130
    except Exception as exc:
        record.update(status="failed", error=str(exc), error_type=type(exc).__name__)
        code = 1
    record.update(finished_utc=stamp(), elapsed_seconds=round(time.monotonic()-start, 3))
    write_json(run / "receipt.json", record)
    print(f"{record['status']}: {run / 'receipt.json'}")
    return code


if __name__ == "__main__":
    sys.exit(main())
