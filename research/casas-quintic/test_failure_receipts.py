#!/usr/bin/env python3
"""Exercise four deliberate failures in the same output directory as a successful replay."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import venv

import replay


def require(condition, message):
    if not condition:
        raise ValueError(message)


def exercise(fc, success):
    success = success.resolve(strict=True)
    original = json.loads(success.read_text(encoding="utf-8"))
    require(original["status"] == "passed" and success.parent.name == original["run_id"],
            "Supply the passed receipt in its original run directory")
    require(original["driver_sha256"] == replay.sha(replay.PACKAGE / "replay.py"),
            "The supplied receipt was produced by another replay driver")
    previous = {success: replay.sha(success)}
    if original["symbolic_requested"]:
        data = success.with_name("symbolic.json")
        previous[data] = original["symbolic"]["sha256"]
        require(replay.sha(data) == previous[data], "The successful symbolic file has changed")
    out = success.parent.parent
    results = {}
    run_ids = {original["run_id"]}

    def check_failure(label, pkg, checkout, phase, reason, python=sys.executable, symbolic=False):
        cmd = [python, "-B", pkg / "replay.py", "--fc", checkout, "--out", out]
        if symbolic:
            cmd.append("--symbolic")
        env = os.environ.copy()
        env.pop("PYTHONPATH", None)
        env.pop("PYTHONHOME", None)
        proc = subprocess.run(cmd, capture_output=True, text=True, env=env)
        require(proc.returncode == 1 and proc.stdout.startswith("Receipt "),
                f"Expected a failed replay with a receipt for {label}")
        receipt = Path(proc.stdout.splitlines()[0][len("Receipt "):]).resolve(strict=True)
        record = json.loads(receipt.read_text(encoding="utf-8"))
        require(receipt.parent.parent == out and receipt.parent.name == record["run_id"]
                and record["run_id"] not in run_ids, f"Reused receipt for {label}")
        run_ids.add(record["run_id"])
        require(record["status"] == "failed" and record["phase"] == phase
                and reason in record["error"]["message"], f"Unexpected failure for {label}")
        modules = record["modules"]
        if symbolic:
            require([m["module"] for m in modules] == list(replay.IMPORTS)
                    and all(m["status"] == "passed" for m in modules)
                    and record["symbolic"]["exit"] != 0 and "ModuleNotFoundError" in record["symbolic"]["output"],
                    "The late failure did not follow a successful seven-module build")
        else:
            require(not modules, "Input validation should fail before compilation")
        require(all(replay.sha(file) == digest for file, digest in previous.items()),
                f"The earlier success changed after {label}")
        results[label] = {"run_id": record["run_id"], "receipt_sha256": replay.sha(receipt),
                          "phase": phase, "message": record["error"]["message"],
                          "completed_modules": len(modules), "seconds": record["seconds"],
                          "earlier_files_unchanged": True}

    with tempfile.TemporaryDirectory(prefix="quintic negative controls ") as tmp:
        scratch = Path(tmp)
        check_failure("absent-checkout", replay.PACKAGE, scratch / "absent checkout",
                      "compiler and external cache", "lean-toolchain")
        altered = scratch / "modified package"
        shutil.copytree(replay.PACKAGE / "src", altered / "src")
        for name in ("replay.py", "fc-sources.json", "provenance.json"):
            shutil.copyfile(replay.PACKAGE / name, altered / name)
        proof = altered / "src/CasasAlveroGoodQuintic.lean"
        data = proof.read_bytes()
        proof.write_bytes(data[:-1] + bytes([data[-1] ^ 1]))
        check_failure("one-byte-proof-edit", altered, fc, "source validation", proof.name)

        changed_fc = scratch / "modified FC input"
        changed_fc.mkdir()
        pins = json.loads((replay.PACKAGE / "provenance.json").read_text(encoding="utf-8"))
        for name in pins["host_inputs"]:
            shutil.copyfile(fc / name, changed_fc / name)
        sources = json.loads((replay.PACKAGE / "fc-sources.json").read_text(encoding="utf-8"))
        for name in sources:
            target = changed_fc / name
            target.parent.mkdir(parents=True, exist_ok=True)
            data = (fc / name).read_bytes()
            if name == "FormalConjecturesUtil.lean":
                target.write_bytes(data[:-1] + bytes([data[-1] ^ 1]))
                break
            target.write_bytes(data)
        else:
            raise ValueError("FC utility pin absent from the package")
        check_failure("one-byte-fc-utility-edit", replay.PACKAGE, changed_fc,
                      "compiler and external cache", "FormalConjecturesUtil.lean")

        empty_env = scratch / "without symbolic dependencies"
        venv.EnvBuilder(with_pip=False).create(empty_env)
        python = empty_env / ("Scripts/python.exe" if os.name == "nt" else "bin/python")
        check_failure("missing-symbolic-dependencies", replay.PACKAGE, fc, "symbolic checks",
                      "Symbolic checks failed", python=python, symbolic=True)
    return {"success_run_id": original["run_id"], "preserved_sha256": {p.name: h for p, h in previous.items()},
            "release_invocation": original["invocation"],
            "release_temp_alias_resolved": original["environment"]["system_temp_alias_resolved"],
            "expected_failures": results}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fc", required=True, type=Path)
    parser.add_argument("--receipt", required=True, type=Path)
    args = parser.parse_args()
    print(json.dumps(exercise(args.fc.expanduser(), args.receipt.expanduser()), indent=2))
