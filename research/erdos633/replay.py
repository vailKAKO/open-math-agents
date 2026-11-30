#!/usr/bin/env python3
"""Replay the square-tiling criterion against the pinned original declaration."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time


def run(args, *, cwd, env=None):
    result = subprocess.run(args, cwd=cwd, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fc", required=True, type=Path,
                        help="Prepared checkout of the pinned Formal Conjectures commit")
    args = parser.parse_args()
    fc = args.fc.expanduser().resolve()
    here = Path(__file__).resolve().parent
    manifest = json.loads((here / "sources.json").read_text())
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=fc, text=True).strip()
    if commit != manifest["formal_conjectures"]:
        raise SystemExit("Formal Conjectures commit differs from sources.json")
    packages = json.loads((fc / "lake-manifest.json").read_text())["packages"]
    if next(p["rev"] for p in packages if p["name"] == "mathlib") != manifest["mathlib"]:
        raise SystemExit("Mathlib pin differs from sources.json")
    original = fc / manifest["original_file"]
    checks = [(original, manifest["original_sha256"])]
    checks += [(here / name, digest) for name, digest in manifest["proofs"].items()]
    for path, digest in checks:
        actual = hashlib.sha256(path.read_bytes()).hexdigest()
        if actual != digest:
            raise SystemExit(f"Source hash mismatch: {path}")
        print(f"Verified {path.name}: {digest}", flush=True)

    lean = subprocess.check_output(["lake", "env", "which", "lean"], cwd=fc, text=True).strip()
    lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=fc,
                                        text=True).strip()
    version = run([lean, "--version"], cwd=fc)
    if not re.search(r"Lean \(version 4\.33\.1(?:,|\s)", version):
        raise SystemExit("Expected Lean 4.33.1")
    started = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="erdos633-replay-") as tmp:
        stage = Path(tmp)
        src, lib = stage / "src", stage / "lib"
        module = Path(manifest["original_file"])
        (src / module).parent.mkdir(parents=True)
        (lib / module).parent.mkdir(parents=True)
        shutil.copyfile(original, src / module)
        for name in manifest["proofs"]:
            shutil.copyfile(here / name, src / name)
        env = os.environ.copy()
        env["LEAN_PATH"] = str(lib) + os.pathsep + lean_path
        common = [lean, "--root=" + str(src)]
        proof_log = run(common + ["-DwarningAsError=true", "-o",
                        str(lib / "Erdos633SquareCriterion.olean"),
                        str(src / "Erdos633SquareCriterion.lean")], cwd=fc, env=env)
        run(common + ["-o", str((lib / module).with_suffix(".olean")),
                      str(src / module)], cwd=fc, env=env)
        consumer_log = run(common + ["-DwarningAsError=true",
                           str(src / "Exact633Consumer.lean")], cwd=fc, env=env)
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        audits = re.findall(r"depends on axioms: \[([^\]]*)\]", proof_log + consumer_log)
        if len(audits) != 14:
            raise SystemExit(f"Expected 14 axiom audits, got {len(audits)}")
        for audit in audits:
            if {a.strip() for a in audit.split(",") if a.strip()} - allowed:
                raise SystemExit("Unexpected axiom: " + audit)
    print(f"PASS: fresh original-source replay and 14 axiom audits; {time.monotonic()-started:.2f}s")


if __name__ == "__main__":
    main()
