#!/usr/bin/env python3
"""Freshly check the high-exponent H4 certificate and its exact imported type."""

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
                        help="Prepared pinned Formal Conjectures checkout")
    args = parser.parse_args()
    fc = args.fc.expanduser().resolve()
    here = Path(__file__).resolve().parent
    manifest = json.loads((here / "sources.json").read_text())
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=fc, text=True).strip()
    if commit != manifest["formal_conjectures"]:
        raise SystemExit("Formal Conjectures pin differs from sources.json")
    packages = json.loads((fc / "lake-manifest.json").read_text())["packages"]
    if next(p["rev"] for p in packages if p["name"] == "mathlib") != manifest["mathlib"]:
        raise SystemExit("Mathlib pin differs from sources.json")
    original = fc / manifest["original_file"]
    checks = [(original, manifest["original_sha256"]),
              (here / "Solution.lean", manifest["solution_sha256"])]
    checks += [(here / x["file"], x["sha256"]) for x in manifest["reductions"]]
    for path, digest in checks:
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Source hash mismatch: {path}")
        print(f"Verified {path.name}: {digest}", flush=True)
    lean = subprocess.check_output(["lake", "env", "which", "lean"], cwd=fc, text=True).strip()
    lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                       cwd=fc, text=True).strip()
    version = run([lean, "--version"], cwd=fc)
    if not re.search(r"Lean \(version 4\.33\.1(?:,|\s)", version):
        raise SystemExit("Expected Lean 4.33.1")
    started = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="erdos470-replay-") as tmp:
        stage = Path(tmp)
        src, lib = stage / "src", stage / "lib"
        modules = [(original, Path(manifest["original_file"]))]
        modules += [(here / x["file"], Path(x["module_path"]))
                    for x in manifest["reductions"]]
        for source, module in modules:
            (src / module).parent.mkdir(parents=True, exist_ok=True)
            (lib / module).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, src / module)
        env = os.environ.copy()
        env["LEAN_PATH"] = str(lib) + os.pathsep + lean_path
        common = [lean, "--root=" + str(src)]
        for _, module in modules:
            run(common + ["-o", str((lib / module).with_suffix(".olean")),
                          str(src / module)], cwd=fc, env=env)
        proof = (here / "Solution.lean").read_text()
        audit = proof + "\nexample : _root_." + manifest["target"]
        audit += " := _root_.OMA.solution\n#print axioms OMA.solution\n"
        (src / "Audit.lean").write_text(audit)
        log = run(common + ["-j1", "-DElab.async=false", "-M6500",
                            "-DwarningAsError=true", str(src / "Audit.lean")], cwd=fc, env=env)
        audits = re.findall(r"depends on axioms: \[([^\]]*)\]", log)
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        if len(audits) != 1:
            raise SystemExit(f"Expected one final axiom audit, got {len(audits)}")
        if {a.strip() for a in audits[0].split(",") if a.strip()} - allowed:
            raise SystemExit("Unexpected axiom: " + audits[0])
    print(f"PASS: fresh six-input staging and complete exact H4 audit; {time.monotonic()-started:.2f}s")


if __name__ == "__main__":
    main()
