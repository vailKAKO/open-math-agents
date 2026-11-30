#!/usr/bin/env python3
"""Rebuild the seven bundled Lean modules and check their named axiom reports."""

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
from uuid import uuid4


PACKAGE = Path(__file__).resolve().parent
FC = "FormalConjectures.Paper.CasasAlvero"
R2 = "OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R2"
PROOF = "CasasAlveroGoodQuintic"
AUDIT = "QuinticBoundaryAudit"
IMPORTS = {
    FC: ("FormalConjecturesUtil",),
    R2: (FC,),
    "RegisteredH1": (R2,),
    PROOF: (R2, FC),
    AUDIT: (R2, FC),
    "BoundaryControls": (AUDIT,),
    "NativeConsumer": (PROOF, "RegisteredH1"),
}
ALLOWED = frozenset(("propext", "Classical.choice", "Quot.sound"))
AXIOM_ROW = re.compile(
    r"^'([^'\r\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)[ \t]*\r?$", re.M)
WARNING = re.compile(r":(\d+):\d+: warning:")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def timestamp():
    return datetime.now(timezone.utc).isoformat(timespec="milliseconds")


def atomic_json(path, data):
    with tempfile.NamedTemporaryFile(dir=path.parent, prefix=".receipt-", delete=False) as stream:
        temp = Path(stream.name)
        try:
            stream.write((json.dumps(data, ensure_ascii=False, indent=2) + "\n").encode())
            stream.flush()
            os.fsync(stream.fileno())
        except BaseException:
            stream.close()
            temp.unlink(missing_ok=True)
            raise
    try:
        os.replace(temp, path)
    finally:
        temp.unlink(missing_ok=True)


def module_file(name):
    return Path(*name.split(".")).with_suffix(".lean")


def checked_hash(path, expected):
    if not path.is_file() or sha(path) != expected:
        raise ValueError(f"Pinned input missing or changed: {path}")


def validate_sources(package, pins):
    rows = pins["modules"]
    if [r["module"] for r in rows] != list(IMPORTS):
        raise ValueError("Bundled module graph differs from the release")
    files = {p.relative_to(package).as_posix() for p in package.rglob("*.lean")}
    if files != {r["file"] for r in rows}:
        raise ValueError("Lean source inventory mismatch")
    for row in rows:
        rel = Path("src") / module_file(row["module"])
        f = package / rel
        if rel.as_posix() != row["file"] or f.is_symlink():
            raise ValueError(f"Invalid source path for {row['module']}")
        checked_hash(f, row["sha256"])
        if f.stat().st_size != row["bytes"]:
            raise ValueError(f"Incorrect length: {rel}")
    src = package / "src"
    main = (src / module_file(PROOF)).read_bytes()
    if not (src / module_file(AUDIT)).read_bytes().startswith(main):
        raise ValueError("Boundary audit does not contain the complete frozen proof")
    for item in pins["retained_segments"]:
        start = item["quintic_offset"]
        data = main[start:start + item["bytes"]]
        if hashlib.sha256(data).hexdigest() != item["sha256"]:
            raise ValueError(f"Retained source mismatch: {item['origin']}")
    checked_hash(package / "fc-sources.json", pins["fc_sources_sha256"])


def environment(fc, package, pins):
    for rel, expected in pins["host_inputs"].items():
        checked_hash(fc / rel, expected)
    fc_sources = json.loads((package / "fc-sources.json").read_text(encoding="utf-8"))
    for rel, expected in fc_sources.items():
        checked_hash(fc / rel, expected)
    lock = json.loads((fc / "lake-manifest.json").read_text(encoding="utf-8"))
    packages = fc / lock["packagesDir"]
    mathlib = next(item for item in lock["packages"] if item["name"] == "mathlib")
    if mathlib["rev"] != pins["mathlib_commit"]:
        raise ValueError("Unexpected Mathlib lock revision")
    checked_hash(packages / "mathlib/Mathlib.lean", pins["mathlib_source_sha256"])
    cache = (fc / ".lake/build/lib/lean").resolve()
    libs = [(packages / p["name"] / ".lake/build/lib/lean").resolve() for p in lock["packages"]]
    util = cache / "FormalConjecturesUtil.olean"
    math = packages / "mathlib/.lake/build/lib/lean/Mathlib.olean"
    if not util.is_file() or not math.is_file():
        raise FileNotFoundError("Build the pinned FormalConjecturesUtil and Mathlib caches first (see README).")
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    launcher = shutil.which("lean", path=env.get("PATH"))
    if launcher is None:
        env["PATH"] = str(Path.home()/".elan/bin") + os.pathsep + env.get("PATH", "")
        launcher = shutil.which("lean", path=env["PATH"])
    if launcher is None:
        raise FileNotFoundError("Lean was not found; install the toolchain specified in the FC checkout.")
    prefix = Path(subprocess.check_output([launcher, "--print-prefix"], cwd=fc, env=env, text=True).strip()).resolve()
    lean = prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    version = subprocess.check_output([lean, "--version"], cwd=fc, env=env, text=True).strip()
    if not re.search(r"\bversion 4\.33\.1\b", version) or pins["lean_commit"] not in version:
        raise ValueError(f"Unexpected Lean compiler: {version}")
    syslib = prefix / "lib/lean"
    env["LEAN_PATH"] = os.pathsep.join(map(str, [cache] + [p for p in libs if p.is_dir()]))
    details = {"lean": version, "formal_conjectures_commit": pins["formal_conjectures_commit"],
               "verified_fc_source_files": len(fc_sources), "mathlib_commit": mathlib["rev"],
               "locked_packages": {p["name"]: p["rev"] for p in lock["packages"]},
               "cache_util_olean_sha256": sha(util), "cache_mathlib_olean_sha256": sha(math),
               "external_cache": "Prebuilt FormalConjecturesUtil, its support modules, Mathlib and transitive packages"}
    return lean, syslib, cache, env, details


def named_axioms(output, required):
    seen = {}
    for row in AXIOM_ROW.finditer(output):
        name, values = row.groups()
        if name in seen:
            raise ValueError(f"Duplicate axiom report: {name}")
        atoms = [] if not values or not values.strip() else [v.strip() for v in values.split(",")]
        if len(set(atoms)) != len(atoms) or not set(atoms) <= ALLOWED:
            raise ValueError(f"Unexpected axioms for {name}: {atoms}")
        seen[name] = atoms
    headers = re.findall(r"^'[^'\r\n]+' (?:depends on axioms|does not depend on any axioms)", output, re.M)
    if len(headers) != len(seen) or set(seen) != set(required):
        raise ValueError(f"Axiom reports differ: missing {sorted(set(required)-set(seen))}, extra {sorted(set(seen)-set(required))}")
    return seen


def import_paths(output, build, cache, syslib, name):
    expected = {(syslib / "Init.olean").resolve(strict=True): "<lean>/Init.olean"}
    for dep in IMPORTS[name]:
        local = dep in IMPORTS
        rel = module_file(dep).with_suffix(".olean")
        obj = ((build if local else cache) / rel).resolve(strict=True)
        expected[obj] = ("<private>/" if local else "<fc-cache>/") + rel.as_posix()
    actual = {Path(line).resolve(strict=True) for line in output.splitlines() if line.strip()}
    if actual != expected.keys():
        raise ValueError(f"{name} import mismatch; expected {sorted(map(str,expected))}, found {sorted(map(str,actual))}")
    return sorted(expected.values())


def check_warnings(name, output):
    warnings = WARNING.findall(output)
    expected = {FC: ["124", "135", "146", "162"], R2: ["41"], "RegisteredH1": ["7","54","54","54","96"]}
    if warnings != expected.get(name, []):
        raise ValueError(f"Unexpected warning locations for {name}: {warnings}")
    if name == FC and output.count("warning: declaration uses `sorry`") != 4:
        raise ValueError("FC placeholder diagnostics differ")
    if name == R2 and "preferred over `haveI`" not in output:
        raise ValueError("R2 style diagnostic differs")
    if name == "RegisteredH1" and (output.count("This simp argument is unused") != 4 or "no module docstring" not in output):
        raise ValueError("H1 style diagnostics differ")
    return len(warnings)


def run_command(args, cwd, env):
    return subprocess.run(args, cwd=cwd, env=env, text=True, encoding="utf-8", errors="replace",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def check_module(row, spec, package, build, lean, syslib, cache, env, redact):
    name = row["module"]
    source = package / spec["file"]
    target = (build / module_file(name)).with_suffix(".olean")
    if target.exists():
        raise ValueError(f"Output exists before fresh compilation: {name}")
    target.parent.mkdir(parents=True, exist_ok=True)
    deps = run_command([lean, "--deps", source], build, env)
    row["deps_exit"] = deps.returncode
    if deps.returncode:
        row["deps_output"] = redact(deps.stdout)
        raise ValueError(f"Lean --deps failed for {name}")
    row["direct_oleans"] = import_paths(deps.stdout, build, cache, syslib, name)
    args = [lean, "-j2", "-Dformat.width=1000", "--root=" + str(package / "src")]
    if name not in (FC, R2, "RegisteredH1"):
        args.append("-DwarningAsError=true")
    proc = run_command([*args, "-o", target, source], build, env)
    row.update(exit=proc.returncode, output=redact(proc.stdout))
    if proc.returncode or not target.is_file():
        raise ValueError(f"Lean compilation failed for {name}")
    row["built_olean_sha256"] = sha(target)
    row["warning_count"] = check_warnings(name, proc.stdout)
    row["axioms"] = named_axioms(proc.stdout, spec["required_axiom_queries"])
    row["status"] = "passed"


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fc", required=True, type=Path, help="Pinned Formal Conjectures checkout with built utility cache")
    parser.add_argument("--out", required=True, type=Path, help="Directory for a new invocation-specific receipt")
    parser.add_argument("--symbolic", action="store_true", help="Also run the pinned SymPy checks")
    args = parser.parse_args(argv)
    started = time.monotonic()
    package = PACKAGE.resolve()
    fc = args.fc.expanduser().resolve()
    out = args.out.expanduser().resolve()
    out.mkdir(parents=True, exist_ok=True)
    run_id = uuid4().hex
    run = out / run_id
    run.mkdir()
    receipt = run / "receipt.json"
    row = {"schema": 1, "run_id": run_id, "started_utc": timestamp(), "status": "running",
           "phase": "source validation", "platform": platform.system() + "-" + platform.machine(),
           "symbolic_requested": args.symbolic, "modules": [], "driver_sha256": sha(package/"replay.py")}
    row["invocation"] = {"package_path_has_spaces": " " in str(package),
                         "fc_argument_has_spaces": " " in str(args.fc),
                         "out_argument_has_spaces": " " in str(args.out),
                         "fc_argument_resolved_alias": Path(os.path.abspath(args.fc.expanduser())) != fc}
    aliases = {str(package): "<package>", str(fc): "<fc>", str(run): "<run>"}

    def redact(text):
        for path in sorted(aliases, key=len, reverse=True):
            text = text.replace(path, aliases[path])
        return text

    print(f"Receipt {receipt}", flush=True)
    atomic_json(receipt, row)
    try:
        pins_file = package / "provenance.json"
        pins = json.loads(pins_file.read_text(encoding="utf-8"))
        row["provenance_sha256"] = sha(pins_file)
        validate_sources(package, pins)
        row["phase"] = "compiler and external cache"
        atomic_json(receipt, row)
        lean, syslib, cache, env, row["environment"] = environment(fc, package, pins)
        aliases[str(syslib.parent.parent)] = "<toolchain>"
        with tempfile.TemporaryDirectory(prefix="casas-quintic-") as tmp:
            build = Path(tmp).resolve(strict=True)
            row["environment"]["system_temp_alias_resolved"] = Path(tmp).absolute() != build
            aliases[str(build)] = "<private>"
            env["LEAN_PATH"] = str(build) + os.pathsep + env["LEAN_PATH"]
            for spec in pins["modules"]:
                row["phase"] = spec["module"]
                stage = {"module": spec["module"], "source_sha256": spec["sha256"], "status": "running"}
                row["modules"].append(stage)
                atomic_json(receipt, row)
                t = time.monotonic()
                try:
                    check_module(stage, spec, package, build, lean, syslib, cache, env, redact)
                finally:
                    stage["seconds"] = round(time.monotonic()-t, 3)
                print(f"{spec['module']} passed ({stage['seconds']:.3f} s, {len(stage['axioms'])} axiom queries)", flush=True)
        if args.symbolic:
            row["phase"] = "symbolic checks"
            atomic_json(receipt, row)
            t = time.monotonic()
            script = package / "symbolic.py"
            checked_hash(script, pins["symbolic_script_sha256"])
            proc = run_command([sys.executable, "-B", script], run, os.environ.copy())
            row["symbolic"] = {"exit": proc.returncode, "seconds": round(time.monotonic()-t, 3)}
            if proc.returncode:
                row["symbolic"]["output"] = redact(proc.stdout)
                raise ValueError("Symbolic checks failed. See the receipt and requirements-symbolic.txt.")
            data = json.loads(proc.stdout)
            atomic_json(run / "symbolic.json", data)
            row["symbolic"].update(file="symbolic.json", sha256=sha(run/"symbolic.json"), sympy=data["sympy"])
        row.update(status="passed", phase="complete", axiom_queries=sum(len(m["axioms"]) for m in row["modules"]))
    except (Exception, KeyboardInterrupt) as exc:
        if row["modules"] and row["modules"][-1]["status"] == "running":
            row["modules"][-1]["status"] = "failed"
        row.update(status="failed", error={"type": type(exc).__name__, "message": redact(str(exc))})
        print(f"Failed at {row['phase']}: {row['error']['message']}", file=sys.stderr)
    row.update(finished_utc=timestamp(), seconds=round(time.monotonic()-started, 3))
    atomic_json(receipt, row)
    print(f"{row['status']} in {row['seconds']:.3f} s", flush=True)
    return 0 if row["status"] == "passed" else 1


if __name__ == "__main__":
    raise SystemExit(main())
