#!/usr/bin/env python3
"""Replay the exact Serre dimension leaf and its native parent consumer."""
import argparse
from datetime import datetime, timezone
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import mkdtemp
from time import monotonic


PACKAGE = Path(__file__).resolve().parent
SPEC_SHA = "450ce446f4eee52bf231b7033b9929baa1e5f3410305622f1ee22be2f31fad56"
LIBRARY = Path(".lake/build/lib/lean")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
PRINTED = re.compile(
    r"^'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", re.M
)
DECLARATION = re.compile(r"^SERRE_DECL (\S+) (\S+) \[([^\]]*)\]$", re.M)
PLACEHOLDER_CONTROL = "SERRE_CONTROL native_nonnegativity_placeholder sorryAx"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(raw):
    return sha256(raw).hexdigest()


def blob(raw):
    return sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()


def now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def module_file(name, suffix):
    return Path(*name.split(".")).with_suffix(suffix)


def pinned(root, relative, expected):
    path = root / relative
    require(path.is_relative_to(root) and path.resolve(strict=True) == path,
            f"Source is outside its expected regular path: {relative}")
    raw = path.read_bytes()
    require(digest(raw) == expected, f"SHA-256 mismatch: {relative}")
    return raw


def check_origin(raw, origin, module):
    rename = origin.get("endpoint_rename")
    if rename:
        spelled = rename["to"].encode()
        require(raw.count(spelled) == rename["occurrences"], f"Endpoint rename count differs: {module}")
        raw = raw.replace(spelled, rename["from"].encode())
    require(digest(raw) == origin["sha256"] and blob(raw) == origin["blob"],
            f"Original source bytes differ: {module}")


def load_inputs(package):
    spec = json.loads(pinned(package, "provenance.json", SPEC_SHA))
    rows = spec["modules"]
    actual_files = {f.relative_to(package).as_posix()
                    for directory in ("src", "verification") for f in (package / directory).rglob("*.lean")}
    require(actual_files == {r["file"] for r in rows}, "Unexpected or missing packaged Lean source")
    names = {r["module"] for r in rows}
    require(len(names) == len(rows) == 11, "Unexpected module inventory")
    sources = {}
    for row in rows:
        name = row["module"]
        parent = "verification" if name == "ReplayAudit" else "src"
        relative = (Path(parent) / module_file(name, ".lean")).as_posix()
        require(relative == row["file"], f"Module file differs: {name}")
        raw = pinned(package, relative, row["sha256"])
        require(len(raw) == row["bytes"], f"Source length differs: {name}")
        direct = ["Init", *re.findall(r"^(?:public )?import (\S+)$", raw.decode(), re.M)]
        require(direct == row["direct_imports"] and all(d in sources for d in direct if d in names),
                f"Import inventory or build order differs: {name}")
        if row["origin"]:
            check_origin(raw, row["origin"], name)
        sources[name] = raw
    rights = spec["license"]
    pinned(package, "LICENSE", rights["license_sha256"])
    notice = rights["upstream_notice"]
    require(blob(pinned(package, notice["file"], notice["sha256"])) == notice["blob"],
            "Original notice blob differs")
    return spec, sources


def head(checkout):
    gitdir = checkout / ".git"
    if gitdir.is_file():
        marker = gitdir.read_text().strip()
        require(marker.startswith("gitdir: "), "Unrecognized Git checkout marker")
        gitdir = checkout / marker.removeprefix("gitdir: ")
    value = (gitdir / "HEAD").read_text().strip()
    if not value.startswith("ref: "):
        return value
    ref = value.removeprefix("ref: ")
    common_file = gitdir / "commondir"
    common = gitdir / common_file.read_text().strip() if common_file.is_file() else gitdir
    for directory in (gitdir, common):
        if (directory / ref).is_file():
            return (directory / ref).read_text().strip()
        packed = directory / "packed-refs"
        if packed.is_file():
            for line in packed.read_text().splitlines():
                if line.endswith(" " + ref):
                    return line.split()[0]
    raise ValueError("Could not resolve pinned checkout revision")


def command(args, cwd, env):
    return subprocess.run(args, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)


def environment(fc, lean, run, pins):
    require(head(fc) == pins["formal_conjectures"], "Wrong Formal Conjectures revision")
    for relative, expected in pins["host_files"].items():
        pinned(fc, relative, expected)
    deps = fc / ".lake/packages"
    for name, rev in pins["lake_packages"].items():
        require(head(deps / name) == rev, f"Wrong Lake dependency revision: {name}")
    env = dict(os.environ)
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_NUM_THREADS", "ELAN_TOOLCHAIN"):
        env.pop(key, None)
    env["PATH"] = str(lean.parent) + os.pathsep + env.get("PATH", "")
    version = command([lean, "--version"], fc, env)
    version.check_returncode()
    number = pins["lean_toolchain"].split(":v")[-1]
    require(f"version {number}," in version.stdout and f'commit {pins["lean_commit"]},' in version.stdout,
            "Wrong Lean compiler revision")
    prefix = command([lean, "--print-prefix"], fc, env)
    prefix.check_returncode()
    syslib = Path(prefix.stdout.strip()).resolve(strict=True) / "lib/lean"
    support = run / "support"
    support.mkdir()
    cache = fc / LIBRARY
    # Expose the FC utility objects. Bundled original and reducer objects resolve only in run/lib.
    for stem in ("FormalConjecturesUtil", "FormalConjecturesForMathlib"):
        require((cache / (stem + ".olean")).is_file() and (cache / stem).is_dir(),
                f"Missing cached FC utility: {stem}")
        for path in [cache / stem, *cache.glob(stem + ".*")]:
            (support / path.name).symlink_to(path, target_is_directory=path.is_dir())
    mathlib = deps / "mathlib" / LIBRARY
    require((mathlib / "Mathlib.olean").is_file(), "Missing cached Mathlib.olean")
    env["LEAN_PATH"] = os.pathsep.join(map(str, [
        run / "lib", support, *(deps / name / LIBRARY for name in pins["lake_packages"])
    ]))
    roots = {"Init": syslib, "Lean": syslib, "FormalConjecturesUtil": support, "Mathlib": mathlib}
    return env, roots, version.stdout.strip()


def check_dependencies(output, cwd, direct):
    actual = {(cwd / line).resolve(strict=True) for line in output.splitlines() if line}
    expected = {path.resolve(strict=True) for path in direct.values()}
    require(actual == expected, "Lean --deps resolved a different direct import object")


def axiom_set(raw, name):
    axioms = [item.strip() for item in raw.split(",") if item.strip()]
    require(len(axioms) == len(set(axioms)) and set(axioms) <= STANDARD,
            f"Unexpected axiom dependencies: {name}")
    return sorted(axioms)


def named_axioms(output, expected):
    reports = {}
    for name, raw in PRINTED.findall(output):
        require(name not in reports, f"Duplicate named axiom report: {name}")
        reports[name] = axiom_set(raw, name)
    require(reports == expected, "Named axiom inventory differs")
    return reports


def module_axioms(output, expected):
    reports = {}
    for module, name, raw in DECLARATION.findall(output):
        scope = reports.setdefault(module, {})
        require(name not in scope, f"Duplicate module axiom report: {name}")
        scope[name] = axiom_set(raw, name)
    require(output.count("SERRE_DECL ") == 6 and reports == expected,
            "New public, private or generated declarations differ")
    require(output.splitlines().count(PLACEHOLDER_CONTROL) == 1, "Catalogue placeholder control failed")
    return reports


def warning_counts(output):
    warnings = re.findall(r"^.*\.lean:\d+:\d+: warning: (.*)$", output, re.M)
    unsupported = [line for line in warnings if "sorry" in line or "admit" in line]
    return {"placeholder": len(unsupported), "other": len(warnings) - len(unsupported)}


def save(path, value):
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    temporary.replace(path)


def run_replay(fc, output, lean, package=PACKAGE):
    require(not output.is_relative_to(package) and not output.is_relative_to(fc),
            "Place --out outside the package and the dependency checkout")
    start = monotonic()
    output.mkdir(parents=True, exist_ok=True)
    run = Path(mkdtemp(prefix="run-", dir=output))
    receipt = run / "receipt.json"
    src, lib, logs = [run / name for name in ("src", "lib", "logs")]
    for path in (src, lib, logs):
        path.mkdir()
    labels = {run: "<run>", package: "<package>", fc: "<fc>", lean.parent.parent: "<lean>", Path.home(): "<home>"}

    def portable(value):
        for path, label in sorted(labels.items(), key=lambda pair: -len(str(pair[0]))):
            value = value.replace(str(path), label)
        return value

    result = {"status": "running", "started_utc": now(), "current": "inputs",
              "driver_sha256": digest((package / "replay.py").read_bytes()), "stages": []}
    save(receipt, result)
    print(receipt, flush=True)
    try:
        spec, sources = load_inputs(package)
        result.update(current="environment", provenance_sha256=SPEC_SHA, claim=spec["claim"],
                      remaining_parent_input=spec["remaining_parent_input"],
                      source_identity_matches=sum(bool(row["origin"]) for row in spec["modules"]))
        save(receipt, result)
        env, roots, version = environment(fc, lean, run, spec["environment"])
        result["environment"] = {"lean": version, "jobs": 2,
                                 "formal_conjectures": spec["environment"]["formal_conjectures"],
                                 "mathlib": spec["environment"]["mathlib"],
                                 "lake_package_heads_checked": len(spec["environment"]["lake_packages"])}
        for row in spec["modules"]:
            module = row["module"]
            result["current"] = module
            save(receipt, result)
            path = src / module_file(module, ".lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(sources[module])
            direct = {name: (lib if name in sources else roots[name.split(".")[0]]) / module_file(name, ".olean")
                      for name in row["direct_imports"]}
            dep = command([lean, "--deps", path], src, env)
            log = logs / (module + ".log")
            if dep.returncode:
                log.write_text(portable(dep.stdout), encoding="utf-8")
                raise ValueError(f"Lean --deps failed for {module}, exit {dep.returncode}")
            check_dependencies(dep.stdout, src, direct)
            target = lib / module_file(module, ".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            flags = ["-DwarningAsError=true"] if row["warning_strict"] else []
            started = monotonic()
            compiled = command([lean, "-j2", f"--root={src}", *flags, "-o", target, path], src, env)
            elapsed = monotonic() - started
            log.write_text(portable(compiled.stdout), encoding="utf-8")
            stage = {
                "module": module, "source_sha256": row["sha256"], "source_bytes": row["bytes"],
                "local_imports": [name for name in direct if name in sources],
                "external_direct_imports": [name for name in direct if name not in sources],
                "seconds": round(elapsed, 3), "exit": compiled.returncode,
                "warning_strict": row["warning_strict"], "warnings": warning_counts(compiled.stdout),
                "log": log.relative_to(run).as_posix(), "log_sha256": digest(log.read_bytes()),
            }
            result["stages"].append(stage)
            save(receipt, result)
            require(compiled.returncode == 0 and target.is_file(), f"Lean failed for {module}, exit {compiled.returncode}")
            require(stage["warnings"] == row["warnings"], f"Warning inventory differs: {module}")
            if module in spec["named_axioms"]:
                stage["named_axioms"] = named_axioms(compiled.stdout, spec["named_axioms"][module])
            if module == "ReplayAudit":
                stage["module_declaration_axioms"] = module_axioms(compiled.stdout, spec["module_declaration_axioms"])
                stage["original_placeholder_control"] = "sorryAx"
            save(receipt, result)
        result.update(status="passed", current=None,
                      compiler_seconds=round(sum(s["seconds"] for s in result["stages"]), 3))
    except (OSError, ValueError, KeyError, subprocess.SubprocessError, KeyboardInterrupt) as issue:
        result.update(status="failed", error=portable(str(issue)) or type(issue).__name__)
    result.update(finished_utc=now(), wall_seconds=round(monotonic() - start, 3))
    save(receipt, result)
    print(f"{result['status']} ({result['wall_seconds']} s)", flush=True)
    return receipt, result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fc", required=True, type=Path, help="prepared pinned Formal Conjectures checkout")
    parser.add_argument("--out", required=True, type=Path, help="parent directory for separate replay runs")
    default_lean = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan")) / (
        "toolchains/leanprover--lean4---v4.33.1/bin/lean"
    )
    parser.add_argument("--lean", type=Path, default=default_lean, help="installed pinned Lean binary")
    args = parser.parse_args()
    try:
        _, result = run_replay(args.fc.resolve(), args.out.resolve(), args.lean.resolve())
    except (OSError, ValueError) as issue:
        parser.exit(1, f"{issue}\n")
    return int(result["status"] != "passed")


if __name__ == "__main__":
    raise SystemExit(main())
