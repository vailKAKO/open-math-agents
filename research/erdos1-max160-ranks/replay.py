#!/usr/bin/env python3
"""Rebuild the maximum-160 rank sieve and its conditional native collision consumer."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import NamedTemporaryFile, mkdtemp
import time

PACKAGE = Path(__file__).resolve().parent
SPEC_SHA = 'f21b71e8f2737835cc50c2b779a4a356cc9c3ebf231cd4cab064be4a7249c16e'
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
LIBRARY = Path(".lake/build/lib/lean")
ORIGINAL = "FormalConjectures.ErdosProblems.1"
REDUCER = "OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2"
MODULES = (ORIGINAL, REDUCER, REDUCER+"_H2_R1", REDUCER+"_H2_R1_H2_R1",
           REDUCER+"_H2_R1_H2_R1_H4_R1", "Max160Ranks", "BoundaryControls", "PositiveControl",
           "ReviewConsumers", "ReviewAudit")
PRINTED = re.compile(r"^'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)$", re.M)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def module_file(name, suffix):
    return Path(*name.split(".")).with_suffix(suffix)


def save(path, value):
    with NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent, delete=False) as handle:
        temporary = Path(handle.name)
        try:
            json.dump(value, handle, ensure_ascii=False, indent=2)
            handle.write("\n")
            handle.flush()
            os.fsync(handle.fileno())
        except BaseException:
            temporary.unlink(missing_ok=True)
            raise
    temporary.replace(path)


def read_pinned(root, relative, expected):
    path = root / relative
    require(path.is_relative_to(root) and path == path.resolve(strict=True),
            f"Input path is not an ordinary local file: {relative}")
    raw = path.read_bytes()
    require(sha(raw) == expected, f"SHA-256 mismatch: {relative}")
    return raw


def head(checkout):
    marker = checkout / ".git"
    if marker.is_file():
        line = marker.read_text().strip()
        require(line.startswith("gitdir: "), "Unrecognized checkout metadata")
        marker = checkout / line.removeprefix("gitdir: ")
    value = (marker / "HEAD").read_text().strip()
    if not value.startswith("ref: "):
        return value
    ref = value.removeprefix("ref: ")
    common = marker / (marker / "commondir").read_text().strip() if (marker / "commondir").is_file() else marker
    for directory in (marker, common):
        if (directory / ref).is_file():
            return (directory / ref).read_text().strip()
        if (directory / "packed-refs").is_file():
            for line in (directory / "packed-refs").read_text().splitlines():
                if line.endswith(" " + ref):
                    return line.split()[0]
    raise ValueError("Could not resolve checkout revision")


def command(args, cwd, env):
    return subprocess.run(args, cwd=cwd, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True)


def environment(fc, pins, run):
    require(head(fc) == pins["formal_conjectures"], "Wrong Formal Conjectures revision")
    for file, digest in pins["host_files"].items():
        read_pinned(fc, file, digest)
    packages = fc / ".lake/packages"
    deps = {r["name"]: r["rev"] for r in json.loads((fc / "lake-manifest.json").read_bytes())["packages"]}
    require(deps == pins["lake_packages"] and deps["mathlib"] == pins["mathlib"], "Wrong Lake dependency pins")
    for name, rev in deps.items():
        require(head(packages / name) == rev, f"Wrong dependency checkout: {name}")
    env = dict(os.environ)
    for var in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN"):
        env.pop(var, None)
    env["PATH"] = env.get("PATH", "") + os.pathsep + str(Path(env.get("ELAN_HOME", Path.home()/".elan"))/"bin")
    launcher = shutil.which("lean", path=env["PATH"])
    require(launcher is not None, "Install the pinned Lean toolchain")
    result = command([launcher, "--print-prefix"], fc, env)
    require(result.returncode == 0, "Could not resolve the installed Lean toolchain")
    prefix = Path(result.stdout.strip()).resolve(strict=True)
    lean = prefix / "bin/lean"
    version = command([lean, "--version"], fc, env)
    number = pins["lean_toolchain"].split(":v")[-1]
    require(version.returncode == 0 and f"version {number}," in version.stdout and
            f'commit {pins["lean_commit"]},' in version.stdout, "Wrong Lean compiler revision")
    support = run / "support"
    support.mkdir()
    cache = fc / LIBRARY
    for stem in ("FormalConjecturesUtil", "FormalConjecturesForMathlib"):
        require((cache / (stem + ".olean")).is_file() and (cache / stem).is_dir(),
                f"Missing prebuilt FC utility: {stem}")
        for item in [cache / stem, *cache.glob(stem + ".*")]:
            (support / item.name).symlink_to(item, target_is_directory=item.is_dir())
    env["PATH"] = str(lean.parent) + os.pathsep + env["PATH"]
    env["LEAN_PATH"] = os.pathsep.join(map(str, [run/"lib", support, *(packages/n/LIBRARY for n in deps)]))
    roots = {"Init":prefix/"lib/lean", "Lean":prefix/"lib/lean", "Mathlib":packages/"mathlib"/LIBRARY, "FormalConjecturesUtil":cache}
    return env, lean, roots, version.stdout.strip()


def check_dependencies(output, cwd, expected):
    found = {(cwd / path).resolve(strict=True) for path in output.splitlines() if path}
    intended = {path.resolve(strict=True) for path in expected.values()}
    require(found == intended, "Lean --deps resolved a different direct import object")


def load_inputs(package):
    spec = json.loads(read_pinned(package, "provenance.json", SPEC_SHA))
    rows = spec["modules"]
    require(tuple(row["module"] for row in rows) == MODULES, "Unexpected module inventory")
    files = {package/row["file"] for row in rows}
    require(files == set((package/"src").rglob("*.lean")), "Missing or additional Lean inputs")
    sources = {}
    for row in rows:
        name = row["module"]
        require(row["file"] == (Path("src")/module_file(name, ".lean")).as_posix(), "Module path mismatch")
        raw = read_pinned(package, row["file"], row["sha256"])
        src_imports = [n.replace("«","").replace("»","")
                       for line in re.findall(r"^(?:public )?import (.+)$", raw.decode(), re.M) for n in line.split()]
        require(row["direct_imports"] == ["Init", *src_imports], f"Direct import manifest mismatch: {name}")
        require(all(dep in sources for dep in src_imports if dep in MODULES), f"Source order mismatch: {name}")
        blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        require(len(raw) == row["bytes"] and blob == row["git_blob"], f"Source identity mismatch: {name}")
        sources[name] = raw
    clause = spec["native_h4"]
    source = sources[clause["module"]]
    literal = source[clause["offset"]:clause["offset"] + clause["bytes"]]
    require(sha(literal) == clause["sha256"], "Registered H4 slice differs from its pin")
    return spec, sources


def validate_named(output, expected):
    observed = {}
    for name, axs in PRINTED.findall(output):
        require(name not in observed, f"Duplicate printed theorem: {name}")
        observed[name] = sorted(word.strip() for word in axs.split(",") if word.strip())
    require(observed == expected and all(set(ax) <= ALLOWED for ax in observed.values()), "Named transitive axiom audit failed")
    return observed


def validate_inventory(output):
    rows = []
    names = set()
    counts = {}
    for module, kind, name, axioms in re.findall(r"^KERNEL (\S+) (\S+) (\S+) #?\[([^\]]*)\]$", output, re.M):
        values = sorted(ax.strip() for ax in axioms.split(",") if ax.strip())
        require(name not in names and set(values) <= ALLOWED, f"Invalid kernel entry {name}")
        names.add(name)
        rows.append({"module":module, "kind":kind, "name":name, "axioms":values})
    for module, size, extras in re.findall(r"^COUNT (\S+) (\d+) (\d+)$", output, re.M):
        require(module not in counts and int(size) == sum(r["module"] == module for r in rows) > 0,
                f"Incomplete inventory for {module}")
        counts[module] = {"kernel":int(size), "compiler_metadata":int(extras)}
    require(list(counts) == list(MODULES[5:-1]), "Missing audited module")
    routes = re.findall(r"^ROUTE (\S+)$", output, re.M)
    require(routes == ["OMA.Max160Ranks.collision_of_rank_failure","RankReview.lowSecond_collision",
                       "RankReview.literal","RankReview.parent"], "Incomplete native route audit")
    positives = re.findall(r"^PLACEHOLDER (\S+)$", output, re.M)
    require(positives == ["Erdos1.erdos_1.variants.least_N_9"], "Catalogue control missing")
    return {"kernel":rows, "module_counts":counts, "routes":routes, "catalogue_positive":positives[0]}


def run_replay(fc, out, package=PACKAGE):
    start = time.monotonic()
    out.mkdir(parents=True, exist_ok=True)
    run = Path(mkdtemp(prefix="run-", dir=out)).resolve()
    receipt = run/"receipt.json"
    state = {"status":"running", "stage":"integrity", "run_id":run.name, "started_utc":now(),
             "mode":"fresh packaged sources", "expected_provenance_sha256":SPEC_SHA, "modules":[]}
    save(receipt, state)
    print(f"Receipt: {receipt}", flush=True)
    aliases = {run:"<run>", package:"<package>", fc:"<fc>", Path.home():"<home>"}

    def portable(value):
        for path in sorted(aliases, key=lambda p:len(str(p)), reverse=True):
            text = str(path)
            if len(text) > 1:
                value = value.replace(text, aliases[path])
                if text.startswith(("/private/tmp/", "/private/var/")):
                    value = value.replace(text.removeprefix("/private"), aliases[path])
        return value

    def enter(stage):
        state["stage"] = stage
        save(receipt, state)

    def recorded(args, env, name):
        stamp = time.monotonic()
        result = command(args, run, env)
        log = "logs/" + name
        raw = portable(result.stdout).encode()
        (run/log).write_bytes(raw)
        info = {"log":log, "sha256":sha(raw), "exit":result.returncode, "seconds":round(time.monotonic()-stamp,3)}
        if result.returncode:
            state["failed_command"] = info
            raise ValueError(f"Command failed with exit {result.returncode}. See {log}")
        return result.stdout, info

    try:
        state["driver_sha256"] = sha((package/"replay.py").read_bytes())
        state["provenance_sha256"] = sha((package/"provenance.json").read_bytes())
        spec, sources = load_inputs(package)
        state.update(pins=spec["pins"], target=spec["target"], affirmative_steps_closed=0,
                     official_checker="unrun", rank_proof_sha256=sha(sources["Max160Ranks"]),
                     rank_proof_bytes=len(sources["Max160Ranks"]), full_search="unrun")
        for sub in ("src","lib","logs"):
            (run/sub).mkdir()
        for name, raw in sources.items():
            src = run/"src"/module_file(name,".lean")
            src.parent.mkdir(parents=True, exist_ok=True)
            src.write_bytes(raw)
        enter("environment")
        env, lean, external, state["lean"] = environment(fc, spec["pins"], run)
        aliases[lean.parent.parent] = "<toolchain>"
        state["reused_support"] = ["installed Lean standard library", "pinned Lake dependencies including Mathlib",
                                   "FormalConjecturesUtil and FormalConjecturesForMathlib support modules"]
        private = {}
        for row in spec["modules"]:
            name = row["module"]
            enter(name)
            src = run/"src"/module_file(name,".lean")
            obj = run/"lib"/module_file(name,".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            require(not os.path.lexists(obj) and obj.parent == obj.parent.resolve(), f"Nonfresh object: {name}")
            expected = {}
            for dep in row["direct_imports"]:
                if dep in MODULES:
                    target = run/"lib"/module_file(dep,".olean")
                    require(target == target.resolve(strict=True) and sha(target.read_bytes()) == private[dep],
                            f"Unverified private dependency: {dep}")
                else:
                    target = external[dep.split(".")[0]]/module_file(dep,".olean")
                expected[dep] = target
            stage = {"module":name, "source_bytes":len(sources[name]), "source_sha256":sha(sources[name])}
            state["modules"].append(stage)
            raw, stage["dependency_check"] = recorded([lean, "--deps", src], env, name+".deps")
            check_dependencies(raw, run, expected)
            stage["resolved_direct_imports"] = {k:portable(str(v.resolve(strict=True))) for k,v in expected.items()}
            flags = [] if name == ORIGINAL else ["-DwarningAsError=true"]
            raw, stage["compiler"] = recorded([lean, "-j2", "--root="+str(run/"src"), *flags, "-o", obj, src],
                                              env, name+".log")
            warnings = re.findall(r"^.*?:(\d+):(\d+): warning: (.*)$", raw, re.M)
            inherited = {ORIGINAL:[(str(line),"8","declaration uses "+chr(96)+"sorry"+chr(96))
                                   for line in (54,91,104,303)]}
            require(warnings == inherited.get(name, []) and not re.search(r"^warning:", raw, re.M),
                    f"Unexpected compiler diagnostic: {name}")
            require(obj == obj.resolve(strict=True) and obj.is_file(), f"Missing fresh output: {name}")
            private[name] = stage["object_sha256"] = sha(obj.read_bytes())
            stage["warnings"] = [f"{line}:{col}: {s}" for line,col,s in warnings]
            stage["named_axioms"] = validate_named(raw, spec["named_axioms"].get(name, {}))
            if name == "ReviewAudit":
                census = validate_inventory(raw)
                save(run/"declarations.json", census)
                state["inventory"] = {"file":"declarations.json", "sha256":sha((run/"declarations.json").read_bytes()),
                                      "module_counts":census["module_counts"], "total":len(census["kernel"]),
                                      "project_routes":census["routes"], "catalogue_positive":census["catalogue_positive"]}
            save(receipt, state)
            print(f"{name}: {stage['compiler']['seconds']:.3f} s", flush=True)
        state.update(status="passed", stage="complete")
    except (Exception, KeyboardInterrupt) as exc:
        message = "Replay interrupted" if isinstance(exc, KeyboardInterrupt) else portable(str(exc))
        state.update(status="failed", error={"type":type(exc).__name__, "message":message})
    state.update(finished_utc=now(), seconds=round(time.monotonic()-start,3))
    save(receipt, state)
    print(f"{state['status']} at {state['stage']} in {state['seconds']:.3f} s", flush=True)
    if state["status"] != "passed":
        print(state["error"]["message"], file=sys.stderr)
    return int(state["status"] != "passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fc", required=True, type=Path, help="pinned Formal Conjectures checkout and library caches")
    parser.add_argument("--output", "--out", required=True, type=Path, help="parent for fresh per-invocation directories")
    args = parser.parse_args()
    sys.exit(run_replay(args.fc.expanduser().resolve(), args.output.expanduser().resolve()))
