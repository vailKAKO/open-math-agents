#!/usr/bin/env python3
"""Rebuild the common-block Green 26 formalization and verify its two native consumers."""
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
SPEC_SHA = "db4b20ca76961e1bf9b6a09e908b185a7dcef44b4cf59273cf4e54f0f85c17dd"
ORIGINAL = "FormalConjectures.GreensOpenProblems.26"
PARENT = "OMAReductions.R_Green26_green_26_variants_open_R1"
DONOR = "Green26AcceptedH3"
PROOF = "Green26Structured"
MODULES = (ORIGINAL, PARENT, DONOR, "Green26BlockPermanent", "StructuredProbe", PROOF,
           "BoundaryControls", "IndependentControls", "GraphAudit", "CatalogueControls")
# A numeric filename needs a quoted string component in the Lean command-line name.
KERNEL_MODULES = ("FormalConjectures.GreensOpenProblems.«26»", PARENT, DONOR, PROOF, "BoundaryControls", "IndependentControls",
                  "GraphAudit", "CatalogueControls")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PLACEHOLDERS = {"Green26.green_26", *("Green26.green_26.variants." + tag for tag in ("yu25", "alm91", "open"))}
PRINTED = re.compile(r"^'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", re.M)
DECLARATION = re.compile(r"^G26_DECL (\S+) (\S+) \[([^\]]*)\]$", re.M)
LIBRARY = Path(".lake/build/lib/lean")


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


def load_inputs(package):
    spec = json.loads(read_pinned(package, "provenance.json", SPEC_SHA))
    sources = {}
    modules = spec["modules"]
    require([r["module"] for r in modules] == list(MODULES), "Unexpected module inventory")
    expected_files = {package / "src" / module_file(m, ".lean") for m in MODULES}
    actual_files = set((package / "src").rglob("*.lean"))
    require(expected_files == actual_files, "Incomplete or unexpected packaged Lean source inventory")
    for row in modules:
        name = row["module"]
        relative = (Path("src") / module_file(name, ".lean")).as_posix()
        require(row["file"] == relative, f"Incorrect path for {name}")
        raw = read_pinned(package, relative, row["sha256"])
        require(len(raw) == row["bytes"], f"Incorrect byte count: {name}")
        direct = ["Init", *(n.replace("«", "").replace("»", "") for n in
                            re.findall(r"^(?:public )?import (\S+)$", raw.decode(), re.M))]
        require(direct == row["direct_imports"] and all(m in sources for m in direct if m in MODULES),
                f"Direct imports or build order differ: {name}")
        sources[name] = raw
    inputs = {name: read_pinned(package, name, digest) for name, digest in spec["identities"].items()}
    for row in spec["frozen_body_slices"]:
        start, end, size = row["source_offset"], row["target_offset"], row["bytes"]
        source = sources[row["source"]]
        body = source[start:start+size]
        require(body == sources[PROOF][end:end+size] and sha(body) == row["sha256"]
                and source.count(body) == sources[PROOF].count(body) == 1,
                f"Shared source range differs for {row['source']}")
    suffix = spec["consumer_suffix"]
    raw = sources[PROOF][suffix["target_offset"]:]
    require(len(raw) == suffix["bytes"] and sha(raw) == suffix["sha256"], "Native consumer suffix differs")
    return spec, sources, json.loads(inputs["verification/expectations.json"])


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
                          stderr=subprocess.STDOUT, text=True, timeout=600)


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
    roots = {"Init":prefix/"lib/lean", "Mathlib":packages/"mathlib"/LIBRARY, "FormalConjecturesUtil":cache}
    return env, lean, roots, version.stdout.strip()


def check_dependencies(output, cwd, expected):
    found = {(cwd / path).resolve(strict=True) for path in output.splitlines() if path}
    intended = {path.resolve(strict=True) for path in expected.values()}
    require(found == intended, "Lean --deps resolved a different direct import object")


def check_axioms(output, name, expected):
    reports = {}
    for decl, raw in PRINTED.findall(output):
        deps = [a.strip() for a in raw.split(",") if a.strip()]
        require(decl not in reports and len(deps) == len(set(deps)), f"Duplicate axiom report: {decl}")
        reports[decl] = sorted(deps)
    positive = {}
    if name == "CatalogueControls":
        for decl in sorted(PLACEHOLDERS):
            actual = reports.pop(decl, None)
            require(actual == expected["catalogue_positive_controls"][decl]
                    and "sorryAx" in actual and set(actual) <= ALLOWED | {"sorryAx"},
                    f"Catalogue placeholder control failed: {decl}")
            positive[decl] = actual
    require(reports == expected["named_axioms"][name] and all(set(a) <= ALLOWED for a in reports.values()),
            "Named transitive axiom reports differ")
    return reports, positive


def compare_graph(output, expected):
    declarations = {PROOF:{}, DONOR:{}}
    for module, name, raw in DECLARATION.findall(output):
        deps = sorted(a.strip() for a in raw.split(",") if a.strip())
        require(module in declarations and name not in declarations[module] and len(deps) == len(set(deps))
                and set(deps) <= ALLOWED, f"Invalid transitive declaration audit: {name}")
        declarations[module][name] = deps
    require(output.count("G26_DECL ") == 37 and len(declarations[PROOF]) == 22 and len(declarations[DONOR]) == 15
            and declarations == expected["module_declaration_axioms"], "Generated or private declaration audit differs")
    grouped = {}
    for line in output.splitlines():
        if line.startswith(("G26_NODE ", "G26_EDGE ")):
            kind, key, left, right = line.split()
            grouped.setdefault(key, []).append(line)
    graphs = {}
    for root, lines in grouped.items():
        require(len(lines) == len(set(lines)), f"Duplicate project-reference record: {root}")
        nodes = sum(line.startswith("G26_NODE ") for line in lines)
        graphs[root] = {"nodes":nodes, "edges":len(lines)-nodes,
                        "canonical_lines_sha256":sha(("\n".join(sorted(lines))+"\n").encode())}
    require(graphs == expected["project_graphs"], "Project-reference graph differs")
    return declarations, graphs


def run_replay(fc, out, package=PACKAGE):
    start = time.monotonic()
    out.mkdir(parents=True, exist_ok=True)
    run = Path(mkdtemp(prefix="run-", dir=out)).resolve()
    receipt = run / "receipt.json"
    state = {"status":"running", "stage":"integrity", "run_id":run.name, "started_utc":now(),
             "mode":"fresh packaged sources", "expected_provenance_sha256":SPEC_SHA, "modules":[]}
    save(receipt, state)
    print(f"Receipt: {receipt}", flush=True)
    aliases = {run:"<run>", package:"<package>", fc:"<fc>", Path.home():"<home>"}

    def portable(text):
        for path in sorted(aliases, key=lambda k:len(str(k)), reverse=True):
            value = str(path)
            if len(value) > 1:
                text = text.replace(value, aliases[path])
                if value.startswith(("/private/tmp/", "/private/var/")):
                    text = text.replace(value.removeprefix("/private"), aliases[path])
        return text

    def enter(name):
        state["stage"] = name
        save(receipt, state)

    def recorded(args, env, name):
        stamp = time.monotonic()
        result = command(args, run, env)
        log = "logs/" + name
        data = portable(result.stdout).encode()
        (run / log).write_bytes(data)
        info = {"log":log,"sha256":sha(data),"exit":result.returncode,"seconds":round(time.monotonic()-stamp,3)}
        if result.returncode:
            state["failed_command"] = info
            raise ValueError(f"Command failed with exit {result.returncode}. See {log}")
        return result.stdout, info

    try:
        state["driver_sha256"] = sha((package/"replay.py").read_bytes())
        state["provenance_sha256"] = sha((package/"provenance.json").read_bytes())
        spec, sources, expectations = load_inputs(package)
        state.update(pins=spec["pins"], remaining_registered_leaf=spec["status_at_snapshot"]["remaining_leaf"],
                     registered_steps_closed_here=spec["status_at_snapshot"]["registered_steps_closed_here"])
        for name in ("src", "lib", "logs"):
            (run/name).mkdir()
        for name, data in sources.items():
            file = run/"src"/module_file(name,".lean")
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_bytes(data)
        enter("environment")
        env, lean, external, state["lean"] = environment(fc, spec["pins"], run)
        aliases[lean.parent.parent] = "<toolchain>"
        state["external_cache"] = ["Lean standard library", "pinned Lake dependencies including Mathlib",
                                   "FormalConjecturesUtil and FormalConjecturesForMathlib support modules"]
        private_objects = {}
        for row in spec["modules"]:
            name = row["module"]
            enter(name)
            source = run/"src"/module_file(name,".lean")
            obj = run/"lib"/module_file(name,".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            require(not os.path.lexists(obj) and obj.parent == obj.parent.resolve(), f"Nonfresh target: {name}")
            expected = {}
            for dep in row["direct_imports"]:
                if dep in MODULES:
                    target = run/"lib"/module_file(dep,".olean")
                    require(target == target.resolve(strict=True) and sha(target.read_bytes()) == private_objects[dep],
                            f"Private input changed or was not built in this invocation: {dep}")
                else:
                    target = external[dep.split(".")[0]]/module_file(dep,".olean")
                expected[dep] = target
            stage = {"module":name,"source_bytes":len(sources[name]),"source_sha256":sha(sources[name])}
            state["modules"].append(stage)
            raw, stage["dependency_check"] = recorded([lean, "--deps", source], env, name+".deps")
            check_dependencies(raw, run, expected)
            stage["resolved_direct_imports"] = {dep:portable(str(obj.resolve(strict=True))) for dep,obj in expected.items()}
            flags = [] if name in (ORIGINAL, DONOR) else ["-DwarningAsError=true"]
            raw, stage["compiler"] = recorded([lean, "-j2", "--root="+str(run/"src"), *flags, "-o", obj, source],
                                               env, name+".log")
            warnings = re.findall(r"^.*?:(\d+):(\d+): warning: (.*)$", raw, re.M)
            require([list(w) for w in warnings] == expectations["warnings"][name]
                    and raw.count("warning:") == len(warnings), f"Unexpected compiler diagnostics: {name}")
            require(obj == obj.resolve(strict=True) and obj.is_file(), f"Missing fresh object: {name}")
            private_objects[name] = stage["object_sha256"] = sha(obj.read_bytes())
            stage["warnings"] = [f"{line}:{col}: {text}" for line,col,text in warnings]
            stage["named_axioms"], control = check_axioms(raw, name, expectations)
            if control:
                state["catalogue_placeholder_positive_control"] = control
            if name == "GraphAudit":
                decls, graphs = compare_graph(raw, expectations)
                output = run/"proof-audits.json"
                save(output, {"module_declaration_axioms":decls, "project_graphs":graphs})
                state["proof_audits"] = {"per_module":{n:len(d) for n,d in decls.items()},
                                         "file":output.name,"sha256":sha(output.read_bytes()),"project_graphs":graphs}
            save(receipt, state)
            print(f"{name}: {stage['compiler']['seconds']:.3f} s", flush=True)
        enter("leanchecker")
        raw, state["kernel_replay"] = recorded([lean.parent/"leanchecker", "-v", *KERNEL_MODULES], env, "kernel.log")
        require(sorted(re.findall(r"^replaying (\S+)$", raw, re.M)) == sorted(KERNEL_MODULES),
                "Separate kernel replay omitted or added a module")
        state["kernel_replay"]["modules"] = list(KERNEL_MODULES)
        enter("finite_examples")
        filename = "verification/finite_examples.py"
        script = run/"finite_examples.py"
        script.write_bytes(read_pinned(package, filename, spec["identities"][filename]))
        _, state["finite_examples"] = recorded([sys.executable, "-I", "-B", script], env, "finite_examples.log")
        finite = run/"finite-results.json"
        require(sha(finite.read_bytes()) == spec["identities"]["verification/finite-results.json"],
                "Independent permanent or cube-sum enumeration changed")
        state["finite_examples"].update(file=finite.name, result_sha256=sha(finite.read_bytes()))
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fc", required=True, type=Path, help="pinned Formal Conjectures checkout with support caches")
    parser.add_argument("--out", required=True, type=Path, help="parent of independent per-invocation directories")
    args = parser.parse_args()
    return run_replay(args.fc.expanduser().resolve(), args.out.expanduser().resolve())


if __name__ == "__main__":
    raise SystemExit(main())
