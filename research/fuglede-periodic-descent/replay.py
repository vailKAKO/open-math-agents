#!/usr/bin/env python3
"""Replay periodic-spectrum descent, its literal finite cyclic consumers and finite checks."""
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
SPEC_SHA = 'e80919c9a2b8f0def6290dc22854c8ec31d98afd336398de56343e3dd7c57120'
ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}
LIBRARY = Path('.lake/build/lib/lean')
ORIGINAL = 'FormalConjectures.Wikipedia.Fuglede'
CATALOGUE = 'Fuglede.FugledeConjecture.variants.dim_1'
PROOF = 'PeriodicFuglede'
CONSUMER = 'PeriodicConsumer'
PROOF_SHA = 'd5993e454bb25c23936527008fae27245bf29f4e52f16da79b87f002cb6849c8'
CONSUMER_SHA = 'e2fb2e53fe64a0e224178b708dc87bb76f142c2bd1efac8323d55a95d3528b1a'
KERNEL_MODULES = ('CyclicFibers', PROOF, CONSUMER, 'PeriodicControls', 'NativeControls', 'ReviewAudit')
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
    roots = {"Init":prefix/"lib/lean", "Lean":prefix/"lib/lean", "Mathlib":packages/"mathlib"/LIBRARY, "FormalConjecturesUtil":cache}
    return env, lean, roots, version.stdout.strip()


def check_dependencies(output, cwd, expected):
    found = {(cwd / path).resolve(strict=True) for path in output.splitlines() if path}
    intended = {path.resolve(strict=True) for path in expected.values()}
    require(found == intended, "Lean --deps resolved a different direct import object")


def load_inputs(package):
    spec = json.loads(read_pinned(package, 'provenance.json', SPEC_SHA))
    modules = spec['modules']
    names = [r['module'] for r in modules]
    require(len(set(names)) == len(names) == 22, 'Expected 22 distinct modules')
    expected_files = {package / 'src' / module_file(n, '.lean') for n in names}
    require(expected_files == set((package / 'src').rglob('*.lean')), 'Incomplete or unexpected Lean source inventory')
    sources = {}
    for row in modules:
        name = row['module']
        filename = (Path('src') / module_file(name, '.lean')).as_posix()
        require(filename == row['file'], f'Incorrect source path for {name}')
        data = read_pinned(package, filename, row['sha256'])
        direct = ['Init', *[m for line in re.findall(r'^(?:public )?import ([^\r\n]+)$', data.decode(), re.M)
                             for m in line.split()]]
        require(len(data) == row['bytes'] and direct == row['direct_imports'], f'Source inventory mismatch: {name}')
        require(all(m in sources for m in direct if m in names), f'Incorrect build order: {name}')
        blob = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
        require(blob == row['git_blob'], f'Git blob mismatch for {name}')
        sources[name] = data
    require(sha(sources[PROOF]) == PROOF_SHA and sha(sources[CONSUMER]) == CONSUMER_SHA,
            'Frozen mathematical source mismatch')
    for clause, entry in spec['native_clauses'].items():
        raw = sources[entry['module']]
        start = raw.index(f'def {clause} : Prop :=\n'.encode())
        end = raw.index(b'\n\n', start) + 1
        require((start, end - start, sha(raw[start:end])) == (entry['offset'], entry['bytes'], entry['sha256']),
                f'Actual registered declaration mismatch: {clause}')
    identities = {path: read_pinned(package, path, h) for path, h in spec['identities'].items()}
    audit = json.loads(identities['verification/independent/expectations.json'])
    require(set(audit['printed']) == set(names), 'Named kernel audits do not match packaged modules')
    return spec, sources, audit


def axiom_names(raw):
    names = [v.strip() for v in raw.split(',') if v.strip()]
    require(len(names) == len(set(names)), 'Duplicate axiom in a kernel report')
    return sorted(names)


def check_axioms(output, expected):
    observed = {}
    for decl, raw in PRINTED.findall(output):
        require(decl not in observed, f'Duplicate named axiom report: {decl}')
        observed[decl] = axiom_names(raw)
    require(observed == expected and all(set(v) <= ALLOWED for v in observed.values()),
            'Missing, unexpected or forbidden named axioms')
    return observed


def check_graph(output, expected):
    declarations = {}
    for mod, name, raw in re.findall(r'^AX (\S+) (\S+) \[([^\]]*)\]$', output, re.M):
        ax = axiom_names(raw)
        require(name not in declarations and set(ax) <= ALLOWED, f'Invalid declaration axiom closure: {name}')
        declarations[name] = {'module':mod, 'axioms':ax}
    require(declarations == expected['declarations'] and len(declarations) == 90,
            'Incomplete or changed private/generated declaration audit')
    counts = re.findall(r'^MODULE_DECLARATIONS (\S+) (\d+)$', output, re.M)
    require(len(counts) == 7 and {m:int(n) for m,n in counts} == expected['module_counts']
            and re.findall(r'^CHECKED_DECLARATIONS (\d+)$', output, re.M) == ['90'], 'Module inventory mismatch')
    routes = {}
    edges = re.findall(r'^ROUTE (\S+) (\S+)$', output, re.M)
    for name, count, uses_prior in re.findall(r'^REACH (\S+) (\d+) (true|false)$', output, re.M):
        require(name not in routes, 'Duplicate dependency root')
        routes[name] = dict(marked_constants=int(count), uses_prior_commonAt=uses_prior == 'true',
                            checked_dependencies=sorted(dep for n,dep in edges if n == name))
    require(len(routes) == 7 and routes == expected['routes'] and all(n in routes for n,_ in edges),
            'Required conditional and unconditional dependency routes differ')
    control = re.findall(r'^CATALOGUE_CONTROL (\S+) \[([^\]]*)\]$', output, re.M)
    require(len(control) == 1 and control[0][0] == CATALOGUE and
            axiom_names(control[0][1]) == sorted(ALLOWED | {'sorryAx'}), 'Expected catalogue placeholder control')
    return dict(declarations=len(declarations), modules=len(counts), routes=routes,
                catalogue_positive_control={CATALOGUE:axiom_names(control[0][1])})


def finite_result(text, expected):
    obj = json.loads(text)
    require(obj == expected, 'Fresh finite arithmetic differs from the independent reference')
    negative = obj['without_periodicity']
    require(negative['sizes'] == [6, 0] and negative['same_quotient_distinct_membership'] == [0, 18]
            and 0 in negative['K'] and 18 not in negative['K'], 'Inverse-image omission control failed')
    partners = obj['exhaustive_fixed_K']
    require(len(partners['compatible_W']) == 36 and partners['upstairs_target_counts_equal_one'] == 1296,
            'Fixed common complement control failed')
    return obj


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
        state.update(pins=spec["pins"], research_proof_sha256=PROOF_SHA, native_consumer_sha256=CONSUMER_SHA,
                     registered_steps_closed=0)
        module_names = set(sources)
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
                if dep in module_names:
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
            flags = [] if name == ORIGINAL else ["-DwarningAsError=true"]
            raw, stage["compiler"] = recorded([lean, "-j2", "--root="+str(run/"src"), *flags, "-o", obj, source],
                                               env, name+".log")
            warnings = re.findall(r"^.*?:(\d+):(\d+): warning: (.*)$", raw, re.M)
            native = [(str(line), "8", "declaration uses " + chr(96) + "sorry" + chr(96)) for line in (47,59,71)]
            require(warnings == (native if name == ORIGINAL else []) and raw.count("warning:") == len(warnings),
                    f"Unexpected compiler diagnostics: {name}")
            require(obj == obj.resolve(strict=True) and obj.is_file(), f"Missing fresh object: {name}")
            private_objects[name] = stage["object_sha256"] = sha(obj.read_bytes())
            stage["warnings"] = [f"{line}:{col}: {text}" for line,col,text in warnings]
            stage["named_axioms"] = check_axioms(raw, expectations["printed"][name])
            if name == "ReviewAudit":
                state["declaration_audit"] = check_graph(raw, expectations)
            save(receipt, state)
            print(f"{name}: {stage['compiler']['seconds']:.3f} s", flush=True)
        enter("finite-controls")
        raw, state["finite_check"] = recorded([sys.executable,"-I","-B",package/"finite_controls.py"], env, "finite-controls.log")
        expected = json.loads(read_pinned(package, "verification/independent/finite-controls.json",
                                           spec["identities"]["verification/independent/finite-controls.json"]))
        save(run/"finite-controls.json", finite_result(raw, expected))
        state["finite_check"]["result_sha256"] = sha((run/"finite-controls.json").read_bytes())
        enter("leanchecker")
        raw, state["kernel_replay"] = recorded([lean.parent/"leanchecker", "-v", *KERNEL_MODULES], env, "kernel.log")
        require(sorted(re.findall(r"^replaying (\S+)$", raw, re.M)) == sorted(KERNEL_MODULES),
                "Separate kernel replay omitted or added a module")
        state["kernel_replay"]["modules"] = list(KERNEL_MODULES)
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
