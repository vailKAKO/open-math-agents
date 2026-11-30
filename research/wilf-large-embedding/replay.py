#!/usr/bin/env python3
"""Replay Sammartano's large-embedding Wilf theorem and its independent controls."""
import argparse
from datetime import datetime, timezone
from hashlib import sha1, sha256
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
from tempfile import NamedTemporaryFile, mkdtemp
import time


PACKAGE = Path(__file__).resolve().parent
SUPPORT = "FormalConjecturesForMathlib.NumberTheory.NumericalSemigroup"
UMBRELLA = "FormalConjecturesForMathlib"
UTILITY = "FormalConjecturesUtil"
ORIGINAL = "FormalConjectures.Wikipedia.WilfNumericalSemigroupConjecture"
R2 = "OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R2"
PROOF = "WilfLargeEmbedding"
DONOR = "AcceptedDonor"
MODULES = (SUPPORT, UMBRELLA, UTILITY, ORIGINAL, R2, PROOF, DONOR,
           "NativeControls", "BranchArithmetic", "EndpointAudit", "DonorAudit")
FC_SOURCES = MODULES[:4]
KERNEL_MODULES = (SUPPORT, ORIGINAL, R2, PROOF)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
STUBS = {"WilfNumericalSemigroupConjecture." + suffix for suffix in
         ("wilf_numerical_semigroup_conjecture", "wilf_conjecture_embedding_dim_le_three")}
PROVENANCE_SHA = "9e471dc38a74a18c64ad64083f6ba5cdb20e467fa0b486e260a132539671154d"
IMPORT = re.compile(r"^(?:(?:public|private|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?([^\s]+)[ \t]*$", re.M)
PRINT_HEADER = re.compile(r"^'([^'\r\n]+)'\s+(?=depends\s+on\s+axioms\b|does\s+not\s+depend\s+on\s+any\s+axioms\b)", re.M)
PRINT_BODY = re.compile(r"(?:depends\s+on\s+axioms\s*:\s*\[([^\]]*)\]|does\s+not\s+depend\s+on\s+any\s+axioms)[ \t]*\r?$", re.M)
WARNING = re.compile(r"^.*?:(\d+):(\d+): warning: (.*)$", re.M)


class ReplayFailure(ValueError):
    """Verification failure suitable for a portable receipt."""


def require(ok, message):
    if not ok:
        raise ReplayFailure(message)


def digest(data):
    return sha256(data).hexdigest()


def identity(data):
    return {"bytes": len(data), "sha256": digest(data),
            "git_blob": sha1(f"blob {len(data)}\0".encode() + data).hexdigest()}


def module_path(name, extension):
    return Path(*name.split(".")).with_suffix(extension)


def declared_imports(source):
    names = ["Init"]
    for spelling in IMPORT.findall(source):
        parts = spelling.split(".")
        require(all(re.fullmatch(r"\w+|«\w+»", p) for p in parts), "Unrecognized module name in pinned source")
        names.append(".".join(p.removeprefix("«").removesuffix("»") for p in parts))
    return list(dict.fromkeys(names))


def now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def elapsed(start):
    return round(time.monotonic() - start, 3)


def save(path, state):
    with NamedTemporaryFile(dir=path.parent, mode="w", encoding="utf-8", delete=False) as tmp:
        temporary = Path(tmp.name)
        try:
            json.dump(state, tmp, ensure_ascii=False, indent=2)
            tmp.write("\n")
            tmp.flush()
            os.fsync(tmp.fileno())
            tmp.close()
            temporary.replace(path)
        finally:
            tmp.close()
            temporary.unlink(missing_ok=True)


def verified_file(root, name, expected):
    file = root / name
    require(file.is_file(), f"Missing file: {name}")
    data = file.read_bytes()
    require(digest(data) == expected, f"SHA-256 mismatch: {name}")
    return data


def release_files(package, out):
    files = set()
    for directory, subdirs, names in os.walk(package):
        parent = Path(directory)
        subdirs[:] = [name for name in subdirs if name not in (".git", "__pycache__")
                      and not (parent == out and name.startswith("run-"))]
        for name in subdirs:
            require(not (parent / name).is_symlink(), "Unexpected symbolic link in release tree")
        files.update((parent / n).relative_to(package).as_posix() for n in names)
    return files - {"SHA256SUMS"}


def load_release(package, out=None):
    package = package.resolve()
    rows = {}
    for line in (package / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        require(match is not None, "Invalid SHA256SUMS row")
        checksum, name = match.groups()
        rel = PurePosixPath(name)
        require(not rel.is_absolute() and ".." not in rel.parts and rel.as_posix() == name
                and name not in rows and name != "SHA256SUMS", "Invalid or duplicate manifest path")
        file = package / name
        require(file.resolve() == file, f"Packaged input is a symbolic link: {name}")
        rows[name] = verified_file(package, name, checksum)
    require(release_files(package, out) == rows.keys(), "Distribution file inventory differs from SHA256SUMS")
    require("provenance.json" in rows, "Missing immutable provenance")
    spec_bytes = rows["provenance.json"]
    require(digest(spec_bytes) == PROVENANCE_SHA, "Immutable provenance digest mismatch")
    spec = json.loads(spec_bytes)
    sources = {}
    require([r["module"] for r in spec["modules"]] == list(MODULES), "Incomplete Lean replay chain")
    for row in spec["modules"]:
        module = row["module"]
        name = (Path("src") / module_path(module, ".lean")).as_posix()
        require(row["file"] == name and name in rows, f"Missing packaged Lean source: {module}")
        data = rows[name]
        require(all(row[k] == v for k, v in identity(data).items()), f"Source identity mismatch: {module}")
        sources[module] = data
    lean_paths = {row["file"] for row in spec["modules"]}
    require(lean_paths == {p for p in rows if p.endswith(".lean")},
            "Packaged Lean inventory differs from the replay chain")
    for name, checksum in spec["verified_inputs"].items():
        require(name in rows and digest(rows[name]) == checksum, f"Verification input mismatch: {name}")
    for name, item in spec["licenses"].items():
        require(name in rows and all(item[k] == v for k, v in identity(rows[name]).items()),
                f"License identity mismatch: {name}")
    mandatory = {"README.md", "replay.py", "verification/test_replay.py"}
    require(mandatory <= rows.keys(), "Incomplete distribution manifest")
    audit = json.loads(rows["verification/review-expectations.json"])
    require(set(audit["negative_controls"]) == STUBS and set(audit["printed_axioms"]) == set(MODULES),
            "Named audit inventory mismatch")
    return spec, sources, rows, audit


def check_slices(sources, spec):
    item = spec["copied_peak"]

    def lines(key):
        first, last = item[key + "_lines_inclusive"]
        return b"".join(sources[item[key + "_module"]].splitlines(keepends=True)[first-1:last])

    excerpt = lines("donor")
    require(excerpt == lines("target") and all(item[k] == v for k, v in identity(excerpt).items()),
            "Copied donor declarations differ")
    require(sources[DONOR].count(excerpt) == sources[PROOF].count(excerpt) == 1, "Donor excerpt is not unique")
    leaf = spec["literal_H2"]
    start = sources[R2].index(b"def H2 : Prop :=")
    end = sources[R2].index(b"\n\ntheorem main", start)
    require((start, end) == (leaf["start_byte"], leaf["end_byte_exclusive"]) and
            all(leaf[k] == v for k, v in identity(sources[R2][start:end]).items()), "Merged H2 slice differs")
    return {"donor_excerpt": identity(excerpt), "R2_H2": identity(sources[R2][start:end])}


def run_command(args, cwd, env):
    return subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, encoding="utf-8", errors="replace")


def environment(fc, spec, run):
    require(fc.is_dir(), "The --fc checkout directory is absent")
    pins = spec["pins"]
    host = {k: verified_file(fc, k, v) for k, v in spec["host_file_sha256"].items()}
    for row in spec["modules"]:
        if row["module"] in FC_SOURCES:
            verified_file(fc, row["file"].removeprefix("src/"), row["sha256"])
    manifest = json.loads(host["lake-manifest.json"])
    packages = fc / manifest["packagesDir"]
    env = os.environ.copy()
    for key in ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(key, None)
    env.update(GIT_OPTIONAL_LOCKS="0", GIT_NO_LAZY_FETCH="1", ELAN_TOOLCHAIN=pins["toolchain"])
    revisions = {row["name"]: row["rev"] for row in manifest["packages"]}
    require(revisions == pins["lake_packages"] and revisions["mathlib"] == pins["mathlib"],
            "Lake package revisions differ from the pins")
    for label, directory, expected in [("Formal Conjectures", fc, pins["formal_conjectures"])] + [
            (name, packages/name, rev) for name, rev in revisions.items()]:
        require(directory.is_dir(), f"Missing dependency checkout: {label}")
        result = run_command(["git", "rev-parse", "--verify", "HEAD"], directory, env)
        require(result.returncode == 0 and result.stdout.strip() == expected, f"Git revision mismatch: {label}")
    search = env.get("PATH", "") + os.pathsep + str(Path(env.get("ELAN_HOME", Path.home()/".elan"))/"bin")
    launcher = shutil.which("lean", path=search)
    require(launcher is not None, "Lean is unavailable on PATH or in the elan installation")
    prefix_info = run_command([launcher, "--print-prefix"], fc, env)
    require(prefix_info.returncode == 0, "Cannot find the installed pinned Lean toolchain")
    prefix = Path(prefix_info.stdout.strip()).resolve(strict=True)
    lean = prefix / "bin/lean"
    checker = prefix / "bin/leanchecker"
    require(lean.is_file() and checker.is_file(), "The pinned toolchain needs lean and leanchecker")
    version = run_command([lean, "--version"], fc, env)
    actual = re.fullmatch(r"Lean \(version ([\d.]+), ([\w.-]+), commit ([0-9a-f]+), \w+\)",
                          version.stdout.strip())
    require(version.returncode == 0 and actual and (actual[1], actual[3]) ==
            (pins["lean_version"], pins["lean_commit"]), "Lean version or compiler revision differs")
    libraries = Path(".lake/build/lib/lean")
    cache = fc / libraries
    private = run / "lib"
    env.update(PATH=str(lean.parent) + os.pathsep + search,
               LEAN_PATH=os.pathsep.join(str(p) for p in [private, cache] +
                                         [packages/name/libraries for name in revisions]))
    roots = {"Init": prefix/"lib/lean", "Lean": prefix/"lib/lean",
             "Mathlib": packages/"mathlib"/libraries, UMBRELLA: cache, UTILITY: cache}
    return env, lean, checker, roots, version.stdout.strip()


def expose_cached_siblings(private, cache):
    # Lean selects one root per package name. Forward only siblings of the fresh native module.
    for directory, owned in [(UMBRELLA, "NumberTheory"), (UMBRELLA + "/NumberTheory", "NumericalSemigroup")]:
        (private / directory).mkdir(parents=True, exist_ok=True)
        require((cache / directory).is_dir(), "Missing compiled FC support modules")
        for child in (cache / directory).iterdir():
            if child.name == owned or child.name.startswith(owned + "."):
                continue
            (private / directory / child.name).symlink_to(child, target_is_directory=child.is_dir())
    require((cache / UTILITY).is_dir(), "Missing compiled FormalConjecturesUtil submodules")
    (private / UTILITY).symlink_to(cache / UTILITY, target_is_directory=True)


def verify_objects(output, cwd, expected):
    # macOS may spell the same object using a filesystem alias. Identical suffixes are insufficient.
    try:
        resolved = {name: obj.resolve(strict=True) for name, obj in expected.items()}
        found = {(cwd / line).resolve(strict=True) for line in output.splitlines() if line}
    except (OSError, RuntimeError) as exc:
        raise ReplayFailure("Missing or unresolvable direct import object") from exc
    missing = sorted(name for name, obj in resolved.items() if obj not in found)
    require(not missing, "Wrong or missing direct import: " + ", ".join(missing))
    require(found == set(resolved.values()), "Unexpected direct import object")


def verify_private(path, lib):
    require(path.is_file() and path.resolve(strict=True) == lib.resolve() / path.relative_to(lib),
            "A private import did not resolve to its own newly built object")


def portable(text, aliases):
    replacements = {}
    for path, label in aliases.items():
        name = str(path)
        if len(name) > 1:
            replacements[name] = label
            if name.startswith(("/private/tmp/", "/private/var/")):
                replacements[name.removeprefix("/private")] = label
    for name in sorted(replacements, key=len, reverse=True):
        text = text.replace(name, replacements[name])
    return text


def recorded(command, env, run, aliases, log):
    start = time.monotonic()
    result = run_command(command, run, env)
    data = portable(result.stdout, aliases).encode()
    (run / log).write_bytes(data)
    return result, {"exit": result.returncode, "seconds": elapsed(start), "log": log, "log_sha256": digest(data)}


def axiom_list(raw):
    axioms = [a.strip() for a in raw.split(",")] if raw.strip() else []
    require(all(re.fullmatch(r"[\w.]+", a) for a in axioms) and len(axioms) == len(set(axioms)),
            "Malformed or duplicate axiom name")
    return sorted(axioms)


def parse_printed(output, expected):
    found = {}
    for header in PRINT_HEADER.finditer(output):
        name = header[1]
        require(name in expected and name not in found, "Unexpected or duplicate named axiom report")
        body = PRINT_BODY.match(output, header.end())
        require(body is not None, f"Malformed axiom report: {name}")
        axioms = axiom_list(body[1] or "")
        if name in STUBS:
            require("sorryAx" in axioms and set(axioms) <= ALLOWED | {"sorryAx"},
                    f"Upstream negative control failed: {name}")
        else:
            require(set(axioms) <= ALLOWED, f"Unexpected axiom: {name}")
        require(axioms == expected[name], f"Axiom set differs from the independent audit: {name}")
        found[name] = axioms
    require(found.keys() == expected.keys(), "Missing named axiom reports: " + ", ".join(sorted(expected.keys()-found.keys())))
    return found


def check_named(output, marker, expected):
    entries = re.findall(r"^" + marker + r" (\S+) \[([^\]]*)\][ \t]*$", output, re.M)
    found = {name: axiom_list(raw) for name, raw in entries}
    require(len(found) == len(entries) and found == expected and
            all(set(axioms) <= ALLOWED for axioms in found.values()), f"Incorrect reports: {marker}")
    return found


def check_names_file(path, count, checksum):
    data = verified_file(path.parent, path.name, checksum)
    names = data.decode().splitlines()
    require(len(names) == len(set(names)) == count, f"Wrong reachable name count: {path.name}")
    return {"file": "audits/" + path.name, "count": count, "sha256": checksum}


def compare_audits(module, output, run, expected, row):
    if module == "EndpointAudit":
        row["written_axioms"] = check_named(output, "DECL_AXIOMS", expected["written_axioms"])
        endpoints = re.findall(r"^ENDPOINT (\S+) reachable=(\d+) axioms=\[([^\]]*)\][ \t]*$", output, re.M)
        require(len(endpoints) == len(expected["endpoints"]) and
                {n for n, _, _ in endpoints} == expected["endpoints"].keys(), "Incorrect endpoint reports")
        row["closures"] = {}
        for name, count, raw in endpoints:
            ref = expected["endpoints"][name]
            require(int(count) == ref["count"] and set(axiom_list(raw)) == ALLOWED, f"Endpoint audit mismatch: {name}")
            row["closures"][name] = check_names_file(run/"audits"/(name+".txt"), ref["count"], ref["names_sha256"])
    if module == "DonorAudit":
        donor = expected["donor"]
        matched = sorted(re.findall(r"^MATCHED_TYPE_AND_BODY (\S+)$", output, re.M))
        require(matched == donor["matched_types_and_bodies"], "Incomplete or changed donor type/body comparison")
        total = re.findall(r"^PEAK_CLOSURES_EQUAL locals=(\d+) imports=(\d+)$", output, re.M)
        require(total == [(str(len(matched)), str(donor["external_count"]))], "Donor closure size mismatch")
        row["matching_types_and_bodies"] = matched
        row["donor_and_copy_axioms"] = check_named(output, "DONOR_AND_COPY_AXIOMS", donor["axioms"])
        row["donor_imports"] = check_names_file(run/"audits/peak-imports.txt", donor["external_count"],
                                                 donor["sorted_external_names_sha256"])


def compile_module(module, source, row, lean, roots, env, run, aliases, audit):
    private = run / "lib"
    rel = module_path(module, ".lean")
    input_file = run / "src" / rel
    target = private / module_path(module, ".olean")
    target.parent.mkdir(parents=True, exist_ok=True)
    require(not os.path.lexists(target) and target.parent.resolve() == target.parent, "Target object is not fresh")
    expected, bundled = {}, []
    for dep in declared_imports(source.decode()):
        if dep in MODULES:
            obj = private / module_path(dep, ".olean")
            verify_private(obj, private)
            bundled.append(dep)
        else:
            root = dep.split(".")[0]
            require(root in roots, f"Unknown external module origin: {dep}")
            obj = roots[root] / module_path(dep, ".olean")
        expected[dep] = obj
    dep_result, row["dependencies"] = recorded([lean, "--deps", input_file], env, run, aliases, f"logs/{module}.deps")
    require(dep_result.returncode == 0, f"Lean --deps failed: {module}")
    verify_objects(dep_result.stdout, run, expected)
    row["private_imports"] = bundled
    row["external_imports"] = sorted(expected.keys() - set(bundled))
    flags = [] if module == ORIGINAL else ["-DwarningAsError=true"]
    proc, row["compiler"] = recorded([lean, "-j2", "--root="+str(run/"src"), *flags, "-o", target, input_file],
                                     env, run, aliases, f"logs/{module}.log")
    require(proc.returncode == 0, f"Lean compilation failed: {module}")
    verify_private(target, private)
    warnings = WARNING.findall(proc.stdout)
    expected_warnings = [("97","8","declaration uses " + chr(96)+"sorry"+chr(96)),
                         ("104","8","declaration uses " + chr(96)+"sorry"+chr(96))] if module == ORIGINAL else []
    require(warnings == expected_warnings and proc.stdout.count("warning:") == len(warnings),
            f"Unexpected compiler warnings: {module}")
    row["warnings"] = [{"line":int(line),"column":int(col),"message":msg} for line,col,msg in warnings]
    row["object_sha256"] = digest(target.read_bytes())
    row["printed_axioms"] = parse_printed(proc.stdout, audit["printed_axioms"][module])
    compare_audits(module, proc.stdout, run, audit, row)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fc", required=True, type=Path, help="pinned Formal Conjectures checkout with its compiled dependencies")
    parser.add_argument("--out", required=True, type=Path, help="parent of unique private replay directories")
    args = parser.parse_args(argv)
    start = time.monotonic()
    out = args.out.expanduser().resolve()
    out.mkdir(parents=True, exist_ok=True)
    run = Path(mkdtemp(prefix="run-", dir=out)).resolve()
    receipt = run / "receipt.json"
    state = {"schema_version":1, "run_id":run.name, "status":"running", "started_utc":now(),
             "current_stage":"integrity", "modules":[], "threads":2}
    save(receipt, state)
    print(f"Receipt for this invocation: {receipt}", flush=True)
    aliases = {Path.home():"<home>", PACKAGE:"<package>", run:"<run>"}

    def begin(stage):
        state["current_stage"] = stage
        save(receipt, state)
        print(f"Checking {stage}", flush=True)

    try:
        for directory in ("logs","audits","lib","src","verification"):
            (run/directory).mkdir()
        state["driver_sha256"] = digest((PACKAGE/"replay.py").read_bytes())
        state["release_manifest_sha256"] = digest((PACKAGE/"SHA256SUMS").read_bytes())
        spec, sources, files, audit = load_release(PACKAGE, out)
        state["provenance_sha256"] = PROVENANCE_SHA
        state["slices"] = check_slices(sources, spec)
        state["pins"] = spec["pins"]
        begin("environment")
        fc = args.fc.expanduser().resolve()
        aliases[fc] = "<fc>"
        env, lean, checker, roots, state["lean"] = environment(fc, spec, run)
        aliases[lean.parent.parent] = "<toolchain>"
        state["external_cache"] = ["Lean standard library", "pinned Mathlib and Lake packages",
                                   "FC support siblings and utility submodules"]
        expose_cached_siblings(run/"lib", roots[UTILITY])
        for module, data in sources.items():
            path = run/"src"/module_path(module, ".lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        for module, source in sources.items():
            row = {"module":module, "source_sha256":digest(source), "bytes":len(source)}
            state["modules"].append(row)
            begin(module)
            compile_module(module, source, row, lean, roots, env, run, aliases, audit)
            save(receipt, state)

        begin("leanchecker")
        proc, state["kernel_replay"] = recorded([checker, "-v", *KERNEL_MODULES], env, run, aliases, "logs/kernel.log")
        checked = re.findall(r"^replaying (\S+)$", proc.stdout, re.M)
        require(proc.returncode == 0 and sorted(checked) == sorted(KERNEL_MODULES),
                "Separate kernel replay failed or omitted a target")
        state["kernel_replay"].update(origin="this invocation", modules=sorted(checked))

        begin("finite_controls")
        for name in ("independent.py","finite_probe.py","compare_probe.py"):
            (run/"verification"/name).write_bytes(files["verification/"+name])
        finite = state["finite_controls"] = {}
        expected = json.loads(files[audit["finite"]["expected_file"]])
        for script in ("independent","compare_probe"):
            proc, finite[script] = recorded([sys.executable, "-I", "-B", run/"verification"/(script+".py")],
                                            env, run, aliases, f"logs/{script}.log")
            require(proc.returncode == 0, f"Finite check failed: {script}")
            if script == "independent":
                require(json.loads((run/"audits/finite.json").read_bytes()) == expected,
                        "Finite census or concrete semigroup controls differ")
            else:
                comparison = json.loads(proc.stdout)
                ref = audit["finite"]
                require(comparison["matched_rows"] == ref["eligible"] and
                        comparison["ordered_records_sha256"] == ref["ordered_records_sha256"] and
                        comparison["original_stdout_sha256"] == ref["original_stdout_sha256"] and
                        comparison["counts"] == {k:v for k,v in expected["counts"].items() if k!="complement"},
                        "Original and independent finite records differ")
                finite["comparison"] = comparison
        state["private_import_edges"] = sum(len(r["private_imports"]) for r in state["modules"])
        state.update(status="passed", current_stage="complete")
    except (Exception, KeyboardInterrupt) as exc:
        if isinstance(exc, ReplayFailure):
            message = portable(str(exc), aliases)
        else:
            message = "Interrupted" if isinstance(exc, KeyboardInterrupt) else "Unexpected replay failure"
            (run/"failure.log").write_text(portable(str(exc), aliases)+"\n", encoding="utf-8")
            message += ". See failure.log"
        state.update(status="failed", error={"type":type(exc).__name__, "message":message})
        print(message, file=sys.stderr)
    state.update(finished_utc=now(), seconds=elapsed(start))
    save(receipt, state)
    print(f"{state['status']} at {state['current_stage']} in {state['seconds']:.3f} s", flush=True)
    return int(state["status"] != "passed")


if __name__ == "__main__":
    raise SystemExit(main())
