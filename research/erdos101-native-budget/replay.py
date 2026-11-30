#!/usr/bin/env python3
"""Rebuild the Erdős 101 native-budget proof and checks in a private run directory."""

import argparse
from collections import Counter
from datetime import datetime, timezone
from hashlib import sha1, sha256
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
ORIGINAL = "FormalConjectures.ErdosProblems.101"
R37 = "OMAReductions.R_Erdos101_erdos_101_R37"
PARENT = R37 + "_H2_R2"
RESIDUAL = PARENT + "_H2_R1"
NS = "Erdos101NativeRepair."
CORE = NS + "AcceptedRobustCore"
CUT = NS + "AcceptedOrderedCut"
PEEL = NS + "NativePeeling"
CALLER = NS + "OrderedCutConsumer"
EXACT = NS + "ExactConsumer"
CONSUMER = NS + "ImportedEndpoint"
CONTROLS = "ReviewControls"

# --deps reports Init twice for sources using the legacy module header.
IMPORTS = {
    ORIGINAL: ("Init", "FormalConjecturesUtil"),
    R37: ("Init", ORIGINAL),
    PARENT: ("Init", R37),
    RESIDUAL: ("Init", PARENT, "Mathlib"),
    CORE: ("Init", R37, "Mathlib"),
    CUT: ("Init", PARENT),
    PEEL: ("Init", ORIGINAL),
    CALLER: ("Init", PARENT),
    EXACT: ("Init", PEEL, CALLER, CORE, CUT, RESIDUAL),
    CONSUMER: ("Init", EXACT),
    CONTROLS: ("Init", EXACT),
}
UPSTREAM = {
    ORIGINAL: "FC",
    R37: "R37",
    PARENT: "R37.H2.R2",
    RESIDUAL: "R37.H2.R2.H2.R1",
    CORE: "Erdos101.erdos_101.R37.H1",
    CUT: "Erdos101.erdos_101.R37.H2.R2.H1",
}
EXPORTS = {CORE: NS + "acceptedRobustCore", CUT: NS + "acceptedOrderedCut"}
PEEL_AUDITS = {NS + "exists_induced_min_degree", NS + "native_peeling"}
ENDPOINT = NS + "erdos101_of_remaining_sparsity"
EXACT_AUDITS = {ENDPOINT, NS + "budgeted_bound_of_sparsity", NS + "r37_H2_of_sparsity"}
AUDITS = {
    PEEL: PEEL_AUDITS,
    EXACT: EXACT_AUDITS,
    CONSUMER: {ENDPOINT},
    CONTROLS: PEEL_AUDITS | EXACT_AUDITS | set(EXPORTS.values()) |
        {NS + "BudgetedSecantBound", NS + "r37_H2_of_budgeted_bound"} |
        {"E101NativeAudit." + name for name in (
            "perPartBudgetDoesNotBoundUnion", "fullSecantBoundRestricts", "zeroOrderStrictBoundary",
            "fourTracePoints", "retainedPositiveTraces", "literalResidual",
            "exactConditionalEndpoint", "originalCounterexampleWouldRefuteSparsity",
        )},
}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_HEADER = re.compile(
    r"^[ \t]*'([^'\r\n]+)'\s+(?=depends\s+on\s+axioms\b|does\s+not\s+depend\s+on\s+any\s+axioms\b)",
    re.MULTILINE,
)
AXIOM_BODY = re.compile(
    r"(?:depends\s+on\s+axioms\s*:\s*\[([^\]]*)\]|does\s+not\s+depend\s+on\s+any\s+axioms)[ \t]*\r?$",
    re.MULTILINE,
)
DOC_WARNING = "This file has no module docstring (`/-! ... -/`). Add one after the imports to document the file."
WARNINGS = {
    ORIGINAL: ["declaration uses `sorry`"],
    CORE: [DOC_WARNING],
    CUT: [DOC_WARNING, "Variable name `htie` is not explicitly referenced."],
}
COMPARISON = "verification/source-comparison.json"
REVIEW = "verification/independent-evidence.json"
FINITE = "verification/finite_score.py"
FINITE_RESULT = "verification/finite-score.json"


class ReplayFailure(ValueError):
    """A verification failure with a path-independent message."""


def now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def elapsed(start):
    return round(time.monotonic() - start, 3)


def digest(data):
    return sha256(data).hexdigest()


def identity(data):
    size = len(data)
    blob = sha1(b"blob " + str(size).encode("ascii") + b"\0" + data).hexdigest()
    return {"bytes": size, "sha256": digest(data), "git_blob": blob}


def source_path(module, suffix):
    return Path(*module.split(".")).with_suffix(suffix)


def read_verified(root, name, sha256_pin):
    path = root / name
    if not path.is_file():
        raise ReplayFailure(f"Required file is absent: {name}")
    data = path.read_bytes()
    if digest(data) != sha256_pin:
        raise ReplayFailure(f"SHA-256 mismatch for {name}")
    return data


def validate_sources(spec, comparison):
    modules = spec["modules"]
    if [row["module"] for row in modules] != list(IMPORTS):
        raise ReplayFailure("Expected the full Lean module list in dependency order")
    src = PACKAGE / "src"
    files = {source_path(name, ".lean") for name in IMPORTS}
    if {path.relative_to(src) for path in src.rglob("*.lean")} != files:
        raise ReplayFailure("The packaged Lean file inventory differs from the replay chain")

    sources = {}
    for row in modules:
        module = row["module"]
        name = (Path("src") / source_path(module, ".lean")).as_posix()
        data = read_verified(PACKAGE, name, row["sha256"])
        actual = identity(data)
        if row["file"] != name or any(row[key] != value for key, value in actual.items()):
            raise ReplayFailure(f"Source identity differs for {name}")
        sources[module] = data
        if module not in UPSTREAM:
            continue
        upstream = comparison["immutable_sources"][UPSTREAM[module]]
        if module in EXPORTS:
            original = b"theorem OMA.solution :"
            export = f"theorem {EXPORTS[module]} :".encode("ascii")
            if data.count(export) != 1 or original in data:
                raise ReplayFailure(f"Expected exactly one export rename for {module}")
            if row["export_rename"] != {"from": "OMA.solution", "to": EXPORTS[module]}:
                raise ReplayFailure(f"Wrong export rename record for {module}")
            data = data.replace(export, original)
        if any(upstream[key] != value for key, value in identity(data).items()):
            raise ReplayFailure(f"Upstream source identity differs for {module}")

    leaf = spec["literal_residual"]
    reducer = sources[RESIDUAL]
    start = reducer.index(b"def H2 : Prop :=")
    stop = reducer.index(b"\n\nlemma blocks_pairwise_disjoint", start)
    actual = identity(reducer[start:stop])
    name = "OMA." + RESIDUAL.split(".")[1] + ".H2"
    if (leaf != dict(module=RESIDUAL, start_zero_based=start, end_exclusive=stop, declaration=name, **actual)
            or actual != comparison["unresolved_sparsity_H2"]):
        raise ReplayFailure("The exact registered H2 source slice differs")
    return sources


def save(path, result):
    # A reader sees one complete JSON document even while the run updates it.
    with NamedTemporaryFile(dir=path.parent, mode="w", encoding="utf-8", delete=False) as tmp:
        temporary = Path(tmp.name)
        try:
            json.dump(result, tmp, indent=2, ensure_ascii=False)
            tmp.write("\n")
            tmp.flush()
            os.fsync(tmp.fileno())
            tmp.close()
            temporary.replace(path)
        finally:
            tmp.close()
            temporary.unlink(missing_ok=True)


def run_command(command, cwd, env=None):
    return subprocess.run(
        command, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        encoding="utf-8", errors="replace",
    )


def command_output(command, cwd, env, description):
    proc = run_command(command, cwd, env)
    if proc.returncode:
        raise ReplayFailure(f"{description} failed with exit {proc.returncode}")
    return proc.stdout.strip()


def check_environment(fc, spec):
    if not fc.is_dir():
        raise ReplayFailure("The --fc checkout directory is absent")
    pins = spec["pins"]
    host = {name: read_verified(fc, name, pin) for name, pin in spec["host_file_sha256"].items()}
    manifest = json.loads(host["lake-manifest.json"])
    mathlib = fc / manifest["packagesDir"] / "mathlib"
    revisions = [row["rev"] for row in manifest["packages"] if row["name"] == "mathlib"]
    if revisions != [pins["mathlib"]]:
        raise ReplayFailure("Mathlib's Lake manifest revision differs from the pin")

    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "GIT_DIR", "GIT_WORK_TREE"):
        env.pop(key, None)
    for path, pin, label in ((fc, pins["formal_conjectures"], "Formal Conjectures"),
                             (mathlib, pins["mathlib"], "Mathlib")):
        if not path.is_dir():
            raise ReplayFailure(f"The {label} dependency checkout is missing")
        head = command_output(["git", "rev-parse", "--verify", "HEAD"], path, env, f"{label} Git check")
        if head != pin:
            raise ReplayFailure(f"The {label} checkout is at a different Git revision")

    lake = shutil.which("lake", path=env.get("PATH"))
    if not lake:
        env["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + env.get("PATH", "")
        lake = shutil.which("lake", path=env["PATH"])
    if not lake:
        raise ReplayFailure("Lake is unavailable. Add the pinned toolchain to PATH")
    command = [lake, "env", sys.executable, "-I", "-B", "-c", "import json, os; print(json.dumps(dict(os.environ)))"]
    env = json.loads(command_output(command, fc, env, "Lake environment"))
    lean = shutil.which("lean", path=env["PATH"])
    if not lean:
        raise ReplayFailure("The Lake environment did not expose Lean")
    version = command_output([lean, "--version"], fc, env, "Lean version check")
    build = re.fullmatch(r"Lean \(version ([0-9.]+), ([\w.-]+), commit ([a-f0-9]+), \w+\)", version)
    if not build or (build[1], build[3]) != (pins["lean_version"], pins["lean_commit"]):
        raise ReplayFailure("The Lean version or compiler commit differs from the pin")
    prefix = Path(command_output([lean, "--print-prefix"], fc, env, "Lean library path check"))
    external = {
        "Init": prefix / "lib/lean/Init.olean",
        "Mathlib": mathlib / ".lake/build/lib/lean/Mathlib.olean",
        "FormalConjecturesUtil": fc / ".lake/build/lib/lean/FormalConjecturesUtil.olean",
    }
    for module, obj in external.items():
        if not obj.is_file():
            raise ReplayFailure(f"The dependency cache is missing {module}.olean")
    return lean, env, version, external


def parse_axioms(output, expected):
    parsed = {}
    for header in AXIOM_HEADER.finditer(output):
        name = header[1]
        if name not in expected:
            raise ReplayFailure("Unexpected named axiom report")
        if name in parsed:
            raise ReplayFailure(f"Duplicate axiom report for {name}")
        body = AXIOM_BODY.match(output, header.end())
        if not body:
            raise ReplayFailure(f"Malformed axiom report for {name}")
        raw = body[1] or ""
        axioms = [token.strip() for token in raw.split(",")] if raw.strip() else []
        if len(axioms) != len(set(axioms)) or not set(axioms) <= ALLOWED_AXIOMS:
            raise ReplayFailure(f"Unexpected axiom dependencies for {name}")
        parsed[name] = axioms
    if parsed.keys() != expected:
        raise ReplayFailure("Missing named axiom reports for " + ", ".join(sorted(expected - parsed.keys())))
    return parsed


def check_warnings(output, module):
    actual = re.findall(r"^(?:.*:\d+:\d+: )?warning: (.*)$", output, re.MULTILINE)
    if actual != WARNINGS.get(module, []):
        raise ReplayFailure(f"Unexpected warnings for {module}")
    return actual


def verify_objects(output, cwd, expected):
    # Compare canonical paths for aliases such as macOS /var and /private/var.
    # Checking a basename or even a full module suffix admits stale cache files.
    resolved = {name: obj.resolve(strict=True) for name, obj in expected.items()}
    found = {(cwd / line).resolve(strict=True) for line in output.splitlines() if line}
    missing = [name for name, obj in resolved.items() if obj not in found]
    if missing:
        raise ReplayFailure("Wrong or missing object for direct import " + ", ".join(missing))
    if found != set(resolved.values()):
        raise ReplayFailure("Unexpected object among the direct imports")


def check_root_graph(output, expected):
    nodes = re.findall(r"^ROOT_REACH (\S+) (\S+)$", output, re.MULTILINE)
    ordered = "".join(f"{module} {name}\n" for module, name in sorted(nodes)).encode("utf-8")
    result = {
        "nodes": len(nodes),
        "per_module": dict(sorted(Counter(module for module, _ in nodes).items())),
        "sorted_root_proof_dependencies_sha256": digest(ordered),
    }
    if len(set(nodes)) != len(nodes) or result != expected:
        raise ReplayFailure("The checked root dependency graph differs from the independent audit")
    return result


def portable_log(output, fc, run):
    names = {str(PACKAGE): "<package>", str(fc): "<fc>", str(run): "<run>", str(Path.home()): "<home>"}
    for path, label in list(names.items()):
        if path.startswith(("/private/tmp/", "/private/var/")):
            names[path.removeprefix("/private")] = label
    for path in sorted(names, key=len, reverse=True):
        if path != "/":
            output = output.replace(path, names[path])
    return output


def record_command(command, fc, env, run, log_file):
    start = time.monotonic()
    proc = run_command(command, fc, env)
    output = portable_log(proc.stdout, fc, run).encode("utf-8")
    (run / log_file).write_bytes(output)
    return proc, {"exit": proc.returncode, "seconds": elapsed(start), "log": log_file, "output_sha256": digest(output)}


def compile_module(name, lean, fc, env, run, external, row):
    source = run / "src" / source_path(name, ".lean")
    target = run / "lib" / source_path(name, ".olean")
    target.parent.mkdir(parents=True, exist_ok=True)
    proc, row["dependencies"] = record_command(
        [lean, "--deps", str(source)], fc, env, run, f"logs/{name}.deps",
    )
    if proc.returncode:
        raise ReplayFailure(f"Lean --deps failed for {name} with exit {proc.returncode}")
    expected = {
        dep: run / "lib" / source_path(dep, ".olean") if dep in IMPORTS else external[dep]
        for dep in IMPORTS[name]
    }
    verify_objects(proc.stdout, fc, expected)
    row["fresh_private_imports"] = [dep for dep in expected if dep in IMPORTS]
    row["external_imports"] = [dep for dep in expected if dep not in IMPORTS]

    flags = [] if name in WARNINGS else ["-DwarningAsError=true"]
    command = [lean, "-j2", "--root=" + str(run / "src"), *flags, "-o", str(target), str(source)]
    proc, row["compiler"] = record_command(command, fc, env, run, f"logs/{name}.log")
    if proc.returncode:
        raise ReplayFailure(f"Lean compilation failed for {name} with exit {proc.returncode}")
    if target.is_symlink() or not target.is_file():
        raise ReplayFailure(f"Lean did not create a fresh object for {name}")
    row["warnings"] = check_warnings(proc.stdout, name)
    row["axioms"] = parse_axioms(proc.stdout, AUDITS.get(name, set()))
    return proc.stdout


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fc", required=True, type=Path, help="pinned Formal Conjectures Git checkout with cached dependencies")
    parser.add_argument("--out", required=True, type=Path, help="parent of a fresh private run directory")
    args = parser.parse_args(argv)
    start = time.monotonic()
    out = args.out.expanduser().resolve()
    out.mkdir(parents=True, exist_ok=True)
    run = Path(mkdtemp(prefix="run-", dir=out)).resolve()
    receipt = run / "receipt.json"
    state = {
        "schema_version": 1, "run_id": run.name, "status": "running", "started_utc": now(),
        "current_stage": "integrity", "stages": [], "threads": 2,
        "external_cache": ["Lean standard library", "Mathlib and Lake dependencies", "FormalConjecturesUtil"],
    }
    save(receipt, state)
    print(f"Receipt for this invocation: {receipt}", flush=True)

    def begin(stage):
        state["current_stage"] = stage
        save(receipt, state)
        print(f"Checking {stage}", flush=True)

    fc = args.fc
    try:
        fc = args.fc.expanduser().resolve()
        (run / "logs").mkdir()
        spec_bytes = (PACKAGE / "provenance.json").read_bytes()
        state.update(driver_sha256=digest(Path(__file__).read_bytes()), provenance_sha256=digest(spec_bytes))
        spec = json.loads(spec_bytes)
        inputs = {name: read_verified(PACKAGE, name, spec["verified_inputs"][name])
                  for name in (COMPARISON, REVIEW, FINITE, FINITE_RESULT)}
        comparison, review, finite_expected = (json.loads(inputs[name]) for name in (COMPARISON, REVIEW, FINITE_RESULT))
        sources = validate_sources(spec, comparison)
        if finite_expected != review["independent_finite_test"] or AUDITS[CONTROLS] != review["axioms"].keys():
            raise ReplayFailure("The packaged expectations differ from the independent review")
        state.update(
            lean_source_count=len(sources),
            proof_sha256={name: digest(sources[name]) for name in (PEEL, CALLER, EXACT)},
            literal_residual=spec["literal_residual"],
            review_input_sha256={name: digest(inputs[name]) for name in (COMPARISON, REVIEW)},
        )

        begin("environment")
        lean, env, state["lean"], external = check_environment(fc, spec)
        state["pins"] = spec["pins"]
        env["LEAN_PATH"] = os.pathsep.join((str(run / "lib"), env["LEAN_PATH"]))
        for name, data in sources.items():
            source = run / "src" / source_path(name, ".lean")
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_bytes(data)

        for name, data in sources.items():
            begin(name)
            row = {"module": name, "bytes": len(data), "source_sha256": digest(data)}
            state["stages"].append(row)
            output = compile_module(name, lean, fc, env, run, external, row)
            if name == CONTROLS:
                row["root_graph"] = check_root_graph(output, review["checked_graph"])
            save(receipt, state)

        begin("finite_score")
        finite = run / "finite_score.py"
        finite.write_bytes(inputs[FINITE])
        proc, state["finite_score"] = record_command(
            [sys.executable, "-I", "-B", str(finite)], fc, env, run, "logs/finite_score.log",
        )
        if proc.returncode:
            raise ReplayFailure(f"Finite score check failed with exit {proc.returncode}")
        counts = json.loads(proc.stdout)
        if counts != finite_expected:
            raise ReplayFailure("The finite score counts differ from the checked reference")
        state["finite_score"].update(counts=counts, source_sha256=digest(inputs[FINITE]))
        state["private_import_edges"] = sum(len(row["fresh_private_imports"]) for row in state["stages"])
        state["axiom_reports"] = sum(len(row["axioms"]) for row in state["stages"])
        state["distinct_axiom_declarations"] = len(AUDITS[CONTROLS])
        state.update(status="passed", current_stage="complete")
    except (Exception, KeyboardInterrupt) as exc:
        if isinstance(exc, ReplayFailure):
            message = str(exc)
        else:
            message = "Interrupted" if isinstance(exc, KeyboardInterrupt) else "Unexpected replay failure"
            log = run / "failure.log"
            log.write_text(portable_log(str(exc) + "\n", fc, run), encoding="utf-8")
            message += ". See failure.log"
        state.update(status="failed", error={"type": type(exc).__name__, "message": message})
        print(message, file=sys.stderr)

    state.update(finished_utc=now(), seconds=elapsed(start))
    save(receipt, state)
    print(f"{state['status']} at {state['current_stage']} in {state['seconds']:.3f} s", flush=True)
    return 0 if state["status"] == "passed" else 1


if __name__ == "__main__":
    raise SystemExit(main())
