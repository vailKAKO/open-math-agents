#!/usr/bin/env python3
"""Rebuild full-component saturation, both literal cyclic consumers and the independent checks."""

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
from tempfile import NamedTemporaryFile, mkdtemp
import time

PACKAGE = Path(__file__).resolve().parent
ORIGINAL = "FormalConjectures.Wikipedia.Fuglede"
PROOF = "SaturatedFuglede"
PROOF_SHA = "cbb00ad15cda7aa151d9890f438026f9870a71d79b1ac535e771d1731741e54c"
WORKER_MANIFEST_SHA = "e18901e0e4e1339bc21e47fc5b9fd5df1c2bbc106963b991ff879c5d0b453510"
RECEIPT_SHA = "a982f9f161265a912e3eb3909107337b3a9ae706f74d336f79e27ecb58f97a56"
REVIEW_SHA = "857698e87e7a05a32b1eef0afc5c33d87eb48ff7162a4d735cd43aa6105842c8"
PARENT = "OMAReductions.R_Fuglede_FugledeConjecture_variants_dim_1_R1"
MODULES = {ORIGINAL, PARENT, PARENT + "_H4_R1", PARENT + "_H4_R1_H2_R1", "FugledePrimePower",
           "FugledeAudit.PaperStatements", "FugledeAudit.FiniteFourierBasics", "ModularFourier",
           "TwoPrimePowerAlgebra", "TwoPrimePowerFuglede", "FiberTiling", PROOF, "SaturatedConsumer",
           "SaturatedControls", "NativeControls", "Audit", "SaturationBoundary", "SaturationEndpoint",
           "SaturationDependency"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def utc():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def save(path, data):
    with NamedTemporaryFile(dir=path.parent, mode="w", encoding="utf-8", delete=False) as handle:
        temporary = Path(handle.name)
        try:
            json.dump(data, handle, indent=2, ensure_ascii=False)
            handle.write("\n")
            handle.flush()
            os.fsync(handle.fileno())
        except BaseException:
            temporary.unlink(missing_ok=True)
            raise
    temporary.replace(path)


def pinned_bytes(entry, filename, expected):
    raw = (PACKAGE / filename).read_bytes()
    if entry["file"] != filename or entry["sha256"] != expected or digest(raw) != expected:
        raise ValueError(f"Frozen identity mismatch for {filename}")
    return raw


def validate(spec):
    review = json.loads(pinned_bytes(spec["independent_receipt"], "review-receipt.json", RECEIPT_SHA))
    pinned_bytes(spec["sealed_report"], "REVIEW.md", REVIEW_SHA)
    frozen = json.loads(pinned_bytes(spec["worker_manifest"], "worker-source-manifest.json", WORKER_MANIFEST_SHA))
    if frozen["pinned_environment"] != {"lean": spec["lean_toolchain"], "formal_conjectures": spec["formal_conjectures_commit"],
                                         "mathlib": spec["mathlib_commit"]}:
        raise ValueError("Host pins differ from the frozen work unit")
    modules = spec["modules"]
    names = {row["module"] for row in modules}
    paths = {p.relative_to(PACKAGE).as_posix() for p in (PACKAGE / "src").rglob("*.lean")}
    if names != MODULES or len(names) != len(modules) or paths != {m["file"] for m in modules}:
        raise ValueError("Expected the 19 complete, distinct packaged source modules")
    known = set()
    audits = set()
    supplied = {}
    for row in modules:
        name = row["module"]
        filename = "src/" + name.replace(".", "/") + ".lean"
        if row["file"] != filename:
            raise ValueError(f"Invalid module path for {name}")
        raw = (PACKAGE / filename).read_bytes()
        sealed = review["modules"][name]
        if (len(raw), digest(raw)) != (row["bytes"], row["sha256"]) or (row["bytes"], row["sha256"]) != (sealed["bytes"], sealed["sha256"]):
            raise ValueError(f"Source identity mismatch for {filename}")
        if name == PROOF and row["sha256"] != PROOF_SHA:
            raise ValueError("The main theorem differs from its immutable source")
        source = raw.decode()
        printed = re.findall(r"(?m)^#print axioms (\S+)$", source)
        expected = row["axioms"]
        if expected != sealed["axioms"] or any(not set(a) <= ALLOWED for a in expected.values()):
            raise ValueError(f"Invalid axiom-audit inventory in {name}")
        matches = [[full for full in expected if full == short or full.endswith("." + short)] for short in printed]
        if (any(len(one) != 1 for one in matches) or len(matches) != len(expected)
                or {one[0] for one in matches} != set(expected) or audits.intersection(expected)):
            raise ValueError(f"Invalid named source audits in {name}")
        audits.update(expected)
        imports = re.findall(r"(?m)^\s*(?:public\s+)?import\s+([^\r\n]+)$", source)
        direct = {m for line in imports for m in line.split() if m in names}
        if sorted(direct) != row["imports"] or row["imports"] != sealed["private_imports"] or not direct <= known:
            raise ValueError(f"Incorrect private import inventory or order for {name}")
        supplied[name] = (len(raw), digest(raw))
        known.add(name)
    if len(audits) != 67 or len(frozen["sources"]) != 16 or sum(r["bytes"] for r in frozen["sources"]) != 202189:
        raise ValueError("The frozen source or named audit inventory is incomplete")
    for entry in frozen["sources"]:
        name = entry["module"] or Path(entry["path"]).stem
        if supplied[name] != (entry["bytes"], entry["sha256"]):
            raise ValueError(f"The source for {name} differs from its frozen work-unit record")
    slices = spec["registered_declaration_slices"]
    if set(slices) != {"H1", "H2"}:
        raise ValueError("Expected both native declaration slices")
    for name, row in slices.items():
        if row != {"name": name, **review["native_slices"][name]}:
            raise ValueError("A native declaration pin differs from the independent receipt")
        raw = (PACKAGE / ("src/" + row["module"].replace(".", "/") + ".lean")).read_bytes()
        start = raw.index(f"def {name} : Prop :=\n".encode())
        end = raw.index(b"\n\n", start) + 1
        if (start, end - start, digest(raw[start:end])) != (row["offset"], row["bytes"], row["sha256"]):
            raise ValueError(f"The actual registered declaration differs for {name}")
    graph = review["dependency_graph"]
    if spec["checked_graph"] != {"entries": graph["lines"], "sha256": graph["sha256"], "roots": len(graph["roots"])}:
        raise ValueError("The pinned elaborated dependency graph differs")
    controls = spec["python_controls"]
    if len(controls) != 1 or (controls[0]["stage"], controls[0]["file"], controls[0]["result"]) != ("finite_controls", "finite_controls.py", "finite-controls.json"):
        raise ValueError("The independent arithmetic inventory differs")
    control = controls[0]
    if digest((PACKAGE / control["file"]).read_bytes()) != control["sha256"] or digest((PACKAGE / control["result"]).read_bytes()) != control["expected_json_sha256"] or control["expected_json_sha256"] != review["finite_controls_sha256"]:
        raise ValueError("The independent finite-control sources or expected output differ")
    donor = spec["donor"]
    if donor["license_file"] != "LICENSES/FugledeAudit-MIT.txt" or digest((PACKAGE / donor["license_file"]).read_bytes()) != review["donor_license"]["sha256"] or donor["commit"] != review["donor_identities"]["donor_commit"]:
        raise ValueError("The Liang donor attribution or license differs")


def checkout_head(root):
    marker = root / ".git"
    if marker.is_file():
        pointer = marker.read_text().strip()
        if not pointer.startswith("gitdir: "):
            raise ValueError("Unexpected checkout gitdir pointer")
        marker = root / pointer.removeprefix("gitdir: ")
    head = (marker / "HEAD").read_text().strip()
    if not head.startswith("ref: "):
        return head
    ref = head.removeprefix("ref: ")
    common = marker / (marker / "commondir").read_text().strip() if (marker / "commondir").is_file() else marker
    for gitdir in (marker, common):
        if (gitdir / ref).is_file():
            return (gitdir / ref).read_text().strip()
        if (gitdir / "packed-refs").is_file():
            for line in (gitdir / "packed-refs").read_text().splitlines():
                if line.endswith(" " + ref):
                    return line.split()[0]
    raise ValueError("Unable to resolve the pinned checkout revision")


def environment(fc, spec):
    for checkout, expected in ((fc, spec["formal_conjectures_commit"]), (fc / ".lake/packages/mathlib", spec["mathlib_commit"])):
        if checkout_head(checkout) != expected:
            raise ValueError("The checkout revision differs from the pinned commit")
    for file, expected in spec["host_file_sha256"].items():
        if digest((fc / file).read_bytes()) != expected:
            raise ValueError(f"The checkout differs from the pinned source at {file}")
    if not (fc / ".lake/build/lib/lean/FormalConjecturesUtil.olean").is_file():
        raise FileNotFoundError("Build the specified Formal Conjectures dependencies first")
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    if not shutil.which("lake", path=env.get("PATH")):
        env["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + env.get("PATH", "")
    lake = shutil.which("lake", path=env["PATH"])
    if not lake:
        raise FileNotFoundError("Install the pinned Lean toolchain and add Lake to PATH")
    env = json.loads(subprocess.check_output(
        [lake, "env", sys.executable, "-c", "import json, os; print(json.dumps(dict(os.environ)))"],
        cwd=fc, env=env, text=True))
    lean = shutil.which("lean", path=env["PATH"])
    if not lean:
        raise FileNotFoundError("Lake did not expose a Lean executable")
    version = subprocess.check_output([lean, "--version"], cwd=fc, env=env, text=True).strip()
    if spec["lean_commit"] not in version:
        raise ValueError(f"Unexpected Lean compiler: {version}")
    return lean, env, version


def parse_axioms(output, expected):
    claims = re.findall(r"(?m)^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", output)
    if len(claims) != len(expected) or {name for name, _ in claims} != set(expected):
        raise ValueError("The named Lean axiom reports are missing, duplicated or unexpected")
    observations = {}
    for name, raw in claims:
        values = [v.strip() for v in raw.split(",")] if raw else []
        if len(set(values)) != len(values) or set(values) != set(expected[name]) or not set(values) <= ALLOWED:
            raise ValueError(f"Unexpected axiom set for {name}: {values}")
        observations[name] = values
    return observations


def graph_identity(output, expected):
    rows = [line for line in output.splitlines() if line.startswith(("CONST ", "MODULE "))]
    result = digest(("\n".join(sorted(rows)) + "\n").encode())
    if len(rows) != len(set(rows)) or len(rows) != expected["entries"] or result != expected["sha256"]:
        raise ValueError("The checked dependency graph differs from the independent source replay")
    return result


def private_imports(lean, fc, env, row, lib):
    proc = subprocess.run([lean, "--deps", str(PACKAGE / row["file"])], cwd=fc, env=env, capture_output=True, text=True)
    if proc.returncode:
        raise RuntimeError(f"{row['module']} import resolution failed: {proc.stderr.strip()}")
    paths = [(fc / p).resolve() for p in proc.stdout.splitlines()]
    pinned = {p.relative_to(lib).with_suffix("").as_posix().replace("/", ".") for p in paths if p.is_relative_to(lib)}
    private_names = {name.replace(".", "/") + ".olean" for name in row["imports"]}
    external_duplicate = any(not p.is_relative_to(lib) and any(p.as_posix().endswith("/" + f) for f in private_names) for p in paths)
    if external_duplicate or pinned != set(row["imports"]) or not all(p.is_file() for p in paths):
        raise ValueError(f"Unexpected private import resolution for {row['module']}")
    return sorted(pinned)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fc", type=Path, required=True, help="pinned Formal Conjectures checkout and dependency cache")
    parser.add_argument("--out", type=Path, required=True, help="parent directory for fresh per-invocation results")
    args = parser.parse_args()
    fc = args.fc.expanduser().resolve()
    out = args.out.expanduser().resolve()
    out.mkdir(parents=True, exist_ok=True)
    run = Path(mkdtemp(prefix="run-", dir=out))
    report = run / "receipt.json"
    started = time.monotonic()
    state = {"status": "running", "run_id": run.name, "started_utc": utc(), "current_stage": "integrity",
             "mode": "all packaged sources fresh", "platform": platform.platform(), "stages": []}
    save(report, state)
    print(f"Receipt: {report}", flush=True)

    def portable(value):
        for path, alias in ((run, "<run>"), (PACKAGE, "<package>"), (fc, "<fc>"), (Path.home(), "<home>")):
            value = value.replace(str(path), alias)
        return value

    def enter(stage):
        state["current_stage"] = stage
        save(report, state)

    def execute(stage, command, env):
        start = time.monotonic()
        proc = subprocess.run(command, cwd=fc, env=env, capture_output=True, text=True)
        data = portable(proc.stdout + proc.stderr).encode()
        filename = stage + ".log"
        (run / filename).write_bytes(data)
        row = {"stage": stage, "seconds": round(time.monotonic()-start, 3), "exit": proc.returncode,
               "log": filename, "output_sha256": digest(data)}
        state["stages"].append(row)
        if proc.returncode:
            raise RuntimeError(f"{stage} exited {proc.returncode}; see {filename}")
        return row, data.decode()

    try:
        state["driver_sha256"] = digest(Path(__file__).read_bytes())
        raw = (PACKAGE / "provenance.json").read_bytes()
        state["provenance_sha256"] = digest(raw)
        spec = json.loads(raw)
        validate(spec)
        state.update(proof_sha256=PROOF_SHA, frozen_worker_manifest_sha256=WORKER_MANIFEST_SHA,
                     formal_conjectures_commit=spec["formal_conjectures_commit"], mathlib_commit=spec["mathlib_commit"])
        enter("environment")
        lean, env, state["lean"] = environment(fc, spec)
        lib = run / "lib"
        env["LEAN_PATH"] = str(lib) + os.pathsep + env["LEAN_PATH"]
        for module in spec["modules"]:
            name = module["module"]
            enter(name)
            obj = lib / (name.replace(".", "/") + ".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            resolved = private_imports(lean, fc, env, module, lib)
            options = [] if name == ORIGINAL else ["-DwarningAsError=true"]
            row, output = execute(name, [lean, "-j2", "--root=" + str(PACKAGE / "src"), *options,
                                        "-o", str(obj), str(PACKAGE / module["file"])], env)
            if not obj.is_file():
                raise RuntimeError(f"Missing compiled object for {name}")
            row.update(source_sha256=module["sha256"], private_imports=resolved, axioms=parse_axioms(output, module["axioms"]))
            if name == ORIGINAL:
                warnings = [line for line in output.splitlines() if "warning:" in line]
                if len(warnings) != 3 or any("warning: declaration uses `sorry`" not in line for line in warnings):
                    raise ValueError("Unexpected catalogue diagnostics")
                row["catalogue_placeholder_warnings"] = len(warnings)
            if name == "SaturationDependency":
                row["checked_graph_sha256"] = graph_identity(output, spec["checked_graph"])
            print(f"{name} {row['seconds']}s", flush=True)
        for control in spec["python_controls"]:
            name = control["stage"]
            enter(name)
            # The reviewed scripts save their JSON beside themselves. Run a byte-identical private copy.
            work = run / "control-sources"
            work.mkdir(exist_ok=True)
            script = work / (name + ".py")
            shutil.copyfile(PACKAGE / control["file"], script)
            row, _ = execute(name, [sys.executable, "-B", str(script)], env)
            result = work / control["result"]
            expected = control["expected_json_sha256"]
            if digest(result.read_bytes()) != expected:
                raise ValueError(f"The exact arithmetic in {name} differs from the independent result")
            result.replace(run / result.name)
            row.update(source_sha256=control["sha256"], result=result.name, result_sha256=expected,
                       counts=control["counts"])
        state.update(status="passed", current_stage="complete")
    except (Exception, KeyboardInterrupt) as exc:
        state.update(status="failed", error={"type": type(exc).__name__, "message": portable(str(exc))})
    state.update(finished_utc=utc(), seconds=round(time.monotonic()-started, 3))
    save(report, state)
    print(f"{state['status']} at {state['current_stage']} after {state['seconds']}s", flush=True)
    if state["status"] != "passed":
        print(state["error"]["message"], file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
