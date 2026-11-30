#!/usr/bin/env python3
"""Replay the frozen proof in a new output directory using explicit dependency pins."""
import argparse
import os
import platform
import re
import shutil
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path

sys.dont_write_bytecode = True
PACKAGE = Path(__file__).resolve().parent
sys.path.insert(0, str(PACKAGE / "checks"))
from integrity import (NATIVE, NATIVE_PATH, PROOF, STANDARD, census_summary,
                       checkout_revision, read_json, require, sha, utility_fingerprint,
                       verify_manifest, write_json)

GROUPS = {"fc": ("fc",), "proof": ("proof", "fc"), "consumer": ("consumer", "proof", "fc"),
          "infra": ("infra",), "audit": ("audit", "consumer", "proof", "fc", "infra"),
          "diagnostic": ("diagnostic", "consumer", "proof", "fc", "infra"), "repair": ("repair",)}
FC_FLAGS = ["-Dpp.unicode.fun=true", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
AXIOM_LINE = re.compile(r"^'(.+)' depends on axioms: \[([^\]]*)\]", re.M)
IMPORT = re.compile(r"^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(\S+)", re.M)


def utc():
    return datetime.now(timezone.utc).isoformat(timespec="milliseconds")


def prints(log):
    return {k: [a.strip() for a in v.split(",")] for k, v in AXIOM_LINE.findall(log)}


def module_path(name):
    return Path(*name.replace("«", "").replace("»", "").split("."))


def isolated_env():
    env = {k: os.environ[k] for k in ("PATH", "HOME", "USERPROFILE", "SYSTEMROOT", "WINDIR",
                                       "COMSPEC", "ELAN_HOME", "LANG", "LC_ALL") if k in os.environ}
    env.update(ELAN_TOOLCHAIN="leanprover/lean4:v4.33.1", PYTHONDONTWRITEBYTECODE="1")
    return env


def external_pins(fc, pins):
    require(checkout_revision(fc) == pins["fc_commit"], "FC revision differs from the lock")
    require((fc / "lean-toolchain").read_text().strip() == pins["lean_toolchain"], "FC toolchain mismatch")
    require(sha((fc / "lake-manifest.json").read_bytes()) == pins["lake_manifest_sha256"]
            == sha((PACKAGE / "pins/lake-manifest.json").read_bytes()), "Lake manifest mismatch")
    require(sha((fc / NATIVE_PATH).read_bytes()) == pins["fc961_sha256"]
            == sha((PACKAGE / "fc" / NATIVE_PATH).read_bytes()), "FC 961 source mismatch")
    for module, digest in pins["utility_source_sha256_by_module"].items():
        rel = module_path(module).with_suffix(".lean")
        require(sha((fc / rel).read_bytes()) == digest, f"Source mismatch for {module}")
    packages = read_json(PACKAGE / "pins/lake-manifest.json")["packages"]
    revisions, libraries = {}, {}
    for p in packages:
        root = fc / ".lake/packages" / p["name"]
        revisions[p["name"]] = checkout_revision(root)
        require(revisions[p["name"]] == p["rev"], f"Revision mismatch for {p['name']}")
        lib = root / ".lake/build/lib/lean"
        if lib.is_dir():
            libraries[p["name"]] = lib.resolve()
    require(revisions["mathlib"] == pins["mathlib_commit"] and
            (libraries["mathlib"] / "Mathlib.olean").is_file(), "Missing pinned Mathlib build")
    return revisions, libraries


class Replay:
    def __init__(self, out, fc, cache, runner, pins, explicit_pin):
        self.out, self.pins = out, pins
        self.started, self.clock = utc(), time.monotonic()
        self.utility = out / "objects/utilities"
        self.records = out / "records"
        self.records.mkdir()
        (out / "evidence").mkdir()
        (out / "tmp").mkdir()
        self.env = isolated_env()
        self.env.update({k: str(out / "tmp") for k in ("TMPDIR", "TMP", "TEMP")})
        self.prefix = Path(subprocess.check_output([runner, "--print-prefix"], cwd=out,
                               env=self.env, text=True).strip()).resolve()
        self.lean = self.prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
        self.version = subprocess.check_output([self.lean, "--version"], cwd=out, env=self.env, text=True).strip()
        require("version " + pins["lean_version"] + "," in self.version and
                "commit " + pins["lean_commit"] in self.version, "Lean version or commit mismatch")
        self.revisions, self.libs = external_pins(fc, pins)
        self.env["PATH"] = str(self.lean.parent) + os.pathsep + self.env.get("PATH", "")
        self.cache = utility_fingerprint(pins["utility_source_sha256_by_module"], cache, self.utility)
        profiles = {v["sha256"]: k for k, v in pins["utility_binary_profiles"].items()}
        expected = explicit_pin or self.cache["sha256"]
        require(self.cache["sha256"] == expected and (explicit_pin is not None or expected in profiles),
                "Unrecognized utility cache. Supply a matching locked cache or an independently verified --utility-pin.")
        self.cache["profile"] = profiles.get(expected, "operator-supplied external pin")
        self.cache["explicit_pin"] = explicit_pin
        self.roles = {str(PACKAGE): "$PACKAGE", str(out): "$RUN", str(fc): "$FC",
                      str(self.prefix): "$LEAN_PREFIX", sys.executable: "$PYTHON"}
        for name, path in self.libs.items():
            self.roles[str(path)] = "$FC/.lake/packages/" + name + "/.lake/build/lib/lean"
        self.steps = []
        self.compile_count = 0
        self.warning_rows = []
        self.prints = {}
        self.census = None
        self.finite = None
        self.native_diag = None

    def normalize(self, value):
        value = str(value)
        for path in sorted(self.roles, key=len, reverse=True):
            value = value.replace(path, self.roles[path])
        return value

    def command(self, label, argv, cwd, roots=(), domain="clean"):
        env = self.env.copy()
        if roots:
            env["LEAN_PATH"] = os.pathsep.join(map(str, roots))
        start = time.monotonic()
        stamp = utc()
        proc = subprocess.run(list(map(str, argv)), cwd=cwd, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="strict")
        seconds = round(time.monotonic() - start, 3)
        logname = f"logs/{domain}/{label}.txt"
        log = self.normalize(proc.stdout)
        dest = self.records / logname
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(log.encode())
        entry = {"label": label, "domain": domain, "start_utc": stamp, "seconds": seconds,
                 "exit": proc.returncode, "cwd": self.normalize(cwd),
                 "argv": [self.normalize(a) for a in argv], "LEAN_PATH": [self.normalize(r) for r in roots],
                 "log": logname, "log_sha256": sha(dest.read_bytes())}
        self.steps.append(entry)
        write_json(self.out / "command-journal.json", self.steps)
        if proc.returncode:
            raise RuntimeError(f"{label} exited {proc.returncode}. See {dest}")
        return proc.stdout

    def roots(self, group):
        return [*(self.out / "objects" / g for g in GROUPS[group]), self.utility, *self.libs.values()]

    def expected_object(self, module, group):
        rel = module_path(module).with_suffix(".olean")
        clean = module.replace("«", "").replace("»", "")
        if clean == NATIVE:
            owner = "repair" if group == "repair" else "fc"
        elif clean in PROOF:
            owner = "proof"
        elif clean in {"NativeConsumers", "ReviewKernel", "NativeAxiomProbe", "AppliedDiagnostic"}:
            owner = {"NativeConsumers": "consumer", "ReviewKernel": "infra",
                     "NativeAxiomProbe": "diagnostic", "AppliedDiagnostic": "diagnostic"}[clean]
        elif clean == "FormalConjecturesUtil":
            return self.utility / rel
        elif clean == "Mathlib":
            return self.libs["mathlib"] / rel
        elif clean in {"Lean", "Init"}:
            return self.prefix / "lib/lean" / rel
        else:
            raise ValueError(f"Unmapped direct import {module}")
        require(owner in GROUPS[group], f"Disallowed dependency in {group}: {module}")
        return self.out / "objects" / owner / rel

    def build(self, group, name, packaged, domain="clean"):
        src = self.out / "src" / group
        local = module_path(name).with_suffix(".lean")
        source, obj = src / local, self.out / "objects" / group / local.with_suffix(".olean")
        require(not source.exists() and not obj.exists(), f"Freshness failure for {name}")
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_bytes((PACKAGE / packaged).read_bytes())
        for g in GROUPS[group]:
            (self.out / "objects" / g).mkdir(parents=True, exist_ok=True)
        obj.parent.mkdir(parents=True, exist_ok=True)
        args = ["-j1", *(FC_FLAGS if group == "fc" else []), "--root=" + str(src)]
        roots = self.roots(group)
        lines = self.command(name + ".deps", [self.lean, *args, "--deps", source], src, roots, domain)
        found = [Path(line).resolve() for line in lines.splitlines() if line.strip()]
        expected = [self.expected_object(n, group) for n in IMPORT.findall(source.read_text(encoding="utf-8"))]
        # Lean 4.33 includes implicit Init imports in addition to the explicit source imports.
        require(set(expected).issubset(found) and set(found) <= set(expected + [self.expected_object("Init", group)])
                and all(p.is_file() for p in found), f"Unexpected direct import resolution for {name}")
        log = self.command(name + ".build", [self.lean, *args, "-o", obj, source], src, roots, domain)
        require(obj.is_file() and obj.stat().st_size > 0, f"Missing freshly built object {name}")
        self.compile_count += 1
        self.steps[-1].update(source=packaged, source_sha256=sha(source.read_bytes()),
                              object=self.normalize(obj), object_sha256=sha(obj.read_bytes()),
                              direct_imports=[self.normalize(p) for p in found])
        warnings = [self.normalize(line) for line in log.splitlines() if ": warning:" in line]
        for warning in warnings:
            if name == NATIVE and "declaration uses `sorry`" in warning:
                kind = "inherited FC placeholder"
            elif (name == "Block" and "not explicitly referenced" in warning) or (
                    name == "IntermediateCount" and "has been deprecated" in warning):
                kind = "frozen proof lint"
            else:
                raise ValueError(f"Unexpected warning for {name}: {warning}")
            self.warning_rows.append({"module": name, "domain": domain, "kind": kind, "message": warning})
        write_json(self.out / "command-journal.json", self.steps)
        print(f"{domain}  {name}  {self.steps[-1]['seconds']:.3f} s  exit 0", flush=True)
        return log

    def clean(self):
        expected = read_json(PACKAGE / "checks/expected-clean.json")
        self.build("fc", NATIVE, "fc/" + NATIVE_PATH.as_posix())
        for name in PROOF:
            self.prints[name] = prints(self.build("proof", name, f"proof/{name}.lean"))
        self.prints["NativeConsumers"] = prints(self.build("consumer", "NativeConsumers", "checks/NativeConsumers.lean"))
        require(self.prints == expected["printed_axioms"], "The printed clean axiom reports differ from the lock")
        self.build("infra", "ReviewKernel", "checks/ReviewKernel.lean")
        self.build("audit", "CleanAudit", "checks/CleanAudit.lean")
        full = read_json(self.out / "evidence/clean-census.json")
        for module in full["modules"]:
            name = module["module"]
            group = "consumer" if name == "NativeConsumers" else "proof"
            require(Path(module["object"]).resolve() == self.expected_object(name, group),
                    f"Census opened a different {name} object")
            module["object"] = self.normalize(module["object"])
            for item in module["direct_imports"]:
                require(Path(item["path"]).resolve() == self.expected_object(item["name"], group),
                        f"Census import differs for {name} at {item['name']}")
                item["path"] = self.normalize(item["path"])
        require([w["module"] for w in self.warning_rows] == [NATIVE] * 4 + ["Block", "IntermediateCount"],
                "Expected frozen source warning controls changed")
        self.census = census_summary(full)
        require(self.census == expected["summary"], "Declaration census differs from the independently sealed baseline")
        write_json(self.records / "clean-census.json", full)
        self.command("finite-controls", [sys.executable, "-I", "-B", PACKAGE / "checks/finite.py",
                     self.out / "evidence/finite.json"], self.out)
        self.finite = read_json(self.out / "evidence/finite.json")
        require(self.finite == read_json(PACKAGE / "checks/expected-finite.json"), "Finite controls differ")
        write_json(self.records / "finite.json", self.finite)

    def diagnostic(self):
        self.build("diagnostic", "NativeAxiomProbe", "proof/NativeAxiomProbe.lean", "registered-f")
        log = self.build("diagnostic", "AppliedDiagnostic", "diagnostic/AppliedDiagnostic.lean", "registered-f")
        require(set(prints(log)["Review961Diagnostic.original_ub"]) == STANDARD | {"sorryAx"},
                "Application to the registered type failed to reproduce the blocker")
        self.build("diagnostic", "DiagnosticAudit", "diagnostic/DiagnosticAudit.lean", "registered-f")
        self.native_diag = read_json(self.out / "evidence/diagnostic-walks.json")
        require(self.native_diag == read_json(PACKAGE / "diagnostic/expected-walks.json"), "Native diagnostic differs")
        write_json(self.records / "registered-f.json", self.native_diag)

    def record(self, main_manifest):
        both = ["clean", "registered-f"]
        primary = [s for s in self.steps if s["domain"] in both]
        return {"schema": 1, "scope": "Local kernel replay of the native floor bound and attained minimum",
                "started_utc": self.started, "completed_utc": utc(), "elapsed_seconds": round(time.monotonic()-self.clock, 3),
                "exit": 0, "lean_version": self.version, "platform": platform.system() + " " + platform.machine(),
                "python": platform.python_version(), "input_manifest_sha256": main_manifest,
                "driver_sha256": sha(Path(__file__).read_bytes()), "proof_manifest_sha256": sha((PACKAGE / "proof/PROOF.sha256").read_bytes()),
                "fc_revision": self.pins["fc_commit"], "packages": self.revisions,
                "library_roots": {k:self.normalize(v) for k,v in self.libs.items()}, "utility_cache": self.cache,
                "source_modules_rebuilt": {d:sum(s["domain"] == d and s["label"].endswith(".build") for s in primary) for d in both},
                "clean_prints": self.prints, "census": self.census, "finite_controls": self.finite,
                "registered_f_diagnostic": self.native_diag, "warnings": [w for w in self.warning_rows if w["domain"] in both],
                "source_logs": "Normalized UTF-8 logs. $RUN, $FC, $LEAN_PREFIX, $PACKAGE and $PYTHON denote the explicit replay locations.",
                "commands": primary, "clean_census_file": "clean-census.json",
                "clean_census_file_sha256": sha((self.records / "clean-census.json").read_bytes()),
                "local_kernel": "pass", "official_checker": "not run", "candidate_upstream_pr": None,
                "original_polylogarithmic_conjecture": "open"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fc", type=Path, help="Pinned FC checkout containing its built Lake packages")
    parser.add_argument("--utility-cache", type=Path, help="Explicitly selected external FC library directory")
    parser.add_argument("--utility-pin", help="Independently authenticated SHA-256 for a different utility build")
    parser.add_argument("--lean", default="lean", help="Pinned Lean executable or elan proxy")
    parser.add_argument("--out", type=Path, help="New output directory, outside the package and external inputs")
    parser.add_argument("--with-pr8550", action="store_true", help="After sealing the pinned result, run the isolated optional snapshot")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--verify-package", action="store_true", help="Verify the complete transport manifest without invoking Lean")
    modes.add_argument("--fingerprint-utilities", action="store_true", help="Describe an external cache, without approving its origin")
    opt = parser.parse_args()
    if opt.verify_package:
        rows = verify_manifest(PACKAGE, "MANIFEST.sha256", full=True)
        print(f"Verified {len(rows)} files. Manifest SHA-256 {sha((PACKAGE/'MANIFEST.sha256').read_bytes())}")
        return
    verify_manifest(PACKAGE, "INPUTS.sha256")
    pinned_proof = verify_manifest(PACKAGE / "proof", "PROOF.sha256", full=True)
    require(set(pinned_proof) == {n + ".lean" for n in PROOF} | {"LICENSE", "replay.sh", "NativeAxiomProbe.lean"},
            "Frozen proof inputs differ")
    pins = read_json(PACKAGE / "pins/environment.json")
    require(opt.utility_cache is not None, "Supply --utility-cache explicitly")
    cache = opt.utility_cache.resolve(strict=True)
    if opt.fingerprint_utilities:
        print(utility_fingerprint(pins["utility_source_sha256_by_module"], cache))
        return
    require(opt.fc and opt.out, "Supply --fc and --out")
    require(opt.utility_pin is None or re.fullmatch(r"[a-f0-9]{64}", opt.utility_pin), "Invalid utility pin")
    fc, out = opt.fc.resolve(strict=True), opt.out.resolve()
    for root in (fc, cache, PACKAGE):
        require(out != root and root not in out.parents, "Use a new output directory outside all input trees")
    runner = shutil.which(opt.lean)
    require(runner, "Cannot find Lean. Supply --lean with the pinned executable")
    require(not out.exists(), "Output directory already exists. Choose a new path")
    # Lean encodes its module search path as a platform-separated list.
    require(all(os.pathsep not in str(p) for p in (fc, out)),
            "The FC and output paths must not contain the Lean search-path separator")
    out.mkdir(parents=True, exist_ok=False)
    run = Replay(out, fc, cache, runner, pins, opt.utility_pin)
    run.clean()
    run.diagnostic()
    primary = run.record(sha((PACKAGE / "INPUTS.sha256").read_bytes()))
    write_json(run.records / "receipt.json", primary)
    primary_file_sha = sha((run.records / "receipt.json").read_bytes())
    extra_count = 0
    if opt.with_pr8550:
        import runpy
        extra = PACKAGE / "optional/pr-8550"
        verify_manifest(extra, "MANIFEST.sha256", full=True)
        runpy.run_path(str(extra / "check.py"))["check"](run, extra)
        extra_count = 2
    require(sha((run.records / "receipt.json").read_bytes()) == primary_file_sha, "Primary receipt changed")
    end = {"exit": 0, "started_utc": run.started, "completed_utc": utc(),
           "total_seconds": round(time.monotonic() - run.clock, 3), "primary_seconds": primary["elapsed_seconds"],
           "primary_receipt_sha256": primary_file_sha, "primary_builds": sum(primary["source_modules_rebuilt"].values()),
           "optional_snapshot_builds": extra_count, "total_fresh_builds": run.compile_count,
           "dependency_commands": sum(s["label"].endswith(".deps") for s in run.steps),
           "recorded_commands":len(run.steps), "failed_commands":sum(s["exit"] != 0 for s in run.steps)}
    end["invocation"] = ["$PYTHON", "-B", "$PACKAGE/replay.py", "--fc", "$FC", "--utility-cache", "$UTILITY_CACHE",
                         "--lean", "$LEAN_PREFIX/bin/lean", "--out", "$RUN"]
    if opt.utility_pin:
        end["invocation"].extend(["--utility-pin", opt.utility_pin])
    if extra_count:
        end["invocation"].append("--with-pr8550")
        end["optional_receipt_sha256"] = sha((run.records / "optional-pr8550/receipt.json").read_bytes())
    write_json(run.records / "run.json", end)
    print(f"PASS. {run.compile_count} fresh Lean builds in {end['total_seconds']:.3f} s. Records in {run.records}", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as e:
        sys.exit(str(e))
