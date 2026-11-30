"""Failure and portability controls for the Wilf replay driver."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import redirect_stderr, redirect_stdout
from hashlib import sha256
import importlib.util
from io import StringIO
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory, gettempdir
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
PACKAGE = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("wilf_replay", PACKAGE / "replay.py")
driver = importlib.util.module_from_spec(spec)
spec.loader.exec_module(driver)


def invoke(package, fc, out):
    return subprocess.run([sys.executable, "-I", "-B", str(package/"replay.py"), "--fc", str(fc),
                           "--out", str(out)], capture_output=True, text=True)


def sole_receipt(out):
    receipt, = out.glob("run-*/receipt.json")
    return receipt, json.loads(receipt.read_bytes())


def rehash(package):
    entries = []
    for path in sorted(package.rglob("*")):
        if path.is_file() and path.name != "SHA256SUMS":
            entries.append(f"{driver.digest(path.read_bytes())}  {path.relative_to(package).as_posix()}")
    (package/"SHA256SUMS").write_text("\n".join(entries)+"\n")


class ReplayTests(unittest.TestCase):
    def assert_early_failure(self, base, pkg, expected):
        out = base/"failed runs"
        result = invoke(pkg, base/"missing FC", out)
        self.assertEqual(result.returncode, 1, result.stdout)
        _, state = sole_receipt(out)
        self.assertEqual((state["status"], state["current_stage"], state["modules"]), ("failed","integrity",[]))
        self.assertIn(expected, state["error"]["message"])
        self.assertNotIn(str(base), json.dumps(state))

    def test_frozen_proof_tamper_is_rejected(self):
        with TemporaryDirectory(prefix="changed proof ") as tmp:
            base = Path(tmp).resolve()
            pkg = base/"public copy"
            shutil.copytree(PACKAGE, pkg)
            with (pkg/"src/WilfLargeEmbedding.lean").open("ab") as f:
                f.write(b"\n")
            self.assert_early_failure(base, pkg, "SHA-256 mismatch: src/WilfLargeEmbedding.lean")

    def test_rehashing_changed_native_support_cannot_change_the_pin(self):
        with TemporaryDirectory() as tmp:
            base = Path(tmp).resolve()
            pkg = base/"package"
            shutil.copytree(PACKAGE, pkg)
            with (pkg/"src"/driver.module_path(driver.SUPPORT,".lean")).open("ab") as f:
                f.write(b" ")
            rehash(pkg)
            self.assert_early_failure(base, pkg, "Source identity mismatch")

    def test_unlisted_file_and_relisted_extra_lean_source(self):
        with TemporaryDirectory() as tmp:
            base = Path(tmp).resolve()
            pkg = base/"package"
            shutil.copytree(PACKAGE, pkg)
            (pkg/"Extra.lean").touch()
            with self.assertRaisesRegex(driver.ReplayFailure, "inventory differs"):
                driver.load_release(pkg)
            rehash(pkg)
            self.assert_early_failure(base, pkg, "Lean inventory differs")

    def test_provenance_pin_is_independent_of_the_distribution_manifest(self):
        with TemporaryDirectory() as tmp:
            base = Path(tmp).resolve()
            pkg = base/"package"
            shutil.copytree(PACKAGE, pkg)
            with (pkg/"provenance.json").open("ab") as f:
                f.write(b" ")
            rehash(pkg)
            self.assert_early_failure(base, pkg, "Immutable provenance digest mismatch")

    def test_excerpt_newline_and_exact_consumer_are_checked(self):
        spec, originals, _, _ = driver.load_release(PACKAGE)
        for module, old, new, message in [
                (driver.PROOF, b"rw [Nat.add_mul, Nat.one_mul]; omega\n\nend PeakCounting",
                 b"rw [Nat.add_mul, Nat.one_mul]; omega \n\nend PeakCounting", "donor declarations differ"),
                (driver.R2, b"S.embeddingDim < sInf", b"S.embeddingDim \xe2\x89\xa4 sInf", "H2 slice differs")]:
            with self.subTest(module=module):
                self.assertIn(old, originals[module])
                changed = dict(originals)
                changed[module] = originals[module].replace(old,new)
                with self.assertRaisesRegex(driver.ReplayFailure, message):
                    driver.check_slices(changed, spec)

    def test_two_failures_preserve_a_previous_receipt(self):
        with TemporaryDirectory(prefix="parallel Wilf runs ") as tmp:
            base = Path(tmp).resolve()
            out = base/"same output"
            prior = out/"run-earlier/receipt.json"
            prior.parent.mkdir(parents=True)
            before = b'{"run_id":"run-earlier","status":"passed"}\n'
            prior.write_bytes(before)
            with ThreadPoolExecutor(max_workers=2) as pool:
                futures = [pool.submit(invoke, PACKAGE, base/"missing checkout", out) for _ in range(2)]
                results = [f.result() for f in futures]
            self.assertEqual([r.returncode for r in results],[1,1])
            self.assertEqual(prior.read_bytes(),before)
            failed = [p for p in out.glob("*/receipt.json") if p != prior]
            self.assertEqual(len(failed),2)
            for path in failed:
                state = json.loads(path.read_bytes())
                self.assertEqual((state["run_id"],state["status"],state["current_stage"]),
                                 (path.parent.name,"failed","environment"))
                self.assertIn("absent",state["error"]["message"])
                self.assertNotIn(str(base),json.dumps(state))

    def test_atomic_interruption_preserves_the_last_complete_json(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/"receipt.json"
            driver.save(path, {"status":"running"})
            before = path.read_bytes()
            def interrupt(_state, stream, **_kwargs):
                stream.write("{")
                raise OSError("interrupted test write")
            with patch.object(driver.json, "dump", side_effect=interrupt), self.assertRaises(OSError):
                driver.save(path, {"status":"passed"})
            self.assertEqual(path.read_bytes(),before)
            self.assertEqual(list(path.parent.iterdir()),[path])

    def test_exact_private_object_and_canonical_alias(self):
        with TemporaryDirectory(prefix="import path ") as tmp:
            base = Path(tmp).resolve()
            relative = driver.module_path(driver.ORIGINAL,".olean")
            fresh = base/"private build"/relative
            stale = base/"stale cache"/relative
            for path in (fresh,stale):
                path.parent.mkdir(parents=True)
                path.touch()
            alias = base/"second spelling"
            alias.symlink_to(fresh.parent, target_is_directory=True)
            expected = {driver.ORIGINAL:fresh}
            driver.verify_objects(str(alias/fresh.name)+"\n",base,expected)
            for output in (str(stale),str(fresh)+"\n"+str(stale),"",str(base/"missing.olean")):
                with self.subTest(output=output), self.assertRaises(driver.ReplayFailure):
                    driver.verify_objects(output,base,expected)
            fresh.unlink()
            fresh.symlink_to(stale)
            with self.assertRaisesRegex(driver.ReplayFailure,"own newly built object"):
                driver.verify_private(fresh,base/"private build")

    def test_quoted_geometry_imports_in_the_actual_umbrella(self):
        source = (PACKAGE/"src/FormalConjecturesForMathlib.lean").read_text()
        names = driver.declared_imports(source)
        self.assertEqual(len(names),267)
        for geometry in ("2d","3d"):
            self.assertIn(f"FormalConjecturesForMathlib.Geometry.{geometry}",names)
        self.assertEqual(names.count("Init"),1)

    @unittest.skipUnless(sys.platform == "darwin", "macOS path aliases")
    def test_mac_filesystem_aliases(self):
        for real,alias in [(Path("/private/tmp"),Path("/tmp")), (Path("/private/var"),Path("/var"))]:
            base = Path(gettempdir()).resolve() if real.name == "var" else real
            if not base.is_relative_to(real) or alias.resolve() != real:
                continue
            with self.subTest(root=real.name), TemporaryDirectory(prefix="Wilf alias ", dir=base) as tmp:
                actual = Path(tmp)/"Fresh.olean"
                actual.touch()
                alternate = alias/actual.relative_to(real)
                self.assertNotEqual(actual,alternate)
                driver.verify_objects(str(alternate)+"\n",base,{"Fresh":actual})
                driver.verify_objects(str(actual)+"\n",base,{"Fresh":alternate})

    def test_exact_named_axioms_and_expected_upstream_sorry(self):
        proof = "WilfLargeEmbedding.wilf_of_multiplicity_le_twice_embeddingDim"
        stub = sorted(driver.STUBS)[0]
        expected = {proof:["propext"],stub:["propext","sorryAx"]}
        good = f"'{proof}' depends on axioms: [propext]\n'{stub}' depends on axioms: [propext,\n sorryAx]\n"
        self.assertEqual(driver.parse_printed(good,expected),expected)
        for output in (good.replace(" sorryAx"," Classical.choice"), good.replace("[propext]", "[sorryAx]"),
                       good.replace(proof,"renamed"), good+good, good.splitlines()[0],
                       good.replace("[propext]","[propext, propext]"),good.replace("[propext]","broken")):
            with self.subTest(output=output), self.assertRaises(driver.ReplayFailure):
                driver.parse_printed(output,expected)
        self.assertEqual(driver.parse_printed("'x' does not depend on any axioms\n",{"x":[]}),{"x":[]})

    def test_generated_terms_and_import_names_not_just_graph_size(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root/"audits").mkdir()
            path = root/"audits/peak-imports.txt"
            path.write_bytes(b"ExpectedExternal")
            ref = json.loads((PACKAGE/"verification/review-expectations.json").read_bytes())
            donor = ref["donor"]
            donor["external_count"] = 1
            donor["sorted_external_names_sha256"] = driver.digest(path.read_bytes())
            output = "".join(f"MATCHED_TYPE_AND_BODY {n}\n" for n in donor["matched_types_and_bodies"])
            output += "DONOR_AND_COPY_AXIOMS peak [propext]\nDONOR_AND_COPY_AXIOMS count_peaks [propext, Classical.choice, Quot.sound]\n"
            output += "PEAK_CLOSURES_EQUAL locals=7 imports=1\n"
            driver.compare_audits("DonorAudit",output,root,ref,{})
            with self.assertRaisesRegex(driver.ReplayFailure,"type/body"):
                driver.compare_audits("DonorAudit",output.replace("_proof_1_5","_proof_1_6"),root,ref,{})
            path.write_bytes(b"DifferentExternal")
            with self.assertRaisesRegex(driver.ReplayFailure,"SHA-256 mismatch"):
                driver.compare_audits("DonorAudit",output,root,ref,{})

    def test_failed_compiler_keeps_prior_module_and_the_failing_log(self):
        with TemporaryDirectory(prefix="Wilf partial ") as tmp:
            root = Path(tmp).resolve()
            cache = root/"fixture cache"
            src = PACKAGE/"src"
            for module in driver.MODULES[:2]:
                for dep in driver.declared_imports((src/driver.module_path(module,".lean")).read_text()):
                    if dep not in driver.MODULES:
                        obj = cache/driver.module_path(dep,".olean")
                        obj.parent.mkdir(parents=True,exist_ok=True)
                        obj.touch()
            roots = {k:cache for k in ["Init","Mathlib",driver.UMBRELLA,driver.UTILITY]}
            def compiler(command, run, env):
                source = command[-1]
                if "--deps" in command:
                    deps = driver.declared_imports(source.read_text())
                    objects = [(run/"lib" if d in driver.MODULES else cache)/driver.module_path(d,".olean") for d in deps]
                    return subprocess.CompletedProcess(command,0,"\n".join(map(str,objects))+"\n")
                if source.name == "NumericalSemigroup.lean":
                    Path(command[command.index("-o")+1]).write_bytes(b"fixture object")
                    return subprocess.CompletedProcess(command,0,"")
                return subprocess.CompletedProcess(command,23,f"{source}: failure fixture\n")
            result = ({},root/"toolchain/bin/lean",root/"toolchain/bin/leanchecker",roots,"fixture")
            with patch.object(driver,"environment",return_value=result), patch.object(driver,"expose_cached_siblings"), \
                    patch.object(driver,"run_command",side_effect=compiler), \
                    redirect_stdout(StringIO()), redirect_stderr(StringIO()):
                self.assertEqual(driver.main(["--fc",str(root),"--out",str(root/"runs")]),1)
            path, state = sole_receipt(root/"runs")
            first,second = state["modules"]
            self.assertEqual((state["status"],state["current_stage"]),("failed",driver.UMBRELLA))
            self.assertEqual((first["compiler"]["exit"],second["compiler"]["exit"]),(0,23))
            self.assertEqual(second["private_imports"],[driver.SUPPORT])
            log = (path.parent/second["compiler"]["log"]).read_bytes()
            self.assertEqual(sha256(log).hexdigest(),second["compiler"]["log_sha256"])
            self.assertIn(b"<run>/src/",log)
            self.assertNotIn(str(root),json.dumps(state)+log.decode())


if __name__ == "__main__":
    unittest.main()
