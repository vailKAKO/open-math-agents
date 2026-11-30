"""Driver regressions for integrity, dependency identity, and failed-run evidence."""

from concurrent.futures import ThreadPoolExecutor
from contextlib import redirect_stderr, redirect_stdout
import importlib.util
from io import StringIO
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory, gettempdir
import unittest
from unittest.mock import patch


PACKAGE = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location("native_budget_replay", PACKAGE / "replay.py")
driver = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(driver)


def invoke(root, package=PACKAGE):
    return subprocess.run(
        [sys.executable, "-B", str(package / "replay.py"), "--fc", "missing checkout", "--out", "replay runs"],
        cwd=root, text=True, capture_output=True,
    )


def read_receipts(root):
    return {p.parent.name: json.loads(p.read_bytes()) for p in (root / "replay runs").glob("*/receipt.json")}


class ReplayTests(unittest.TestCase):
    def check_preflight_failure(self, root, package, message):
        process = invoke(root, package)
        self.assertEqual(process.returncode, 1, process.stderr)
        state, = read_receipts(root).values()
        self.assertEqual((state["status"], state["current_stage"], state["stages"]), ("failed", "integrity", []))
        self.assertIn(message, state["error"]["message"])
        self.assertNotIn(str(root), json.dumps(state))

    def test_parallel_failures_leave_prior_success_unchanged(self):
        with TemporaryDirectory(prefix="native budget ") as temp:
            root = Path(temp).resolve()
            prior = root / "replay runs/earlier/receipt.json"
            prior.parent.mkdir(parents=True)
            baseline = b'{"status":"passed","run_id":"earlier"}\n'
            prior.write_bytes(baseline)
            with ThreadPoolExecutor(max_workers=2) as pool:
                results = list(pool.map(invoke, [root, root]))
            self.assertEqual([p.returncode for p in results], [1, 1])
            self.assertEqual(prior.read_bytes(), baseline)
            states = read_receipts(root)
            del states["earlier"]
            self.assertEqual(len(states), 2)
            for run_id, state in states.items():
                self.assertEqual((state["status"], state["current_stage"], state["stages"]), ("failed", "environment", []))
                self.assertEqual(state["run_id"], run_id)
                self.assertIn("absent", state["error"]["message"])
                self.assertNotIn(str(root), json.dumps(state))

    def test_changed_frozen_proof_stops_before_environment(self):
        with TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            copy = root / "package"
            shutil.copytree(PACKAGE, copy)
            proof = copy / "src/Erdos101NativeRepair/ExactConsumer.lean"
            with proof.open("ab") as stream:
                stream.write(b"\n")
            self.check_preflight_failure(root, copy, "SHA-256 mismatch for src/Erdos101NativeRepair/ExactConsumer.lean")

    def test_unlisted_lean_source_is_rejected(self):
        with TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            copy = root / "package"
            shutil.copytree(PACKAGE, copy)
            (copy / "src/Unlisted.lean").touch()
            self.check_preflight_failure(root, copy, "Lean file inventory differs")

    def test_renamed_sibling_must_restore_the_pinned_upstream_blob(self):
        with TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            copy = root / "package"
            shutil.copytree(PACKAGE, copy)
            provenance = copy / "provenance.json"
            spec = json.loads(provenance.read_bytes())
            sibling = next(row for row in spec["modules"] if row["module"] == driver.CORE)
            source = copy / sibling["file"]
            changed = source.read_bytes() + b"\n-- This changes more than the export name.\n"
            source.write_bytes(changed)
            sibling.update(driver.identity(changed))
            provenance.write_text(json.dumps(spec), encoding="utf-8")
            self.check_preflight_failure(root, copy, "Upstream source identity differs")

    def test_literal_h2_slice_is_checked_independently(self):
        with TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            copy = root / "package"
            shutil.copytree(PACKAGE, copy)
            provenance = copy / "provenance.json"
            spec = json.loads(provenance.read_bytes())
            spec["literal_residual"]["start_zero_based"] += 1
            provenance.write_text(json.dumps(spec), encoding="utf-8")
            self.check_preflight_failure(root, copy, "exact registered H2 source slice differs")

    def test_named_axioms_accept_multiline_whitespace_and_subsets(self):
        report = (
            "  'A.full' depends on axioms: [propext,\r\n"
            "\tClassical.choice,  \r\n  Quot.sound ]\r\n"
            "'A.pair'\n depends on axioms:\n  [propext,\tQuot.sound]\n"
            "'A.none' does not depend on any axioms\n"
        )
        self.assertEqual(driver.parse_axioms(report, {"A.full", "A.pair", "A.none"}), {
            "A.full": ["propext", "Classical.choice", "Quot.sound"],
            "A.pair": ["propext", "Quot.sound"],
            "A.none": [],
        })

    def test_axioms_reject_wrong_missing_duplicate_malformed_or_forbidden_reports(self):
        good = "'A.valid' depends on axioms: [propext, Quot.sound]\n"
        extra = "'A.extra' does not depend on any axioms\n"
        for output, names in [
            ("", {"A.valid"}), (extra, {"A.valid"}), (good + extra, {"A.valid"}), (good, set()),
            (good * 2, {"A.valid"}),
            (good.replace("Quot.sound", "sorryAx"), {"A.valid"}),
            (good.replace("Quot.sound", "propext"), {"A.valid"}),
            (good.replace("Quot.sound", ", Quot.sound"), {"A.valid"}),
            (good.replace("]", ""), {"A.valid"}),
        ]:
            with self.subTest(output=output, names=names), self.assertRaises(driver.ReplayFailure):
                driver.parse_axioms(output, names)

    def test_same_module_suffix_at_another_location_is_rejected(self):
        with TemporaryDirectory(prefix="object identity ") as temp:
            root = Path(temp).resolve()
            suffix = Path("Erdos101NativeRepair/ExactConsumer.olean")
            fresh = root / "fresh private lib" / suffix
            stale = root / "external cache" / suffix
            for path in (fresh, stale):
                path.parent.mkdir(parents=True)
                path.write_bytes(b"identical object bytes")
            expected = {driver.EXACT: fresh}
            driver.verify_objects(f"{fresh}\n", root, expected)
            for output in (f"{stale}\n", f"{fresh}\n{stale}\n"):
                with self.subTest(output=output), self.assertRaises(driver.ReplayFailure):
                    driver.verify_objects(output, root, expected)

    @unittest.skipUnless(sys.platform == "darwin" and Path("/var").resolve() == Path("/private/var"),
                         "requires the macOS /var alias")
    def test_macos_var_alias_resolves_to_the_same_objects(self):
        base = Path(gettempdir()).resolve()
        if not base.is_relative_to(Path("/private/var")):
            self.skipTest("requires a writable macOS temporary directory under /private/var")
        with TemporaryDirectory(prefix="alias objects ", dir=base) as temp:
            canonical = Path(temp) / "ExactConsumer.olean"
            canonical.touch()
            alias = Path("/var") / canonical.relative_to("/private/var")
            self.assertNotEqual(canonical, alias)
            self.assertEqual(alias.resolve(strict=True), canonical)
            driver.verify_objects(f"{alias}\n", base, {driver.EXACT: canonical})
            driver.verify_objects(f"{canonical}\n", base, {driver.EXACT: alias})

    def test_atomic_write_failure_preserves_the_last_complete_receipt(self):
        with TemporaryDirectory() as temp:
            path = Path(temp) / "receipt.json"
            before = b'{"status":"running","current_stage":"integrity"}'
            path.write_bytes(before)

            def interrupted_write(_document, stream, **_kwargs):
                stream.write('{"status":')
                raise OSError("interrupted write fixture")

            with patch.object(driver.json, "dump", side_effect=interrupted_write):
                with self.assertRaisesRegex(OSError, "interrupted write"):
                    driver.save(path, {"status": "passed"})
            self.assertEqual(path.read_bytes(), before)
            self.assertEqual(list(path.parent.iterdir()), [path])

    def test_partial_compiler_failure_keeps_prior_module_and_failed_log(self):
        with TemporaryDirectory(prefix="native budget partial ") as temp:
            root = Path(temp).resolve()
            external = {}
            for name in driver.IMPORTS[driver.ORIGINAL]:
                path = root / f"{name}.olean"
                path.touch()
                external[name] = path

            def compile_fixture(command, _cwd, env):
                lib = Path(env["LEAN_PATH"].split(os.pathsep)[0])
                source = Path(command[-1])
                module = ".".join(source.relative_to(lib.parent / "src").with_suffix("").parts)
                if "--deps" in command:
                    objects = [external[dep] if dep in external else lib / driver.source_path(dep, ".olean")
                               for dep in driver.IMPORTS[module]]
                    return subprocess.CompletedProcess(command, 0, "".join(f"{obj}\n" for obj in objects))
                if module == driver.ORIGINAL:
                    Path(command[command.index("-o") + 1]).touch()
                    return subprocess.CompletedProcess(command, 0, "warning: " + driver.WARNINGS[module][0] + "\n")
                return subprocess.CompletedProcess(command, 23, f"{source}: compiler failure fixture\n")

            with patch.object(driver, "check_environment", return_value=("lean", {"LEAN_PATH": ""}, "fixture", external)), \
                    patch.object(driver, "run_command", side_effect=compile_fixture), \
                    redirect_stdout(StringIO()), redirect_stderr(StringIO()):
                self.assertEqual(driver.main(["--fc", str(root), "--out", str(root / "replay runs")]), 1)
            state, = read_receipts(root).values()
            original, failed = state["stages"]
            self.assertEqual((state["status"], state["current_stage"]), ("failed", driver.R37))
            self.assertEqual((original["compiler"]["exit"], failed["compiler"]["exit"]), (0, 23))
            self.assertEqual(failed["fresh_private_imports"], [driver.ORIGINAL])
            log = root / "replay runs" / state["run_id"] / failed["compiler"]["log"]
            self.assertEqual(driver.digest(log.read_bytes()), failed["compiler"]["output_sha256"])
            self.assertIn("<run>/src/", log.read_text())
            self.assertNotIn(str(root), json.dumps(state) + log.read_text())

    def test_proof_graph_checks_constant_identities_as_well_as_counts(self):
        expected = {
            "nodes": 2, "per_module": {"ProofModule": 2},
            "sorted_root_proof_dependencies_sha256": driver.digest(b"ProofModule exact\nProofModule needed\n"),
        }
        good = "ROOT_REACH ProofModule needed\nROOT_REACH ProofModule exact\n"
        self.assertEqual(driver.check_root_graph(good, expected), expected)
        for bad in (good.replace("needed", "unused"), good.replace("needed", "exact")):
            with self.subTest(bad=bad), self.assertRaises(driver.ReplayFailure):
                driver.check_root_graph(bad, expected)


if __name__ == "__main__":
    unittest.main()
