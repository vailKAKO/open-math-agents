"""Regression tests for immutable receipts, exact audit sets and private import resolution."""
from contextlib import redirect_stderr, redirect_stdout
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

PACKAGE = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("two_prime_power_replay", PACKAGE / "replay.py")
driver = importlib.util.module_from_spec(spec)
spec.loader.exec_module(driver)


class ReplayTests(unittest.TestCase):
    def test_missing_checkout_keeps_preexisting_success_and_identifies_new_failure(self):
        with TemporaryDirectory() as tmp:
            base = Path(tmp) / "report archive"
            prior = base / "run-prior/receipt.json"
            prior.parent.mkdir(parents=True)
            prior.write_bytes(b'{"status":"passed","run_id":"run-prior"}\n')
            before = prior.read_bytes()
            proc = subprocess.run([sys.executable, "-B", str(PACKAGE / "replay.py"),
                                   "--fc", str(Path(tmp) / "absent checkout"), "--out", str(base)],
                                  cwd=tmp, capture_output=True, text=True)
            self.assertNotEqual(proc.returncode, 0)
            [fresh] = set(base.glob("*/receipt.json")) - {prior}
            state = json.loads(fresh.read_bytes())
            self.assertEqual((state["status"], state["current_stage"], state["stages"]), ("failed", "environment", []))
            self.assertEqual(state["run_id"], fresh.parent.name)
            self.assertIn(str(fresh), proc.stdout)
            self.assertEqual(before, prior.read_bytes())

    def test_edited_exact_proof_fails_before_environment(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            pkg = root / "package with spaces"
            shutil.copytree(PACKAGE / "src", pkg / "src")
            shutil.copy(PACKAGE / "replay.py", pkg)
            shutil.copy(PACKAGE / "provenance.json", pkg)
            with (pkg / "src/TwoPrimePowerFuglede.lean").open("ab") as handle:
                handle.write(b"\n")
            proc = subprocess.run([sys.executable, "-B", str(pkg / "replay.py"), "--fc", str(root),
                                   "--out", str(root / "runs")], capture_output=True, cwd=tmp)
            self.assertNotEqual(proc.returncode, 0)
            [receipt] = (root / "runs").glob("*/receipt.json")
            state = json.loads(receipt.read_bytes())
            self.assertEqual((state["status"], state["current_stage"]), ("failed", "integrity"))
            self.assertIn("src/TwoPrimePowerFuglede.lean", state["error"]["message"])

    def test_failed_compiler_keeps_previous_stage_log_and_current_exit(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            env = {**os.environ, "LEAN_PATH": ""}
            def compiler(command, **_):
                if command[-1].endswith("FormalConjectures/Wikipedia/Fuglede.lean"):
                    Path(command[command.index("-o") + 1]).touch()
                    return subprocess.CompletedProcess(command, 0, "warning: declaration uses \x60sorry\x60\n" * 3, "")
                return subprocess.CompletedProcess(command, 27, "", "fixture compiler failure\n")
            args = ["replay.py", "--fc", str(root), "--out", str(root / "runs")]
            with patch.object(driver, "environment", return_value=("lean", env, "fixture")), \
                    patch.object(driver, "private_imports", return_value=[]), \
                    patch.object(driver.subprocess, "run", side_effect=compiler), \
                    patch.object(sys, "argv", args), redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
                self.assertEqual(driver.main(), 1)
            [receipt] = (root / "runs").glob("*/receipt.json")
            state = json.loads(receipt.read_bytes())
            self.assertEqual(state["status"], "failed")
            self.assertEqual([r["exit"] for r in state["stages"]], [0, 27])
            failed = state["stages"][-1]
            self.assertEqual(state["current_stage"], failed["stage"])
            result = (receipt.parent / failed["log"]).read_bytes()
            self.assertEqual(failed["output_sha256"], hashlib.sha256(result).hexdigest())
            self.assertIn(b"fixture compiler failure", result)

    def test_multiline_and_named_axiom_subsets_are_exact(self):
        expected = {"A": ["propext", "Quot.sound"], "B": []}
        good = "'A' depends on axioms: [propext,\n Quot.sound]\n'B' does not depend on any axioms\n"
        self.assertEqual(driver.parse_axioms(good, expected), expected)
        for bad in ("", good + good, good.replace("Quot.sound", "sorryAx"),
                    good.replace("Quot.sound", "Classical.choice"), good.replace("Quot.sound", "propext"),
                    good.replace("'B'", "'C'")):
            with self.subTest(output=bad), self.assertRaises(ValueError):
                driver.parse_axioms(bad, expected)

    def test_same_size_different_checked_graph_is_rejected(self):
        good = "CONST T FugledeAudit.M f\nMODULE T FugledeAudit.M 1\n"
        expected = {"entries": 2, "sha256": driver.digest(good.encode())}
        self.assertEqual(driver.graph_identity(good, expected), expected["sha256"])
        for bad in (good.replace(" f\n", " g\n"), good + good, good.splitlines()[0] + "\n"):
            with self.subTest(output=bad), self.assertRaises(ValueError):
                driver.graph_identity(bad, expected)

    def test_cached_object_cannot_replace_required_private_import(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            lib = root / "fresh objects"
            lib.mkdir()
            external = root / "shared/FugledePrimePower.olean"
            external.parent.mkdir()
            external.touch()
            module = {"module": "Control", "file": "src/Control.lean", "imports": ["FugledePrimePower"]}
            def resolved(path):
                return subprocess.CompletedProcess(["lean"], 0, str(path) + "\n", "")
            with patch.object(driver.subprocess, "run", return_value=resolved(external)), self.assertRaises(ValueError):
                driver.private_imports("lean", root, {}, module, lib)
            local = lib / external.name
            local.touch()
            with patch.object(driver.subprocess, "run", return_value=resolved(local)):
                self.assertEqual(driver.private_imports("lean", root, {}, module, lib), ["FugledePrimePower"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
