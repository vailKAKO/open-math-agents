"""Offline regression tests. Uses temporary copies and the Python standard library."""

from concurrent.futures import ThreadPoolExecutor
from contextlib import redirect_stdout, redirect_stderr
import hashlib
import io
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import replay
from verify_inventory import verify


class AxiomReports(unittest.TestCase):
    def test_wrapped_unwrapped_and_empty_subsets(self):
        text = ("'A' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
                "'B' depends on axioms: [Quot.sound]\n"
                "'C' does not depend on any axioms\n"
                "'D' depends on axioms:[]\n")
        self.assertEqual(replay.named_axioms(text, ["A", "B", "C", "D"]),
                         {"A": ["propext", "Classical.choice", "Quot.sound"],
                          "B": ["Quot.sound"], "C": [], "D": []})

    def test_forbidden_axioms_and_incomplete_reports(self):
        valid = "'A' depends on axioms: [propext]\n"
        for text in ("", valid.replace("'A'", "'B'"), valid * 2,
                     valid + "'B' depends on axioms: []\n", valid.replace("]", ""),
                     valid.replace("propext", "propext,propext"),
                     valid.replace("propext", "sorryAx"), valid.replace("propext", "Lean.trustCompiler")):
            with self.subTest(text=text), self.assertRaises(ValueError):
                replay.named_axioms(text, ["A"])


class PrivateImports(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix="quintic import paths ")
        self.addCleanup(temp.cleanup)
        physical = Path(temp.name).resolve()
        self.alias = physical / "temporary alias"
        self.build = physical / "new objects"
        self.build.mkdir()
        self.alias.symlink_to(self.build, target_is_directory=True)
        self.cache, self.toolchain = physical / "cache", physical / "sysroot"
        self.rel = replay.module_file(replay.FC).with_suffix(".olean")
        self.init = self.toolchain / "Init.olean"
        for obj in (self.init, self.build / self.rel, self.cache / self.rel):
            obj.parent.mkdir(parents=True, exist_ok=True)
            obj.touch()

    def deps(self, first, *others):
        return "\n".join(str(p) for p in (self.init, first, *others))

    def test_resolves_both_spellings_of_the_same_private_object(self):
        for build, shown in ((self.build, self.alias), (self.alias, self.build)):
            names = replay.import_paths(self.deps(shown / self.rel), build, self.cache,
                                        self.toolchain, replay.R2)
            self.assertIn("<private>/" + self.rel.as_posix(), names)

    def test_stale_shared_object_and_extra_import_rejected(self):
        for output in (self.deps(self.cache / self.rel),
                       self.deps(self.build / self.rel, self.cache / self.rel), str(self.init)):
            with self.subTest(output=output), self.assertRaises(ValueError):
                replay.import_paths(output, self.build, self.cache, self.toolchain, replay.R2)

    def test_missing_private_object_cannot_fall_back_to_cache(self):
        (self.build / self.rel).unlink()
        with self.assertRaises(FileNotFoundError):
            replay.import_paths(self.deps(self.cache / self.rel), self.build, self.cache,
                                self.toolchain, replay.R2)


class LocalCopies(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix="quintic release tests ")
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)

    def test_frozen_same_size_edit_extra_module_and_donor_segment(self):
        shutil.copytree(replay.PACKAGE / "src", self.root / "src")
        shutil.copyfile(replay.PACKAGE / "fc-sources.json", self.root / "fc-sources.json")
        pins = json.loads((replay.PACKAGE / "provenance.json").read_text())
        replay.validate_sources(self.root, pins)
        extra = self.root / "Inadvertent.lean"
        extra.touch()
        with self.assertRaisesRegex(ValueError, "inventory"):
            replay.validate_sources(self.root, pins)
        extra.unlink()
        proof = self.root / "src/CasasAlveroGoodQuintic.lean"
        original = proof.read_bytes()
        proof.write_bytes(original[:-1] + b"!")
        with self.assertRaisesRegex(ValueError, "Pinned input"):
            replay.validate_sources(self.root, pins)
        proof.write_bytes(original)
        pins["retained_segments"][1]["quintic_offset"] += 1
        with self.assertRaisesRegex(ValueError, "Retained source"):
            replay.validate_sources(self.root, pins)

    def test_atomically_replacing_a_receipt_preserves_it_on_error(self):
        target = self.root / "receipt.json"
        replay.atomic_json(target, {"status": "passed"})
        old = target.read_bytes()
        with patch.object(replay.os, "replace", side_effect=OSError("injected write failure")):
            with self.assertRaisesRegex(OSError, "injected"):
                replay.atomic_json(target, {"status": "failed"})
        self.assertEqual(target.read_bytes(), old)
        self.assertEqual(list(self.root.iterdir()), [target])

    def test_parallel_failed_invocations_keep_an_existing_receipt(self):
        existing = self.root / "previous" / "receipt.json"
        existing.parent.mkdir()
        existing.write_bytes(b'{"status":"passed"}\n')
        cmd = [sys.executable, "-B", str(replay.PACKAGE / "replay.py"),
               "--fc", str(self.root / "absent checkout"), "--out", str(self.root)]
        with ThreadPoolExecutor(max_workers=2) as pool:
            runs = list(pool.map(lambda _: subprocess.run(cmd, capture_output=True), range(2)))
        self.assertEqual([proc.returncode for proc in runs], [1, 1])
        self.assertEqual(existing.read_bytes(), b'{"status":"passed"}\n')
        receipts = [json.loads(p.read_text()) for p in self.root.glob("*/receipt.json") if p != existing]
        self.assertEqual(len({r["run_id"] for r in receipts}), 2)
        for r in receipts:
            self.assertEqual((r["status"], r["phase"], r["modules"]),
                             ("failed", "compiler and external cache", []))

    def test_late_failure_records_the_completed_module(self):
        def fail_second(row, spec, *_args):
            if spec["module"] == replay.R2:
                raise ValueError("injected module failure")
            row.update(status="passed", axioms={})

        with patch.object(replay, "environment", return_value=(None, self.root, self.root, {"LEAN_PATH": ""}, {})), \
             patch.object(replay, "check_module", side_effect=fail_second), \
             redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
            code = replay.main(["--fc", str(self.root/"checkout"), "--out", str(self.root)])
        self.assertEqual(code, 1)
        receipt = json.loads(next(self.root.glob("*/receipt.json")).read_text())
        self.assertEqual(receipt["phase"], replay.R2)
        self.assertEqual([(m["module"], m["status"]) for m in receipt["modules"]],
                         [(replay.FC, "passed"), (replay.R2, "failed")])

    def test_inventory_detects_changed_missing_extra_and_aliased_files(self):
        file = self.root / "proof with spaces"
        file.write_bytes(b"proof")
        digest = hashlib.sha256(file.read_bytes()).hexdigest()
        manifest = self.root / "SHA256SUMS"
        line = f"{digest}  {file.name}\n"
        manifest.write_text(line)
        self.assertEqual(verify(self.root), 1)
        file.write_bytes(b"Proof")
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            verify(self.root)
        file.unlink()
        with self.assertRaisesRegex(ValueError, "missing"):
            verify(self.root)
        file.write_bytes(b"proof")
        extra = self.root / "extra"
        extra.touch()
        with self.assertRaisesRegex(ValueError, "extra"):
            verify(self.root)
        extra.unlink()
        extra.symlink_to(file)
        with self.assertRaisesRegex(ValueError, "Non-regular"):
            verify(self.root)
        extra.unlink()
        manifest.write_text(line * 2)
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            verify(self.root)
        manifest.write_text(f"{digest}  ../proof\n")
        with self.assertRaisesRegex(ValueError, "Inventory mismatch"):
            verify(self.root)


if __name__ == "__main__":
    unittest.main(verbosity=2)
