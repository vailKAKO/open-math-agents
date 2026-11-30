"""Check that the replay rejects bad source, import and axiom evidence."""
from pathlib import Path
import runpy
import shutil
from tempfile import TemporaryDirectory
import unittest


PACKAGE = Path(__file__).resolve().parents[1]
DRIVER = runpy.run_path(str(PACKAGE / "replay.py"))


class ReplayControls(unittest.TestCase):
    def test_mutated_frozen_source_is_rejected(self):
        with TemporaryDirectory() as directory:
            copy = Path(directory).resolve() / "copy with spaces"
            shutil.copytree(PACKAGE / "src", copy / "src")
            shutil.copytree(PACKAGE / "verification", copy / "verification")
            shutil.copyfile(PACKAGE / "provenance.json", copy / "provenance.json")
            path = copy / "src/SerreDimExact.lean"
            path.write_bytes(path.read_bytes() + b"\n")
            # The inventory check precedes the source pins; the license is checked after the sources.
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch: src/SerreDimExact.lean"):
                DRIVER["load_inputs"](copy)

    def test_donor_requires_the_whole_original_blob(self):
        spec, sources = DRIVER["load_inputs"](PACKAGE)
        row = next(row for row in spec["modules"] if row["module"] == "SerreAcceptedH2")
        source = sources["SerreAcceptedH2"]
        driver_check = DRIVER["check_origin"]
        driver_check(source, row["origin"], row["module"])
        with self.assertRaisesRegex(ValueError, "Original source bytes differ"):
            driver_check(source + b"\n", row["origin"], row["module"])

    def test_same_module_name_in_external_cache_is_rejected(self):
        with TemporaryDirectory() as directory:
            cwd = Path(directory).resolve()
            local = cwd / "private objects/SerreDimExact.olean"
            stale = cwd / "external/SerreDimExact.olean"
            for obj in (local, stale):
                obj.parent.mkdir()
                obj.touch()
            self.assertEqual(local.name, stale.name)
            direct = {"SerreDimExact": local}
            DRIVER["check_dependencies"](str(local) + "\n", cwd, direct)
            with self.assertRaisesRegex(ValueError, "different direct import object"):
                DRIVER["check_dependencies"](str(stale) + "\n", cwd, direct)

    def test_named_axiom_set_rejects_placeholder_or_missing_report(self):
        expected = {"OMA.solution": ["Classical.choice", "Quot.sound", "propext"]}
        report = "'OMA.solution' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
        self.assertEqual(DRIVER["named_axioms"](report, expected), expected)
        with self.assertRaisesRegex(ValueError, "Unexpected axiom dependencies"):
            DRIVER["named_axioms"](report.replace("propext", "sorryAx"), expected)
        with self.assertRaisesRegex(ValueError, "Named axiom inventory differs"):
            DRIVER["named_axioms"]("", expected)

    def test_private_declaration_or_placeholder_control_cannot_disappear(self):
        spec, _ = DRIVER["load_inputs"](PACKAGE)
        expected = spec["module_declaration_axioms"]
        lines = [f"SERRE_DECL {module} {name} [{', '.join(axioms)}]"
                 for module, declarations in expected.items() for name, axioms in declarations.items()]
        control = DRIVER["PLACEHOLDER_CONTROL"]
        self.assertEqual(DRIVER["module_axioms"]("\n".join([*lines, control]), expected), expected)
        with self.assertRaisesRegex(ValueError, "generated declarations differ"):
            DRIVER["module_axioms"]("\n".join([*lines[1:], control]), expected)
        with self.assertRaisesRegex(ValueError, "placeholder control failed"):
            DRIVER["module_axioms"]("\n".join(lines), expected)


if __name__ == "__main__":
    unittest.main(verbosity=2)
