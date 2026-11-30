"""Check the fresh-run boundary and the independent, all-declaration inventory."""
import contextlib
import importlib.util
import io
import json
from pathlib import Path
import shutil
import tempfile
import unittest

PACKAGE = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("primitive_replay", PACKAGE / "replay.py")
replay = importlib.util.module_from_spec(spec)
spec.loader.exec_module(replay)


class ReplayTests(unittest.TestCase):
    def test_changed_source_creates_its_own_failed_receipt(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            copy = root / "another location"
            copy.mkdir()
            for name in ("provenance.json","replay.py"):
                shutil.copyfile(PACKAGE/name,copy/name)
            shutil.copytree(PACKAGE/"src",copy/"src")
            with (copy/"src/PrimitiveAffine.lean").open("a") as stream:
                stream.write("\n")
            runs = root/"results"
            earlier = runs/"earlier"
            earlier.mkdir(parents=True)
            old = earlier/"receipt.json"
            old.write_text('{"status":"passed"}\n')
            with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
                self.assertEqual(replay.run_replay(root/"missing-fc", runs, copy), 1)
            result, = [json.loads(path.read_bytes()) for path in runs.glob("run-*/receipt.json")]
            self.assertEqual((result["status"],result["stage"]), ("failed","integrity"))
            self.assertIn("SHA-256 mismatch: src/PrimitiveAffine.lean",result["error"]["message"])
            self.assertEqual(old.read_text(),'{"status":"passed"}\n')

    def test_duplicate_object_in_other_directory_is_rejected(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            one, other = root/"one.olean", root/"other.olean"
            for file in (one,other):
                file.write_bytes(b"the same bytes")
            with self.assertRaisesRegex(ValueError,"different direct import"):
                replay.check_dependencies(str(other),root,{"PrimitiveAffine":one})

    def test_census_detects_omission_and_forbidden_axiom(self):
        log = (PACKAGE/"verification/reference-run/logs/ReviewAudit.log").read_text()
        records = replay.validate_inventory(log)
        row = next(r for r in records["declarations"]
                   if r["name"].startswith("_private.") and r["module"]=="PrimitiveAffine")
        line = next(line for line in log.splitlines() if line.startswith("DECL ") and
                    json.loads(line[5:])["name"]==row["name"])
        with self.assertRaisesRegex(ValueError,"Incomplete kernel declaration"):
            replay.validate_inventory(log.replace(line+"\n","",1))
        changed = {**row,"axioms":[*row["axioms"],"sorryAx"]}
        with self.assertRaisesRegex(ValueError,"Forbidden axiom"):
            replay.validate_inventory(log.replace(line,"DECL "+json.dumps(changed),1))


if __name__=="__main__":
    unittest.main(verbosity=2)
