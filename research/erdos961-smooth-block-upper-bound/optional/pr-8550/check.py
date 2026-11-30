"""Separate historical source-repair experiment. Loaded only after the primary receipt exists."""
from integrity import NATIVE, NATIVE_PATH, STANDARD, read_json, require, sha, write_json
import re
import time


def check(run, here):
    started = time.monotonic()
    snapshot = read_json(here / "snapshot.json")
    source = "optional/pr-8550/" + NATIVE_PATH.as_posix()
    run.build("repair", NATIVE, source, "optional-pr8550")
    log = run.build("repair", "RepairConsumer", "optional/pr-8550/RepairConsumer.lean", "optional-pr8550")
    printed = {k: v.split(", ") for k, v in re.findall(r"^'(.+)' depends on axioms: \[([^\]]*)\]", log, re.M)}
    require(printed == snapshot["expected_printed_axioms"] and all(set(z) == STANDARD for z in printed.values()),
            "Optional source-repair result differs from the snapshot")
    require(sum(w["domain"] == "optional-pr8550" for w in run.warning_rows) == 4,
            "The optional FC snapshot warning controls changed")
    write_json(run.records / "optional-pr8550/receipt.json", {
        "scope": "Conditional consumer on the historical, single-file repair snapshot",
        "head": snapshot["head"], "base": snapshot["base"], "source_sha256": snapshot["head_source"]["sha256"],
        "input_manifest_sha256": sha((here / "MANIFEST.sha256").read_bytes()), "elapsed_seconds":round(time.monotonic()-started,3),
        "exit": 0, "printed_axioms": printed, "warnings":[s for s in run.warning_rows if s["domain"] == "optional-pr8550"],
        "commands":[s for s in run.steps if s["domain"] == "optional-pr8550"]})
