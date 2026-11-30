"""Reproduce the original Kunz census and compare its ordered eligible records."""
from collections import Counter
from contextlib import redirect_stdout
from hashlib import sha256
from itertools import product
from pathlib import Path
import io
import json
import runpy

here = Path(__file__).resolve().parent
with redirect_stdout(io.StringIO()) as output:
    original = runpy.run_path(str(here / "finite_probe.py"))

digest = sha256()
counts = Counter()
for m in range(2, 10):
    limit = 8 if m <= 6 else 4
    for position, levels in enumerate(product(range(1, limit + 1), repeat=m - 1), 1):
        row = original["analyze"](m, levels)
        if row is None:
            continue
        branch, (row_m, e, c, representatives, left) = row
        assert row_m == m
        counts[branch] += 1
        record = [m, position, branch, e, c, representatives, left]
        digest.update((json.dumps(record, separators=(",", ":")) + "\n").encode())

independent = json.loads((here.parent / "audits/finite.json").read_bytes())
assert digest.hexdigest() == independent["accepted_records_sha256"]
assert sum(counts.values()) == independent["eligible"]
print(json.dumps({
    "matched_rows": sum(counts.values()),
    "counts": dict(counts),
    "ordered_records_sha256": digest.hexdigest(),
    "original_stdout_sha256": sha256(output.getvalue().encode()).hexdigest(),
}, sort_keys=True))
