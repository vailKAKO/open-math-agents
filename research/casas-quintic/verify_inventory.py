#!/usr/bin/env python3
"""Check every file in this directory against SHA256SUMS."""

import argparse
import hashlib
from pathlib import Path
import re
import sys


MANIFEST = "SHA256SUMS"
ENTRY = re.compile(r"([0-9a-f]{64})  (.+)")


def verify(root):
    root = root.resolve(strict=True)
    paths = {}
    for path in root.rglob("*"):
        name = path.relative_to(root).as_posix()
        if path.is_symlink() or not (path.is_file() or path.is_dir()):
            raise ValueError(f"Non-regular entry: {name}")
        if path.is_file() and name != MANIFEST:
            paths[name] = path
    expected = {}
    for line in (root / MANIFEST).read_text(encoding="utf-8").splitlines():
        row = ENTRY.fullmatch(line)
        if row is None:
            raise ValueError("Malformed SHA256SUMS entry")
        digest, name = row.groups()
        if name in expected:
            raise ValueError(f"Duplicate SHA256SUMS entry: {name}")
        expected[name] = digest
    if not expected or paths.keys() != expected.keys():
        missing = sorted(expected.keys() - paths.keys())
        extra = sorted(paths.keys() - expected.keys())
        raise ValueError(f"Inventory mismatch: missing {missing}, extra {extra}")
    for name, path in sorted(paths.items()):
        if hashlib.sha256(path.read_bytes()).hexdigest() != expected[name]:
            raise ValueError(f"SHA-256 mismatch: {name}")
    return len(paths)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", nargs="?", type=Path, default=Path(__file__).resolve().parent)
    try:
        count = verify(parser.parse_args().package)
    except (OSError, ValueError) as err:
        print(err, file=sys.stderr)
        raise SystemExit(1)
    print(f"Verified {count} files and the complete directory inventory (apart from {MANIFEST} itself).")
