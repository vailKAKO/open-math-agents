"""Integrity checks for a source-only replay. All paths in the catalogs are relative."""
import hashlib
import json
import re
from pathlib import Path, PurePosixPath

ARTIFACT_SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")
PROOF = ("QuantTheta", "Block", "Near", "Far", "SieveWeights", "SieveMass",
         "Interval", "IntervalAsymptotic", "IntermediateCount", "Intermediate",
         "ExactPredicate", "Controls")
NATIVE = "FormalConjectures.ErdosProblems.961"
NATIVE_PATH = Path("FormalConjectures/ErdosProblems/961.lean")
STANDARD = {"Classical.choice", "propext", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read_json(path):
    return json.loads(path.read_bytes())


def write_json(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


def verify_manifest(directory, filename, full=False):
    path = directory / filename
    entries = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        require(match, f"Malformed digest record in {filename}")
        digest, name = match.groups()
        rel = PurePosixPath(name)
        require(not rel.is_absolute() and ".." not in rel.parts and str(rel) == name
                and "\\" not in name and name != filename and name not in entries,
                f"Invalid or duplicated path {name}")
        target = directory / rel
        require(target.is_file() and not target.is_symlink()
                and target.resolve() == directory.resolve() / rel, f"Missing or indirect file {name}")
        require(sha(target.read_bytes()) == digest, f"Digest mismatch for {name}")
        entries[name] = digest
    require(entries, f"Empty manifest {filename}")
    if full:
        paths = list(directory.rglob("*"))
        require(not any(p.is_symlink() for p in paths), "Package contains a symlink")
        inventory = {p.relative_to(directory).as_posix() for p in paths if p.is_file()}
        require(inventory == set(entries) | {filename}, f"Inventory differs from {filename}")
    return entries


def checkout_revision(root):
    """Read normal or linked checkout metadata without executing Git or changing an index."""
    directory = root / ".git"
    if directory.is_file():
        value = directory.read_text().strip()
        require(value.startswith("gitdir: "), "Invalid checkout pointer")
        directory = (root / value[8:]).resolve()
    head = (directory / "HEAD").read_text().strip()
    if head.startswith("ref: "):
        ref = head[5:]
        common = directory
        if (directory / "commondir").is_file():
            common = (directory / (directory / "commondir").read_text().strip()).resolve()
        for base in (directory, common):
            path = base / ref
            if path.is_file():
                head = path.read_text().strip()
                break
        else:
            refs = (common / "packed-refs").read_text().splitlines()
            values = [line.split(" ", 1)[0] for line in refs if line.endswith(" " + ref)]
            require(len(values) == 1, f"Missing pinned reference {ref}")
            head = values[0]
    require(re.fullmatch(r"[a-f0-9]{40}", head), "Unrecognized checkout revision")
    return head


def utility_fingerprint(modules, cache, destination=None):
    """Fingerprint exactly the selectable artifacts, and copy the very bytes hashed."""
    digest = hashlib.sha256()
    count = size = 0
    for module in sorted(modules):
        require(module.split(".")[0] in {"FormalConjecturesUtil", "FormalConjecturesForMathlib"},
                f"Unexpected FC utility namespace {module}")
        stem = module.replace(".", "/")
        for extension in ARTIFACT_SUFFIXES:
            relative = stem + extension
            data = (cache / relative).read_bytes()
            digest.update(f"{sha(data)}  {relative}\n".encode())
            if destination is not None:
                dest = destination / relative
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(data)
            count += 1
            size += len(data)
    return {"sha256": digest.hexdigest(), "files": count, "bytes": size, "modules": len(modules)}


def math_census(record):
    """Discard only filesystem locations. Keep every declaration, import name, edge and walk."""
    return {**record, "modules": [
        {**{k: v for k, v in m.items() if k not in {"object", "direct_imports"}},
         "direct_imports": [item["name"] for item in m["direct_imports"]]}
        for m in record["modules"]]}


def census_summary(record):
    from collections import Counter

    modules = [m for m in record["modules"] if m["module"] != "NativeConsumers"]
    rows = [r for m in modules for r in m["constants"]]
    def counts(items):
        return dict(sorted(Counter(items).items()))
    return {
        "modules": {m["module"]: len(m["constants"]) for m in record["modules"]},
        "candidate_kernel": len(rows), "candidate_private": sum(r["private"] for r in rows),
        "candidate_kinds": counts(r["kind"] for r in rows),
        "candidate_name_patterns": {kind: sum(re.search(pattern, r["name"]) is not None for r in rows)
                                    for kind, pattern in (("proof", r"\._proof_"), ("simp", r"\._simp_"),
                                                          ("equation", r"\.eq_\d+$"), ("matcher", r"\.match_\d+(?:_\d+)*$"))},
        "candidate_axiom_profiles": counts(" ".join(sorted(r["axioms"])) or "(none)" for r in rows),
        "kernel_with_consumers": record["all_kernel"], "compiler_only": record["all_compiler_only"],
        "candidate_transitive": record["candidate_transitive_count"], "with_consumers_transitive": record["union_transitive_count"],
        "root_visits": {w["root"]: w["visited"] for w in record["walks"]},
        "math_census_sha256": sha(canonical(math_census(record)))}
