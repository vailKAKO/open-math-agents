"""Measure the standard Linux checker for the repaired Green 14 endpoint in upstream PR 148486."""

import argparse
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
from time import monotonic


ROOT = Path(__file__).resolve().parents[1]
PROOF = Path("proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H2.lean")
SHA256 = "e7790ed396f30ad529e4b3e6a8f74ed18c4081649bd7ee1454ac034254d933b7"
BYTES = 503638
SOURCE_HEAD = "50b214beea92ee4c4f1a8d53df418b85365dbc7a"
SOURCE_BLOB = "75519b8bf4b2ebf0993f2ef9f6be0d932f99f09d"
TARGET = "OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1.H2"
FC_PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_PIN = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
CHECKER_FILES = {
    "tools/check.sh": "538c43d67e9af68d9afac301b4dac37856b7d285c42577dd7a5119590cfe7d96",
    "tools/lint.py": "d35977cd0603285f939cfd7532185f5134316d4ad2c6ac6707d97f51c9558f59",
    "tools/oma_audit.lean": "a02f308e18dd140361e4a3f32d2f115dea2b9bcc8d699811cf9dcb8da32b506c",
}
CGROUP_ROOT = Path("/sys/fs/cgroup")
PROC = Path("/proc")
TIME = "/usr/bin/time"
CHECKPOINT_SECONDS = 30


def verify_proof():
    source = ROOT / PROOF
    if not source.is_file() or source.is_symlink():
        raise ValueError(f"expected a regular proof file at {PROOF}")
    content = source.read_bytes()
    digest = sha256(content).hexdigest()
    if len(content) != BYTES or digest != SHA256:
        raise ValueError(f"wrong proof bytes at {PROOF}: {len(content)} bytes, SHA-256 {digest}")
    blob = sha1(b"blob " + str(len(content)).encode() + b"\0" + content).hexdigest()
    if blob != SOURCE_BLOB:
        raise ValueError(f"wrong proof blob: {blob}")
    pin = json.loads((ROOT / "data/catalog.json").read_text())["meta"]["upstreamCommit"]
    if pin != FC_PIN:
        raise ValueError(f"wrong catalogue pin: {pin}")
    print(f"proof={PROOF} bytes={len(content)} sha256={digest}", flush=True)
    print(f"upstream_pr=148486 source_head={SOURCE_HEAD} source_blob={blob} fc={pin}", flush=True)
    for name, expected in CHECKER_FILES.items():
        path = ROOT / name
        if path.is_symlink() or not path.is_file() or sha256(path.read_bytes()).hexdigest() != expected:
            raise ValueError(f"unexpected checker bytes: {name}")
        print(f"checker_file={name} sha256={expected}", flush=True)


def read_optional(path):
    try:
        return path.read_text().strip()
    except OSError:
        return None


def current_cgroup():
    membership = read_optional(PROC / "self/cgroup")
    for line in (membership or "").splitlines():
        if line.startswith("0::"):
            group = CGROUP_ROOT / line.removeprefix("0::").lstrip("/")
            if group.is_dir():
                return membership, group
    return membership, None


def snapshot(phase, group):
    lines = [f"[{phase}] runner resource counters"]
    meminfo = read_optional(PROC / "meminfo") or ""
    lines.extend(line for line in meminfo.splitlines()
                 if line.split(":", 1)[0] in {"MemTotal", "MemAvailable", "SwapTotal", "SwapFree"})
    lines.append("swap devices: " + " / ".join((read_optional(PROC / "swaps") or "unavailable").splitlines()))
    files = ("memory.current", "memory.peak", "memory.max", "memory.high", "memory.swap.max",
             "memory.events", "cpu.max", "cpuset.cpus.effective", "pids.current", "pids.max")
    if group is None:
        lines.append("cgroup v2 counters unavailable")
    else:
        while True:
            values = [f"{name}={' '.join(value.splitlines())}" for name in files
                      if (value := read_optional(group / name)) is not None]
            lines.append(f"{group}: {', '.join(values)}")
            if group == CGROUP_ROOT:
                break
            group = group.parent
    return "\n".join(lines)


def record(runner, text):
    print(text, flush=True)
    try:
        with runner.open("a", encoding="utf-8") as out:
            print(text, file=out)
    except OSError as error:
        print(f"resource report append failed: {error}", file=sys.stderr, flush=True)


def process_rows(listing):
    rows = {}
    for line in listing.splitlines():
        fields = line.split(maxsplit=4)
        if len(fields) == 5 and all(value.isdecimal() for value in fields[:4]):
            pid, parent, threads, rss = map(int, fields[:4])
            rows[pid] = (parent, threads, rss, fields[4].strip())
    return rows


def checker_tasks(rows, checker_pid):
    descendants = {checker_pid}
    while True:
        children = {pid for pid, (parent, _, _, _) in rows.items() if parent in descendants}
        if children <= descendants:
            break
        descendants.update(children)
    phases = set()
    lean_rss = []
    for pid in descendants & rows.keys():
        _, _, rss, name = rows[pid]
        if name == "lean":
            lean_rss.append(rss)
        if name != "timeout":
            continue
        try:
            args = (PROC / str(pid) / "cmdline").read_bytes().split(b"\0")
        except OSError:
            continue
        if args[1:4] == [b"1200", b"lake", b"build"]:
            phases.add("import-build")
        elif args[1:5] == [b"1800", b"lake", b"env", b"lean"]:
            phases.add("proof-compile")
    return "+".join(sorted(phases)) or "unobserved", len(lean_rss), max(lean_rss, default=None)


def checkpoint(elapsed, phase, lean_count, lean_rss, group):
    counters = {"elapsed_s": round(elapsed, 1), "sampled_phase": phase,
                "checker_lean_count": lean_count, "largest_lean_rss_kib": lean_rss}
    meminfo = read_optional(PROC / "meminfo") or ""
    for key in ("MemAvailable", "SwapFree"):
        value = next((line.split()[1] for line in meminfo.splitlines()
                      if line.startswith(key + ":") and len(line.split()) >= 2), None)
        counters[key + "_kib"] = int(value) if value and value.isdecimal() else None
    if group is not None:
        for key in ("memory.current", "memory.peak", "memory.swap.current"):
            value = read_optional(group / key)
            counters["cgroup." + key] = int(value) if value and value.isdecimal() else None
        events = read_optional(group / "memory.events")
        counters["cgroup.memory.events"] = " ".join(events.split()) if events is not None else None
    return "resource_checkpoint " + json.dumps(counters, separators=(",", ":"))


def sample_tasks(process, runner, group):
    samples = peak_lean = peak_lake = peak_threads = 0
    start = monotonic()
    next_checkpoint = 0
    last_phase = None
    while process.poll() is None:
        listing = subprocess.run(["ps", "-eo", "pid=,ppid=,nlwp=,rss=,comm="],
                                 text=True, capture_output=True)
        phase, lean_count, lean_rss = "unobserved", None, None
        if listing.returncode == 0:
            rows = process_rows(listing.stdout)
            selected = [(name, threads) for _, threads, _, name in rows.values()
                        if name in {"lean", "lake"}]
            samples += 1
            peak_lean = max(peak_lean, sum(name == "lean" for name, _ in selected))
            peak_lake = max(peak_lake, sum(name == "lake" for name, _ in selected))
            peak_threads = max(peak_threads, sum(threads for _, threads in selected))
            phase, lean_count, lean_rss = checker_tasks(rows, process.pid)
        elapsed = monotonic() - start
        if elapsed >= next_checkpoint or phase != last_phase:
            record(runner, checkpoint(elapsed, phase, lean_count, lean_rss, group))
            next_checkpoint = elapsed + CHECKPOINT_SECONDS
            last_phase = phase
        try:
            process.wait(timeout=5)
        except subprocess.TimeoutExpired:
            pass
    return f"task samples (runner-wide, 5 s): n={samples} lean={peak_lean} lake={peak_lake} threads={peak_threads}"


def replay(report):
    report.mkdir(parents=True, exist_ok=True)
    fc = Path(os.environ["OMA_FC"])
    membership, group = current_cgroup()
    affinity = sorted(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else "unavailable"
    pin = json.loads((ROOT / "data/catalog.json").read_text())["meta"]["upstreamCommit"]
    packages = json.loads((fc / "lake-manifest.json").read_text())["packages"]
    mathlib = next(p["rev"] for p in packages if p["name"] == "mathlib")
    print("environment_probe=start", flush=True)
    lean = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=fc, text=True).strip()
    if mathlib != MATHLIB_PIN or "version 4.33.1," not in lean or f"commit {LEAN_COMMIT}," not in lean:
        raise ValueError(f"unexpected library or compiler: mathlib={mathlib} {lean}")
    threads = os.environ.get("LEAN_NUM_THREADS")
    observed = [
        f"image={os.environ.get('ImageOS', 'unknown')} version={os.environ.get('ImageVersion', 'unknown')}",
        f"host={platform.system()} {platform.release()} {platform.machine()} cpus={os.cpu_count()} affinity={affinity}",
        f"head={os.environ.get('GITHUB_SHA', 'unknown')} fc={pin} mathlib={mathlib}",
        f"cache_hit={os.environ.get('CACHE_HIT', '') == 'true'} {lean}",
        f"LEAN_NUM_THREADS={threads if threads and threads.isdecimal() else 'unset or nonnumeric'}",
        f"cgroup membership={membership or 'unavailable'}",
        snapshot("before checker", group),
    ]
    runner = report / "runner.txt"
    runner.write_text("", encoding="utf-8")
    record(runner, "\n".join(observed))
    verdict = report / "verdict.json"
    timing = report / "time.txt"
    command = [TIME, "-v", "-o", str(timing), "bash", "tools/check.sh", str(PROOF), str(verdict)]
    with subprocess.Popen(command, cwd=ROOT) as process:
        record(runner, f"checker_started time_wrapper_pid={process.pid}")
        sampled = sample_tasks(process, runner, group)
        exit_code = process.wait()
    record(runner, "\n".join((sampled, f"checker_exit={exit_code}", snapshot("after checker", group))))
    if timing.is_file():
        print(timing.read_text(), end="")
    if not verdict.is_file():
        raise ValueError("the unchanged checker produced no verdict")
    result = json.loads(verdict.read_text())
    print(f"checker verdict={result.get('verdict')} reason={result.get('reason')}")
    if not (exit_code == 0 and result.get("verdict") == "accepted" and
            result.get("problem") == PROOF.stem and result.get("theorem") == "OMA.solution" and
            result.get("target") == TARGET):
        raise ValueError("the unchanged checker did not accept the exact OMA.solution")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(dest="operation", required=True)
    subparsers.add_parser("verify", help="check the committed proof bytes")
    measure = subparsers.add_parser("replay", help="run and measure the unchanged checker")
    measure.add_argument("report", type=Path)
    args = parser.parse_args()
    try:
        verify_proof()
        if args.operation == "replay":
            replay(args.report.resolve())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f"lean resource replay: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
