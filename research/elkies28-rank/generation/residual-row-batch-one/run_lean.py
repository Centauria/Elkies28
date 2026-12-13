#!/usr/bin/env python3
"""Run one bounded single-thread whole-file Lean attempt (exactly 1 or 2).

Usage: python -B run_lean.py 1   (or attempt 2).  The compiler return code is
preserved in JSON and as this process's exit status.  Source hashes are checked
before/after and explicit OLean/ILean paths and hashes are recorded.
"""
from __future__ import annotations

import datetime
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve()
OUT = HERE.parent
ROOT = HERE.parents[4]
SOURCE = ROOT / "proof" / "K28ResidualRowBatchOne.lean"
OLEAN = ROOT / ".lake" / "build" / "lib" / "lean" / "K28ResidualRowBatchOne.olean"
ILEAN = ROOT / ".lake" / "build" / "lib" / "lean" / "K28ResidualRowBatchOne.ilean"
LIMIT_SECONDS = 720


def utc_now() -> str:
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def digest(path: Path) -> str | None:
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else None


def main() -> None:
    if len(sys.argv) != 2 or sys.argv[1] not in {"1", "2"}:
        raise SystemExit("usage: run_lean.py ATTEMPT where ATTEMPT is exactly 1 or 2")
    attempt = int(sys.argv[1])
    lake = shutil.which("lake")
    if not lake:
        raise SystemExit("lake not found on PATH")
    if not SOURCE.is_file():
        raise SystemExit(f"source not found: {SOURCE}")
    OLEAN.parent.mkdir(parents=True, exist_ok=True)
    source_hash_before = digest(SOURCE)
    command = [lake, "env", "lean", "-j1",
               "-o", str(OLEAN), "-i", str(ILEAN), str(SOURCE)]
    stdout_path = OUT / f"attempt{attempt}.stdout.log"
    stderr_path = OUT / f"attempt{attempt}.stderr.log"
    result_path = OUT / f"attempt{attempt}.result.json"
    if result_path.exists():
        raise SystemExit(f"refusing to overwrite existing attempt receipt: {result_path}")
    # Outputs are module-specific: eliminate stale artifacts from any prior run.
    for path in (OLEAN, ILEAN):
        if path.is_file():
            path.unlink()
    started_utc = utc_now()
    started = time.perf_counter()
    timed_out = False
    with stdout_path.open("w", encoding="utf-8", newline="\n") as stdout, \
            stderr_path.open("w", encoding="utf-8", newline="\n") as stderr:
        process = subprocess.Popen(command, cwd=ROOT, stdout=stdout, stderr=stderr)
        try:
            return_code = process.wait(timeout=LIMIT_SECONDS)
        except subprocess.TimeoutExpired:
            timed_out = True
            subprocess.run(["taskkill", "/PID", str(process.pid), "/T", "/F"],
                           stdout=stdout, stderr=stderr, check=False)
            return_code = process.wait()
    elapsed = time.perf_counter() - started
    source_hash_after = digest(SOURCE)
    result = {
        "schema": "elkies28.localized-residual-row-batch-one.compiler-attempt.v1",
        "attempt": attempt,
        "command": command,
        "displayCommand": ("lake env lean -j1 -o "
            ".lake/build/lib/lean/K28ResidualRowBatchOne.olean -i "
            ".lake/build/lib/lean/K28ResidualRowBatchOne.ilean "
            "proof/K28ResidualRowBatchOne.lean"),
        "workingDirectory": str(ROOT),
        "startedUtc": started_utc,
        "endedUtc": utc_now(),
        "elapsedSeconds": elapsed,
        "wallLimitSeconds": LIMIT_SECONDS,
        "timedOut": timed_out,
        "returnCode": return_code,
        "source": str(SOURCE),
        "sourceSha256Before": source_hash_before,
        "sourceSha256After": source_hash_after,
        "sourceUnchangedDuringAttempt": source_hash_before == source_hash_after,
        "stdout": str(stdout_path),
        "stdoutSha256": digest(stdout_path),
        "stderr": str(stderr_path),
        "stderrSha256": digest(stderr_path),
        "olean": str(OLEAN),
        "oleanExists": OLEAN.is_file(),
        "oleanSha256": digest(OLEAN),
        "oleanBytes": OLEAN.stat().st_size if OLEAN.is_file() else None,
        "ilean": str(ILEAN),
        "ileanExists": ILEAN.is_file(),
        "ileanSha256": digest(ILEAN),
        "ileanBytes": ILEAN.stat().st_size if ILEAN.is_file() else None,
        "singleThreadOption": "-j1",
        "noConcurrentSourceEditByRunner": True,
    }
    result_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))
    raise SystemExit(return_code)


if __name__ == "__main__":
    main()
