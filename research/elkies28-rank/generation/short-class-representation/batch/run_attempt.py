#!/usr/bin/env python3
"""Run one bounded GP batch slot and verify small per-row result files.

The external timeout/prlimit command is authoritative.  A GP process status by
itself is never considered a result: the final marker, summary, and status files
must all agree.  At most slots 1 and 2 exist; outputs are never overwritten.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

assert __debug__
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
INDICES = list(range(22))
GP = ROOT / "research" / "elkies28-rank" / "tools" / "pari-wsl" / "root" / "usr" / "bin" / "gp"


def wsl_path(path: Path) -> str:
    resolved = path.resolve()
    return "/mnt/" + resolved.drive[0].lower() + resolved.as_posix()[2:]


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--slot", type=int, choices=(1, 2), required=True)
    args = parser.parse_args()
    script = HERE / f"attempt{args.slot}.gp"
    manifest_path = HERE / f"manifest-attempt{args.slot}.json"
    assert script.is_file() and manifest_path.is_file() and GP.exists()
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    assert manifest["slot"] == args.slot and manifest["indices"] == INDICES
    outdir = HERE / "out" / f"attempt{args.slot}"
    assert not outdir.exists(), f"refusing to overwrite existing output directory: {outdir}"
    outdir.mkdir(parents=True)

    command = [
        "wsl.exe", "--", "prlimit", "--as=2147483648", "--",
        "/usr/bin/timeout", "--signal=TERM", "--kill-after=10", "240",
        wsl_path(GP), "-f", "-q", wsl_path(script),
    ]
    command_path = outdir / "command.json"
    command_path.write_text(json.dumps({
        "argv": command,
        "working_directory": str(ROOT),
        "external_wall_timeout_seconds": 240,
        "external_kill_after_seconds": 10,
        "address_space_limit_bytes": 2147483648,
        "gp_nbthreads": 1,
        "gp_initial_stack_bytes": 268435456,
        "gp_maximum_stack_bytes": 805306368,
        "runtime_expected_version": [2, 17, 3],
    }, indent=2) + "\n", encoding="utf-8", newline="\n")

    stdout_path = outdir / "stdout.log"
    stderr_path = outdir / "stderr.log"
    started = time.monotonic()
    timed_out = False
    with stdout_path.open("x", encoding="utf-8", newline="\n") as stdout, \
            stderr_path.open("x", encoding="utf-8", newline="\n") as stderr:
        try:
            completed = subprocess.run(command, cwd=ROOT, stdout=stdout, stderr=stderr,
                                       timeout=260, check=False)
            rc = completed.returncode
        except subprocess.TimeoutExpired as exc:
            timed_out = True
            rc = "PYTHON_TIMEOUT_WSL_KILLED_AFTER_260S"
            stderr.write(str(exc) + "\n")
    elapsed_ms = round((time.monotonic() - started) * 1000)

    summary_path = outdir / "summary.txt"
    summary = summary_path.read_text(encoding="utf-8").strip() if summary_path.is_file() else ""
    statuses = []
    for i in INDICES:
        path = outdir / f"status-{i:02d}.txt"
        if path.is_file():
            statuses.append((i, path.read_text(encoding="utf-8").strip()))
    attempted = [i for i, _ in statuses]
    cleared = [i for i, text in statuses if "factorback_equals_J=1" in text]
    status_shape_ok = len(attempted) == len(set(attempted)) and attempted == list(range(len(attempted)))
    for i, text in statuses:
        status_shape_ok &= text.startswith(f"index={i}; square_and_norm_verified=1; extended_idealred_identity=1;")
        status_shape_ok &= ("factorback_equals_J=0;" in text) != ("factorback_equals_J=1;" in text)
    early = summary.startswith("BATCH_EARLY_CLEARED ")
    complete = summary.startswith("BATCH_COMPLETE ")
    summary_marker_ok = summary.endswith("FINAL_SUCCESS_MARKER=23")
    summary_count_ok = False
    candidate_files_ok = True
    if complete:
        summary_count_ok = (summary == f"BATCH_COMPLETE attempted={len(attempted)} cleared={len(cleared)} FINAL_SUCCESS_MARKER=23"
                            and not cleared and len(attempted) == 22)
    elif early and len(cleared) == 1:
        i = cleared[0]
        summary_count_ok = (summary == f"BATCH_EARLY_CLEARED attempted={len(attempted)} cleared=1 candidate_index={i} FINAL_SUCCESS_MARKER=23"
                            and len(attempted) == i + 1)
        for suffix in ("J", "F", "principalPart"):
            path = outdir / f"candidate-{i:02d}-{suffix}.gp"
            candidate_files_ok &= path.is_file() and path.stat().st_size > 0
        candidate_files_ok &= not any("factorback_equals_J=1" in text for j, text in statuses if j != i)
    verified_completion = bool(not timed_out and rc == 23 and status_shape_ok and summary_marker_ok
                               and summary_count_ok and candidate_files_ok and (complete or early))
    result_lines = [
        f"GP_BATCH_ATTEMPT={args.slot}",
        f"GP_BATCH_RC={rc}",
        f"ELAPSED_MS={elapsed_ms}",
        f"PYTHON_TIMEOUT={int(timed_out)}",
        f"VERIFIED_COMPLETION={int(verified_completion)}",
        f"SUMMARY={summary or 'MISSING'}",
        "ATTEMPTED_INDICES=" + ",".join(map(str, attempted)),
        "CLEARED_INDICES=" + ",".join(map(str, cleared)),
        f"STDOUT_SHA256={sha256(stdout_path)}",
        f"STDERR_SHA256={sha256(stderr_path)}",
    ]
    if verified_completion:
        result_lines.append(f"OUTCOME={len(cleared)}/{len(attempted)} reduced ideals cleared")
    else:
        result_lines.append("OUTCOME=INVALID_OR_INCOMPLETE_NO_ARITHMETIC_CONCLUSION")
    result_path = outdir / "result.txt"
    result_path.write_text("\n".join(result_lines) + "\n", encoding="utf-8", newline="\n")
    print("\n".join(result_lines))
    if not verified_completion:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
