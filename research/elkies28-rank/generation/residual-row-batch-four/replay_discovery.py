#!/usr/bin/env python3
"""Replay bounded discovery and compare both artifacts without writing them."""
import datetime
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve()
ROOT = HERE.parents[4]
OUT = HERE.parent
DISCOVERY = OUT / "discovery.json"
ACCEPTED = OUT / "accepted.json"
STDOUT = OUT / "discovery-replay.stdout.log"
STDERR = OUT / "discovery-replay.stderr.log"
RESULT = OUT / "discovery-replay.result.json"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    watched = [DISCOVERY, ACCEPTED]
    before = {str(path): digest(path) for path in watched}
    command = [sys.executable, "-B", str(OUT / "discover.py"), "--check"]
    started_utc = datetime.datetime.now(datetime.timezone.utc).isoformat()
    started = time.perf_counter()
    timed_out = False
    try:
        done = subprocess.run(command, cwd=ROOT, capture_output=True, text=True,
                              encoding="utf-8", timeout=120, check=False)
        rc = done.returncode
        out, err = done.stdout, done.stderr
    except subprocess.TimeoutExpired as error:
        timed_out = True
        rc = None
        out, err = error.stdout or "", error.stderr or ""
        if isinstance(out, bytes):
            out = out.decode("utf-8", errors="replace")
        if isinstance(err, bytes):
            err = err.decode("utf-8", errors="replace")
    STDOUT.write_text(out, encoding="utf-8", newline="\n")
    STDERR.write_text(err, encoding="utf-8", newline="\n")
    after = {str(path): digest(path) for path in watched}
    receipt = {
        "schema": "elkies28.localized-residual-row-batch-four.discovery-replay.v1",
        "command": command,
        "displayCommand": ("python -B research/elkies28-rank/generation/"
                           "residual-row-batch-four/discover.py --check"),
        "workingDirectory": str(ROOT),
        "startedUtc": started_utc,
        "endedUtc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "elapsedSeconds": time.perf_counter() - started,
        "wallLimitSeconds": 120,
        "returnCode": rc,
        "timedOut": timed_out,
        "beforeSha256": before,
        "afterSha256": after,
        "artifactsUnchanged": before == after,
        "stdout": str(STDOUT),
        "stdoutSha256": digest(STDOUT),
        "stderr": str(STDERR),
        "stderrSha256": digest(STDERR),
        "literalInspectedSlotRange": [31, 63],
        "literalInspectedSlotCount": 33,
        "retainedTriples": [[31, 70298, 83449], [34, 56179, 83452],
                            [35, 38939, 83453], [36, 124919, 83454]],
        "externalDataNotLeanProof": True,
    }
    RESULT.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(receipt, indent=2))
    raise SystemExit(0 if rc == 0 and not timed_out and before == after else 1)


if __name__ == "__main__":
    main()
