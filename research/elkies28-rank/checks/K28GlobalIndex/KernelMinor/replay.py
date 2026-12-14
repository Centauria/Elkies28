#!/usr/bin/env python3
"""Replay only the bounded generic row-addition proof, with private logs."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
from pathlib import Path
import subprocess
import sys


def main() -> int:
    if sys.version_info[:2] != (3, 12):
        raise SystemExit("Python 3.12 is required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True,
                        help="new private output directory; never a source directory")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[5]
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    source = root / "proof/K28ModularUnitStep.lean"
    command = ["lake", "env", "lean", "-j1", "proof/K28ModularUnitStep.lean"]
    started = datetime.now(timezone.utc)
    with (out / "stdout.txt").open("x", encoding="utf-8") as stdout, \
            (out / "stderr.txt").open("x", encoding="utf-8") as stderr:
        result = subprocess.run(command, cwd=root, stdout=stdout, stderr=stderr)
    ended = datetime.now(timezone.utc)
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    (out / "receipt.txt").write_text(
        f"command={command}\nUTC_START={started.isoformat()}\nUTC_END={ended.isoformat()}\n"
        f"RETURN_CODE={result.returncode}\nPYTHON={sys.version}\nPROOF_SHA256={digest}\n"
        "CACHE=existing dependency oleans; direct single-file check, not a cold build\n",
        encoding="utf-8")
    print(f"RETURN_CODE={result.returncode} UTC_START={started.isoformat()} "
          f"UTC_END={ended.isoformat()} PROOF_SHA256={digest}")
    print(f"Private stdout/stderr/receipt: {out}")
    return result.returncode


if __name__ == "__main__":
    raise SystemExit(main())
