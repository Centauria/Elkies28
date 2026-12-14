#!/usr/bin/env python3
"""Authenticate the actual modular data, then build and inspect the Lean pilot."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[5]
HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main() -> int:
    if sys.version_info[:2] != (3, 12) or sys.flags.optimize:
        raise SystemExit("unoptimized native Python 3.12 is required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primitive", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True,
                        help="new private directory for all logs and receipts")
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    source = ROOT / "proof/K28PrimitiveModP1000000007.lean"
    primitive = args.primitive.resolve(strict=True)
    commands = [
        ("verify", [sys.executable, "-B", str(HERE / "verify.py"),
                    "--primitive", str(primitive), "--source", str(source),
                    "--out", str(out / "verify")]),
        ("lake-build", ["lake", "build", "K28PrimitiveModP1000000007"]),
        ("direct-lean", ["lake", "env", "lean", "-j1",
                         "proof/K28PrimitiveModP1000000007.lean"]),
        ("direct-support", ["lake", "env", "lean", "-j1",
                            "proof/K28PrimitiveModularSupport.lean"]),
    ]
    for name, command in commands:
        started = datetime.now(timezone.utc)
        env = dict(os.environ)
        env.pop("PYTHONOPTIMIZE", None)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        with (out / f"{name}.stdout.txt").open("x", encoding="utf-8") as stdout, \
                (out / f"{name}.stderr.txt").open("x", encoding="utf-8") as stderr:
            result = subprocess.run(command, cwd=ROOT, env=env, stdout=stdout, stderr=stderr)
        ended = datetime.now(timezone.utc)
        (out / f"{name}.receipt.txt").write_text(
            f"COMMAND={command}\nUTC_START={started.isoformat()}\nUTC_END={ended.isoformat()}\n"
            f"RETURN_CODE={result.returncode}\nPYTHON={sys.version}\n"
            "CACHE=existing dependency oleans; new component modules built by the lake-build step\n"
            "PEAK_RSS=not measured by this replay entry\n",
            encoding="utf-8")
        print(f"{name}: RETURN_CODE={result.returncode} "
              f"UTC_START={started.isoformat()} UTC_END={ended.isoformat()}")
        if result.returncode:
            print(f"Failure logs retained privately in {out}")
            return result.returncode
    direct = (out / "direct-lean.stdout.txt").read_text(encoding="utf-8")
    support = (out / "direct-support.stdout.txt").read_text(encoding="utf-8")
    for text, expected in ((direct, 11), (support, 5)):
        axiom_lines = __import__("re").findall(
            r"'(Elkies28\.K28PrimitiveModular\.[A-Za-z0-9_]+)' "
            r"(?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", text)
        if len(axiom_lines) != expected:
            print(f"Expected {expected} raw axiom reports, found {len(axiom_lines)}")
            return 1
        for name, line in axiom_lines:
            used = {item.strip() for item in line.split(",") if item.strip()}
            if not used <= ALLOWED:
                print(f"Rejected raw axiom dependencies for {name}: {sorted(used - ALLOWED)}")
                return 1
    print("RAW_AXIOMS_OK: direct data 11, direct support 5; allowed axioms only; lake build RC=0")
    print("BOUNDARY: one actual modular pilot in Lean; no integer determinant/global index/class-number theorem")
    print(f"Private logs and receipts: {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
