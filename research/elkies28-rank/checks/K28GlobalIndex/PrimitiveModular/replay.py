#!/usr/bin/env python3
"""Authenticate the actual modular data, then build and inspect the full small column."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import os
from pathlib import Path
import re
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
    audit = out / "AuditBlocks.lean"
    audit.write_text(
        "import K28PrimitiveModP1000000007CompleteBlocks\n"
        "import K28Audit.AxiomCheck\n"
        "open Elkies28.K28PrimitiveModP1000000007\n"
        "#print sig pilot_zero_outside_checked\n"
        "#print axioms pilot_zero_outside_checked\n"
        "assert_axioms_only pilot_zero_outside_checked\n",
        encoding="utf-8")
    commands = [
        ("verify", [sys.executable, "-B", str(HERE / "verify.py"),
                    "--primitive", str(primitive), "--source", str(source),
                    "--out", str(out / "verify")]),
        ("generate-complete", [sys.executable, "-B", str(HERE / "generate_complete.py"),
                               "--check"]),
        ("lake-build", ["lake", "build", "K28PrimitiveModP1000000007Complete"]),
        ("direct-lean", ["lake", "env", "lean", "-j1",
                         "proof/K28PrimitiveModP1000000007.lean"]),
        ("direct-support", ["lake", "env", "lean", "-j1",
                             "proof/K28PrimitiveModularSupport.lean"]),
        ("direct-complete", ["lake", "env", "lean", "-j1",
                              "proof/K28PrimitiveModularComplete.lean"]),
        ("audit-blocks", ["lake", "env", "lean", "-j1", str(audit)]),
        ("direct-complete-data", ["lake", "env", "lean", "-j1",
                                   "proof/K28PrimitiveModP1000000007Complete.lean"]),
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
            "CACHE=see lake-build stdout for fresh Built lines vs existing dependency oleans; "
            "direct steps elaborate source and audit-blocks imports the built certificate\n"
            "PEAK_RSS=not measured by this replay entry\n",
            encoding="utf-8")
        print(f"{name}: RETURN_CODE={result.returncode} "
              f"UTC_START={started.isoformat()} UTC_END={ended.isoformat()}")
        if result.returncode:
            print(f"Failure logs retained privately in {out}")
            return result.returncode
    modular = "Elkies28.K28PrimitiveModular"
    audits = [
        ("direct-lean", modular, [
            "modulus", "coefficientNat", "coefficient", "denominator", "pilotColumn",
            "pilotTerms", "pilot_checked", "pilot_modular_relation", "pilot_card",
            "coefficientNat_lt_two_pow_thirty", "modulus_prime",
        ]),
        ("direct-support", modular, [
            "ModTerm", "termOK", "value", "blockOK", "actual_entry", "bounded_modular_relation",
        ]),
        ("direct-complete", modular, [
            "sparseEntry", "modularColumnSupport", "zeroOutside", "zeroOutsideOK", "zeroOutsideOK_sound",
            "complete_support_of_zero_outside", "full_modular_column_relation",
        ]),
        ("audit-blocks", "Elkies28.K28PrimitiveModP1000000007", [
            "pilot_zero_outside_checked",
        ]),
        ("direct-complete-data", "Elkies28.K28PrimitiveModP1000000007", [
            "pilot_complete_support", "pilot_complete_modular_relation",
        ]),
    ]
    for log, namespace, expected in audits:
        text = (out / f"{log}.stdout.txt").read_text(encoding="utf-8")
        axiom_lines = re.findall(
            r"'(" + re.escape(namespace) + r"\.[A-Za-z0-9_]+)' "
            r"(?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", text)
        expected_names = {f"{namespace}.{name}" for name in expected}
        if len(axiom_lines) != len(expected) or {name for name, _ in axiom_lines} != expected_names:
            print(f"Wrong raw axiom report set in {log}: {axiom_lines}")
            return 1
        for name, line in axiom_lines:
            used = {item.strip() for item in line.split(",") if item.strip()}
            if not used <= ALLOWED:
                print(f"Rejected raw axiom dependencies for {name}: {sorted(used - ALLOWED)}")
                return 1
    print("RAW_AXIOMS_OK: all 27 expected public declarations; allowed axioms only; lake build RC=0")
    print("BOUNDARY: one complete actual modular column in Lean; no integer determinant/global index/class-number theorem")
    print(f"Private logs and receipts: {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
