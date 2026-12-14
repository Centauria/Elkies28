#!/usr/bin/env python3
"""Replay the corrected bounded short-unit character result; not full saturation.

This never writes a Lean theorem or a class-number equality. Fresh base
production (including exact principal-ideal valuation) and fresh p-search are
mandatory; no previously produced receipt can replace these stages.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import subprocess
import sys
from fractions import Fraction
import json

ROOT = Path(__file__).resolve().parents[5]
PARENT = ROOT / "research/elkies28-rank/checks/K28ActualClassNumber/ShortUnitIndex"
# A file Path is not a directory Path: FullUnitIndex is parents[0], and
# repository root is parents[5]. Do not confuse this with sibling HERE.parents[4].
if (Path(__file__).resolve().relative_to(ROOT).as_posix()
        != "research/elkies28-rank/checks/K28ActualClassNumber/FullUnitIndex/replay.py"):
    raise RuntimeError("full-unit replay is missing from its documented public path")



def main() -> int:
    if sys.flags.optimize:
        raise RuntimeError("verification requires asserts; run without -O/PYTHONOPTIMIZE")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--public", action="store_true", dest="removed_public",
                        help=argparse.SUPPRESS)
    parser.add_argument("--run", type=Path)
    parser.add_argument("--short-output", type=Path)
    parser.add_argument("--gp", type=Path)
    args = parser.parse_args()
    if args.removed_public:
        parser.error("fresh --short-output base production is required")
    if args.output.exists():
        parser.error("--output must be a new private directory")
    if not args.short_output:
        parser.error("fresh production is required: provide --short-output NEW_BASE and --gp PATH")
    if args.short_output and not args.gp:
        parser.error("fresh base production requires the native GP executable")
    python = ROOT / ".venv/Scripts/python.exe"
    if not python.is_file():
        parser.error("the pinned public CPython 3.12 .venv interpreter is absent")
    command = [str(python), "-B", str(PARENT / "run_game.py"),
               "--run", str(args.run or args.output.parent / "new-characters"),
               "--output", str(args.output), "--short-output", str(args.short_output)]
    if args.gp:
        command += ["--gp", str(args.gp)]
    print("COMMAND", command, flush=True)
    subprocess.run(command, cwd=ROOT, check=True)
    sys.path.insert(0, str(PARENT.resolve(strict=True)))
    import common
    data = common.prerequisites(151)
    receipt = json.loads((args.output / "verification.json").read_text(encoding="utf-8"))
    assert receipt["source_sha256"] == common.source_digest()
    assert receipt["kind"] == "SHORT_UNIT_BOUNDED_CHARACTER_ARITHMETIC_ONLY"
    assert len(receipt["character_replays"]) == 26
    assert int(data["actual_h_divisor"]) == 1048576
    assert receipt["index_prime_exclusions_complete_through"] == 151, receipt
    assert receipt["complete_coverage_through_bound"] is True
    # R_U = I*R.  Therefore an upper hR bound gives N*s*L < HR*I,
    # not an upper bound on I.  Retain only the ratio consequences.
    regulator_L = int(data["subgroup_log_determinant_L"])
    regulator_U = int(data["subgroup_log_determinant_U"])
    assert regulator_L == 1528509226852813063771127 << 129
    assert regulator_U == 1528509226852813063771128 << 129
    assert 0 < regulator_L < regulator_U
    hr = Fraction(int(data["hr_upper_num"]), int(data["hr_upper_den"]))
    hr_lower = Fraction(int(data["hr_lower_num"]), int(data["hr_lower_den"]))
    multiplier_index_upper_ratio = hr / (1048576 * regulator_L)
    multiplier_index_lower_ratio = hr_lower / (1048576 * regulator_U)
    assert multiplier_index_upper_ratio > 151
    assert multiplier_index_upper_ratio < 152
    assert multiplier_index_lower_ratio > 0
    assert multiplier_index_lower_ratio < 1
    assert (hr / regulator_L).numerator // (hr / regulator_L).denominator == 158610869
    print("SUBGROUP_REGULATOR_INTERVAL_COEFFICIENTS_2_129", 1528509226852813063771127, 1528509226852813063771128, flush=True)
    print("GENUINE_UNIT_INDEX_PRIME_EXCLUSIONS_COMPLETE_ALL_P_LE_151", flush=True)
    print("CORRECT_RATIO_ONLY HL/(N*U) < (h/N)/I < HR/(N*L); NO_I_OR_H_CORRIDOR", flush=True)
    print("NO_FULL_SATURATION_NO_EXACT_REGULATOR_NO_CLASS_NUMBER", flush=True)
    print("NOT_LEAN_CONCRETE_UNIT_INSTANTIATION; NOT hrows/hpi; NOT [V:R]=h", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
