#!/usr/bin/env python3
"""Replay the retained/hidden AB1 rank component and audit its raw axioms."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[5]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MODULES = [
    "K28HiddenCharacterBasis",
    "K28HiddenKummerData",
    "K28HiddenProduct",
    "K28ResidueLocalBridge",
    "K28RetainedLocalRank",
    "K28SquareProduct",
    "K28HiddenDimension",
    "K28JointIndependence",
    "K28JointIdealDimension",
    "K28AB1Final",
]
DECLS = {
    "K28HiddenCharacterBasis": [
        "hiddenCharacters", "hiddenDim", "hiddenBasis", "hiddenBasis_linearIndependent",
        "hidden_sum_eq_zero",
    ],
    "K28HiddenKummerData": [
        "HiddenKummerData", "hiddenKummerData", "hiddenKummerData_positive",
        "hiddenKummerData_galois", "hiddenKummerData_localSquare", "hiddenKummerData_spanSquare",
    ],
    "K28HiddenProduct": [
        "hiddenUnit", "hiddenUnit_positive", "hiddenUnit_localSquare", "hiddenUnit_spanSquare",
        "hiddenUnit_galois", "hidden_binary_localSquare", "hidden_binary_positive", "hiddenQZ_add",
        "hiddenQZ_sum_on", "hiddenQZ_sum", "galoisQZ_hidden_binary",
        "hidden_binary_eq_zero_of_isSquare", "hidden_binary_not_neg_square", "hidden_binary_nonsquares",
    ],
    "K28ResidueLocalBridge": [
        "residueFieldZModEquiv", "residueFieldZModEquiv_algebraMap",
        "isSquare_residueMap_of_isSquare_algebraMap",
    ],
    "K28RetainedLocalRank": [
        "eq_zero_of_signed_local_squares_of_character_inverse",
        "retained_short_eq_zero_of_signed_local_squares",
    ],
    "K28SquareProduct": [
        "SignedSquare", "SignedSquare.map", "SignedSquare.of_mul_right",
        "isSquare_binaryElement_map", "binaryElement_sum",
    ],
    "K28HiddenDimension": [
        "CmodTwo", "retainedPiModTwo", "hiddenQuotientHom", "hiddenQuotientLinear",
        "hiddenDualAnnihilatorAddEquiv", "hiddenDualAnnihilatorLinearEquiv",
        "hiddenDim_add_range_finrank", "hiddenDim_eq_zero_of_surjective",
    ],
    "K28JointIndependence": [
        "jointUnit", "hiddenIdeal", "jointIdeal", "jointIdeal_sq",
        "joint_short_eq_zero_of_signedSquare", "joint_eq_zero_of_signedSquare", "joint_nonsquares",
        "twentytwo_add_hiddenDim_le_twoRank_add_two", "twenty_add_hiddenDim_le_twoRank",
    ],
    "K28AB1Final": [
        "ordinary_range_finrank_eq_twenty_of_raw_relations",
        "ordinary_twoRank_eq_twenty_of_raw_relations_and_surjective",
    ],
    "K28JointIdealDimension": [
        "two_pow_twenty_add_hiddenDim_dvd_natCard",
        "two_pow_twenty_add_hiddenDim_dvd_classNumber",
        "two_pow_twenty_add_hiddenDim_le_classNumber",
        "two_pow_twenty_add_hiddenDim_lt_classNumber_of_lt_twoRank",
    ],
}


def main() -> int:
    if sys.version_info[:2] != (3, 12) or sys.flags.optimize:
        raise SystemExit("unoptimized native Python 3.12 is required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ)
    env.pop("PYTHONOPTIMIZE", None)
    env["PYTHONDONTWRITEBYTECODE"] = "1"

    def run(name: str, command: list[str]) -> bool:
        started = datetime.now(timezone.utc)
        with (out / f"{name}.stdout.txt").open("x", encoding="utf-8") as stdout, \
                (out / f"{name}.stderr.txt").open("x", encoding="utf-8") as stderr:
            result = subprocess.run(command, cwd=ROOT, env=env, stdout=stdout, stderr=stderr)
        ended = datetime.now(timezone.utc)
        (out / f"{name}.receipt.txt").write_text(
            f"COMMAND={command}\nUTC_START={started.isoformat()}\nUTC_END={ended.isoformat()}\n"
            f"RETURN_CODE={result.returncode}\nPYTHON={sys.version}\n"
            "CACHE=direct lean elaborates source; imported dependencies use the fixed local oleans\n"
            "PEAK_RSS=not measured by this replay entry\n", encoding="utf-8")
        print(f"{name}: RETURN_CODE={result.returncode} UTC_START={started.isoformat()} "
              f"UTC_END={ended.isoformat()}")
        if result.returncode:
            print(f"Failure logs retained privately in {out}")
            return False
        return True

    if not run("lake-build", ["lake", "build", "K28AB1Final", "K28JointIdealDimension"]):
        return 1
    for module in MODULES:
        if not run(f"direct-{module}", ["lake", "env", "lean", "-j1", f"proof/{module}.lean"]):
            return 1

    audit = out / "Audit.lean"
    lines = ["import K28AB1Final", "import K28JointIdealDimension", "import K28Audit.AxiomCheck"]
    for module, names in DECLS.items():
        lines.append(f"open Elkies28.{module}")
        for name in names:
            lines.extend([f"#print sig {name}", f"#print axioms {name}",
                          f"assert_axioms_only {name}"])
    audit.write_text("\n".join(lines) + "\n", encoding="utf-8")
    if not run("audit", ["lake", "env", "lean", "-j1", str(audit)]):
        return 1
    text = (out / "audit.stdout.txt").read_text(encoding="utf-8")
    expected = {f"Elkies28.{module}.{name}" for module, names in DECLS.items() for name in names}
    found = set(re.findall(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", text))
    names = {name for name, _ in found}
    if names != expected:
        print(f"RAW_AXIOM_SET_MISMATCH missing={sorted(expected-names)} extra={sorted(names-expected)}")
        return 1
    for name, body in found:
        used = {item.strip() for item in (body or "").split(",") if item.strip()}
        if not used <= ALLOWED:
            print(f"REJECTED_AXIOMS {name}: {sorted(used-ALLOWED)}")
            return 1
    print(f"RAW_AXIOMS_OK: {len(expected)} public declarations; allowed axioms only")
    print("BOUNDARY: range rank=20 requires allRows; whole two-rank=20 additionally requires hpi")
    print("NOT_YET: exact class number, numerical global index/odd-primary presentation, unconditional ordinary exactness")
    print(f"Private logs and receipts: {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
