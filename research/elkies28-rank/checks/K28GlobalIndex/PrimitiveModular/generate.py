#!/usr/bin/env python3
"""Generate one small actual modular primitive relation from current FullData.

The 840 MB primitive file is read with its full integral Bezout/GCD checks, but
only residues are emitted.  Direct raw packed-row positions are retained; no
retained-only enumeration is mistaken for a raw position.  This is a modular
candidate generator, not an integer determinant or class-number certificate.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
sys.path.insert(0, str(HERE.parent))
from source_matrix import table  # noqa: E402
from BoundedCRT.bounded_crt import primitive  # noqa: E402

P = 1000000007
N = 92638
RAW = 92945


def utc() -> str:
    return datetime.now(timezone.utc).isoformat()


def digest(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 22), b""):
            h.update(chunk)
    return h.hexdigest()


def selected_ids() -> list[int]:
    text = (ROOT / "proof/K28SelectedRowLiteralData.lean").read_text(encoding="utf-8")
    words = [int(x) for x in re.findall(r"^\s*\| \d+ => (\d+)$", text, re.M)]
    if len(words) != 1448:
        raise ValueError("wrong selected-row packed page count")
    ids = [(word >> (18 * j)) & ((1 << 18) - 1)
           for word in words for j in range(64)][:N]
    if ids != sorted(set(ids)) or ids[-1] != 149154 or 4 in ids:
        raise ValueError("invalid actual selected-row identifiers")
    return ids


def raw_row(code: int, raw_to_slot: dict[int, int]) -> list[tuple[int, int, int]]:
    """Directly decode (projected column, raw position, sign-coded field)."""
    count = code % 131072
    if code >> (17 + 22 * count):
        raise ValueError("noncanonical trailing packed-row bits")
    result = []
    previous = -1
    for position in range(count):
        word = (code >> (17 + 22 * position)) % (1 << 22)
        raw, field = word % 131072, word // 131072
        if raw >= RAW or raw <= previous or field < 2:
            raise ValueError("invalid raw packed row entry")
        if raw not in raw_to_slot:
            raise ValueError("non-retained raw entry in actual FullData")
        result.append((raw_to_slot[raw], position, field))
        previous = raw
    return result


def packed_page(values: list[int]) -> str:
    if len(values) != (N + 1) // 2:
        raise ValueError("wrong coefficient-page length")
    lines: list[str] = []

    def emit(lo: int, hi: int, depth: int) -> None:
        indent = "  " * depth
        if hi == lo + 1:
            lines.append(indent + f"0x{values[lo]:015x}")
        else:
            mid = (lo + hi) // 2
            lines.append(indent + f"if p < {mid} then")
            emit(lo, mid, depth + 1)
            lines.append(indent + "else")
            emit(mid, hi, depth + 1)

    emit(0, len(values), 0)
    return "\n".join(lines)


def main() -> int:
    if sys.version_info[:2] != (3, 12) or sys.flags.optimize:
        raise SystemExit("unoptimized native Python 3.12 is required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primitive", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--private-out", type=Path, required=True)
    args = parser.parse_args()
    started = utc()
    primitive_path = args.primitive.resolve(strict=True)
    output = args.output.resolve()
    out = args.private_out.resolve()
    if output.exists():
        raise FileExistsError(f"refusing to overwrite {output}")
    out.mkdir(parents=True, exist_ok=False)
    ids = selected_ids()
    d, huge_coefficients, _ = primitive(primitive_path, ids)
    coefficients = [huge_coefficients.get(slot, 0) % P for slot in range(N)]
    del huge_coefficients
    keep = table(ROOT / "proof/FullData/Projection.lean", "keepCodePage", N, 64, 17)
    inverse = table(ROOT / "proof/FullData/Projection.lean", "invCodePage", RAW, 64, 17)
    raw_to_slot = {raw: slot for slot, raw in enumerate(keep)}
    if any(inverse[raw] != slot for raw, slot in raw_to_slot.items()):
        raise ValueError("projection inverse mismatch")
    matrix = table(ROOT / "proof/FullData/Payload.lean", "rowCodePage", 149155, 16, 586)
    columns: list[list[tuple[int, int, int]]] = [[] for _ in range(N)]
    sums = [0] * N
    for slot, raw in enumerate(ids):
        residue = coefficients[slot]
        for column, position, field in raw_row(matrix[raw], raw_to_slot):
            if residue:
                signed = -(field // 2) if field % 2 else field // 2
                columns[column].append((slot, position, field))
                sums[column] = (sums[column] + residue * signed) % P
    row_four = {column: (-(field // 2) if field % 2 else field // 2)
                for column, _, field in raw_row(matrix[4], raw_to_slot)}
    wrong = [column for column in range(N)
             if sums[column] != (d % P) * row_four.get(column, 0) % P]
    if wrong:
        raise ValueError(f"modular relation failed; first columns {wrong[:5]}")
    candidates = [column for column, terms in enumerate(columns)
                  if 2 <= len(terms)]
    if not candidates:
        raise ValueError("no nonzero modular column with at least two terms")
    pilot = min(candidates, key=lambda column: (len(columns[column]), column))
    terms = columns[pilot]
    words = [coefficients[2 * i] | (coefficients[2 * i + 1] << 30)
             for i in range(len(coefficients) // 2)]
    term_text = ", ".join(f"⟨{slot}, {position}, {field}⟩" for slot, position, field in terms)
    source = f"""-- Generated by PrimitiveModular/generate.py; do not hand-edit packed pages.
import K28PrimitiveModularSupport

/-! One bounded primitive relation modulo 1000000007.  The full integer
primitive source and the independent modular verifier are named in RESULT.md.
This is not an integer relation, complete Lean column support, a determinant,
a global-index theorem or a class-number result. -/
namespace Elkies28.K28PrimitiveModular

open Elkies28.K28PrimitiveIntSupport

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def modulus : Nat := {P}

/-- Two little-endian 30-bit coefficient residues per 60-bit packed word. -/
private def coefficientPage (p : Nat) : Nat :=
{packed_page(words)}

/-- Canonical nonnegative residue in `[0,2^30)`, indexed by all selected slots. -/
def coefficientNat (slot : Nat) : Nat :=
  (coefficientPage (slot / 2) >>> (30 * (slot % 2))) % 1073741824

def coefficient (slot : Nat) : ZMod modulus := coefficientNat slot

/-- The positive primitive denominator reduced modulo `modulus`. -/
def denominator : ZMod modulus := {d % P}

/-- The smallest genuine nonzero modular column; its right-hand side may be zero. -/
def pilotColumn : Nat := {pilot}

/-- Direct raw positions, not positions after dropping unretained raw columns. -/
def pilotTerms : List ModTerm := [{term_text}]

/-- This is deliberately a bounded block, not a full-support theorem. -/
theorem pilot_checked : blockOK coefficient pilotColumn pilotTerms denominator = true := by
  decide +kernel

/-- The checked sparse modular relation on actual selected `FullData.A` rows. -/
theorem pilot_modular_relation :
    (pilotTerms.map (fun t => coefficient t.slot *
      (actualA t.slot pilotColumn : ZMod modulus))).sum =
      denominator * (actualA 92638 pilotColumn : ZMod modulus) :=
  bounded_modular_relation pilot_checked

theorem pilot_card : pilotTerms.length = {len(terms)} := by decide +kernel

/-- The extraction is 30-bit.  The independent source verifier additionally
checks the stronger fact that every generated residue is below `modulus`. -/
theorem coefficientNat_lt_two_pow_thirty (slot : Nat) : coefficientNat slot < 1073741824 := by
  unfold coefficientNat
  exact Nat.mod_lt _ (by norm_num)

theorem modulus_prime : Nat.Prime modulus := by norm_num [modulus]

#print sig modulus
#print sig coefficientNat
#print sig coefficient
#print sig denominator
#print sig pilotColumn
#print sig pilotTerms
#print sig pilot_checked
#print sig pilot_modular_relation
#print sig pilot_card
#print sig coefficientNat_lt_two_pow_thirty
#print sig modulus_prime
#print axioms modulus
#print axioms coefficientNat
#print axioms coefficient
#print axioms denominator
#print axioms pilotColumn
#print axioms pilotTerms
#print axioms pilot_checked
#print axioms pilot_modular_relation
#print axioms pilot_card
#print axioms coefficientNat_lt_two_pow_thirty
#print axioms modulus_prime
assert_axioms_only modulus coefficientNat coefficient denominator pilotColumn pilotTerms
  pilot_checked pilot_modular_relation pilot_card coefficientNat_lt_two_pow_thirty modulus_prime

end Elkies28.K28PrimitiveModular
"""
    output.write_text(source, encoding="utf-8", newline="\n")
    (out / "pilot.txt").write_text(
        f"column {pilot}\ncount {len(terms)}\nright_hand_side {row_four.get(pilot, 0)}\n" +
        "\n".join(f"{slot} {position} {field} {coefficients[slot]}" for slot, position, field in terms) + "\n",
        encoding="utf-8")
    paths = [primitive_path, ROOT / "proof/K28SelectedRowLiteralData.lean",
             ROOT / "proof/FullData/Payload.lean", ROOT / "proof/FullData/Projection.lean"]
    (out / "receipt.txt").write_text(
        f"COMMAND={sys.executable} {Path(__file__).resolve()} --primitive {primitive_path} --output {output} --private-out {out}\n"
        f"UTC_START={started}\nUTC_END={utc()}\nRETURN_CODE=0\nPYTHON={sys.version}\n"
        f"PRIME={P}\nSELECTED_ROWS={N}\nPRIMITIVE_NONZERO_RESIDUES={sum(x != 0 for x in coefficients)}\n"
        f"MODULAR_COLUMNS={N}\nMODULAR_INCIDENCES={sum(map(len, columns))}\n"
        f"PILOT_COLUMN={pilot}\nPILOT_TERMS={len(terms)}\nPILOT_RHS={row_four.get(pilot, 0)}\n"
        f"DENOMINATOR_MOD_P={d % P}\nOUTPUT_SHA256={digest(output)}\n" +
        "".join(f"INPUT_SHA256={digest(path)} {path}\n" for path in paths) +
        "BOUNDARY=full external modular relation and primitive gcd/Bezout; only pilot is emitted as a Lean checked block; not integer determinant/global index/class number\n",
        encoding="utf-8")
    print(f"GENERATED={output} PILOT_COLUMN={pilot} PILOT_TERMS={len(terms)}")
    print(f"VERIFIED_EXTERNAL_MODULAR_COLUMNS={N} INCIDENCES={sum(map(len, columns))}")
    print(f"Private receipt: {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
