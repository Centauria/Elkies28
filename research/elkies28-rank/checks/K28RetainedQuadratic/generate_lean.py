#!/usr/bin/env python3
"""Generate the Lean certificate for the actual retained quadratic characters."""
from __future__ import annotations

from argparse import ArgumentParser
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
SHORT = ROOT / "research/elkies28-rank/checks/K28ActualClassNumber/ShortTwoTorsion"
sys.path.insert(0, str(SHORT))
import verify_candidates  # noqa: E402
from verify_short import inverse  # noqa: E402

TARGET = ROOT / "proof/K28RetainedQuadratic.lean"


def candidates() -> list[tuple[int, str, str, int, int, int, int, int]]:
    lines = (HERE / "candidates.txt").read_text(encoding="ascii").splitlines()
    assert lines[0] == "K28RETAINEDCHAR1 22" and len(lines) == 23
    result = []
    for line in lines[1:]:
        raw, namespace, datum, p, root, t, eta, mask = [s.strip() for s in line.split("|")]
        result.append((int(raw), namespace, datum, int(p), int(root), int(t), int(eta), int(mask)))
    return result


def vector(values: list[str]) -> str:
    return "![" + ", ".join(values) + "]"


def matrix(masks: list[int]) -> str:
    rows = [vector([str((mask >> i) & 1) for i in range(22)]) for mask in masks]
    return "![" + ",\n  ".join(rows) + "]"


def generate() -> str:
    rows = candidates()
    short = verify_candidates.short_vectors()
    raw_lines = verify_candidates.raw_c000_lines()
    masks = []
    references = []
    for raw, namespace, datum, p, raw_root, t, eta, old_mask in rows:
        assert raw_lines[raw] == f"Elkies28.K28Column.ofDatum Elkies28.{namespace}.{datum}"
        assert verify_candidates.datum_fields(namespace, datum) == (raw, p, raw_root, t)
        references.append(f"Elkies28.{namespace}.{datum}")
        mask = 0
        for i, (a, b, c) in enumerate(short):
            value = a+b*t+c*eta
            power = pow(value, (p-1)//2, p)
            assert value % p and power in (1, p-1)
            mask |= (power == p-1) << i
        assert mask == old_mask
        masks.append(mask)
    selected, inverse_masks = inverse(masks)
    assert selected == list(range(22))
    for i in range(22):
        for j in range(22):
            value = sum(((inverse_masks[i] >> k) & 1) * ((masks[k] >> j) & 1)
                        for k in range(22)) % 2
            assert value == int(i == j)

    out = '''import K28ActualTwoTorsionShort
import K28OrdinaryPresentation
import roots.K28R000
import K28ZModBinaryPower
import K28Audit.AxiomCheck

/-!
# Quadratic characters at actual retained K28 primes

These 22 degree-one primes are literal retained columns, not a new factor base.
The matrix on the actual `shortZ` family and a left inverse are kernel checked.
This is the retained-character input; it does not assert class-group rank 22,
all ordinary rows, ordinary generation, or an integer-kernel equality.
-/
open NumberField Matrix IsDedekindDomain UniqueFactorizationMonoid
open K28Cubic (K)
open scoped BigOperators nonZeroDivisors

namespace Elkies28.K28RetainedQuadratic

open K28IntegralTriple K28ShortCharacterRank K28ClassTwoTorsionBridge
open K28ActualTwoTorsionShort K28RootDatum K28ZModBinaryPower
open K28OrdinaryPresentation
open K28Cubic (k c1)
open K28EtaGenerator (xiD)

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

noncomputable section

/-- Zero-based original raw-column labels. -/
def retainedRaw : Fin 22 → Fin 92945 :=
  ''' + vector([str(row[0]) for row in rows]) + '''

/-- Their retained ordinals; equality with raw labels is checked, not assumed. -/
def retainedSlot : Fin 22 → Fin 92638 :=
  ''' + vector([str(row[0]) for row in rows]) + '''

/-- The actual root-labelled maximal-order primes. -/
def retainedDatum : Fin 22 → Datum :=
  ''' + vector(references) + '''

/-- The residue of the actual integral generator eta. -/
def retainedEta : Fin 22 → Nat :=
  ''' + vector([str(row[6]) for row in rows]) + '''

/-- Quadratic-residue signs, with one bit for each actual shortZ. -/
def retainedMatrix : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  ''' + matrix(masks) + '''

/-- A left inverse over F2. -/
def retainedInverse : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  ''' + matrix(inverse_masks) + '''

theorem retained_keep (j : Fin 22) :
    (FullData.keep (retainedSlot j)).val = (retainedRaw j).val := by
  fin_cases j <;> decide +kernel

theorem retained_rawPrime (j : Fin 22) :
    rawPrime (retainedRaw j) = (retainedDatum j).primeIdeal := by
  fin_cases j <;> rfl

theorem retained_ordinaryPrime (j : Fin 22) :
    ordinaryPrime (retainedSlot j) = (retainedDatum j).primeIdeal := by
  unfold ordinaryPrime
  rw [show FullData.keep (retainedSlot j) = retainedRaw j from Fin.ext (retained_keep j)]
  exact retained_rawPrime j

theorem retained_ordinaryClass (j : Fin 22) :
    ordinaryClass (retainedSlot j) =
      Additive.ofMul (retainedDatum j).primeIdeal.classGroupMk := by
  rw [ordinaryClass, retained_ordinaryPrime]

theorem retained_eta_coordinate (j : Fin 22) :
    (c1 : ZMod (retainedDatum j).rationalPrime) *
      (retainedEta j : ZMod (retainedDatum j).rationalPrime) =
      ((retainedDatum j).translatedRoot : ZMod (retainedDatum j).rationalPrime) ^ 2 -
        (k : ZMod (retainedDatum j).rationalPrime) *
          ((retainedDatum j).translatedRoot : ZMod (retainedDatum j).rationalPrime) -
        2 * (xiD : ZMod (retainedDatum j).rationalPrime) := by
  fin_cases j <;> decide

'''
    for j, (raw, namespace, datum, p, raw_root, t, eta, mask) in enumerate(rows):
        reference = references[j]
        out += f'''private theorem residue_nonzero_{j} (i : Fin 22) :
    (retainedDatum {j}).residueMap (eval (shortZ i)) ≠ 0 := by
  rw [residueMap_eval (retainedDatum {j}) (retainedEta {j}) (retained_eta_coordinate {j})]
  fin_cases i <;> norm_num [residue, shortZ, retainedEta, retainedDatum, {reference}] <;> decide

private theorem character_row_{j} (i : Fin 22) :
    quadraticChar (ZMod (retainedDatum {j}).rationalPrime)
      ((retainedDatum {j}).residueMap (eval (shortZ i))) =
        if retainedMatrix {j} i = 0 then 1 else -1 := by
  let _ : Fact (Nat.Prime {p}) := ⟨by norm_num⟩
  rw [residueMap_eval (retainedDatum {j}) (retainedEta {j}) (retained_eta_coordinate {j})]
  fin_cases i
'''
        exponent = (p-1)//2
        bits = '[' + ', '.join('true' if (exponent >> b) & 1 else 'false'
                              for b in range(exponent.bit_length())) + ']'
        for i, (a, b, c) in enumerate(short):
            residue = a+b*t+c*eta
            power = pow(residue, exponent, p)
            sign = -1 if power == p-1 else 1
            out += f'''  · change quadraticChar (ZMod {p}) ({residue} : ZMod {p}) = {sign}
    exact quadraticChar_eq_of_stagedPow ({residue} : ZMod {p}) ({power} : ZMod {p})
      {bits} ({sign}) (by decide) (by decide) (by decide) (by decide) (by decide)
'''
        out += '\n'
    out += '''theorem retained_residue_nonzero (j i : Fin 22) :
    (retainedDatum j).residueMap (eval (shortZ i)) ≠ 0 := by
  fin_cases j
'''
    out += ''.join(f'  · exact residue_nonzero_{j} i\n' for j in range(22))
    out += '''
theorem retained_character_values (j i : Fin 22) :
    quadraticChar (ZMod (retainedDatum j).rationalPrime)
      ((retainedDatum j).residueMap (eval (shortZ i))) =
        if retainedMatrix j i = 0 then 1 else -1 := by
  fin_cases j
'''
    out += ''.join(f'  · exact character_row_{j} i\n' for j in range(22))
    out += '''
theorem retained_four (j : Fin 22) : (retainedDatum j).rationalPrime % 4 = 1 := by
  fin_cases j <;> decide

theorem retained_character_inverse : retainedInverse * retainedMatrix = 1 := by decide

/-- The actual retained characters detect every nonempty signed shortZ product. -/
theorem retained_short_nonsquares : ∀ c : Fin 22 → ZMod 2, c ≠ 0 →
    ¬ IsSquare (binaryElement shortUnit c : K) ∧
      ¬ IsSquare (-(binaryElement shortUnit c : K)) :=
  nonsquares_of_character_inverse (fun i => eval (shortZ i)) shortUnit
    (fun _ => rfl) retainedDatum retained_four retainedMatrix retainedInverse
    retained_character_inverse retained_character_values

'''
    public = [
        'retainedRaw', 'retainedSlot', 'retainedDatum', 'retainedEta',
        'retainedMatrix', 'retainedInverse', 'retained_keep', 'retained_rawPrime',
        'retained_ordinaryPrime', 'retained_ordinaryClass', 'retained_eta_coordinate',
        'retained_residue_nonzero', 'retained_character_values', 'retained_four',
        'retained_character_inverse', 'retained_short_nonsquares',
    ]
    out += ''.join(f'#print sig {name}\n#print axioms {name}\n' for name in public)
    out += 'assert_axioms_only ' + ' '.join(public) + '\n\nend\n\nend Elkies28.K28RetainedQuadratic\n'
    return out


def main() -> None:
    parser = ArgumentParser()
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--output', type=Path, default=TARGET)
    args = parser.parse_args()
    text = generate()
    if args.check:
        assert args.output.read_bytes() == text.encode(), f'stale generated source: {args.output}'
        print(f'REGENERATION_MATCH {args.output}')
    else:
        args.output.write_text(text, encoding='utf-8', newline='\n')
        print(f'WROTE {args.output}')
    print(f'RETAINED_CERTIFICATE rows=22 public_declarations=16 bytes={len(text.encode())}')


if __name__ == '__main__':
    main()
