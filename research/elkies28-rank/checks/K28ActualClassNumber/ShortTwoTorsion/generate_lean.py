"""Generate the independently replayable short square-ideal Lean certificate.

The source certificate is plain signed decimal text.  Its Python checker must
pass before this source is accepted.  No GP, JSON, runtime package manager,
precomputed unit lattice, or previous relation table is involved.
"""
from argparse import ArgumentParser
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[5]
HERE = Path(__file__).resolve().parent
DATA = HERE / 'witnesses.txt'
TARGET = ROOT / 'proof/K28ActualTwoTorsionShort.lean'
NAMES = ('Z', 'U', 'V', 'A', 'B')
SELECTED = (0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 18, 19,
            21, 22, 24, 25, 27, 28, 30, 33)


def triple(v):
    return '(' + ','.join(map(str, v)) + ')'


def vector(name, values):
    return f'def short{name} : Fin 22 → T := ![' + ',\n  '.join(
        triple(v) for v in values) + ']\n'


def parse(text):
    lines = text.splitlines()
    assert lines[0] == 'K28SHORT1 22' and len(lines) == 23
    result = []
    for line in lines[1:]:
        s = line.split('|')
        assert len(s) == 6
        idx = tuple(map(int, s[0].strip('() ').split(',')))
        vecs = tuple(tuple(map(int, term.split(','))) for term in s[1:])
        assert len(idx) in (2, 3) and len(set(idx)) == len(idx)
        assert all(0 <= i < 28 for i in idx)
        assert all(len(v) == 3 for v in vecs)
        result.append((idx, vecs))
    assert len(result) == 22
    return result


def character_proofs(rows, selected, eta):
    """Emit closed numeric checks, including binary exponentiation tapes."""
    text = (ROOT / 'proof/K28CheckedCharacterPrimes.lean').read_text(encoding='utf-8')
    records = {int(n): (int(p), int(t)) for n, p, raw, t in re.findall(
        r'def checkedCharacter(\d{3}) : Datum :=\s*⟨\d+, (\d+), (\d+), (\d+)', text)}
    assert len(records) == 36 and set(records) == set(range(36))
    out = ''
    for j, number in enumerate(selected):
        p, t = records[number]
        datum = f'checkedCharacter{number:03d}'
        out += f'''private theorem residue_nonzero_{j} (i : Fin 22) :
    {datum}.residueMap (eval (shortZ i)) ≠ 0 := by
  rw [residueMap_eval {datum} (etaLift {j}) (eta_coordinate {j})]
  fin_cases i <;> norm_num [residue, shortZ, etaLift, {datum}] <;> decide

private theorem character_row_{j} (i : Fin 22) :
    quadraticChar (ZMod {datum}.rationalPrime)
      ({datum}.residueMap (eval (shortZ i))) =
        if charMatrix {j} i = 0 then 1 else -1 := by
  let _ : Fact (Nat.Prime {p}) := ⟨by norm_num⟩
  rw [residueMap_eval {datum} (etaLift {j}) (eta_coordinate {j})]
  fin_cases i
'''
        exponent = (p-1)//2
        bits = '[' + ', '.join('true' if (exponent >> b) & 1 else 'false'
                              for b in range(exponent.bit_length())) + ']'
        for i, (_, (z, *_)) in enumerate(rows):
            a, b, c = z
            residue = a+b*t+c*eta[number]
            power = pow(residue, exponent, p)
            assert residue % p != 0 and power in (1, p-1)
            sign = -1 if power == p-1 else 1
            out += f'''  · change quadraticChar (ZMod {p}) ({residue} : ZMod {p}) = {sign}
    exact quadraticChar_eq_of_stagedPow ({residue} : ZMod {p}) ({power} : ZMod {p})
      {bits} ({sign}) (by decide) (by decide) (by decide) (by decide) (by decide)
'''
        out += '\n'
    return out


def render(rows):
    idx = [x[0] for x in rows]
    vals = {k: [x[1][i] for x in rows] for i, k in enumerate(NAMES)}
    masks = []
    # Verify all 36 records, original source primality/root fields and every
    # coefficient before choosing the independent rows.
    # The full character values are recomputed in verify.py.  These candidate
    # masks and left inverse are replaced below after exact verification, by
    # verify_short.computed_masks; generation does not carry trusted JSON.
    import verify_short
    inverse, masks, selected_masks = verify_short.character_certificate(rows)
    assert selected_masks and len(selected_masks) == 22
    sel = selected_masks
    eta_values = verify_short.eta_lifts(ROOT)
    def bits(mask):
        return ', '.join(str((mask >> i) & 1) for i in range(22))
    # The negative of the short matrix rows is encoded by the function sign,
    # rather than an imported enumeration oracle.
    out = '''import K28ShortCharacterRank
import K28ShortSquareRank
import K28SquareIdealPair
import K28CheckedCharacterPrimes
import K28IntegralTriple
import K28ZModBinaryPower

/-!
# Actual K28 ordinary two-torsion lower bound from short algebraic inputs

Each `(z,u,v,a,b)` in `witnesses.txt` satisfies `u² = z*v` and `a*z+b*v = 1`
in the actual integer ring.  Hence the invertible fractional ideal `(z,u)`
has square `(z)`.  Twenty-two independent degree-one residue characters
separate every nonempty binary product from being a square or the negative of
a square.  The actual K28 Dirichlet unit cover loses at most two further
coordinates.  The result is `twoRank >= 20` and `2^20 ∣ h_K`, not equality,
nor class-group generation.  The numbers are not related to left-kernel
units or to all rows of `FullData.A`.

The indices in `sourcePoints` record how these elements were discovered from
`LowerBoundLocal.cert28.points`, but are not assumptions in the proof: every
square ideal and residue identity is checked directly.
-/
open NumberField
open K28Cubic (K)
open scoped BigOperators nonZeroDivisors

namespace Elkies28.K28ActualTwoTorsionShort

open K28IntegralTriple
open K28SquareIdealPair
open K28ShortCharacterRank
open K28ClassTwoTorsionBridge
open K28ShortSquareRank
open K28CheckedCharacterPrimes
open K28ZModBinaryPower
open K28Cubic (k c1)
open K28EtaGenerator (xiD)

set_option maxHeartbeats 1600000
set_option maxRecDepth 64000

noncomputable section

/-- Discovering subsets of the 28 points, in actual source order. -/
def sourcePoints : Fin 22 → List ℕ := ![
'''
    out += ',\n  '.join('[' + ','.join(map(str, t)) + ']' for t in idx) + ']\n\n'
    out += ''.join(vector(k, vals[k]) for k in NAMES) + '\n'
    out += 'def shortDatum : Fin 22 → K28RootDatum.Datum := ![' + ',\n  '.join(
        f'checkedCharacter{n:03d}' for n in sel) + ']\n\n'
    out += 'def etaLift : Fin 22 → ℕ := ![' + ',\n  '.join(
        str(verify_short.eta_lifts(ROOT)[i]) for i in sel) + ']\n\n'
    out += 'def charMatrix : Matrix (Fin 22) (Fin 22) (ZMod 2) := ![\n  ' + ',\n  '.join(
        '![' + bits(m) + ']' for m in masks) + ']\n\n'
    out += 'def charInverse : Matrix (Fin 22) (Fin 22) (ZMod 2) := ![\n  ' + ',\n  '.join(
        '![' + ', '.join(str((m >> j) & 1) for j in SELECTED) + ']' for m in inverse) + ']\n\n'
    out += '''private theorem eta_coordinate (j : Fin 22) :
    (c1 : ZMod (shortDatum j).rationalPrime) *
      (etaLift j : ZMod (shortDatum j).rationalPrime) =
      ((shortDatum j).translatedRoot : ZMod (shortDatum j).rationalPrime) ^ 2 -
        (k : ZMod (shortDatum j).rationalPrime) *
          ((shortDatum j).translatedRoot : ZMod (shortDatum j).rationalPrime) -
        2 * (xiD : ZMod (shortDatum j).rationalPrime) := by
  fin_cases j <;> decide

''' + character_proofs(rows, sel, eta_values) + '''/-- Every integral z is nonzero in the field because a simple residue
is nonzero; this is not inferred from the supplied norm of a sound-alike model. -/
def shortUnit (i : Fin 22) : Kˣ :=
  (shortDatum i).integerResidueUnit (eval (shortZ i)) (by
    fin_cases i
''' + ''.join(f'    · exact residue_nonzero_{j} _\n' for j in range(22)) + ''')

@[simp] theorem coe_shortUnit (i : Fin 22) :
    (shortUnit i : K) = algebraMap (𝓞 K) K (eval (shortZ i)) := rfl

private theorem short_square_triples (i : Fin 22) :
    mul (shortU i) (shortU i) = mul (shortZ i) (shortV i) := by
  fin_cases i <;> decide

private theorem short_bezout_triples (i : Fin 22) :
    add (mul (shortA i) (shortZ i)) (mul (shortB i) (shortV i)) = (1, 0, 0) := by
  fin_cases i <;> decide

private theorem short_square (i : Fin 22) :
    eval (shortU i) ^ 2 = eval (shortZ i) * eval (shortV i) := by
  rw [eval_sq, ← eval_mul, short_square_triples]

private theorem short_bezout (i : Fin 22) :
    eval (shortA i) * eval (shortZ i) + eval (shortB i) * eval (shortV i) = 1 := by
  rw [← eval_mul, ← eval_mul, ← eval_add, short_bezout_triples, eval_one]

/-- All 22 ordinary principal fractional ideals have explicit integral roots. -/
def shortIdeal (i : Fin 22) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  fractionalRoot (eval (shortZ i)) (eval (shortU i)) (eval (shortV i))
    (eval (shortA i)) (eval (shortB i)) (short_square i) (short_bezout i)
    (shortUnit i) (coe_shortUnit i)

theorem shortIdeal_sq (i : Fin 22) :
    FractionalIdeal.spanSingleton (𝓞 K)⁰ (shortUnit i : K) =
      ((shortIdeal i : FractionalIdeal (𝓞 K)⁰ K) ^ 2) := by
  exact spanSingleton_eq_span_pair_sq (eval (shortZ i)) (eval (shortU i))
    (eval (shortV i)) (eval (shortA i)) (eval (shortB i))
    (short_square i) (short_bezout i) (shortUnit i) (coe_shortUnit i)

private theorem datum_four (i : Fin 22) : (shortDatum i).rationalPrime % 4 = 1 := by
  fin_cases i <;> decide

private theorem character_values (j i : Fin 22) :
    quadraticChar (ZMod (shortDatum j).rationalPrime)
      ((shortDatum j).residueMap (eval (shortZ i))) =
        if charMatrix j i = 0 then 1 else -1 := by
  fin_cases j
''' + ''.join(f'  · exact character_row_{j} i\n' for j in range(22)) + '''

private theorem character_inverse : charInverse * charMatrix = 1 := by decide

/-- The corrected signed character criterion, applied to actual field units. -/
theorem short_nonsquares : ∀ c : Fin 22 → ZMod 2, c ≠ 0 →
    ¬ IsSquare (binaryElement shortUnit c : K) ∧
      ¬ IsSquare (-(binaryElement shortUnit c : K)) :=
  nonsquares_of_character_inverse (fun i => eval (shortZ i)) shortUnit
    (fun _ => rfl) shortDatum datum_four charMatrix charInverse
    character_inverse character_values

/-- **Unconditional actual K28 lower bound, not a claimed exact class number.**
The conclusion contains no matrix, hrows, hpi, GRH, unit-fundamentality or
ordinary-generation assumption. -/
theorem twenty_le_twoRank_and_two_pow_twenty_dvd_classNumber :
    20 ≤ ClassCount.twoRank Elkies28.K28IntegralKernelObstruction.OrdinaryClassGroup28 ∧
      2 ^ 20 ∣ NumberField.classNumber K28Cubic.K :=
  K28ShortSquareRank.twenty_le_twoRank_and_two_pow_twenty_dvd_classNumber
    shortIdeal shortUnit shortIdeal_sq short_nonsquares

#print sig twenty_le_twoRank_and_two_pow_twenty_dvd_classNumber
#print axioms twenty_le_twoRank_and_two_pow_twenty_dvd_classNumber
assert_axioms_only twenty_le_twoRank_and_two_pow_twenty_dvd_classNumber

end
end Elkies28.K28ActualTwoTorsionShort
'''
    return out


def main():
    assert __debug__, 'assertions required'
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--check', action='store_true',
                        help='recompute and compare the committed source (the default)')
    parser.add_argument('--candidate-json', type=Path,
                        help='one-time export of independently advised candidate data to signed decimal text')
    args = parser.parse_args()
    assert not (args.write and args.check), '--write and --check are mutually exclusive'
    if args.candidate_json is not None:
        import verify_short
        assert not DATA.exists(), 'refuse silent replacement of the public certificate'
        verify_short.export_candidate(args.candidate_json, DATA)
        print('EXPORTED signed decimal candidates; next verify and generate')
        return
    import verify_short
    verify_short.main()
    rows = parse(DATA.read_text(encoding='ascii'))
    output = render(rows)
    if args.write:
        TARGET.write_text(output, encoding='utf-8', newline='\n')
        print('GENERATED actual short square-ideal/character certificate')
    else:
        assert TARGET.read_text(encoding='utf-8') == output
        print('GENERATED_SOURCE_MATCHES')


if __name__ == '__main__':
    main()
