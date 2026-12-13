#!/usr/bin/env python3
"""Render a self-contained Lean proof for source row 34672, residual slot 0.

No existing row proof is read or rewritten by this renderer.  All row-specific
literals come from discovery.json.  The single selected valuation 2 is retained
in an explicit exponent vector; no coefficient is forced to one or zero.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve()
ROOT = HERE.parents[4]
C1_PRIMES = [2, 5, 7, 11, 13, 17, 19]
SMALL_NINE = {2, 3, 5, 7, 11, 13, 17, 19, 48463}


def vector(values) -> str:
    values = list(values)
    lines, current = [], "  !["
    for index, value in enumerate(values):
        token = str(value) + ("," if index + 1 < len(values) else "]")
        if len(current) + len(token) + 1 > 96:
            lines.append(current.rstrip())
            current = "    "
        current += token + (" " if index + 1 < len(values) else "")
    lines.append(current.rstrip())
    return "\n".join(lines)


def entries_literal(entries) -> str:
    tokens = [f"({x['rawCoordinate']},{x['signedField']})" for x in entries]
    lines, current = [], "  ["
    for index, token in enumerate(tokens):
        token += "," if index + 1 < len(tokens) else "]"
        if len(current) + len(token) + 1 > 100:
            lines.append(current.rstrip())
            current = "    "
        current += token + (" " if index + 1 < len(tokens) else "")
    lines.append(current.rstrip())
    return "\n".join(lines)


def prime_cover(factors, selected) -> str:
    primes = [x["rationalPrime"] for x in factors]
    selected_primes = [x["rationalPrime"] for x in selected]
    assert set(primes) <= set(C1_PRIMES) | {3} | set(selected_primes)
    rewrites = ["residualZeroNormNat", "hp.dvd_mul"]
    rewrites += [
        f"prime_dvd_pow_eq hp (q := {p}) (n := {x['multiplicity']}) (by norm_num) (by decide)"
        for p, x in zip(primes, factors)
    ]
    rewrites += [
        f"Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime {p})"
        for p in primes
    ]
    rewrite_text = ",\n      ".join(rewrites)
    disjunction = " ∨\n      ".join(f"p = {p}" for p in primes)
    cases = []
    for p in primes:
        if p in C1_PRIMES:
            cases.append("  · exact Or.inl (hc.mpr (by norm_num))")
        elif p == 3:
            cases.append("  · exact Or.inr (Or.inl rfl)")
        else:
            j = selected_primes.index(p)
            cases.append(
                f"  · exact Or.inr (Or.inr ⟨{j}, by rw [datum_prime]; "
                f"norm_num [residualZeroRationalPrime]⟩)"
            )
    return f"""private theorem prime_cover (p : ℕ) (hp : p.Prime) (h : p ∣ residualZeroNormNat) :
    p ∣ K28Cubic.c1.natAbs ∨ p = 3 ∨ ∃ i, p = (residualZeroDatum i).rationalPrime := by
  have hc : p ∣ K28Cubic.c1.natAbs ↔
      p = 2 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
    have hf : K28Cubic.c1.natAbs = 2^10 * 5^3 * 7^2 * 11^1 * 13^2 * 17^2 * 19^1 := by decide
    rw [hf]
    simpa only [hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 10) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 3) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 1) (by norm_num) (by decide), or_assoc]
  have hfactor : {disjunction} := by
    simpa only [
      {rewrite_text}, or_assoc] using h
  rcases hfactor with {" | ".join("rfl" for _ in primes)}
{chr(10).join(cases)}

"""


def raw_valuations(selected) -> str:
    exponents = [x["expectedRawPrincipalExponentFromNormAtom"] for x in selected]
    n = len(selected)
    return f"""private def residualExponent : Fin {n} → ℕ :=
{vector(exponents)}

private theorem raw_at_cert (i : Fin {n}) : rawPrincipalExponents residualA residualB habResidual
    (primeOfCert (cert i)) = residualExponent i := by
  apply rawPrincipalExponents_primeOfCert_of_norm residualA residualB habResidual (cert i)
    (cert_hb i) (cert_hr i) (residualExponent i)
  · rw [cert_p, residual_norm_scaled]
    fin_cases i <;> norm_num [residualZeroNormNat, residualZeroRationalPrime, residualExponent]
  · rw [cert_p, residual_norm_scaled]
    fin_cases i <;> norm_num [residualZeroNormNat, residualZeroRationalPrime, residualExponent]

private theorem raw_at_datum (i : Fin {n}) :
    rawPrincipalExponents residualA residualB habResidual
      (residualZeroDatum i).primeIdeal = residualExponent i := by
  rw [← primeOfCert_certOfDatum (residualZeroDatum i) (datum_hcol i)]
  exact raw_at_cert i

"""


def support_theorem(entries, selected, small) -> str:
    lines = []
    for x in entries:
        if x["supportClass"] == "selected":
            j = next(k for k, y in enumerate(selected)
                     if y["rawCoordinate"] == x["rawCoordinate"])
            lines.extend([
                f"  · refine Or.inl ⟨{j}, ?_⟩",
                f"    rw [keep_eq ({j} : Fin {len(selected)})]; rfl",
            ])
        else:
            j = next(k for k, y in enumerate(small)
                     if y["rawCoordinate"] == x["rawCoordinate"])
            lines.append(f"  · exact Or.inr ⟨{j}, rfl⟩")
    return f"""private theorem residualZeroEntries_support : ∀ e ∈ residualZeroEntries,
    (∃ j, e.1 = (FullData.keep (residualZeroRetained j)).val) ∨
      (∃ j, e.1 = (residualZeroBad j).val) := by
  intro e he
  simp only [residualZeroEntries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with {" | ".join("rfl" for _ in entries)}
{chr(10).join(lines)}

"""


def render(record) -> str:
    i, k = record["sourceRowTested"], 83418
    a, b = record["producerMetadata"][:2]
    entries = record["rawCSR"]["entries"]
    selected = [x for x in entries if x["supportClass"] == "selected"]
    small = [x for x in entries if x["supportClass"] == "small_rational"]
    factors = record["absoluteNormFactorization"]
    n, nb = len(selected), len(small)
    norm_expression = " * ".join(
        f"{x['rationalPrime']}^{x['multiplicity']}" for x in factors)
    return f"""import K28LocalizedSparseRow
import K28LocalizedFiniteSparseSupport
import K28NonScalarOutsideCertificate
import KrylovData.Tables.ResidualRow
import K28CertifiedRowKernel
import K28Audit.AxiomCheck

/-!
# One certified residual-side localized source-row relation

This is only actual source row {i}, i.e. residual slot zero at certified position
{k}.  It is not a family relation, a generation result, or a global rank claim.
Its {len(entries)} nonzero decoded raw entries are partitioned into {nb} explicit
SmallNine entries and {n} selected root datums.  The selected exponent vector is
not identically one: raw coordinate 65 carries exact coefficient/valuation two.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000
set_option Elab.async false

open Polynomial NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace Elkies28.K28LocalizedResidualRow

noncomputable section
open scoped Classical
open Elkies28.K28OrdinaryPresentation Elkies28.K28PrimeThree
open Elkies28.K28CompactRoot Elkies28.K28CompactRoot.RawRoot
open Elkies28.K28RawPrincipalRelations Elkies28.K28LocalizedRawRelations
open Elkies28.K28ValuationAtoms Elkies28.K28RootDatum
open Elkies28.K28LinearFactorNorm Elkies28.K28LocalizedMod2Characters
open Elkies28.K28LocalizedPrincipalRelations Elkies28.K28TwoLocal Elkies28.K28CertifiedRowKernel
open Elkies28.K28SmallLocalization Elkies28.FactorRingTransport
open Elkies28.K28NormParity Elkies28.K28NonScalarOutsideCertificate
open Elkies28.K28LocalizedSparseRow Elkies28.PackedCSR

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩
local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor
local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- Producer values exactly as read at RelationInput.txt line {i + 1}. -/
private def residualA : ℤ := {a}
private def residualB : ℤ := {b}
private theorem habResidual : residualA ≠ 0 ∨ residualB ≠ 0 :=
  Or.inr (by decide : residualB ≠ 0)

/-- Exact twenty-entry signed-field encoding of actual source row {i}. -/
private def residualZeroEntries : List Entry :=
{entries_literal(entries)}

/-- Actual raw coordinates of the twelve selected non-small factors. -/
def residualZeroRawCoord : Fin {n} → Fin 92945 :=
{vector([x['rawCoordinate'] for x in selected])}

/-- Actual retained coordinates from targeted inv/keep lookups. -/
def residualZeroRetained : Fin {n} → Fin 92638 :=
{vector([x['retainedCoordinate'] for x in selected])}

/-- Actual root-labelled raw datums for all twelve selected factors. -/
def residualZeroDatum : Fin {n} → Datum :=
{vector([x['datum']['datumName'] for x in selected])}

/-- Exact pairwise-distinct selected rational primes. -/
private def residualZeroRationalPrime : Fin {n} → ℕ :=
{vector([x['rationalPrime'] for x in selected])}

/-- Exact complete absolute ideal norm, with every multiplicity retained. -/
private def residualZeroNormNat : ℕ :=
  {norm_expression}

private def residualRowIntegral : 𝓞 K28Cubic.K :=
  (((residualA * K28Cubic.c1 - residualB * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (residualB : 𝓞 K28Cubic.K) * theta

private theorem residualRowIntegral_eq_scaled :
    residualRowIntegral = Elkies28.K28RowSixteen.scaledRaw residualA residualB := rfl

private theorem residual_norm_rowIntegral :
    Algebra.norm ℤ residualRowIntegral = (residualZeroNormNat : ℤ) := by
  rw [residualRowIntegral, norm_sub_mul_theta]
  norm_num [linearNorm, residualA, residualB, residualZeroNormNat,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem residual_norm_scaled :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw residualA residualB) =
      (residualZeroNormNat : ℤ) := by
  rw [← residualRowIntegral_eq_scaled]
  exact residual_norm_rowIntegral

private theorem residual_absNorm_scaled :
    (Ideal.span {{Elkies28.K28RowSixteen.scaledRaw residualA residualB}}).absNorm =
      residualZeroNormNat := by
  rw [Ideal.absNorm_span_singleton, ← residualRowIntegral_eq_scaled, residual_norm_rowIntegral]
  simp

private theorem datum_rawColumn (i : Fin {n}) :
    (residualZeroDatum i).rawColumn = (residualZeroRawCoord i).val := by
  fin_cases i <;> rfl

private theorem datum_hcol (i : Fin {n}) : (residualZeroDatum i).rawColumn < 92945 := by
  rw [datum_rawColumn]
  exact (residualZeroRawCoord i).isLt

private def cert (i : Fin {n}) : RootCert := certOfDatum (residualZeroDatum i) (datum_hcol i)

private theorem datum_prime (i : Fin {n}) :
    (residualZeroDatum i).rationalPrime = residualZeroRationalPrime i := by
  fin_cases i <;> rfl

private theorem cert_p (i : Fin {n}) : (cert i).p = residualZeroRationalPrime i := datum_prime i

private theorem cert_hb (i : Fin {n}) : ¬((cert i).p : ℤ) ∣ residualB := by
  rw [cert_p]
  fin_cases i <;> norm_num [residualB, residualZeroRationalPrime]

private theorem cert_hr (i : Fin {n}) :
    (residualA : ZMod (cert i).p) + (residualB : ZMod (cert i).p) * (cert i).r = 0 := by
  fin_cases i <;>
    norm_num [cert, residualZeroDatum, certOfDatum, residualA, residualB] <;> decide +kernel

private theorem datum_norm_dvd (i : Fin {n}) : (residualZeroDatum i).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw residualA residualB)).natAbs := by
  rw [residual_norm_scaled, datum_prime i]
  fin_cases i <;> norm_num [residualZeroNormNat, residualZeroRationalPrime]

private theorem datum_hb (i : Fin {n}) :
    ¬((residualZeroDatum i).rationalPrime : ℤ) ∣ residualB := cert_hb i

private theorem datum_hr (i : Fin {n}) :
    (residualA : ZMod (residualZeroDatum i).rationalPrime) +
      (residualB : ZMod (residualZeroDatum i).rationalPrime) *
        ((residualZeroDatum i).rawRoot : ZMod (residualZeroDatum i).rationalPrime) = 0 :=
  cert_hr i

/-- Actual root membership for the exact integral scaledRaw element. -/
private theorem datum_mem (i : Fin {n}) :
    Elkies28.K28RowSixteen.scaledRaw residualA residualB ∈
      (residualZeroDatum i).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd residualA residualB habResidual
    (residualZeroDatum i) (datum_hcol i) (datum_hb i) (datum_hr i) (datum_norm_dvd i)

{raw_valuations(selected)}private theorem rawPrime_eq (i : Fin {n}) :
    rawPrime (residualZeroRawCoord i) = (residualZeroDatum i).primeIdeal := by
  fin_cases i <;> rfl

private theorem keep_eq (i : Fin {n}) :
    FullData.keep (residualZeroRetained i) = residualZeroRawCoord i := by
  fin_cases i <;> decide +kernel

/-- Actual retained ordinary primes equal the selected root-datum primes. -/
theorem residualZeroOrdinaryPrime_eq (i : Fin {n}) :
    ordinaryPrime (residualZeroRetained i) = (residualZeroDatum i).primeIdeal := by
  rw [ordinaryPrime, keep_eq]
  exact rawPrime_eq i

private theorem rationalPrime_inj {{i j : Fin {n}}}
    (h : (residualZeroDatum i).primeIdeal = (residualZeroDatum j).primeIdeal) :
    (residualZeroDatum i).rationalPrime = (residualZeroDatum j).rationalPrime := by
  have hu : Ideal.span {{((residualZeroDatum i).rationalPrime : ℤ)}} =
      Ideal.span {{((residualZeroDatum j).rationalPrime : ℤ)}} := by
    calc
      _ = (residualZeroDatum i).primeIdeal.asIdeal.under ℤ :=
        (residualZeroDatum i).primeIdeal_mem.2.over
      _ = (residualZeroDatum j).primeIdeal.asIdeal.under ℤ := by rw [h]
      _ = _ := (residualZeroDatum j).primeIdeal_mem.2.over.symm
  have habs := congrArg Ideal.absNorm hu
  simpa only [Ideal.absNorm_span_natCast, Module.finrank_self, pow_one] using habs

/-- Injectivity is finite and proved by distinct underlying rational primes. -/
private theorem ordinary_injective :
    Function.Injective (fun i => ordinaryPrime (residualZeroRetained i)) := by
  intro i j h
  have hp : (residualZeroDatum i).rationalPrime = (residualZeroDatum j).rationalPrime := by
    apply rationalPrime_inj
    rw [← residualZeroOrdinaryPrime_eq i, ← residualZeroOrdinaryPrime_eq j]
    exact h
  rw [datum_prime i, datum_prime j] at hp
  fin_cases i <;> fin_cases j <;> norm_num [residualZeroRationalPrime] at hp <;> rfl

{prime_cover(factors, selected)}private theorem smallNine_cover {{p : ℕ}}
    (hp : p.Prime) (h : p ∣ residualZeroNormNat) :
    SmallNine p ∨ ∃ i, p = (residualZeroDatum i).rationalPrime := by
  rcases prime_cover p hp h with hc | rfl | hs
  · exact Or.inl (smallNine_of_c1_dvd hp hc)
  · exact Or.inl (by simp [SmallNine])
  · exact Or.inr hs

/-- Exact source-row CSR equality, including every nonzero signed small entry. -/
private theorem residualZero_decode :
    decode 131072 32 (FullData.rowCode {i}) = residualZeroEntries := by
  decide +kernel

/-- Every selected signed coefficient equals its exact raw principal valuation. -/
private theorem selected_coeff (j : Fin {n}) : lookup residualZeroEntries
    (FullData.keep (residualZeroRetained j)).val =
      (rawPrincipalExponents residualA residualB habResidual
        (residualZeroDatum j).primeIdeal : ℤ) := by
  rw [keep_eq, raw_at_datum]
  fin_cases j <;> decide +kernel

private theorem below_raw (c : Fin 92945) :
    below (rawPrime c) = (rawData.get (Fin.cast rawData_length.symm c)).rationalPrime := by
  change ((rawData.get (Fin.cast rawData_length.symm c)).prime.asIdeal.under ℤ).absNorm = _
  rw [← (rawData.get (Fin.cast rawData_length.symm c)).mem_primesOver.2.over,
    Ideal.absNorm_span_natCast, Module.finrank_self, pow_one]

/-- The eight remaining nonzero entries carry their real small rational primes. -/
private def residualZeroBad : Fin {nb} → Fin 92945 :=
{vector([x['rawCoordinate'] for x in small])}
private def residualZeroBadPrime : Fin {nb} → ℕ :=
{vector([x['rationalPrime'] for x in small])}

private theorem residualZeroBad_certified (j : Fin {nb}) :
    (residualZeroBadPrime j).Prime ∧
      below (rawPrime (residualZeroBad j)) = residualZeroBadPrime j ∧
      SmallNine (residualZeroBadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [residualZeroBadPrime], ?_,
      by norm_num [residualZeroBadPrime, SmallNine]⟩ <;>
    rw [below_raw] <;> rfl

private theorem residualZeroEntries_bound : ∀ e ∈ residualZeroEntries, e.1 < 92945 := by
  decide +kernel

/-- Exact finite support partition; selected coordinates use actual keep proofs. -/
{support_theorem(entries, selected, small)}/-- A genuine localized relation for actual source matrix row {i}. -/
theorem localizedResidualRowZero (χ : Character) :
    Amod.mulVec (characterEvaluation χ) ({i} : Fin 149155) = 0 := by
  exact Elkies28.K28LocalizedFiniteSparseSupport.Amod_mulVec_characterEvaluation_of_finite_bad_support
    residualA residualB habResidual residualZeroNormNat residual_absNorm_scaled
    residualZeroDatum residualZeroRetained residualZeroOrdinaryPrime_eq
    ordinary_injective datum_mem cert_hb smallNine_cover
    ({i} : Fin 149155) residualZeroEntries residualZero_decode selected_coeff
    residualZeroBad residualZeroBadPrime residualZeroBad_certified
    residualZeroEntries_bound residualZeroEntries_support χ

/-- Precise residual branch equality: certified position 83418 is residual slot zero. -/
theorem certifiedRow_{k} : certifiedRow ({k} : Fin 92618) = ({i} : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow 0 = {i}
  decide +kernel

/-- The same source-row equation at its certified residual position. -/
theorem localizedResidualRowZero_at_certifiedIndex (χ : Character) :
    Amod.mulVec (characterEvaluation χ) (certifiedRow ({k} : Fin 92618)) = 0 := by
  rw [certifiedRow_{k}]
  exact localizedResidualRowZero χ

assert_axioms_only residualZeroOrdinaryPrime_eq
assert_axioms_only localizedResidualRowZero
assert_axioms_only certifiedRow_{k}
assert_axioms_only localizedResidualRowZero_at_certifiedIndex

#print residualZeroOrdinaryPrime_eq
#print localizedResidualRowZero
#print certifiedRow_{k}
#print localizedResidualRowZero_at_certifiedIndex
#print axioms residualZeroOrdinaryPrime_eq
#print axioms localizedResidualRowZero
#print axioms certifiedRow_{k}
#print axioms localizedResidualRowZero_at_certifiedIndex

end
end Elkies28.K28LocalizedResidualRow
"""


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=HERE.parent / "discovery.json")
    parser.add_argument("--output", type=Path,
                        default=ROOT / "proof" / "K28LocalizedResidualRow.lean")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    document = json.loads(args.input.read_text(encoding="utf-8"))
    record = document["acceptedCandidate"]
    assert record is not None and len(document["attempts"]) == 1
    assert document["attempts"][0] == record
    assert document["scope"]["sourceRowTested"] == 34672
    assert document["scope"]["knownResidualIndex"] == 0
    assert document["scope"]["certifiedPosition"] == 83418
    assert (record["sourceRowTested"], *record["producerMetadata"][:2]) == (
        34672, -6220069540463, 4)
    assert record["candidateAcceptedForSmallPilot"]
    assert record["remainingCofactor"] == 1
    assert record["normSign"] == 1
    assert not record["deletedRawCoordinates"]
    assert not record["unaccountedNonzeroDecodedEntries"]
    entries = record["rawCSR"]["entries"]
    selected = [x for x in entries if x["supportClass"] == "selected"]
    small = [x for x in entries if x["supportClass"] == "small_rational"]
    assert len(entries) == len(selected) + len(small) == 20
    assert len(selected) == 12 and len(small) == 8
    assert all(x["decodedCoefficientMatchesNormAtom"] for x in selected)
    assert [x["expectedRawPrincipalExponentFromNormAtom"] for x in selected] == [2] + [1] * 11
    assert len({x["rationalPrime"] for x in selected}) == len(selected)
    assert all(x["rationalPrime"] not in SMALL_NINE for x in selected)
    assert all(x["rationalPrime"] in SMALL_NINE for x in small)
    assert record["naturalCertifiedFamilyOccurrences"] == [{
        "family": "residual", "candidateK": 83418,
        "residualIndex": 0, "sourceRow": 34672,
    }]
    text = render(record)
    assert re.search(r"\b(sorry|admit|native_decide)\b", text) is None
    if args.check:
        assert args.output.read_text(encoding="utf-8") == text
    else:
        args.output.write_text(text, encoding="utf-8", newline="\n")
    print(json.dumps({
        "output": str(args.output), "checkOnly": args.check,
        "sourceRow": 34672, "certifiedResidualPosition": 83418,
        "rawEntries": len(entries), "selected": len(selected), "small": len(small),
        "selectedCoefficients": [x["signedCoefficient"] for x in selected],
        "selectedExponents": [x["expectedRawPrincipalExponentFromNormAtom"] for x in selected],
        "normSign": record["normSign"], "lineCount": len(text.splitlines()),
    }, indent=2))


if __name__ == "__main__":
    main()
