#!/usr/bin/env python3
"""Render the Lean proof for source row 109300, residual slot 18.

No existing row proof is read or rewritten.  All row-specific literals come
from the selected worker-b discovery record.  Every selected valuation is
retained in an explicit exponent vector; no coefficient is forced to one or
zero.  The complete algebraic norm remains signed in the norm theorem.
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
    rewrites = ["residualRow109300NormNat", "hp.dvd_mul"]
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
                f"norm_num [residualRow109300RationalPrime]⟩)"
            )
    return f"""private theorem prime_cover (p : ℕ) (hp : p.Prime) (h : p ∣ residualRow109300NormNat) :
    p ∣ K28Cubic.c1.natAbs ∨ p = 3 ∨ ∃ i, p = (residualRow109300Datum i).rationalPrime := by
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
    fin_cases i <;> norm_num [residualRow109300NormNat, residualRow109300RationalPrime, residualExponent]
  · rw [cert_p, residual_norm_scaled]
    fin_cases i <;> norm_num [residualRow109300NormNat, residualRow109300RationalPrime, residualExponent]

private theorem raw_at_datum (i : Fin {n}) :
    rawPrincipalExponents residualA residualB habResidual
      (residualRow109300Datum i).primeIdeal = residualExponent i := by
  rw [← primeOfCert_certOfDatum (residualRow109300Datum i) (datum_hcol i)]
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
    return f"""private theorem residualRow109300Entries_support : ∀ e ∈ residualRow109300Entries,
    (∃ j, e.1 = (FullData.keep (residualRow109300Retained j)).val) ∨
      (∃ j, e.1 = (residualRow109300Bad j).val) := by
  intro e he
  simp only [residualRow109300Entries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with {" | ".join("rfl" for _ in entries)}
{chr(10).join(lines)}

"""


def render(record) -> str:
    i = record["sourceRowTested"]
    residual_index, k = record["residualIndex"], record["certifiedPosition"]
    a, b = record["producerMetadata"][:2]
    entries = record["rawCSR"]["entries"]
    selected = [x for x in entries if x["supportClass"] == "selected"]
    small = [x for x in entries if x["supportClass"] == "small_rational"]
    factors = record["absoluteNormFactorization"]
    n, nb = len(selected), len(small)
    norm_expression = " * ".join(
        f"{x['rationalPrime']}^{x['multiplicity']}" for x in factors)
    norm_sign = "" if record["normSign"] == 1 else "-"
    return f"""import K28LocalizedSparseRow
import K28LocalizedFiniteSparseSupport
import K28NonScalarOutsideCertificate
import KrylovData.Tables.ResidualRow
import K28CertifiedRowKernel
import K28Audit.AxiomCheck

/-!
# One certified residual-side localized source-row relation

This is only actual source row {i}, i.e. residual slot {residual_index} at certified position
{k}.  It is not a family relation, a generation result, or a global rank claim.
Its {len(entries)} nonzero decoded raw entries are partitioned into {nb} explicit
SmallNine entries and {n} selected root datums.  Every selected signed coefficient
is identified with the exact raw principal valuation, not merely with its parity.
The algebraic norm is negative; its literal sign is retained below.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000
set_option Elab.async false

open Polynomial NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace Elkies28.K28ResidualRow109300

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

/-- Exact {len(entries)}-entry signed-field encoding of actual source row {i}. -/
private def residualRow109300Entries : List Entry :=
{entries_literal(entries)}

/-- Actual raw coordinates of the {n} selected non-small factors. -/
def residualRow109300RawCoord : Fin {n} → Fin 92945 :=
{vector([x['rawCoordinate'] for x in selected])}

/-- Actual retained coordinates from targeted inv/keep lookups. -/
def residualRow109300Retained : Fin {n} → Fin 92638 :=
{vector([x['retainedCoordinate'] for x in selected])}

/-- Actual root-labelled raw datums for all {n} selected factors. -/
def residualRow109300Datum : Fin {n} → Datum :=
{vector([x['datum']['datumName'] for x in selected])}

/-- Exact pairwise-distinct selected rational primes. -/
private def residualRow109300RationalPrime : Fin {n} → ℕ :=
{vector([x['rationalPrime'] for x in selected])}

/-- Exact complete absolute ideal norm, with every multiplicity retained. -/
private def residualRow109300NormNat : ℕ :=
  {norm_expression}

private def residualRowIntegral : 𝓞 K28Cubic.K :=
  (((residualA * K28Cubic.c1 - residualB * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (residualB : 𝓞 K28Cubic.K) * theta

private theorem residualRowIntegral_eq_scaled :
    residualRowIntegral = Elkies28.K28RowSixteen.scaledRaw residualA residualB := rfl

private theorem residual_norm_rowIntegral :
    Algebra.norm ℤ residualRowIntegral = {norm_sign}(residualRow109300NormNat : ℤ) := by
  rw [residualRowIntegral, norm_sub_mul_theta]
  norm_num [linearNorm, residualA, residualB, residualRow109300NormNat,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem residual_norm_scaled :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw residualA residualB) =
      {norm_sign}(residualRow109300NormNat : ℤ) := by
  rw [← residualRowIntegral_eq_scaled]
  exact residual_norm_rowIntegral

private theorem residual_absNorm_scaled :
    (Ideal.span {{Elkies28.K28RowSixteen.scaledRaw residualA residualB}}).absNorm =
      residualRow109300NormNat := by
  rw [Ideal.absNorm_span_singleton, ← residualRowIntegral_eq_scaled, residual_norm_rowIntegral]
  simp

private theorem datum_rawColumn (i : Fin {n}) :
    (residualRow109300Datum i).rawColumn = (residualRow109300RawCoord i).val := by
  fin_cases i <;> rfl

private theorem datum_hcol (i : Fin {n}) : (residualRow109300Datum i).rawColumn < 92945 := by
  rw [datum_rawColumn]
  exact (residualRow109300RawCoord i).isLt

private def cert (i : Fin {n}) : RootCert := certOfDatum (residualRow109300Datum i) (datum_hcol i)

private theorem datum_prime (i : Fin {n}) :
    (residualRow109300Datum i).rationalPrime = residualRow109300RationalPrime i := by
  fin_cases i <;> rfl

private theorem cert_p (i : Fin {n}) : (cert i).p = residualRow109300RationalPrime i := datum_prime i

private theorem cert_hb (i : Fin {n}) : ¬((cert i).p : ℤ) ∣ residualB := by
  rw [cert_p]
  fin_cases i <;> norm_num [residualB, residualRow109300RationalPrime]

private theorem cert_hr (i : Fin {n}) :
    (residualA : ZMod (cert i).p) + (residualB : ZMod (cert i).p) * (cert i).r = 0 := by
  fin_cases i <;>
    norm_num [cert, residualRow109300Datum, certOfDatum, residualA, residualB] <;> decide +kernel

private theorem datum_norm_dvd (i : Fin {n}) : (residualRow109300Datum i).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw residualA residualB)).natAbs := by
  rw [residual_norm_scaled, datum_prime i]
  fin_cases i <;> norm_num [residualRow109300NormNat, residualRow109300RationalPrime]

private theorem datum_hb (i : Fin {n}) :
    ¬((residualRow109300Datum i).rationalPrime : ℤ) ∣ residualB := cert_hb i

private theorem datum_hr (i : Fin {n}) :
    (residualA : ZMod (residualRow109300Datum i).rationalPrime) +
      (residualB : ZMod (residualRow109300Datum i).rationalPrime) *
        ((residualRow109300Datum i).rawRoot : ZMod (residualRow109300Datum i).rationalPrime) = 0 :=
  cert_hr i

/-- Actual root membership for the exact integral scaledRaw element. -/
private theorem datum_mem (i : Fin {n}) :
    Elkies28.K28RowSixteen.scaledRaw residualA residualB ∈
      (residualRow109300Datum i).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd residualA residualB habResidual
    (residualRow109300Datum i) (datum_hcol i) (datum_hb i) (datum_hr i) (datum_norm_dvd i)

{raw_valuations(selected)}private theorem rawPrime_eq (i : Fin {n}) :
    rawPrime (residualRow109300RawCoord i) = (residualRow109300Datum i).primeIdeal := by
  fin_cases i <;> rfl

private theorem keep_eq (i : Fin {n}) :
    FullData.keep (residualRow109300Retained i) = residualRow109300RawCoord i := by
  fin_cases i <;> decide +kernel

/-- Actual retained ordinary primes equal the selected root-datum primes. -/
theorem residualRow109300OrdinaryPrime_eq (i : Fin {n}) :
    ordinaryPrime (residualRow109300Retained i) = (residualRow109300Datum i).primeIdeal := by
  rw [ordinaryPrime, keep_eq]
  exact rawPrime_eq i

private theorem rationalPrime_inj {{i j : Fin {n}}}
    (h : (residualRow109300Datum i).primeIdeal = (residualRow109300Datum j).primeIdeal) :
    (residualRow109300Datum i).rationalPrime = (residualRow109300Datum j).rationalPrime := by
  have hu : Ideal.span {{((residualRow109300Datum i).rationalPrime : ℤ)}} =
      Ideal.span {{((residualRow109300Datum j).rationalPrime : ℤ)}} := by
    calc
      _ = (residualRow109300Datum i).primeIdeal.asIdeal.under ℤ :=
        (residualRow109300Datum i).primeIdeal_mem.2.over
      _ = (residualRow109300Datum j).primeIdeal.asIdeal.under ℤ := by rw [h]
      _ = _ := (residualRow109300Datum j).primeIdeal_mem.2.over.symm
  have habs := congrArg Ideal.absNorm hu
  simpa only [Ideal.absNorm_span_natCast, Module.finrank_self, pow_one] using habs

/-- Injectivity is finite and proved by distinct underlying rational primes. -/
private theorem ordinary_injective :
    Function.Injective (fun i => ordinaryPrime (residualRow109300Retained i)) := by
  intro i j h
  have hp : (residualRow109300Datum i).rationalPrime = (residualRow109300Datum j).rationalPrime := by
    apply rationalPrime_inj
    rw [← residualRow109300OrdinaryPrime_eq i, ← residualRow109300OrdinaryPrime_eq j]
    exact h
  rw [datum_prime i, datum_prime j] at hp
  fin_cases i <;> fin_cases j <;> norm_num [residualRow109300RationalPrime] at hp <;> rfl

{prime_cover(factors, selected)}private theorem smallNine_cover {{p : ℕ}}
    (hp : p.Prime) (h : p ∣ residualRow109300NormNat) :
    SmallNine p ∨ ∃ i, p = (residualRow109300Datum i).rationalPrime := by
  rcases prime_cover p hp h with hc | rfl | hs
  · exact Or.inl (smallNine_of_c1_dvd hp hc)
  · exact Or.inl (by simp [SmallNine])
  · exact Or.inr hs

/-- Exact source-row CSR equality, including every nonzero signed small entry. -/
private theorem residualRow109300_decode :
    decode 131072 32 (FullData.rowCode {i}) = residualRow109300Entries := by
  decide +kernel

/-- Every selected signed coefficient equals its exact raw principal valuation. -/
private theorem selected_coeff (j : Fin {n}) : lookup residualRow109300Entries
    (FullData.keep (residualRow109300Retained j)).val =
      (rawPrincipalExponents residualA residualB habResidual
        (residualRow109300Datum j).primeIdeal : ℤ) := by
  rw [keep_eq, raw_at_datum]
  fin_cases j <;> decide +kernel

private theorem below_raw (c : Fin 92945) :
    below (rawPrime c) = (rawData.get (Fin.cast rawData_length.symm c)).rationalPrime := by
  change ((rawData.get (Fin.cast rawData_length.symm c)).prime.asIdeal.under ℤ).absNorm = _
  rw [← (rawData.get (Fin.cast rawData_length.symm c)).mem_primesOver.2.over,
    Ideal.absNorm_span_natCast, Module.finrank_self, pow_one]

/-- The {nb} remaining nonzero entries carry their real small rational primes. -/
private def residualRow109300Bad : Fin {nb} → Fin 92945 :=
{vector([x['rawCoordinate'] for x in small])}
private def residualRow109300BadPrime : Fin {nb} → ℕ :=
{vector([x['rationalPrime'] for x in small])}

private theorem residualRow109300Bad_certified (j : Fin {nb}) :
    (residualRow109300BadPrime j).Prime ∧
      below (rawPrime (residualRow109300Bad j)) = residualRow109300BadPrime j ∧
      SmallNine (residualRow109300BadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [residualRow109300BadPrime], ?_,
      by norm_num [residualRow109300BadPrime, SmallNine]⟩ <;>
    rw [below_raw] <;> rfl

private theorem residualRow109300Entries_bound : ∀ e ∈ residualRow109300Entries, e.1 < 92945 := by
  decide +kernel

/-- Exact finite support partition; selected coordinates use actual keep proofs. -/
{support_theorem(entries, selected, small)}/-- A genuine localized relation for actual source matrix row {i}. -/
theorem localizedResidualRow109300 (χ : Character) :
    Amod.mulVec (characterEvaluation χ) ({i} : Fin 149155) = 0 := by
  exact Elkies28.K28LocalizedFiniteSparseSupport.Amod_mulVec_characterEvaluation_of_finite_bad_support
    residualA residualB habResidual residualRow109300NormNat residual_absNorm_scaled
    residualRow109300Datum residualRow109300Retained residualRow109300OrdinaryPrime_eq
    ordinary_injective datum_mem cert_hb smallNine_cover
    ({i} : Fin 149155) residualRow109300Entries residualRow109300_decode selected_coeff
    residualRow109300Bad residualRow109300BadPrime residualRow109300Bad_certified
    residualRow109300Entries_bound residualRow109300Entries_support χ

/-- Precise residual branch equality: position {k} is residual slot {residual_index}. -/
theorem certifiedRow_{k} : certifiedRow ({k} : Fin 92618) = ({i} : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow {residual_index} = {i}
  decide +kernel

/-- The same source-row equation at its certified residual position. -/
theorem localizedResidualRow109300_at_certifiedIndex (χ : Character) :
    Amod.mulVec (characterEvaluation χ) (certifiedRow ({k} : Fin 92618)) = 0 := by
  rw [certifiedRow_{k}]
  exact localizedResidualRow109300 χ

assert_axioms_only residualRow109300OrdinaryPrime_eq
assert_axioms_only localizedResidualRow109300
assert_axioms_only certifiedRow_{k}
assert_axioms_only localizedResidualRow109300_at_certifiedIndex

#print residualRow109300OrdinaryPrime_eq
#print localizedResidualRow109300
#print certifiedRow_{k}
#print localizedResidualRow109300_at_certifiedIndex
#print axioms residualRow109300OrdinaryPrime_eq
#print axioms localizedResidualRow109300
#print axioms certifiedRow_{k}
#print axioms localizedResidualRow109300_at_certifiedIndex

end
end Elkies28.K28ResidualRow109300
"""


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=ROOT / "research" /
                        "elkies28-rank" / "generation" / "residual-relation-batch" /
                        "worker-b" / "discovery.json")
    parser.add_argument("--output", type=Path,
                        default=ROOT / "proof" / "K28ResidualRow109300.lean")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    document = json.loads(args.input.read_text(encoding="utf-8"))
    assert document["schema"] == "elkies28.localized-residual-relation-batch.worker-b.v1"
    assert document["scope"]["sourceRowsFromActualResidualRow"]["18"] == 109300
    matches = [x for x in document["attempts"] if x.get("sourceRowTested") == 109300]
    assert len(matches) == 1
    record = matches[0]
    assert (record["residualIndex"], record["certifiedPosition"]) == (18, 83436)
    assert (record["sourceRowTested"], record["relationInputLine"],
            *record["producerMetadata"][:2]) == (109300, 109301, 8531390670796, 3)
    assert record["candidateAcceptedForSmallPilot"] and not record["obstacles"]
    assert record["remainingCofactor"] == 1 and record["factorizationComplete"]
    assert record["normSign"] == -1
    assert record["algebraicNorm"] == -record["absoluteNorm"]
    assert record["factorProduct"] == record["absoluteNorm"]
    assert not record["deletedRawCoordinates"]
    assert not record["unaccountedNonzeroDecodedEntries"]
    entries = record["rawCSR"]["entries"]
    selected = [x for x in entries if x["supportClass"] == "selected"]
    small = [x for x in entries if x["supportClass"] == "small_rational"]
    assert record["rawCSR"]["entryCount"] == len(entries) == 23
    assert len(selected) == 14 and len(small) == 9
    assert record["selectedDatumCoordinates"] == selected
    assert [x["rawCoordinate"] for x in entries] == [
        0, 1, 6, 7, 8, 9, 10, 12, 13, 15, 29, 31, 105, 174,
        247, 606, 1232, 1755, 3259, 21202, 24711, 29285, 47066]
    assert [x["retainedCoordinate"] for x in entries] == [
        0, 1, 6, 7, 8, 9, 10, 12, 13, 15, 29, 31, 105, 174,
        247, 606, 1232, 1755, 3259, 21202, 24711, 29285, 47062]
    assert all(x["decodedCoefficientMatchesNormAtom"] for x in selected)
    assert [x["expectedRawPrincipalExponentFromNormAtom"] for x in selected] == [1] * 14
    assert [x["signedCoefficient"] for x in selected] == [1] * 14
    assert len({x["rationalPrime"] for x in selected}) == len(selected)
    assert all(x["rationalPrime"] not in SMALL_NINE for x in selected)
    assert all(x["rationalPrime"] in SMALL_NINE for x in small)
    assert record["naturalCertifiedFamilyOccurrences"] == [{
        "family": "residual", "candidateK": 83436,
        "residualIndex": 18, "sourceRow": 109300,
    }]
    retention = record["retentionLookupProof"]
    assert retention["deletedSentinel"] == 92638
    by_raw = {x["rawCoordinate"]: x for x in retention["rawToRetained"]}
    for x in entries:
        lookup = by_raw[x["rawCoordinate"]]
        assert not lookup["deleted"]
        assert lookup["invCode"] == lookup["retainedCoordinate"] == x["retainedCoordinate"]
        assert lookup["keepCodeAtRetained"] == x["rawCoordinate"]
    text = render(record)
    assert re.search(r"\b(sorry|admit|native_decide)\b", text) is None
    if args.check:
        assert args.output.read_text(encoding="utf-8") == text
    else:
        args.output.write_text(text, encoding="utf-8", newline="\n")
    print(json.dumps({
        "output": str(args.output), "checkOnly": args.check,
        "sourceRow": 109300, "residualIndex": 18, "certifiedResidualPosition": 83436,
        "rawEntries": len(entries), "selected": len(selected), "small": len(small),
        "selectedRawCoordinates": [x["rawCoordinate"] for x in selected],
        "selectedRetainedCoordinates": [x["retainedCoordinate"] for x in selected],
        "selectedCoefficients": [x["signedCoefficient"] for x in selected],
        "selectedExponents": [x["expectedRawPrincipalExponentFromNormAtom"] for x in selected],
        "normSign": record["normSign"], "lineCount": len(text.splitlines()),
    }, indent=2))


if __name__ == "__main__":
    main()
