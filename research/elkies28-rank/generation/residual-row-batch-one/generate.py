#!/usr/bin/env python3
"""Deterministically rebuild and render exactly residual slots 19,20,21,22.

The bounded replay materializes only four ResidualRow slots, four packed CSR
rows, their producer records, and raw columns occurring in those rows.  The
external selected records are checked, never treated as Lean matrix facts.
`--check` compares all deterministic artifacts without writing them.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import re
import sys
import time

HERE = Path(__file__).resolve()
ROOT = HERE.parents[4]
OUT = HERE.parent
GENERATION = HERE.parents[1]
sys.path.insert(0, str(GENERATION / "row-cert-data"))
sys.path.insert(0, str(GENERATION / "residual-relation-batch" / "worker-b"))
import generate as frozen  # noqa: E402
import pilot as prior  # noqa: E402

SOURCE = ROOT / "proof" / "K28ResidualRowBatchOne.lean"
DISCOVERY = GENERATION / "residual-relation-batch" / "worker-b" / "discovery.json"
TARGETS = ((19, 100165, 83437), (20, 67279, 83438),
           (21, 62450, 83439), (22, 86721, 83440))
SMALL_NINE = {2, 3, 5, 7, 11, 13, 17, 19, 48463}


def json_bytes(document) -> bytes:
    return (json.dumps(document, indent=2, ensure_ascii=False) + "\n").encode("utf-8")


def relative(path: Path) -> str:
    return path.relative_to(ROOT).as_posix()


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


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


def norm_expression(factors) -> str:
    lines = []
    for start in range(0, len(factors), 7):
        chunk = factors[start:start + 7]
        prefix = "  " if start == 0 else "    "
        suffix = " *" if start + 7 < len(factors) else ""
        lines.append(prefix + " * ".join(
            f"{x['rationalPrime']}^{x['multiplicity']}" for x in chunk) + suffix)
    return "\n".join(lines)


def prime_cover(record, p: str, n: int) -> str:
    factors = record["absoluteNormFactorization"]
    selected = record["selectedDatumCoordinates"]
    primes = [x["rationalPrime"] for x in factors]
    rewrites = [f"{p}NormNat", "hp.dvd_mul"]
    rewrites += [
        f"prime_dvd_pow_eq hp (q := {x['rationalPrime']}) "
        f"(n := {x['multiplicity']}) (by norm_num) (by decide)" for x in factors]
    rewrites += [
        f"Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime {q})" for q in primes]
    disjunction = " ∨\n      ".join(f"p = {q}" for q in primes)
    cases = []
    for q in primes:
        if q in SMALL_NINE:
            cases.append("  · exact Or.inl (by norm_num [SmallNine])")
        else:
            j = next(j for j, x in enumerate(selected) if x["rationalPrime"] == q)
            cases.append(
                f"  · exact Or.inr ⟨{j}, by rw [{p}cert_p]; norm_num [{p}RationalPrime]⟩")
    return f"""private theorem {p}cover {{p : ℕ}}
    (hp : p.Prime) (h : p ∣ {p}NormNat) :
    SmallNine p ∨ ∃ j, p = ({p}cert j).p := by
  have hfactor : {disjunction} := by
    simpa only [
      {",\n      ".join(rewrites)}, or_assoc] using h
  rcases hfactor with {" | ".join("rfl" for _ in primes)}
{chr(10).join(cases)}

"""


def support_theorem(record, p: str, n: int, m: int) -> str:
    entries = record["rawCSR"]["entries"]
    selected = record["selectedDatumCoordinates"]
    small = [x for x in entries if x["supportClass"] == "small_rational"]
    lines = []
    for x in entries:
        raw = x["rawCoordinate"]
        if x["supportClass"] == "selected":
            j = next(j for j, y in enumerate(selected) if y["rawCoordinate"] == raw)
            lines.append(f"  · exact Or.inl ⟨{j}, rfl⟩")
        else:
            j = next(j for j, y in enumerate(small) if y["rawCoordinate"] == raw)
            lines.append(f"  · exact Or.inr ⟨{j}, rfl⟩")
    return f"""private theorem {p}Entries_support : ∀ e ∈ {p}Entries,
    (∃ j, e.1 = ({p}RawCoord j).val) ∨ (∃ j, e.1 = ({p}Bad j).val) := by
  intro e he
  simp only [{p}Entries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with {" | ".join("rfl" for _ in entries)}
{chr(10).join(lines)}

"""


def render_row(record) -> str:
    slot = record["residualIndex"]
    k = record["certifiedPosition"]
    i = record["sourceRowTested"]
    p = f"row{i}"
    a, b = record["a"], record["b"]
    sign = record["normSign"]
    entries = record["rawCSR"]["entries"]
    selected = record["selectedDatumCoordinates"]
    small = [x for x in entries if x["supportClass"] == "small_rational"]
    factors = record["absoluteNormFactorization"]
    exponents = [x["expectedRawPrincipalExponentFromNormAtom"] for x in selected]
    n, m = len(selected), len(small)
    norm_rhs = (f"-({p}NormNat : ℤ)" if sign == -1 else f"({p}NormNat : ℤ)")
    return f"""namespace Source{i}

/-- Producer values rebuilt from RelationInput.txt line {i + 1}. -/
private def {p}A : ℤ := {a}
private def {p}B : ℤ := {b}
private theorem {p}hab : {p}A ≠ 0 ∨ {p}B ≠ 0 :=
  Or.inr (by decide : {p}B ≠ 0)

/-- Exact {len(entries)}-entry signed-field encoding of actual source row {i}. -/
private def {p}Entries : List Entry :=
{entries_literal(entries)}

/-- Original raw coordinates of the {n} selected root certificates. -/
def {p}RawCoord : Fin {n} → Fin 92945 :=
{vector(x["rawCoordinate"] for x in selected)}

/-- Actual raw root datums; no retained-coordinate family is used. -/
def {p}Datum : Fin {n} → Datum :=
{vector(x["datum"]["datumName"] for x in selected)}

/-- The selected rational primes are pairwise distinct locally in this row. -/
private def {p}RationalPrime : Fin {n} → ℕ :=
{vector(x["rationalPrime"] for x in selected)}

/-- Exact absolute ideal norm; the algebraic norm below retains sign {sign}. -/
private def {p}NormNat : ℕ :=
{norm_expression(factors)}

private def {p}Integral : 𝓞 K28Cubic.K :=
  ((({p}A * K28Cubic.c1 - {p}B * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    ({p}B : 𝓞 K28Cubic.K) * theta

private theorem {p}Integral_eq_scaled :
    {p}Integral = Elkies28.K28RowSixteen.scaledRaw {p}A {p}B := rfl

private theorem {p}norm_algebraic :
    Algebra.norm ℤ {p}Integral = {norm_rhs} := by
  rw [{p}Integral, norm_sub_mul_theta]
  norm_num [linearNorm, {p}A, {p}B, {p}NormNat,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem {p}norm_scaled :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw {p}A {p}B) = {norm_rhs} := by
  rw [← {p}Integral_eq_scaled]
  exact {p}norm_algebraic

private theorem {p}absNorm_scaled :
    (Ideal.span {{Elkies28.K28RowSixteen.scaledRaw {p}A {p}B}}).absNorm =
      {p}NormNat := by
  rw [Ideal.absNorm_span_singleton, ← {p}Integral_eq_scaled, {p}norm_algebraic]
  simp

private theorem {p}datum_rawColumn (j : Fin {n}) :
    ({p}Datum j).rawColumn = ({p}RawCoord j).val := by
  fin_cases j <;> rfl

private theorem {p}datum_hcol (j : Fin {n}) : ({p}Datum j).rawColumn < 92945 := by
  rw [{p}datum_rawColumn]
  exact ({p}RawCoord j).isLt

private def {p}cert (j : Fin {n}) : RootCert :=
  certOfDatum ({p}Datum j) ({p}datum_hcol j)

private theorem {p}cert_original (j : Fin {n}) :
    ({p}cert j).original = {p}RawCoord j := by
  apply Fin.ext
  exact {p}datum_rawColumn j

/-- Literal rawData/get identity, not an inference from a numerical label. -/
private theorem {p}rawData_at (j : Fin {n}) :
    rawData.get (Fin.cast rawData_length.symm ({p}RawCoord j)) =
      K28Column.ofDatum ({p}Datum j) := by
  fin_cases j <;> rfl

private theorem {p}rawPrime_eq (j : Fin {n}) :
    rawPrime ({p}RawCoord j) = ({p}Datum j).primeIdeal := by
  change (rawData.get (Fin.cast rawData_length.symm ({p}RawCoord j))).prime = _
  rw [{p}rawData_at]
  rfl

private theorem {p}hprime (j : Fin {n}) :
    rawPrime ({p}cert j).original = primeOfCert ({p}cert j) := by
  rw [{p}cert_original, {p}rawPrime_eq]
  exact (primeOfCert_certOfDatum ({p}Datum j) ({p}datum_hcol j)).symm

private theorem {p}datum_prime (j : Fin {n}) :
    ({p}Datum j).rationalPrime = {p}RationalPrime j := by
  fin_cases j <;> rfl

private theorem {p}cert_p (j : Fin {n}) :
    ({p}cert j).p = {p}RationalPrime j := {p}datum_prime j

private theorem {p}hb (j : Fin {n}) : ¬(({p}cert j).p : ℤ) ∣ {p}B := by
  rw [{p}cert_p]
  fin_cases j <;> norm_num [{p}B, {p}RationalPrime]

private theorem {p}hr (j : Fin {n}) :
    ({p}A : ZMod ({p}cert j).p) + ({p}B : ZMod ({p}cert j).p) * ({p}cert j).r = 0 := by
  fin_cases j <;>
    norm_num [{p}cert, {p}Datum, certOfDatum, {p}A, {p}B] <;> decide +kernel

private theorem {p}datum_norm_dvd (j : Fin {n}) : ({p}Datum j).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw {p}A {p}B)).natAbs := by
  rw [{p}norm_scaled, {p}datum_prime j]
  fin_cases j <;> norm_num [{p}NormNat, {p}RationalPrime]

private theorem {p}datum_hb (j : Fin {n}) :
    ¬(({p}Datum j).rationalPrime : ℤ) ∣ {p}B := {p}hb j

private theorem {p}datum_hr (j : Fin {n}) :
    ({p}A : ZMod ({p}Datum j).rationalPrime) +
      ({p}B : ZMod ({p}Datum j).rationalPrime) *
        (({p}Datum j).rawRoot : ZMod ({p}Datum j).rationalPrime) = 0 := {p}hr j

/-- Actual scaled-membership evidence at each raw datum. -/
private theorem {p}datum_mem (j : Fin {n}) :
    Elkies28.K28RowSixteen.scaledRaw {p}A {p}B ∈
      ({p}Datum j).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd {p}A {p}B {p}hab
    ({p}Datum j) ({p}datum_hcol j) ({p}datum_hb j) ({p}datum_hr j) ({p}datum_norm_dvd j)

private def {p}Exponent : Fin {n} → ℕ :=
{vector(exponents)}

private theorem {p}raw_at_cert (j : Fin {n}) :
    rawPrincipalExponents {p}A {p}B {p}hab (primeOfCert ({p}cert j)) = {p}Exponent j := by
  apply rawPrincipalExponents_primeOfCert_of_norm {p}A {p}B {p}hab ({p}cert j)
    ({p}hb j) ({p}hr j) ({p}Exponent j)
  · rw [{p}cert_p, {p}norm_scaled]
    fin_cases j <;> norm_num [{p}NormNat, {p}RationalPrime, {p}Exponent]
  · rw [{p}cert_p, {p}norm_scaled]
    fin_cases j <;> norm_num [{p}NormNat, {p}RationalPrime, {p}Exponent]

private theorem {p}RawCoord_injective : Function.Injective {p}RawCoord := by
  intro j l h
  have hv := congrArg Fin.val h
  fin_cases j <;> fin_cases l <;> norm_num [{p}RawCoord] at hv <;> rfl

private theorem {p}hcoord : Function.Injective (fun j => ({p}cert j).original) := by
  intro j l h
  apply {p}RawCoord_injective
  rw [← {p}cert_original j, ← {p}cert_original l]
  exact h

/-- This injectivity is only for the concrete selected family in this row. -/
private theorem {p}RationalPrime_injective : Function.Injective {p}RationalPrime := by
  intro j l h
  fin_cases j <;> fin_cases l <;> norm_num [{p}RationalPrime] at h <;> rfl

private theorem {p}selectedPrime_injective :
    Function.Injective (fun j => primeOfCert ({p}cert j)) := by
  intro j l h
  apply {p}RationalPrime_injective
  have ha := congrArg
    (fun v : HeightOneSpectrum (𝓞 K28Cubic.K) => v.asIdeal.absNorm) h
  simpa only [primeOfCert_absNorm, {p}cert_p] using ha

{prime_cover(record, p, n)}private theorem {p}decode :
    decode 131072 32 (FullData.rowCode {i}) = {p}Entries := by
  decide +kernel

/-- Aggregate fibre coefficients are evaluated by `finiteExponents` under the
locally proved selected-prime injectivity, not by a pointwise duplicate shortcut. -/
private theorem {p}parity (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∈ Set.range (fun j => primeOfCert ({p}cert j))) :
    (rawPrincipalExponents {p}A {p}B {p}hab v : ZMod 2) =
      (finiteExponents (fun j => primeOfCert ({p}cert j))
        (fun j => lookup {p}Entries ({p}cert j).original.val) v : ZMod 2) := by
  obtain ⟨j, rfl⟩ := hv
  rw [{p}raw_at_cert, finiteExponents_apply_of_injective {p}selectedPrime_injective]
  fin_cases j <;> decide +kernel

private def {p}Bad : Fin {m} → Fin 92945 :=
{vector(x["rawCoordinate"] for x in small)}
private def {p}BadPrime : Fin {m} → ℕ :=
{vector(x["rationalPrime"] for x in small)}

private theorem {p}Bad_certified (j : Fin {m}) :
    ({p}BadPrime j).Prime ∧ below (rawPrime ({p}Bad j)) = {p}BadPrime j ∧
      SmallNine ({p}BadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [{p}BadPrime], ?_, by norm_num [{p}BadPrime, SmallNine]⟩ <;>
    rw [below_rawPrime] <;> rfl

private theorem {p}Entries_bound : ∀ e ∈ {p}Entries, e.1 < 92945 := by
  decide +kernel

{support_theorem(record, p, n, m)}private theorem {p}small (c : Fin 92945)
    (hc : lookup {p}Entries c.val ≠ 0)
    (hout : c ∉ Set.range (fun j => ({p}cert j).original)) : SmallRawCoordinate c := by
  apply smallRawCoordinate_of_original_support {p}Entries {p}RawCoord {p}Bad {p}BadPrime
    {p}Bad_certified {p}Entries_bound {p}Entries_support c hc
  simpa only [{p}cert_original] using hout

/-- Actual localized matrix relation for source row {i} at residual slot {slot}. -/
theorem localizedResidualRow{i} : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) ({i} : Fin 149155) = 0 := by
  intro χ
  exact Amod_mulVec_characterEvaluation_of_rootCert_mapDomain
    {p}A {p}B {p}hab {p}NormNat {p}absNorm_scaled {p}cert {p}hprime {p}hcoord
    {p}hb {p}hr {p}cover ({i} : Fin 149155) {p}Entries {p}decode {p}parity {p}small χ

/-- Literal source-to-certificate bridge rebuilt from ResidualRow slot {slot}. -/
theorem certifiedRow_{k} : certifiedRow ({k} : Fin 92618) = ({i} : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow {slot} = {i}
  decide +kernel

/-- Transport of the same actual row equation to literal certified position {k}. -/
theorem localizedResidualRow{i}_at_certifiedIndex : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (certifiedRow ({k} : Fin 92618)) = 0 := by
  intro χ
  rw [certifiedRow_{k}]
  exact localizedResidualRow{i} χ

assert_axioms_only localizedResidualRow{i}
assert_axioms_only certifiedRow_{k}
assert_axioms_only localizedResidualRow{i}_at_certifiedIndex

#print sig localizedResidualRow{i}
#print sig certifiedRow_{k}
#print sig localizedResidualRow{i}_at_certifiedIndex
#print axioms localizedResidualRow{i}
#print axioms certifiedRow_{k}
#print axioms localizedResidualRow{i}_at_certifiedIndex

end Source{i}

"""


def render(records) -> str:
    header = """import K28UniformCSRPrincipalRelations
import KrylovData.Tables.ResidualRow
import K28CertifiedRowKernel
import K28Audit.AxiomCheck

/-!
# Four literal residual-row localized matrix relations (slots 19--22)

Only source rows 100165, 67279, 62450 and 86721 are treated, at certified
positions 83437, 83438, 83439 and 83440 respectively.  The proofs use actual
rawData/ofDatum entries and finite RootCert families.  Coefficients are grouped
by `finiteExponents`; each concrete selected-prime family is proved injective
from its own pairwise-distinct rational primes.  There is no retained-coordinate
family, global raw-prime injectivity, family quantification, generation or rank
statement here.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000
set_option Elab.async false

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28ResidualRowBatchOne

noncomputable section
open scoped Classical

open Elkies28.FactorRingTransport Elkies28.LargeRamifiedFactorCover
open Elkies28.PackedCSR Elkies28.K28OrdinaryPresentation
open Elkies28.K28CompactRoot Elkies28.K28CompactRoot.RawRoot
open Elkies28.K28RawPrincipalRelations Elkies28.K28LocalizedRawRelations
open Elkies28.K28UniversalPrincipalRelations Elkies28.K28ValuationAtoms
open Elkies28.K28RawKummer Elkies28.K28NonScalarOutsideCertificate
open Elkies28.K28LocalizedMod2Characters Elkies28.K28LocalizedPrincipalRelations
open Elkies28.K28LocalizedSparseRow Elkies28.K28LocalizedFiniteSparseSupport
open Elkies28.K28NormParity Elkies28.K28TwoLocal Elkies28.ClassRankMatrix
open Elkies28.K28RootDatum Elkies28.K28LinearFactorNorm Elkies28.K28CertifiedRowKernel
open Elkies28.K28SmallLocalization Elkies28.K28UniformCSRPrincipalRelations
open Elkies28.K28PrimeThree

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩
local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor
local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- Finite decoded support in original raw coordinates. -/
private theorem smallRawCoordinate_of_original_support {n m : ℕ}
    (es : List Entry) (selected : Fin n → Fin 92945)
    (bad : Fin m → Fin 92945) (badPrime : Fin m → ℕ)
    (hbad : ∀ j, (badPrime j).Prime ∧
      below (rawPrime (bad j)) = badPrime j ∧ SmallNine (badPrime j))
    (hbound : ∀ e ∈ es, e.1 < 92945)
    (hsupport : ∀ e ∈ es, (∃ j, e.1 = (selected j).val) ∨
      (∃ j, e.1 = (bad j).val))
    (c : Fin 92945) (hc : lookup es c.val ≠ 0)
    (hout : c ∉ Set.range selected) : SmallRawCoordinate c := by
  obtain ⟨e, he, hcol⟩ := mem_of_lookup_ne_zero hc
  have hbe := hbound e he
  have hce : c = (⟨e.1, hbe⟩ : Fin 92945) := Fin.ext hcol.symm
  subst c
  rcases hsupport e he with hselected | hsmall
  · exact (hout (by
      obtain ⟨j, hj⟩ := hselected
      exact ⟨j, Fin.ext hj.symm⟩)).elim
  · obtain ⟨j, hj⟩ := hsmall
    have hcj : (⟨e.1, hbe⟩ : Fin 92945) = bad j := Fin.ext hj
    exact ⟨badPrime j, (hbad j).1, by simpa only [hcj] using (hbad j).2.1,
      (hbad j).2.2⟩

"""
    tail = """end
end Elkies28.K28ResidualRowBatchOne
"""
    text = header + "".join(render_row(record) for record in records) + tail
    assert re.search(r"\b(sorry|admit|native_decide|unsafe)\b", text) is None
    assert "ordinary_injective" not in text and "Retained" not in text
    assert text.count("Amod_mulVec_characterEvaluation_of_rootCert_mapDomain") == 4
    assert text.count("assert_axioms_only") == 12
    return text


def slim_record(record) -> dict:
    fields = ("sourceRowTested", "residualIndex", "certifiedPosition", "relationInputLine",
              "producerMetadata", "a", "b", "scaledNumeratorS", "algebraicNorm",
              "normSign", "absoluteNorm", "remainingCofactor")
    result = {key: record[key] for key in fields}
    result["absoluteNormFactorization"] = [
        {"rationalPrime": x["rationalPrime"], "multiplicity": x["multiplicity"]}
        for x in record["absoluteNormFactorization"]]
    slim_entries = []
    for x in record["rawCSR"]["entries"]:
        y = {key: x[key] for key in
             ("rawCoordinate", "signedField", "signedCoefficient", "rationalPrime",
              "supportClass")}
        if x["supportClass"] == "selected":
            d = x["datum"]
            y["datum"] = {key: d[key] for key in
                          ("datumName", "datumDefinition", "rawCoordinate", "rationalPrime",
                           "rawRoot", "translatedRoot", "rawDataEntry", "rawDataEntryText")}
            y["expectedRawPrincipalExponentFromNormAtom"] = x[
                "expectedRawPrincipalExponentFromNormAtom"]
        else:
            for key in ("rawDataEntry", "rawDataEntryText", "rawColumnDefinition"):
                y[key] = x[key]
        slim_entries.append(y)
    result["entries"] = slim_entries
    return result


def collect():
    frozen.verify_norm_definition()
    document = json.loads(DISCOVERY.read_text(encoding="utf-8"))
    found = {record.get("residualIndex"): record for record in document["attempts"]}
    slots = [x[0] for x in TARGETS]
    residual_path = ROOT / "proof" / "KrylovData" / "Tables" / "ResidualRow.lean"
    prior.use(residual_path)
    residual = frozen.packed_slots(residual_path, "residualRowPage",
                                   frozen.RESIDUAL_COUNT, 64, 18, slots)
    assert [residual[slot] for slot, _, _ in TARGETS] == [x[1] for x in TARGETS]
    source_rows = {x[1] for x in TARGETS}
    producers = prior.selected_relation_inputs(source_rows)
    codes = frozen.packed_slots(ROOT / "proof" / "FullData" / "Payload.lean", "rowCodePage",
                                frozen.ROWS, 16, 586, sorted(source_rows))
    decoded = {i: frozen.decode_raw_row(codes[i], i) for i in sorted(source_rows)}
    all_raw = {x["rawCoordinate"] for entries in decoded.values() for x in entries}
    prior.targeted_columns(all_raw)
    records = []
    checks = []
    for slot, source, k in TARGETS:
        record = found[slot]
        assert record["sourceRowTested"] == source and record["certifiedPosition"] == k
        assert record["exactPositionRelation"] == (
            f"KrylovData.residualRow {slot} = {source}; certified position {k}")
        assert record["candidateAcceptedForSmallPilot"] and record["factorizationComplete"]
        assert record["remainingCofactor"] == 1 and not record["obstacles"]
        assert not record["unaccountedNonzeroDecodedEntries"]
        assert record["producerMetadata"] == producers[source]["producerMetadata"]
        code = codes[source]
        assert record["rawCSR"]["packedRowCodeNat"] == code
        checks.append(prior.independent_record_check(record, code))
        entries = record["rawCSR"]["entries"]
        selected = record["selectedDatumCoordinates"]
        small = [x for x in entries if x["supportClass"] == "small_rational"]
        assert len(entries) == len(selected) + len(small)
        assert len({x["rawCoordinate"] for x in selected}) == len(selected)
        assert len({x["rationalPrime"] for x in selected}) == len(selected)
        assert all(x["supportClass"] == "small_rational" and x["rationalPrime"] in SMALL_NINE
                   for x in small)
        assert all(x["signedCoefficient"] ==
                   x["expectedRawPrincipalExponentFromNormAtom"] == 1 for x in selected)
        assert all(x["rationalPrime"] not in SMALL_NINE for x in selected)
        assert all(x["signedCoefficient"] ==
                   (x["signedField"] // 2) * (-1 if x["signedField"] % 2 else 1)
                   for x in entries)
        factors = {x["rationalPrime"]: x["multiplicity"]
                   for x in record["absoluteNormFactorization"]}
        assert math.prod(q ** e for q, e in factors.items()) == record["absoluteNorm"]
        assert record["algebraicNorm"] == record["normSign"] * record["absoluteNorm"]
        for x in entries:
            if x["supportClass"] == "selected":
                d = x["datum"]
                for key in ("rawDataEntry", "datumDefinition"):
                    prior.use(ROOT / d[key])
            else:
                for key in ("rawDataEntry", "rawColumnDefinition"):
                    prior.use(ROOT / x[key])
        records.append(record)
    prior.use(DISCOVERY)
    for name in ("K28UniformCSRPrincipalRelations.lean", "K28ValuationAtoms.lean",
                 "K28NonScalarOutsideCertificate.lean", "K28CertifiedRowKernel.lean"):
        prior.use(ROOT / "proof" / name)
    inputs = {relative(path): {"bytes": path.stat().st_size, "sha256": digest(path)}
              for path in sorted(frozen.USED_SOURCES)}
    return document, records, checks, residual, inputs


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    started_cpu, started_wall = time.process_time(), time.perf_counter()
    external, records, checks, residual, inputs = collect()
    text = render(records)
    compact = {
        "schema": "elkies28.localized-residual-row-batch-one.targets.v1",
        "briefingPilotJsonExists": (DISCOVERY.parent / "pilot.json").is_file(),
        "actualProducerOutput": relative(DISCOVERY),
        "targetTriples": [{"residualSlot": s, "sourceRow": i, "certifiedRow": k}
                          for s, i, k in TARGETS],
        "records": [slim_record(x) for x in records],
    }
    validation = {
        "schema": "elkies28.localized-residual-row-batch-one.validation.v1",
        "status": "external-data-and-rendering-pass-not-a-lean-build",
        "residualSlotsRebuiltFromResidualRow": {str(s): residual[s] for s, _, _ in TARGETS},
        "briefingNamedPilotJsonPresent": compact["briefingPilotJsonExists"],
        "actualSelectedRecordSource": relative(DISCOVERY),
        "independentRecordChecks": checks,
        "allFourAccepted": True,
        "allSelectedCoefficientsAndExactExponentsOne": True,
        "allSelectedPrimesLocallyDistinct": True,
        "allSelectedRawCoordinatesLocallyDistinct": True,
        "rawDataAndDatumLiteralReplay": True,
        "retainedCoordinatesUsedByLeanProof": False,
        "finiteExponentsAggregateRequired": True,
        "forbiddenComputationUsed": False,
        "inputSourcesAndSha256": inputs,
    }
    artifacts = {SOURCE: text.encode("utf-8"), OUT / "targets.json": json_bytes(compact),
                 OUT / "validation.json": json_bytes(validation)}
    if args.check:
        for path, expected in artifacts.items():
            assert path.is_file(), f"missing replay artifact: {path}"
            assert path.read_bytes() == expected, f"replay mismatch: {path}"
    else:
        for path, payload in artifacts.items():
            path.write_bytes(payload)
    print(json.dumps({
        "status": "check-pass" if args.check else "generated",
        "source": relative(SOURCE), "sourceSha256": hashlib.sha256(artifacts[SOURCE]).hexdigest(),
        "lineCount": len(text.splitlines()),
        "targets": [{"slot": x["residualIndex"], "source": x["sourceRowTested"],
                     "certified": x["certifiedPosition"], "entries": x["rawCSR"]["entryCount"],
                     "selected": len(x["selectedDatumCoordinates"]),
                     "sign": x["normSign"]} for x in records],
        "briefingPilotJsonExists": compact["briefingPilotJsonExists"],
        "processCpuSeconds": time.process_time() - started_cpu,
        "wallSeconds": time.perf_counter() - started_wall,
    }, indent=2))


if __name__ == "__main__":
    main()
