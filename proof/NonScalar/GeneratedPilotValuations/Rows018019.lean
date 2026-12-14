-- Generated independently by scripts/non-scalar/generate_pilot_valuations.py; do not edit.
-- Generic RawKummer certificates for ordinary entries in actual signed rows 18 through 18.
-- Actual b and actual norm valuation are used; no TSV-derived membership assumption is made.
import NonScalar.GeneratedLookup.Pilot000020
import NonScalar.PrimeBridge
import NonScalar.RawArithmetic
import RawKummer

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.GeneratedPilotValuations.Rows018019

noncomputable section

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open Elkies28.K28CompactRoot Elkies28.K28RowSixteen
open Elkies28.NonScalar.PrimeBridge Elkies28.NonScalar.RawArithmetic

/-- Actual coefficients of RelationInput row 18; s = a*c1-b*k. -/
def row00018_a : ℤ := (-14787281972213)
def row00018_b : ℤ := 1

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -4383245876172013578879713249). -/
theorem row00018_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00018_a row00018_b) = (-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00018_a, row00018_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Original 17, retained 17: p=41, rawRoot=17, actual exponent 1. -/
theorem row00018_00017_multiplicity : multiplicity (Elkies28.K28R000.datum002.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00018_a row00018_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum002 ⟨17, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00018_a row00018_b
    (Or.inl (by norm_num [row00018_a]))
    (certOfDatum Elkies28.K28R000.datum002 ⟨17, by decide⟩)
  · change ¬ (41 : ℤ) ∣ row00018_b
    norm_num [row00018_b]
  · change (row00018_a : ZMod 41) + (row00018_b : ZMod 41) * (17 : ZMod 41) = 0
    norm_num [row00018_a, row00018_b]
    decide +kernel
  · rw [row00018_scaledNorm]
    change 41 ^ 1 ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num
  · rw [row00018_scaledNorm]
    change ¬ 41 ^ (1 + 1) ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00018_00017_pow_dvd : Elkies28.K28R000.datum002.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00018_a row00018_b} := by
  rw [← row00018_00017_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00018_00017_pow_mem : scaledRaw row00018_a row00018_b ∈
    Elkies28.K28R000.datum002.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00018_00017_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 41. -/
theorem row00018_00017_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨17, by decide⟩).asIdeal.absNorm = 41 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00018_ordinaryPrime_00017]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum002 ⟨17, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00018_00017_mem : scaledRaw row00018_a row00018_b ∈ Elkies28.K28R000.datum002.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00018_00017_pow_mem

/-- Original 169, retained 169: p=907, rawRoot=347, actual exponent 1. -/
theorem row00018_00169_multiplicity : multiplicity (Elkies28.K28R000.datum154.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00018_a row00018_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum154 ⟨169, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00018_a row00018_b
    (Or.inl (by norm_num [row00018_a]))
    (certOfDatum Elkies28.K28R000.datum154 ⟨169, by decide⟩)
  · change ¬ (907 : ℤ) ∣ row00018_b
    norm_num [row00018_b]
  · change (row00018_a : ZMod 907) + (row00018_b : ZMod 907) * (347 : ZMod 907) = 0
    norm_num [row00018_a, row00018_b]
    decide +kernel
  · rw [row00018_scaledNorm]
    change 907 ^ 1 ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num
  · rw [row00018_scaledNorm]
    change ¬ 907 ^ (1 + 1) ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00018_00169_pow_dvd : Elkies28.K28R000.datum154.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00018_a row00018_b} := by
  rw [← row00018_00169_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00018_00169_pow_mem : scaledRaw row00018_a row00018_b ∈
    Elkies28.K28R000.datum154.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00018_00169_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 907. -/
theorem row00018_00169_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨169, by decide⟩).asIdeal.absNorm = 907 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00018_ordinaryPrime_00169]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum154 ⟨169, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00018_00169_mem : scaledRaw row00018_a row00018_b ∈ Elkies28.K28R000.datum154.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00018_00169_pow_mem

/-- Original 235, retained 235: p=1283, rawRoot=723, actual exponent 1. -/
theorem row00018_00235_multiplicity : multiplicity (Elkies28.K28R001.datum020.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00018_a row00018_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum020 ⟨235, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00018_a row00018_b
    (Or.inl (by norm_num [row00018_a]))
    (certOfDatum Elkies28.K28R001.datum020 ⟨235, by decide⟩)
  · change ¬ (1283 : ℤ) ∣ row00018_b
    norm_num [row00018_b]
  · change (row00018_a : ZMod 1283) + (row00018_b : ZMod 1283) * (723 : ZMod 1283) = 0
    norm_num [row00018_a, row00018_b]
    decide +kernel
  · rw [row00018_scaledNorm]
    change 1283 ^ 1 ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num
  · rw [row00018_scaledNorm]
    change ¬ 1283 ^ (1 + 1) ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00018_00235_pow_dvd : Elkies28.K28R001.datum020.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00018_a row00018_b} := by
  rw [← row00018_00235_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00018_00235_pow_mem : scaledRaw row00018_a row00018_b ∈
    Elkies28.K28R001.datum020.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00018_00235_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 1283. -/
theorem row00018_00235_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨235, by decide⟩).asIdeal.absNorm = 1283 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00018_ordinaryPrime_00235]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum020 ⟨235, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00018_00235_mem : scaledRaw row00018_a row00018_b ∈ Elkies28.K28R001.datum020.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00018_00235_pow_mem

/-- Original 240, retained 240: p=1301, rawRoot=1073, actual exponent 1. -/
theorem row00018_00240_multiplicity : multiplicity (Elkies28.K28R001.datum025.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00018_a row00018_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum025 ⟨240, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00018_a row00018_b
    (Or.inl (by norm_num [row00018_a]))
    (certOfDatum Elkies28.K28R001.datum025 ⟨240, by decide⟩)
  · change ¬ (1301 : ℤ) ∣ row00018_b
    norm_num [row00018_b]
  · change (row00018_a : ZMod 1301) + (row00018_b : ZMod 1301) * (1073 : ZMod 1301) = 0
    norm_num [row00018_a, row00018_b]
    decide +kernel
  · rw [row00018_scaledNorm]
    change 1301 ^ 1 ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num
  · rw [row00018_scaledNorm]
    change ¬ 1301 ^ (1 + 1) ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00018_00240_pow_dvd : Elkies28.K28R001.datum025.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00018_a row00018_b} := by
  rw [← row00018_00240_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00018_00240_pow_mem : scaledRaw row00018_a row00018_b ∈
    Elkies28.K28R001.datum025.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00018_00240_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 1301. -/
theorem row00018_00240_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨240, by decide⟩).asIdeal.absNorm = 1301 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00018_ordinaryPrime_00240]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum025 ⟨240, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00018_00240_mem : scaledRaw row00018_a row00018_b ∈ Elkies28.K28R001.datum025.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00018_00240_pow_mem

/-- Original 1760, retained 1760: p=15061, rawRoot=13895, actual exponent 1. -/
theorem row00018_01760_multiplicity : multiplicity (Elkies28.K28R008.datum145.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00018_a row00018_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R008.datum145 ⟨1760, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00018_a row00018_b
    (Or.inl (by norm_num [row00018_a]))
    (certOfDatum Elkies28.K28R008.datum145 ⟨1760, by decide⟩)
  · change ¬ (15061 : ℤ) ∣ row00018_b
    norm_num [row00018_b]
  · change (row00018_a : ZMod 15061) + (row00018_b : ZMod 15061) * (13895 : ZMod 15061) = 0
    norm_num [row00018_a, row00018_b]
    decide +kernel
  · rw [row00018_scaledNorm]
    change 15061 ^ 1 ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num
  · rw [row00018_scaledNorm]
    change ¬ 15061 ^ (1 + 1) ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00018_01760_pow_dvd : Elkies28.K28R008.datum145.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00018_a row00018_b} := by
  rw [← row00018_01760_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00018_01760_pow_mem : scaledRaw row00018_a row00018_b ∈
    Elkies28.K28R008.datum145.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00018_01760_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 15061. -/
theorem row00018_01760_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨1760, by decide⟩).asIdeal.absNorm = 15061 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00018_ordinaryPrime_01760]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R008.datum145 ⟨1760, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00018_01760_mem : scaledRaw row00018_a row00018_b ∈ Elkies28.K28R008.datum145.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00018_01760_pow_mem

/-- Original 1907, retained 1907: p=16529, rawRoot=8256, actual exponent 1. -/
theorem row00018_01907_multiplicity : multiplicity (Elkies28.K28R009.datum092.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00018_a row00018_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R009.datum092 ⟨1907, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00018_a row00018_b
    (Or.inl (by norm_num [row00018_a]))
    (certOfDatum Elkies28.K28R009.datum092 ⟨1907, by decide⟩)
  · change ¬ (16529 : ℤ) ∣ row00018_b
    norm_num [row00018_b]
  · change (row00018_a : ZMod 16529) + (row00018_b : ZMod 16529) * (8256 : ZMod 16529) = 0
    norm_num [row00018_a, row00018_b]
    decide +kernel
  · rw [row00018_scaledNorm]
    change 16529 ^ 1 ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num
  · rw [row00018_scaledNorm]
    change ¬ 16529 ^ (1 + 1) ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00018_01907_pow_dvd : Elkies28.K28R009.datum092.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00018_a row00018_b} := by
  rw [← row00018_01907_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00018_01907_pow_mem : scaledRaw row00018_a row00018_b ∈
    Elkies28.K28R009.datum092.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00018_01907_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 16529. -/
theorem row00018_01907_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨1907, by decide⟩).asIdeal.absNorm = 16529 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00018_ordinaryPrime_01907]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R009.datum092 ⟨1907, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00018_01907_mem : scaledRaw row00018_a row00018_b ∈ Elkies28.K28R009.datum092.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00018_01907_pow_mem

/-- Original 5692, retained 5692: p=56783, rawRoot=9834, actual exponent 1. -/
theorem row00018_05692_multiplicity : multiplicity (Elkies28.K28R028.datum075.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00018_a row00018_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R028.datum075 ⟨5692, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00018_a row00018_b
    (Or.inl (by norm_num [row00018_a]))
    (certOfDatum Elkies28.K28R028.datum075 ⟨5692, by decide⟩)
  · change ¬ (56783 : ℤ) ∣ row00018_b
    norm_num [row00018_b]
  · change (row00018_a : ZMod 56783) + (row00018_b : ZMod 56783) * (9834 : ZMod 56783) = 0
    norm_num [row00018_a, row00018_b]
    decide +kernel
  · rw [row00018_scaledNorm]
    change 56783 ^ 1 ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num
  · rw [row00018_scaledNorm]
    change ¬ 56783 ^ (1 + 1) ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00018_05692_pow_dvd : Elkies28.K28R028.datum075.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00018_a row00018_b} := by
  rw [← row00018_05692_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00018_05692_pow_mem : scaledRaw row00018_a row00018_b ∈
    Elkies28.K28R028.datum075.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00018_05692_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 56783. -/
theorem row00018_05692_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨5692, by decide⟩).asIdeal.absNorm = 56783 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00018_ordinaryPrime_05692]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R028.datum075 ⟨5692, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00018_05692_mem : scaledRaw row00018_a row00018_b ∈ Elkies28.K28R028.datum075.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00018_05692_pow_mem

/-- Original 13679, retained 13679: p=147613, rawRoot=17631, actual exponent 1. -/
theorem row00018_13679_multiplicity : multiplicity (Elkies28.K28R068.datum062.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00018_a row00018_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R068.datum062 ⟨13679, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00018_a row00018_b
    (Or.inl (by norm_num [row00018_a]))
    (certOfDatum Elkies28.K28R068.datum062 ⟨13679, by decide⟩)
  · change ¬ (147613 : ℤ) ∣ row00018_b
    norm_num [row00018_b]
  · change (row00018_a : ZMod 147613) + (row00018_b : ZMod 147613) * (17631 : ZMod 147613) = 0
    norm_num [row00018_a, row00018_b]
    decide +kernel
  · rw [row00018_scaledNorm]
    change 147613 ^ 1 ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num
  · rw [row00018_scaledNorm]
    change ¬ 147613 ^ (1 + 1) ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00018_13679_pow_dvd : Elkies28.K28R068.datum062.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00018_a row00018_b} := by
  rw [← row00018_13679_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00018_13679_pow_mem : scaledRaw row00018_a row00018_b ∈
    Elkies28.K28R068.datum062.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00018_13679_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 147613. -/
theorem row00018_13679_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨13679, by decide⟩).asIdeal.absNorm = 147613 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00018_ordinaryPrime_13679]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R068.datum062 ⟨13679, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00018_13679_mem : scaledRaw row00018_a row00018_b ∈ Elkies28.K28R068.datum062.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00018_13679_pow_mem

/-- Original 24538, retained 24538: p=281381, rawRoot=216569, actual exponent 1. -/
theorem row00018_24538_multiplicity : multiplicity (Elkies28.K28Q017.datum321.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00018_a row00018_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q017.datum321 ⟨24538, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00018_a row00018_b
    (Or.inl (by norm_num [row00018_a]))
    (certOfDatum Elkies28.K28Q017.datum321 ⟨24538, by decide⟩)
  · change ¬ (281381 : ℤ) ∣ row00018_b
    norm_num [row00018_b]
  · change (row00018_a : ZMod 281381) + (row00018_b : ZMod 281381) * (216569 : ZMod 281381) = 0
    norm_num [row00018_a, row00018_b]
    decide +kernel
  · rw [row00018_scaledNorm]
    change 281381 ^ 1 ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num
  · rw [row00018_scaledNorm]
    change ¬ 281381 ^ (1 + 1) ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00018_24538_pow_dvd : Elkies28.K28Q017.datum321.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00018_a row00018_b} := by
  rw [← row00018_24538_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00018_24538_pow_mem : scaledRaw row00018_a row00018_b ∈
    Elkies28.K28Q017.datum321.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00018_24538_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 281381. -/
theorem row00018_24538_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨24538, by decide⟩).asIdeal.absNorm = 281381 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00018_ordinaryPrime_24538]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q017.datum321 ⟨24538, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00018_24538_mem : scaledRaw row00018_a row00018_b ∈ Elkies28.K28Q017.datum321.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00018_24538_pow_mem

/-- Original 51309, retained 51300: p=631409, rawRoot=159531, actual exponent 1. -/
theorem row00018_51300_multiplicity : multiplicity (Elkies28.K28Z003.datum892.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00018_a row00018_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z003.datum892 ⟨51309, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00018_a row00018_b
    (Or.inl (by norm_num [row00018_a]))
    (certOfDatum Elkies28.K28Z003.datum892 ⟨51309, by decide⟩)
  · change ¬ (631409 : ℤ) ∣ row00018_b
    norm_num [row00018_b]
  · change (row00018_a : ZMod 631409) + (row00018_b : ZMod 631409) * (159531 : ZMod 631409) = 0
    norm_num [row00018_a, row00018_b]
    decide +kernel
  · rw [row00018_scaledNorm]
    change 631409 ^ 1 ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num
  · rw [row00018_scaledNorm]
    change ¬ 631409 ^ (1 + 1) ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00018_51300_pow_dvd : Elkies28.K28Z003.datum892.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00018_a row00018_b} := by
  rw [← row00018_51300_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00018_51300_pow_mem : scaledRaw row00018_a row00018_b ∈
    Elkies28.K28Z003.datum892.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00018_51300_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 631409. -/
theorem row00018_51300_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨51300, by decide⟩).asIdeal.absNorm = 631409 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00018_ordinaryPrime_51300]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z003.datum892 ⟨51309, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00018_51300_mem : scaledRaw row00018_a row00018_b ∈ Elkies28.K28Z003.datum892.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00018_51300_pow_mem

/-- Original 56185, retained 56168: p=697457, rawRoot=223286, actual exponent 1. -/
theorem row00018_56168_multiplicity : multiplicity (Elkies28.K28Z008.datum768.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00018_a row00018_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z008.datum768 ⟨56185, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00018_a row00018_b
    (Or.inl (by norm_num [row00018_a]))
    (certOfDatum Elkies28.K28Z008.datum768 ⟨56185, by decide⟩)
  · change ¬ (697457 : ℤ) ∣ row00018_b
    norm_num [row00018_b]
  · change (row00018_a : ZMod 697457) + (row00018_b : ZMod 697457) * (223286 : ZMod 697457) = 0
    norm_num [row00018_a, row00018_b]
    decide +kernel
  · rw [row00018_scaledNorm]
    change 697457 ^ 1 ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num
  · rw [row00018_scaledNorm]
    change ¬ 697457 ^ (1 + 1) ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00018_56168_pow_dvd : Elkies28.K28Z008.datum768.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00018_a row00018_b} := by
  rw [← row00018_56168_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00018_56168_pow_mem : scaledRaw row00018_a row00018_b ∈
    Elkies28.K28Z008.datum768.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00018_56168_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 697457. -/
theorem row00018_56168_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨56168, by decide⟩).asIdeal.absNorm = 697457 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00018_ordinaryPrime_56168]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z008.datum768 ⟨56185, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00018_56168_mem : scaledRaw row00018_a row00018_b ∈ Elkies28.K28Z008.datum768.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00018_56168_pow_mem

/-- Original 84076, retained 83880: p=1077793, rawRoot=812761, actual exponent 1. -/
theorem row00018_83880_multiplicity : multiplicity (Elkies28.K28Z036.datum659.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00018_a row00018_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z036.datum659 ⟨84076, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00018_a row00018_b
    (Or.inl (by norm_num [row00018_a]))
    (certOfDatum Elkies28.K28Z036.datum659 ⟨84076, by decide⟩)
  · change ¬ (1077793 : ℤ) ∣ row00018_b
    norm_num [row00018_b]
  · change (row00018_a : ZMod 1077793) + (row00018_b : ZMod 1077793) * (812761 : ZMod 1077793) = 0
    norm_num [row00018_a, row00018_b]
    decide +kernel
  · rw [row00018_scaledNorm]
    change 1077793 ^ 1 ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num
  · rw [row00018_scaledNorm]
    change ¬ 1077793 ^ (1 + 1) ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00018_83880_pow_dvd : Elkies28.K28Z036.datum659.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00018_a row00018_b} := by
  rw [← row00018_83880_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00018_83880_pow_mem : scaledRaw row00018_a row00018_b ∈
    Elkies28.K28Z036.datum659.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00018_83880_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 1077793. -/
theorem row00018_83880_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨83880, by decide⟩).asIdeal.absNorm = 1077793 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00018_ordinaryPrime_83880]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z036.datum659 ⟨84076, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00018_83880_mem : scaledRaw row00018_a row00018_b ∈ Elkies28.K28Z036.datum659.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00018_83880_pow_mem

end
end Elkies28.NonScalar.GeneratedPilotValuations.Rows018019
