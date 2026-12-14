-- Generated independently by scripts/non-scalar/generate_pilot_valuations.py; do not edit.
-- Generic RawKummer certificates for ordinary entries in actual signed rows 8 through 8.
-- Actual b and actual norm valuation are used; no TSV-derived membership assumption is made.
import NonScalar.GeneratedLookup.Pilot000020
import NonScalar.PrimeBridge
import NonScalar.RawArithmetic
import RawKummer

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.GeneratedPilotValuations.Rows008009

noncomputable section

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open Elkies28.K28CompactRoot Elkies28.K28RowSixteen
open Elkies28.NonScalar.PrimeBridge Elkies28.NonScalar.RawArithmetic

/-- Actual coefficients of RelationInput row 8; s = a*c1-b*k. -/
def row00008_a : ℤ := (-14791700787433)
def row00008_b : ℤ := 3

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -11256564466532669207770531747). -/
theorem row00008_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00008_a row00008_b) = (-18840199134113445222014664185099379061340138649989793212333414929393324441600000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00008_a, row00008_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Original 16, retained 16: p=31, rawRoot=3, actual exponent 2. -/
theorem row00008_00016_multiplicity : multiplicity (Elkies28.K28R000.datum001.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00008_a row00008_b}) = 2 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum001 ⟨16, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00008_a row00008_b
    (Or.inl (by norm_num [row00008_a]))
    (certOfDatum Elkies28.K28R000.datum001 ⟨16, by decide⟩)
  · change ¬ (31 : ℤ) ∣ row00008_b
    norm_num [row00008_b]
  · change (row00008_a : ZMod 31) + (row00008_b : ZMod 31) * (3 : ZMod 31) = 0
    norm_num [row00008_a, row00008_b]
    decide +kernel
  · rw [row00008_scaledNorm]
    change 31 ^ 2 ∣ ((-18840199134113445222014664185099379061340138649989793212333414929393324441600000000) : ℤ).natAbs
    norm_num
  · rw [row00008_scaledNorm]
    change ¬ 31 ^ (2 + 1) ∣ ((-18840199134113445222014664185099379061340138649989793212333414929393324441600000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00008_00016_pow_dvd : Elkies28.K28R000.datum001.primeIdeal.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00008_a row00008_b} := by
  rw [← row00008_00016_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00008_00016_pow_mem : scaledRaw row00008_a row00008_b ∈
    Elkies28.K28R000.datum001.primeIdeal.asIdeal ^ 2 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00008_00016_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 31. -/
theorem row00008_00016_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨16, by decide⟩).asIdeal.absNorm = 31 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00008_ordinaryPrime_00016]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum001 ⟨16, by decide⟩]
  exact primeOfCert_absNorm _

/-- Original 18, retained 18: p=41, rawRoot=19, actual exponent 1. -/
theorem row00008_00018_multiplicity : multiplicity (Elkies28.K28R000.datum003.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00008_a row00008_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum003 ⟨18, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00008_a row00008_b
    (Or.inl (by norm_num [row00008_a]))
    (certOfDatum Elkies28.K28R000.datum003 ⟨18, by decide⟩)
  · change ¬ (41 : ℤ) ∣ row00008_b
    norm_num [row00008_b]
  · change (row00008_a : ZMod 41) + (row00008_b : ZMod 41) * (19 : ZMod 41) = 0
    norm_num [row00008_a, row00008_b]
    decide +kernel
  · rw [row00008_scaledNorm]
    change 41 ^ 1 ∣ ((-18840199134113445222014664185099379061340138649989793212333414929393324441600000000) : ℤ).natAbs
    norm_num
  · rw [row00008_scaledNorm]
    change ¬ 41 ^ (1 + 1) ∣ ((-18840199134113445222014664185099379061340138649989793212333414929393324441600000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00008_00018_pow_dvd : Elkies28.K28R000.datum003.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00008_a row00008_b} := by
  rw [← row00008_00018_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00008_00018_pow_mem : scaledRaw row00008_a row00008_b ∈
    Elkies28.K28R000.datum003.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00008_00018_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 41. -/
theorem row00008_00018_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨18, by decide⟩).asIdeal.absNorm = 41 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00008_ordinaryPrime_00018]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum003 ⟨18, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00008_00018_mem : scaledRaw row00008_a row00008_b ∈ Elkies28.K28R000.datum003.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00008_00018_pow_mem

/-- Original 68, retained 68: p=311, rawRoot=243, actual exponent 1. -/
theorem row00008_00068_multiplicity : multiplicity (Elkies28.K28R000.datum053.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00008_a row00008_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum053 ⟨68, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00008_a row00008_b
    (Or.inl (by norm_num [row00008_a]))
    (certOfDatum Elkies28.K28R000.datum053 ⟨68, by decide⟩)
  · change ¬ (311 : ℤ) ∣ row00008_b
    norm_num [row00008_b]
  · change (row00008_a : ZMod 311) + (row00008_b : ZMod 311) * (243 : ZMod 311) = 0
    norm_num [row00008_a, row00008_b]
    decide +kernel
  · rw [row00008_scaledNorm]
    change 311 ^ 1 ∣ ((-18840199134113445222014664185099379061340138649989793212333414929393324441600000000) : ℤ).natAbs
    norm_num
  · rw [row00008_scaledNorm]
    change ¬ 311 ^ (1 + 1) ∣ ((-18840199134113445222014664185099379061340138649989793212333414929393324441600000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00008_00068_pow_dvd : Elkies28.K28R000.datum053.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00008_a row00008_b} := by
  rw [← row00008_00068_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00008_00068_pow_mem : scaledRaw row00008_a row00008_b ∈
    Elkies28.K28R000.datum053.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00008_00068_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 311. -/
theorem row00008_00068_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨68, by decide⟩).asIdeal.absNorm = 311 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00008_ordinaryPrime_00068]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum053 ⟨68, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00008_00068_mem : scaledRaw row00008_a row00008_b ∈ Elkies28.K28R000.datum053.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00008_00068_pow_mem

/-- Original 74, retained 74: p=347, rawRoot=101, actual exponent 1. -/
theorem row00008_00074_multiplicity : multiplicity (Elkies28.K28R000.datum059.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00008_a row00008_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum059 ⟨74, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00008_a row00008_b
    (Or.inl (by norm_num [row00008_a]))
    (certOfDatum Elkies28.K28R000.datum059 ⟨74, by decide⟩)
  · change ¬ (347 : ℤ) ∣ row00008_b
    norm_num [row00008_b]
  · change (row00008_a : ZMod 347) + (row00008_b : ZMod 347) * (101 : ZMod 347) = 0
    norm_num [row00008_a, row00008_b]
    decide +kernel
  · rw [row00008_scaledNorm]
    change 347 ^ 1 ∣ ((-18840199134113445222014664185099379061340138649989793212333414929393324441600000000) : ℤ).natAbs
    norm_num
  · rw [row00008_scaledNorm]
    change ¬ 347 ^ (1 + 1) ∣ ((-18840199134113445222014664185099379061340138649989793212333414929393324441600000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00008_00074_pow_dvd : Elkies28.K28R000.datum059.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00008_a row00008_b} := by
  rw [← row00008_00074_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00008_00074_pow_mem : scaledRaw row00008_a row00008_b ∈
    Elkies28.K28R000.datum059.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00008_00074_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 347. -/
theorem row00008_00074_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨74, by decide⟩).asIdeal.absNorm = 347 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00008_ordinaryPrime_00074]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum059 ⟨74, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00008_00074_mem : scaledRaw row00008_a row00008_b ∈ Elkies28.K28R000.datum059.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00008_00074_pow_mem

/-- Original 108, retained 108: p=557, rawRoot=67, actual exponent 1. -/
theorem row00008_00108_multiplicity : multiplicity (Elkies28.K28R000.datum093.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00008_a row00008_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum093 ⟨108, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00008_a row00008_b
    (Or.inl (by norm_num [row00008_a]))
    (certOfDatum Elkies28.K28R000.datum093 ⟨108, by decide⟩)
  · change ¬ (557 : ℤ) ∣ row00008_b
    norm_num [row00008_b]
  · change (row00008_a : ZMod 557) + (row00008_b : ZMod 557) * (67 : ZMod 557) = 0
    norm_num [row00008_a, row00008_b]
    decide +kernel
  · rw [row00008_scaledNorm]
    change 557 ^ 1 ∣ ((-18840199134113445222014664185099379061340138649989793212333414929393324441600000000) : ℤ).natAbs
    norm_num
  · rw [row00008_scaledNorm]
    change ¬ 557 ^ (1 + 1) ∣ ((-18840199134113445222014664185099379061340138649989793212333414929393324441600000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00008_00108_pow_dvd : Elkies28.K28R000.datum093.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00008_a row00008_b} := by
  rw [← row00008_00108_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00008_00108_pow_mem : scaledRaw row00008_a row00008_b ∈
    Elkies28.K28R000.datum093.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00008_00108_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 557. -/
theorem row00008_00108_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨108, by decide⟩).asIdeal.absNorm = 557 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00008_ordinaryPrime_00108]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum093 ⟨108, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00008_00108_mem : scaledRaw row00008_a row00008_b ∈ Elkies28.K28R000.datum093.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00008_00108_pow_mem

/-- Original 161, retained 161: p=827, rawRoot=270, actual exponent 1. -/
theorem row00008_00161_multiplicity : multiplicity (Elkies28.K28R000.datum146.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00008_a row00008_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum146 ⟨161, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00008_a row00008_b
    (Or.inl (by norm_num [row00008_a]))
    (certOfDatum Elkies28.K28R000.datum146 ⟨161, by decide⟩)
  · change ¬ (827 : ℤ) ∣ row00008_b
    norm_num [row00008_b]
  · change (row00008_a : ZMod 827) + (row00008_b : ZMod 827) * (270 : ZMod 827) = 0
    norm_num [row00008_a, row00008_b]
    decide +kernel
  · rw [row00008_scaledNorm]
    change 827 ^ 1 ∣ ((-18840199134113445222014664185099379061340138649989793212333414929393324441600000000) : ℤ).natAbs
    norm_num
  · rw [row00008_scaledNorm]
    change ¬ 827 ^ (1 + 1) ∣ ((-18840199134113445222014664185099379061340138649989793212333414929393324441600000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00008_00161_pow_dvd : Elkies28.K28R000.datum146.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00008_a row00008_b} := by
  rw [← row00008_00161_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00008_00161_pow_mem : scaledRaw row00008_a row00008_b ∈
    Elkies28.K28R000.datum146.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00008_00161_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 827. -/
theorem row00008_00161_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨161, by decide⟩).asIdeal.absNorm = 827 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00008_ordinaryPrime_00161]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum146 ⟨161, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00008_00161_mem : scaledRaw row00008_a row00008_b ∈ Elkies28.K28R000.datum146.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00008_00161_pow_mem

/-- Original 234, retained 234: p=1283, rawRoot=334, actual exponent 1. -/
theorem row00008_00234_multiplicity : multiplicity (Elkies28.K28R001.datum019.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00008_a row00008_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum019 ⟨234, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00008_a row00008_b
    (Or.inl (by norm_num [row00008_a]))
    (certOfDatum Elkies28.K28R001.datum019 ⟨234, by decide⟩)
  · change ¬ (1283 : ℤ) ∣ row00008_b
    norm_num [row00008_b]
  · change (row00008_a : ZMod 1283) + (row00008_b : ZMod 1283) * (334 : ZMod 1283) = 0
    norm_num [row00008_a, row00008_b]
    decide +kernel
  · rw [row00008_scaledNorm]
    change 1283 ^ 1 ∣ ((-18840199134113445222014664185099379061340138649989793212333414929393324441600000000) : ℤ).natAbs
    norm_num
  · rw [row00008_scaledNorm]
    change ¬ 1283 ^ (1 + 1) ∣ ((-18840199134113445222014664185099379061340138649989793212333414929393324441600000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00008_00234_pow_dvd : Elkies28.K28R001.datum019.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00008_a row00008_b} := by
  rw [← row00008_00234_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00008_00234_pow_mem : scaledRaw row00008_a row00008_b ∈
    Elkies28.K28R001.datum019.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00008_00234_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 1283. -/
theorem row00008_00234_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨234, by decide⟩).asIdeal.absNorm = 1283 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00008_ordinaryPrime_00234]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum019 ⟨234, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00008_00234_mem : scaledRaw row00008_a row00008_b ∈ Elkies28.K28R001.datum019.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00008_00234_pow_mem

/-- Original 1758, retained 1758: p=14969, rawRoot=10055, actual exponent 1. -/
theorem row00008_01758_multiplicity : multiplicity (Elkies28.K28R008.datum143.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00008_a row00008_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R008.datum143 ⟨1758, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00008_a row00008_b
    (Or.inl (by norm_num [row00008_a]))
    (certOfDatum Elkies28.K28R008.datum143 ⟨1758, by decide⟩)
  · change ¬ (14969 : ℤ) ∣ row00008_b
    norm_num [row00008_b]
  · change (row00008_a : ZMod 14969) + (row00008_b : ZMod 14969) * (10055 : ZMod 14969) = 0
    norm_num [row00008_a, row00008_b]
    decide +kernel
  · rw [row00008_scaledNorm]
    change 14969 ^ 1 ∣ ((-18840199134113445222014664185099379061340138649989793212333414929393324441600000000) : ℤ).natAbs
    norm_num
  · rw [row00008_scaledNorm]
    change ¬ 14969 ^ (1 + 1) ∣ ((-18840199134113445222014664185099379061340138649989793212333414929393324441600000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00008_01758_pow_dvd : Elkies28.K28R008.datum143.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00008_a row00008_b} := by
  rw [← row00008_01758_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00008_01758_pow_mem : scaledRaw row00008_a row00008_b ∈
    Elkies28.K28R008.datum143.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00008_01758_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 14969. -/
theorem row00008_01758_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨1758, by decide⟩).asIdeal.absNorm = 14969 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00008_ordinaryPrime_01758]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R008.datum143 ⟨1758, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00008_01758_mem : scaledRaw row00008_a row00008_b ∈ Elkies28.K28R008.datum143.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00008_01758_pow_mem

/-- Original 2956, retained 2956: p=27299, rawRoot=11807, actual exponent 1. -/
theorem row00008_02956_multiplicity : multiplicity (Elkies28.K28R014.datum141.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00008_a row00008_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R014.datum141 ⟨2956, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00008_a row00008_b
    (Or.inl (by norm_num [row00008_a]))
    (certOfDatum Elkies28.K28R014.datum141 ⟨2956, by decide⟩)
  · change ¬ (27299 : ℤ) ∣ row00008_b
    norm_num [row00008_b]
  · change (row00008_a : ZMod 27299) + (row00008_b : ZMod 27299) * (11807 : ZMod 27299) = 0
    norm_num [row00008_a, row00008_b]
    decide +kernel
  · rw [row00008_scaledNorm]
    change 27299 ^ 1 ∣ ((-18840199134113445222014664185099379061340138649989793212333414929393324441600000000) : ℤ).natAbs
    norm_num
  · rw [row00008_scaledNorm]
    change ¬ 27299 ^ (1 + 1) ∣ ((-18840199134113445222014664185099379061340138649989793212333414929393324441600000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00008_02956_pow_dvd : Elkies28.K28R014.datum141.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00008_a row00008_b} := by
  rw [← row00008_02956_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00008_02956_pow_mem : scaledRaw row00008_a row00008_b ∈
    Elkies28.K28R014.datum141.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00008_02956_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 27299. -/
theorem row00008_02956_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨2956, by decide⟩).asIdeal.absNorm = 27299 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00008_ordinaryPrime_02956]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R014.datum141 ⟨2956, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00008_02956_mem : scaledRaw row00008_a row00008_b ∈ Elkies28.K28R014.datum141.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00008_02956_pow_mem

/-- Original 10560, retained 10560: p=111731, rawRoot=58371, actual exponent 1. -/
theorem row00008_10560_multiplicity : multiplicity (Elkies28.K28R052.datum143.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00008_a row00008_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R052.datum143 ⟨10560, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00008_a row00008_b
    (Or.inl (by norm_num [row00008_a]))
    (certOfDatum Elkies28.K28R052.datum143 ⟨10560, by decide⟩)
  · change ¬ (111731 : ℤ) ∣ row00008_b
    norm_num [row00008_b]
  · change (row00008_a : ZMod 111731) + (row00008_b : ZMod 111731) * (58371 : ZMod 111731) = 0
    norm_num [row00008_a, row00008_b]
    decide +kernel
  · rw [row00008_scaledNorm]
    change 111731 ^ 1 ∣ ((-18840199134113445222014664185099379061340138649989793212333414929393324441600000000) : ℤ).natAbs
    norm_num
  · rw [row00008_scaledNorm]
    change ¬ 111731 ^ (1 + 1) ∣ ((-18840199134113445222014664185099379061340138649989793212333414929393324441600000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00008_10560_pow_dvd : Elkies28.K28R052.datum143.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00008_a row00008_b} := by
  rw [← row00008_10560_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00008_10560_pow_mem : scaledRaw row00008_a row00008_b ∈
    Elkies28.K28R052.datum143.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00008_10560_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 111731. -/
theorem row00008_10560_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨10560, by decide⟩).asIdeal.absNorm = 111731 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00008_ordinaryPrime_10560]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R052.datum143 ⟨10560, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00008_10560_mem : scaledRaw row00008_a row00008_b ∈ Elkies28.K28R052.datum143.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00008_10560_pow_mem

/-- Original 10782, retained 10782: p=114371, rawRoot=104049, actual exponent 1. -/
theorem row00008_10782_multiplicity : multiplicity (Elkies28.K28R053.datum165.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00008_a row00008_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R053.datum165 ⟨10782, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00008_a row00008_b
    (Or.inl (by norm_num [row00008_a]))
    (certOfDatum Elkies28.K28R053.datum165 ⟨10782, by decide⟩)
  · change ¬ (114371 : ℤ) ∣ row00008_b
    norm_num [row00008_b]
  · change (row00008_a : ZMod 114371) + (row00008_b : ZMod 114371) * (104049 : ZMod 114371) = 0
    norm_num [row00008_a, row00008_b]
    decide +kernel
  · rw [row00008_scaledNorm]
    change 114371 ^ 1 ∣ ((-18840199134113445222014664185099379061340138649989793212333414929393324441600000000) : ℤ).natAbs
    norm_num
  · rw [row00008_scaledNorm]
    change ¬ 114371 ^ (1 + 1) ∣ ((-18840199134113445222014664185099379061340138649989793212333414929393324441600000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00008_10782_pow_dvd : Elkies28.K28R053.datum165.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00008_a row00008_b} := by
  rw [← row00008_10782_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00008_10782_pow_mem : scaledRaw row00008_a row00008_b ∈
    Elkies28.K28R053.datum165.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00008_10782_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 114371. -/
theorem row00008_10782_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨10782, by decide⟩).asIdeal.absNorm = 114371 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00008_ordinaryPrime_10782]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R053.datum165 ⟨10782, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00008_10782_mem : scaledRaw row00008_a row00008_b ∈ Elkies28.K28R053.datum165.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00008_10782_pow_mem

/-- Original 14080, retained 14080: p=151969, rawRoot=147724, actual exponent 1. -/
theorem row00008_14080_multiplicity : multiplicity (Elkies28.K28R070.datum063.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00008_a row00008_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R070.datum063 ⟨14080, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00008_a row00008_b
    (Or.inl (by norm_num [row00008_a]))
    (certOfDatum Elkies28.K28R070.datum063 ⟨14080, by decide⟩)
  · change ¬ (151969 : ℤ) ∣ row00008_b
    norm_num [row00008_b]
  · change (row00008_a : ZMod 151969) + (row00008_b : ZMod 151969) * (147724 : ZMod 151969) = 0
    norm_num [row00008_a, row00008_b]
    decide +kernel
  · rw [row00008_scaledNorm]
    change 151969 ^ 1 ∣ ((-18840199134113445222014664185099379061340138649989793212333414929393324441600000000) : ℤ).natAbs
    norm_num
  · rw [row00008_scaledNorm]
    change ¬ 151969 ^ (1 + 1) ∣ ((-18840199134113445222014664185099379061340138649989793212333414929393324441600000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00008_14080_pow_dvd : Elkies28.K28R070.datum063.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00008_a row00008_b} := by
  rw [← row00008_14080_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00008_14080_pow_mem : scaledRaw row00008_a row00008_b ∈
    Elkies28.K28R070.datum063.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00008_14080_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 151969. -/
theorem row00008_14080_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨14080, by decide⟩).asIdeal.absNorm = 151969 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00008_ordinaryPrime_14080]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R070.datum063 ⟨14080, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00008_14080_mem : scaledRaw row00008_a row00008_b ∈ Elkies28.K28R070.datum063.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00008_14080_pow_mem

/-- Original 22457, retained 22457: p=255133, rawRoot=175792, actual exponent 1. -/
theorem row00008_22457_multiplicity : multiplicity (Elkies28.K28Q012.datum240.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00008_a row00008_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q012.datum240 ⟨22457, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00008_a row00008_b
    (Or.inl (by norm_num [row00008_a]))
    (certOfDatum Elkies28.K28Q012.datum240 ⟨22457, by decide⟩)
  · change ¬ (255133 : ℤ) ∣ row00008_b
    norm_num [row00008_b]
  · change (row00008_a : ZMod 255133) + (row00008_b : ZMod 255133) * (175792 : ZMod 255133) = 0
    norm_num [row00008_a, row00008_b]
    decide +kernel
  · rw [row00008_scaledNorm]
    change 255133 ^ 1 ∣ ((-18840199134113445222014664185099379061340138649989793212333414929393324441600000000) : ℤ).natAbs
    norm_num
  · rw [row00008_scaledNorm]
    change ¬ 255133 ^ (1 + 1) ∣ ((-18840199134113445222014664185099379061340138649989793212333414929393324441600000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00008_22457_pow_dvd : Elkies28.K28Q012.datum240.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00008_a row00008_b} := by
  rw [← row00008_22457_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00008_22457_pow_mem : scaledRaw row00008_a row00008_b ∈
    Elkies28.K28Q012.datum240.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00008_22457_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 255133. -/
theorem row00008_22457_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨22457, by decide⟩).asIdeal.absNorm = 255133 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00008_ordinaryPrime_22457]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q012.datum240 ⟨22457, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00008_22457_mem : scaledRaw row00008_a row00008_b ∈ Elkies28.K28Q012.datum240.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00008_22457_pow_mem

/-- Original 30822, retained 30822: p=361357, rawRoot=145490, actual exponent 1. -/
theorem row00008_30822_multiplicity : multiplicity (Elkies28.K28Q033.datum205.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00008_a row00008_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q033.datum205 ⟨30822, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00008_a row00008_b
    (Or.inl (by norm_num [row00008_a]))
    (certOfDatum Elkies28.K28Q033.datum205 ⟨30822, by decide⟩)
  · change ¬ (361357 : ℤ) ∣ row00008_b
    norm_num [row00008_b]
  · change (row00008_a : ZMod 361357) + (row00008_b : ZMod 361357) * (145490 : ZMod 361357) = 0
    norm_num [row00008_a, row00008_b]
    decide +kernel
  · rw [row00008_scaledNorm]
    change 361357 ^ 1 ∣ ((-18840199134113445222014664185099379061340138649989793212333414929393324441600000000) : ℤ).natAbs
    norm_num
  · rw [row00008_scaledNorm]
    change ¬ 361357 ^ (1 + 1) ∣ ((-18840199134113445222014664185099379061340138649989793212333414929393324441600000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00008_30822_pow_dvd : Elkies28.K28Q033.datum205.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00008_a row00008_b} := by
  rw [← row00008_30822_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00008_30822_pow_mem : scaledRaw row00008_a row00008_b ∈
    Elkies28.K28Q033.datum205.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00008_30822_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 361357. -/
theorem row00008_30822_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨30822, by decide⟩).asIdeal.absNorm = 361357 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00008_ordinaryPrime_30822]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q033.datum205 ⟨30822, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00008_30822_mem : scaledRaw row00008_a row00008_b ∈ Elkies28.K28Q033.datum205.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00008_30822_pow_mem

end
end Elkies28.NonScalar.GeneratedPilotValuations.Rows008009
