-- Generated independently by scripts/non-scalar/generate_pilot_valuations.py; do not edit.
-- Generic RawKummer certificates for ordinary entries in actual signed rows 15 through 15.
-- Actual b and actual norm valuation are used; no TSV-derived membership assumption is made.
import NonScalar.GeneratedLookup.Pilot000020
import NonScalar.PrimeBridge
import NonScalar.RawArithmetic
import RawKummer

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.GeneratedPilotValuations.Rows015016

noncomputable section

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open Elkies28.K28CompactRoot Elkies28.K28RowSixteen
open Elkies28.NonScalar.PrimeBridge Elkies28.NonScalar.RawArithmetic

/-- Actual coefficients of RelationInput row 15; s = a*c1-b*k. -/
def row00015_a : ℤ := (-14788945354626)
def row00015_b : ℤ := 1

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -4383352371115770092576097249). -/
theorem row00015_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00015_a row00015_b) = (-9574374375133178164797963298384116289384097559160510958728652964976697180160000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00015_a, row00015_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Original 22, retained 22: p=59, rawRoot=22, actual exponent 1. -/
theorem row00015_00022_multiplicity : multiplicity (Elkies28.K28R000.datum007.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00015_a row00015_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum007 ⟨22, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00015_a row00015_b
    (Or.inl (by norm_num [row00015_a]))
    (certOfDatum Elkies28.K28R000.datum007 ⟨22, by decide⟩)
  · change ¬ (59 : ℤ) ∣ row00015_b
    norm_num [row00015_b]
  · change (row00015_a : ZMod 59) + (row00015_b : ZMod 59) * (22 : ZMod 59) = 0
    norm_num [row00015_a, row00015_b]
    decide +kernel
  · rw [row00015_scaledNorm]
    change 59 ^ 1 ∣ ((-9574374375133178164797963298384116289384097559160510958728652964976697180160000000) : ℤ).natAbs
    norm_num
  · rw [row00015_scaledNorm]
    change ¬ 59 ^ (1 + 1) ∣ ((-9574374375133178164797963298384116289384097559160510958728652964976697180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00015_00022_pow_dvd : Elkies28.K28R000.datum007.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00015_a row00015_b} := by
  rw [← row00015_00022_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00015_00022_pow_mem : scaledRaw row00015_a row00015_b ∈
    Elkies28.K28R000.datum007.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00015_00022_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 59. -/
theorem row00015_00022_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨22, by decide⟩).asIdeal.absNorm = 59 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00015_ordinaryPrime_00022]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum007 ⟨22, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00015_00022_mem : scaledRaw row00015_a row00015_b ∈ Elkies28.K28R000.datum007.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00015_00022_pow_mem

/-- Original 42, retained 42: p=157, rawRoot=93, actual exponent 1. -/
theorem row00015_00042_multiplicity : multiplicity (Elkies28.K28R000.datum027.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00015_a row00015_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum027 ⟨42, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00015_a row00015_b
    (Or.inl (by norm_num [row00015_a]))
    (certOfDatum Elkies28.K28R000.datum027 ⟨42, by decide⟩)
  · change ¬ (157 : ℤ) ∣ row00015_b
    norm_num [row00015_b]
  · change (row00015_a : ZMod 157) + (row00015_b : ZMod 157) * (93 : ZMod 157) = 0
    norm_num [row00015_a, row00015_b]
    decide +kernel
  · rw [row00015_scaledNorm]
    change 157 ^ 1 ∣ ((-9574374375133178164797963298384116289384097559160510958728652964976697180160000000) : ℤ).natAbs
    norm_num
  · rw [row00015_scaledNorm]
    change ¬ 157 ^ (1 + 1) ∣ ((-9574374375133178164797963298384116289384097559160510958728652964976697180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00015_00042_pow_dvd : Elkies28.K28R000.datum027.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00015_a row00015_b} := by
  rw [← row00015_00042_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00015_00042_pow_mem : scaledRaw row00015_a row00015_b ∈
    Elkies28.K28R000.datum027.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00015_00042_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 157. -/
theorem row00015_00042_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨42, by decide⟩).asIdeal.absNorm = 157 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00015_ordinaryPrime_00042]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum027 ⟨42, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00015_00042_mem : scaledRaw row00015_a row00015_b ∈ Elkies28.K28R000.datum027.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00015_00042_pow_mem

/-- Original 57, retained 57: p=257, rawRoot=205, actual exponent 1. -/
theorem row00015_00057_multiplicity : multiplicity (Elkies28.K28R000.datum042.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00015_a row00015_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum042 ⟨57, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00015_a row00015_b
    (Or.inl (by norm_num [row00015_a]))
    (certOfDatum Elkies28.K28R000.datum042 ⟨57, by decide⟩)
  · change ¬ (257 : ℤ) ∣ row00015_b
    norm_num [row00015_b]
  · change (row00015_a : ZMod 257) + (row00015_b : ZMod 257) * (205 : ZMod 257) = 0
    norm_num [row00015_a, row00015_b]
    decide +kernel
  · rw [row00015_scaledNorm]
    change 257 ^ 1 ∣ ((-9574374375133178164797963298384116289384097559160510958728652964976697180160000000) : ℤ).natAbs
    norm_num
  · rw [row00015_scaledNorm]
    change ¬ 257 ^ (1 + 1) ∣ ((-9574374375133178164797963298384116289384097559160510958728652964976697180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00015_00057_pow_dvd : Elkies28.K28R000.datum042.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00015_a row00015_b} := by
  rw [← row00015_00057_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00015_00057_pow_mem : scaledRaw row00015_a row00015_b ∈
    Elkies28.K28R000.datum042.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00015_00057_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 257. -/
theorem row00015_00057_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨57, by decide⟩).asIdeal.absNorm = 257 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00015_ordinaryPrime_00057]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum042 ⟨57, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00015_00057_mem : scaledRaw row00015_a row00015_b ∈ Elkies28.K28R000.datum042.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00015_00057_pow_mem

/-- Original 68, retained 68: p=311, rawRoot=243, actual exponent 1. -/
theorem row00015_00068_multiplicity : multiplicity (Elkies28.K28R000.datum053.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00015_a row00015_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum053 ⟨68, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00015_a row00015_b
    (Or.inl (by norm_num [row00015_a]))
    (certOfDatum Elkies28.K28R000.datum053 ⟨68, by decide⟩)
  · change ¬ (311 : ℤ) ∣ row00015_b
    norm_num [row00015_b]
  · change (row00015_a : ZMod 311) + (row00015_b : ZMod 311) * (243 : ZMod 311) = 0
    norm_num [row00015_a, row00015_b]
    decide +kernel
  · rw [row00015_scaledNorm]
    change 311 ^ 1 ∣ ((-9574374375133178164797963298384116289384097559160510958728652964976697180160000000) : ℤ).natAbs
    norm_num
  · rw [row00015_scaledNorm]
    change ¬ 311 ^ (1 + 1) ∣ ((-9574374375133178164797963298384116289384097559160510958728652964976697180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00015_00068_pow_dvd : Elkies28.K28R000.datum053.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00015_a row00015_b} := by
  rw [← row00015_00068_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00015_00068_pow_mem : scaledRaw row00015_a row00015_b ∈
    Elkies28.K28R000.datum053.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00015_00068_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 311. -/
theorem row00015_00068_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨68, by decide⟩).asIdeal.absNorm = 311 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00015_ordinaryPrime_00068]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum053 ⟨68, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00015_00068_mem : scaledRaw row00015_a row00015_b ∈ Elkies28.K28R000.datum053.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00015_00068_pow_mem

/-- Original 94, retained 94: p=457, rawRoot=48, actual exponent 1. -/
theorem row00015_00094_multiplicity : multiplicity (Elkies28.K28R000.datum079.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00015_a row00015_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum079 ⟨94, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00015_a row00015_b
    (Or.inl (by norm_num [row00015_a]))
    (certOfDatum Elkies28.K28R000.datum079 ⟨94, by decide⟩)
  · change ¬ (457 : ℤ) ∣ row00015_b
    norm_num [row00015_b]
  · change (row00015_a : ZMod 457) + (row00015_b : ZMod 457) * (48 : ZMod 457) = 0
    norm_num [row00015_a, row00015_b]
    decide +kernel
  · rw [row00015_scaledNorm]
    change 457 ^ 1 ∣ ((-9574374375133178164797963298384116289384097559160510958728652964976697180160000000) : ℤ).natAbs
    norm_num
  · rw [row00015_scaledNorm]
    change ¬ 457 ^ (1 + 1) ∣ ((-9574374375133178164797963298384116289384097559160510958728652964976697180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00015_00094_pow_dvd : Elkies28.K28R000.datum079.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00015_a row00015_b} := by
  rw [← row00015_00094_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00015_00094_pow_mem : scaledRaw row00015_a row00015_b ∈
    Elkies28.K28R000.datum079.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00015_00094_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 457. -/
theorem row00015_00094_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨94, by decide⟩).asIdeal.absNorm = 457 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00015_ordinaryPrime_00094]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum079 ⟨94, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00015_00094_mem : scaledRaw row00015_a row00015_b ∈ Elkies28.K28R000.datum079.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00015_00094_pow_mem

/-- Original 124, retained 124: p=641, rawRoot=206, actual exponent 1. -/
theorem row00015_00124_multiplicity : multiplicity (Elkies28.K28R000.datum109.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00015_a row00015_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum109 ⟨124, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00015_a row00015_b
    (Or.inl (by norm_num [row00015_a]))
    (certOfDatum Elkies28.K28R000.datum109 ⟨124, by decide⟩)
  · change ¬ (641 : ℤ) ∣ row00015_b
    norm_num [row00015_b]
  · change (row00015_a : ZMod 641) + (row00015_b : ZMod 641) * (206 : ZMod 641) = 0
    norm_num [row00015_a, row00015_b]
    decide +kernel
  · rw [row00015_scaledNorm]
    change 641 ^ 1 ∣ ((-9574374375133178164797963298384116289384097559160510958728652964976697180160000000) : ℤ).natAbs
    norm_num
  · rw [row00015_scaledNorm]
    change ¬ 641 ^ (1 + 1) ∣ ((-9574374375133178164797963298384116289384097559160510958728652964976697180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00015_00124_pow_dvd : Elkies28.K28R000.datum109.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00015_a row00015_b} := by
  rw [← row00015_00124_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00015_00124_pow_mem : scaledRaw row00015_a row00015_b ∈
    Elkies28.K28R000.datum109.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00015_00124_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 641. -/
theorem row00015_00124_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨124, by decide⟩).asIdeal.absNorm = 641 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00015_ordinaryPrime_00124]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum109 ⟨124, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00015_00124_mem : scaledRaw row00015_a row00015_b ∈ Elkies28.K28R000.datum109.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00015_00124_pow_mem

/-- Original 152, retained 152: p=787, rawRoot=757, actual exponent 1. -/
theorem row00015_00152_multiplicity : multiplicity (Elkies28.K28R000.datum137.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00015_a row00015_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum137 ⟨152, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00015_a row00015_b
    (Or.inl (by norm_num [row00015_a]))
    (certOfDatum Elkies28.K28R000.datum137 ⟨152, by decide⟩)
  · change ¬ (787 : ℤ) ∣ row00015_b
    norm_num [row00015_b]
  · change (row00015_a : ZMod 787) + (row00015_b : ZMod 787) * (757 : ZMod 787) = 0
    norm_num [row00015_a, row00015_b]
    decide +kernel
  · rw [row00015_scaledNorm]
    change 787 ^ 1 ∣ ((-9574374375133178164797963298384116289384097559160510958728652964976697180160000000) : ℤ).natAbs
    norm_num
  · rw [row00015_scaledNorm]
    change ¬ 787 ^ (1 + 1) ∣ ((-9574374375133178164797963298384116289384097559160510958728652964976697180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00015_00152_pow_dvd : Elkies28.K28R000.datum137.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00015_a row00015_b} := by
  rw [← row00015_00152_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00015_00152_pow_mem : scaledRaw row00015_a row00015_b ∈
    Elkies28.K28R000.datum137.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00015_00152_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 787. -/
theorem row00015_00152_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨152, by decide⟩).asIdeal.absNorm = 787 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00015_ordinaryPrime_00152]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum137 ⟨152, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00015_00152_mem : scaledRaw row00015_a row00015_b ∈ Elkies28.K28R000.datum137.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00015_00152_pow_mem

/-- Original 193, retained 193: p=1019, rawRoot=162, actual exponent 1. -/
theorem row00015_00193_multiplicity : multiplicity (Elkies28.K28R000.datum178.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00015_a row00015_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum178 ⟨193, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00015_a row00015_b
    (Or.inl (by norm_num [row00015_a]))
    (certOfDatum Elkies28.K28R000.datum178 ⟨193, by decide⟩)
  · change ¬ (1019 : ℤ) ∣ row00015_b
    norm_num [row00015_b]
  · change (row00015_a : ZMod 1019) + (row00015_b : ZMod 1019) * (162 : ZMod 1019) = 0
    norm_num [row00015_a, row00015_b]
    decide +kernel
  · rw [row00015_scaledNorm]
    change 1019 ^ 1 ∣ ((-9574374375133178164797963298384116289384097559160510958728652964976697180160000000) : ℤ).natAbs
    norm_num
  · rw [row00015_scaledNorm]
    change ¬ 1019 ^ (1 + 1) ∣ ((-9574374375133178164797963298384116289384097559160510958728652964976697180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00015_00193_pow_dvd : Elkies28.K28R000.datum178.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00015_a row00015_b} := by
  rw [← row00015_00193_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00015_00193_pow_mem : scaledRaw row00015_a row00015_b ∈
    Elkies28.K28R000.datum178.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00015_00193_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 1019. -/
theorem row00015_00193_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨193, by decide⟩).asIdeal.absNorm = 1019 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00015_ordinaryPrime_00193]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum178 ⟨193, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00015_00193_mem : scaledRaw row00015_a row00015_b ∈ Elkies28.K28R000.datum178.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00015_00193_pow_mem

/-- Original 241, retained 241: p=1303, rawRoot=1162, actual exponent 1. -/
theorem row00015_00241_multiplicity : multiplicity (Elkies28.K28R001.datum026.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00015_a row00015_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum026 ⟨241, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00015_a row00015_b
    (Or.inl (by norm_num [row00015_a]))
    (certOfDatum Elkies28.K28R001.datum026 ⟨241, by decide⟩)
  · change ¬ (1303 : ℤ) ∣ row00015_b
    norm_num [row00015_b]
  · change (row00015_a : ZMod 1303) + (row00015_b : ZMod 1303) * (1162 : ZMod 1303) = 0
    norm_num [row00015_a, row00015_b]
    decide +kernel
  · rw [row00015_scaledNorm]
    change 1303 ^ 1 ∣ ((-9574374375133178164797963298384116289384097559160510958728652964976697180160000000) : ℤ).natAbs
    norm_num
  · rw [row00015_scaledNorm]
    change ¬ 1303 ^ (1 + 1) ∣ ((-9574374375133178164797963298384116289384097559160510958728652964976697180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00015_00241_pow_dvd : Elkies28.K28R001.datum026.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00015_a row00015_b} := by
  rw [← row00015_00241_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00015_00241_pow_mem : scaledRaw row00015_a row00015_b ∈
    Elkies28.K28R001.datum026.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00015_00241_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 1303. -/
theorem row00015_00241_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨241, by decide⟩).asIdeal.absNorm = 1303 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00015_ordinaryPrime_00241]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum026 ⟨241, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00015_00241_mem : scaledRaw row00015_a row00015_b ∈ Elkies28.K28R001.datum026.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00015_00241_pow_mem

/-- Original 6476, retained 6476: p=65179, rawRoot=45921, actual exponent 1. -/
theorem row00015_06476_multiplicity : multiplicity (Elkies28.K28R032.datum059.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00015_a row00015_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R032.datum059 ⟨6476, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00015_a row00015_b
    (Or.inl (by norm_num [row00015_a]))
    (certOfDatum Elkies28.K28R032.datum059 ⟨6476, by decide⟩)
  · change ¬ (65179 : ℤ) ∣ row00015_b
    norm_num [row00015_b]
  · change (row00015_a : ZMod 65179) + (row00015_b : ZMod 65179) * (45921 : ZMod 65179) = 0
    norm_num [row00015_a, row00015_b]
    decide +kernel
  · rw [row00015_scaledNorm]
    change 65179 ^ 1 ∣ ((-9574374375133178164797963298384116289384097559160510958728652964976697180160000000) : ℤ).natAbs
    norm_num
  · rw [row00015_scaledNorm]
    change ¬ 65179 ^ (1 + 1) ∣ ((-9574374375133178164797963298384116289384097559160510958728652964976697180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00015_06476_pow_dvd : Elkies28.K28R032.datum059.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00015_a row00015_b} := by
  rw [← row00015_06476_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00015_06476_pow_mem : scaledRaw row00015_a row00015_b ∈
    Elkies28.K28R032.datum059.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00015_06476_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 65179. -/
theorem row00015_06476_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨6476, by decide⟩).asIdeal.absNorm = 65179 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00015_ordinaryPrime_06476]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R032.datum059 ⟨6476, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00015_06476_mem : scaledRaw row00015_a row00015_b ∈ Elkies28.K28R032.datum059.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00015_06476_pow_mem

/-- Original 6931, retained 6931: p=70199, rawRoot=18764, actual exponent 1. -/
theorem row00015_06931_multiplicity : multiplicity (Elkies28.K28R034.datum114.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00015_a row00015_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R034.datum114 ⟨6931, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00015_a row00015_b
    (Or.inl (by norm_num [row00015_a]))
    (certOfDatum Elkies28.K28R034.datum114 ⟨6931, by decide⟩)
  · change ¬ (70199 : ℤ) ∣ row00015_b
    norm_num [row00015_b]
  · change (row00015_a : ZMod 70199) + (row00015_b : ZMod 70199) * (18764 : ZMod 70199) = 0
    norm_num [row00015_a, row00015_b]
    decide +kernel
  · rw [row00015_scaledNorm]
    change 70199 ^ 1 ∣ ((-9574374375133178164797963298384116289384097559160510958728652964976697180160000000) : ℤ).natAbs
    norm_num
  · rw [row00015_scaledNorm]
    change ¬ 70199 ^ (1 + 1) ∣ ((-9574374375133178164797963298384116289384097559160510958728652964976697180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00015_06931_pow_dvd : Elkies28.K28R034.datum114.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00015_a row00015_b} := by
  rw [← row00015_06931_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00015_06931_pow_mem : scaledRaw row00015_a row00015_b ∈
    Elkies28.K28R034.datum114.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00015_06931_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 70199. -/
theorem row00015_06931_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨6931, by decide⟩).asIdeal.absNorm = 70199 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00015_ordinaryPrime_06931]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R034.datum114 ⟨6931, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00015_06931_mem : scaledRaw row00015_a row00015_b ∈ Elkies28.K28R034.datum114.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00015_06931_pow_mem

/-- Original 29104, retained 29104: p=339103, rawRoot=239158, actual exponent 1. -/
theorem row00015_29104_multiplicity : multiplicity (Elkies28.K28Q029.datum087.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00015_a row00015_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q029.datum087 ⟨29104, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00015_a row00015_b
    (Or.inl (by norm_num [row00015_a]))
    (certOfDatum Elkies28.K28Q029.datum087 ⟨29104, by decide⟩)
  · change ¬ (339103 : ℤ) ∣ row00015_b
    norm_num [row00015_b]
  · change (row00015_a : ZMod 339103) + (row00015_b : ZMod 339103) * (239158 : ZMod 339103) = 0
    norm_num [row00015_a, row00015_b]
    decide +kernel
  · rw [row00015_scaledNorm]
    change 339103 ^ 1 ∣ ((-9574374375133178164797963298384116289384097559160510958728652964976697180160000000) : ℤ).natAbs
    norm_num
  · rw [row00015_scaledNorm]
    change ¬ 339103 ^ (1 + 1) ∣ ((-9574374375133178164797963298384116289384097559160510958728652964976697180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00015_29104_pow_dvd : Elkies28.K28Q029.datum087.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00015_a row00015_b} := by
  rw [← row00015_29104_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00015_29104_pow_mem : scaledRaw row00015_a row00015_b ∈
    Elkies28.K28Q029.datum087.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00015_29104_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 339103. -/
theorem row00015_29104_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨29104, by decide⟩).asIdeal.absNorm = 339103 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00015_ordinaryPrime_29104]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q029.datum087 ⟨29104, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00015_29104_mem : scaledRaw row00015_a row00015_b ∈ Elkies28.K28Q029.datum087.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00015_29104_pow_mem

/-- Original 50950, retained 50941: p=626581, rawRoot=257959, actual exponent 1. -/
theorem row00015_50941_multiplicity : multiplicity (Elkies28.K28Z003.datum533.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00015_a row00015_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z003.datum533 ⟨50950, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00015_a row00015_b
    (Or.inl (by norm_num [row00015_a]))
    (certOfDatum Elkies28.K28Z003.datum533 ⟨50950, by decide⟩)
  · change ¬ (626581 : ℤ) ∣ row00015_b
    norm_num [row00015_b]
  · change (row00015_a : ZMod 626581) + (row00015_b : ZMod 626581) * (257959 : ZMod 626581) = 0
    norm_num [row00015_a, row00015_b]
    decide +kernel
  · rw [row00015_scaledNorm]
    change 626581 ^ 1 ∣ ((-9574374375133178164797963298384116289384097559160510958728652964976697180160000000) : ℤ).natAbs
    norm_num
  · rw [row00015_scaledNorm]
    change ¬ 626581 ^ (1 + 1) ∣ ((-9574374375133178164797963298384116289384097559160510958728652964976697180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00015_50941_pow_dvd : Elkies28.K28Z003.datum533.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00015_a row00015_b} := by
  rw [← row00015_50941_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00015_50941_pow_mem : scaledRaw row00015_a row00015_b ∈
    Elkies28.K28Z003.datum533.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00015_50941_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 626581. -/
theorem row00015_50941_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨50941, by decide⟩).asIdeal.absNorm = 626581 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00015_ordinaryPrime_50941]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z003.datum533 ⟨50950, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00015_50941_mem : scaledRaw row00015_a row00015_b ∈ Elkies28.K28Z003.datum533.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00015_50941_pow_mem

/-- Original 85269, retained 85058: p=1094089, rawRoot=1015967, actual exponent 1. -/
theorem row00015_85058_multiplicity : multiplicity (Elkies28.K28Z037.datum852.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00015_a row00015_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z037.datum852 ⟨85269, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00015_a row00015_b
    (Or.inl (by norm_num [row00015_a]))
    (certOfDatum Elkies28.K28Z037.datum852 ⟨85269, by decide⟩)
  · change ¬ (1094089 : ℤ) ∣ row00015_b
    norm_num [row00015_b]
  · change (row00015_a : ZMod 1094089) + (row00015_b : ZMod 1094089) * (1015967 : ZMod 1094089) = 0
    norm_num [row00015_a, row00015_b]
    decide +kernel
  · rw [row00015_scaledNorm]
    change 1094089 ^ 1 ∣ ((-9574374375133178164797963298384116289384097559160510958728652964976697180160000000) : ℤ).natAbs
    norm_num
  · rw [row00015_scaledNorm]
    change ¬ 1094089 ^ (1 + 1) ∣ ((-9574374375133178164797963298384116289384097559160510958728652964976697180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00015_85058_pow_dvd : Elkies28.K28Z037.datum852.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00015_a row00015_b} := by
  rw [← row00015_85058_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00015_85058_pow_mem : scaledRaw row00015_a row00015_b ∈
    Elkies28.K28Z037.datum852.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00015_85058_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 1094089. -/
theorem row00015_85058_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨85058, by decide⟩).asIdeal.absNorm = 1094089 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00015_ordinaryPrime_85058]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z037.datum852 ⟨85269, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00015_85058_mem : scaledRaw row00015_a row00015_b ∈ Elkies28.K28Z037.datum852.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00015_85058_pow_mem

end
end Elkies28.NonScalar.GeneratedPilotValuations.Rows015016
