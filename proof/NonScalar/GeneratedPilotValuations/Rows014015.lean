-- Generated independently by scripts/non-scalar/generate_pilot_valuations.py; do not edit.
-- Generic RawKummer certificates for ordinary entries in actual signed rows 14 through 14.
-- Actual b and actual norm valuation are used; no TSV-derived membership assumption is made.
import NonScalar.GeneratedLookup.Pilot000020
import NonScalar.PrimeBridge
import NonScalar.RawArithmetic
import RawKummer

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.GeneratedPilotValuations.Rows014015

noncomputable section

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open Elkies28.K28CompactRoot Elkies28.K28RowSixteen
open Elkies28.NonScalar.PrimeBridge Elkies28.NonScalar.RawArithmetic

/-- Actual coefficients of RelationInput row 14; s = a*c1-b*k. -/
def row00014_a : ℤ := (-14788957049708)
def row00014_b : ℤ := 1

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -4383353119871492218763873249). -/
theorem row00014_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00014_a row00014_b) = (-9574390821793565864372509590277959521259506097705436671464550743781511495680000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00014_a, row00014_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Original 157, retained 157: p=821, rawRoot=128, actual exponent 1. -/
theorem row00014_00157_multiplicity : multiplicity (Elkies28.K28R000.datum142.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00014_a row00014_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum142 ⟨157, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00014_a row00014_b
    (Or.inl (by norm_num [row00014_a]))
    (certOfDatum Elkies28.K28R000.datum142 ⟨157, by decide⟩)
  · change ¬ (821 : ℤ) ∣ row00014_b
    norm_num [row00014_b]
  · change (row00014_a : ZMod 821) + (row00014_b : ZMod 821) * (128 : ZMod 821) = 0
    norm_num [row00014_a, row00014_b]
    decide +kernel
  · rw [row00014_scaledNorm]
    change 821 ^ 1 ∣ ((-9574390821793565864372509590277959521259506097705436671464550743781511495680000000) : ℤ).natAbs
    norm_num
  · rw [row00014_scaledNorm]
    change ¬ 821 ^ (1 + 1) ∣ ((-9574390821793565864372509590277959521259506097705436671464550743781511495680000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00014_00157_pow_dvd : Elkies28.K28R000.datum142.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00014_a row00014_b} := by
  rw [← row00014_00157_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00014_00157_pow_mem : scaledRaw row00014_a row00014_b ∈
    Elkies28.K28R000.datum142.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00014_00157_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 821. -/
theorem row00014_00157_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨157, by decide⟩).asIdeal.absNorm = 821 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00014_ordinaryPrime_00157]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum142 ⟨157, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00014_00157_mem : scaledRaw row00014_a row00014_b ∈ Elkies28.K28R000.datum142.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00014_00157_pow_mem

/-- Original 383, retained 383: p=2657, rawRoot=847, actual exponent 1. -/
theorem row00014_00383_multiplicity : multiplicity (Elkies28.K28R001.datum168.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00014_a row00014_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum168 ⟨383, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00014_a row00014_b
    (Or.inl (by norm_num [row00014_a]))
    (certOfDatum Elkies28.K28R001.datum168 ⟨383, by decide⟩)
  · change ¬ (2657 : ℤ) ∣ row00014_b
    norm_num [row00014_b]
  · change (row00014_a : ZMod 2657) + (row00014_b : ZMod 2657) * (847 : ZMod 2657) = 0
    norm_num [row00014_a, row00014_b]
    decide +kernel
  · rw [row00014_scaledNorm]
    change 2657 ^ 1 ∣ ((-9574390821793565864372509590277959521259506097705436671464550743781511495680000000) : ℤ).natAbs
    norm_num
  · rw [row00014_scaledNorm]
    change ¬ 2657 ^ (1 + 1) ∣ ((-9574390821793565864372509590277959521259506097705436671464550743781511495680000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00014_00383_pow_dvd : Elkies28.K28R001.datum168.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00014_a row00014_b} := by
  rw [← row00014_00383_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00014_00383_pow_mem : scaledRaw row00014_a row00014_b ∈
    Elkies28.K28R001.datum168.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00014_00383_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 2657. -/
theorem row00014_00383_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨383, by decide⟩).asIdeal.absNorm = 2657 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00014_ordinaryPrime_00383]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum168 ⟨383, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00014_00383_mem : scaledRaw row00014_a row00014_b ∈ Elkies28.K28R001.datum168.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00014_00383_pow_mem

/-- Original 1451, retained 1451: p=12269, rawRoot=680, actual exponent 1. -/
theorem row00014_01451_multiplicity : multiplicity (Elkies28.K28R007.datum036.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00014_a row00014_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R007.datum036 ⟨1451, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00014_a row00014_b
    (Or.inl (by norm_num [row00014_a]))
    (certOfDatum Elkies28.K28R007.datum036 ⟨1451, by decide⟩)
  · change ¬ (12269 : ℤ) ∣ row00014_b
    norm_num [row00014_b]
  · change (row00014_a : ZMod 12269) + (row00014_b : ZMod 12269) * (680 : ZMod 12269) = 0
    norm_num [row00014_a, row00014_b]
    decide +kernel
  · rw [row00014_scaledNorm]
    change 12269 ^ 1 ∣ ((-9574390821793565864372509590277959521259506097705436671464550743781511495680000000) : ℤ).natAbs
    norm_num
  · rw [row00014_scaledNorm]
    change ¬ 12269 ^ (1 + 1) ∣ ((-9574390821793565864372509590277959521259506097705436671464550743781511495680000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00014_01451_pow_dvd : Elkies28.K28R007.datum036.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00014_a row00014_b} := by
  rw [← row00014_01451_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00014_01451_pow_mem : scaledRaw row00014_a row00014_b ∈
    Elkies28.K28R007.datum036.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00014_01451_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 12269. -/
theorem row00014_01451_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨1451, by decide⟩).asIdeal.absNorm = 12269 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00014_ordinaryPrime_01451]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R007.datum036 ⟨1451, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00014_01451_mem : scaledRaw row00014_a row00014_b ∈ Elkies28.K28R007.datum036.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00014_01451_pow_mem

/-- Original 3693, retained 3693: p=35083, rawRoot=10949, actual exponent 1. -/
theorem row00014_03693_multiplicity : multiplicity (Elkies28.K28R018.datum078.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00014_a row00014_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R018.datum078 ⟨3693, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00014_a row00014_b
    (Or.inl (by norm_num [row00014_a]))
    (certOfDatum Elkies28.K28R018.datum078 ⟨3693, by decide⟩)
  · change ¬ (35083 : ℤ) ∣ row00014_b
    norm_num [row00014_b]
  · change (row00014_a : ZMod 35083) + (row00014_b : ZMod 35083) * (10949 : ZMod 35083) = 0
    norm_num [row00014_a, row00014_b]
    decide +kernel
  · rw [row00014_scaledNorm]
    change 35083 ^ 1 ∣ ((-9574390821793565864372509590277959521259506097705436671464550743781511495680000000) : ℤ).natAbs
    norm_num
  · rw [row00014_scaledNorm]
    change ¬ 35083 ^ (1 + 1) ∣ ((-9574390821793565864372509590277959521259506097705436671464550743781511495680000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00014_03693_pow_dvd : Elkies28.K28R018.datum078.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00014_a row00014_b} := by
  rw [← row00014_03693_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00014_03693_pow_mem : scaledRaw row00014_a row00014_b ∈
    Elkies28.K28R018.datum078.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00014_03693_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 35083. -/
theorem row00014_03693_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨3693, by decide⟩).asIdeal.absNorm = 35083 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00014_ordinaryPrime_03693]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R018.datum078 ⟨3693, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00014_03693_mem : scaledRaw row00014_a row00014_b ∈ Elkies28.K28R018.datum078.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00014_03693_pow_mem

/-- Original 5767, retained 5767: p=57587, rawRoot=17439, actual exponent 1. -/
theorem row00014_05767_multiplicity : multiplicity (Elkies28.K28R028.datum150.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00014_a row00014_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R028.datum150 ⟨5767, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00014_a row00014_b
    (Or.inl (by norm_num [row00014_a]))
    (certOfDatum Elkies28.K28R028.datum150 ⟨5767, by decide⟩)
  · change ¬ (57587 : ℤ) ∣ row00014_b
    norm_num [row00014_b]
  · change (row00014_a : ZMod 57587) + (row00014_b : ZMod 57587) * (17439 : ZMod 57587) = 0
    norm_num [row00014_a, row00014_b]
    decide +kernel
  · rw [row00014_scaledNorm]
    change 57587 ^ 1 ∣ ((-9574390821793565864372509590277959521259506097705436671464550743781511495680000000) : ℤ).natAbs
    norm_num
  · rw [row00014_scaledNorm]
    change ¬ 57587 ^ (1 + 1) ∣ ((-9574390821793565864372509590277959521259506097705436671464550743781511495680000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00014_05767_pow_dvd : Elkies28.K28R028.datum150.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00014_a row00014_b} := by
  rw [← row00014_05767_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00014_05767_pow_mem : scaledRaw row00014_a row00014_b ∈
    Elkies28.K28R028.datum150.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00014_05767_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 57587. -/
theorem row00014_05767_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨5767, by decide⟩).asIdeal.absNorm = 57587 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00014_ordinaryPrime_05767]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R028.datum150 ⟨5767, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00014_05767_mem : scaledRaw row00014_a row00014_b ∈ Elkies28.K28R028.datum150.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00014_05767_pow_mem

/-- Original 5837, retained 5837: p=58369, rawRoot=17568, actual exponent 1. -/
theorem row00014_05837_multiplicity : multiplicity (Elkies28.K28R029.datum020.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00014_a row00014_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R029.datum020 ⟨5837, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00014_a row00014_b
    (Or.inl (by norm_num [row00014_a]))
    (certOfDatum Elkies28.K28R029.datum020 ⟨5837, by decide⟩)
  · change ¬ (58369 : ℤ) ∣ row00014_b
    norm_num [row00014_b]
  · change (row00014_a : ZMod 58369) + (row00014_b : ZMod 58369) * (17568 : ZMod 58369) = 0
    norm_num [row00014_a, row00014_b]
    decide +kernel
  · rw [row00014_scaledNorm]
    change 58369 ^ 1 ∣ ((-9574390821793565864372509590277959521259506097705436671464550743781511495680000000) : ℤ).natAbs
    norm_num
  · rw [row00014_scaledNorm]
    change ¬ 58369 ^ (1 + 1) ∣ ((-9574390821793565864372509590277959521259506097705436671464550743781511495680000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00014_05837_pow_dvd : Elkies28.K28R029.datum020.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00014_a row00014_b} := by
  rw [← row00014_05837_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00014_05837_pow_mem : scaledRaw row00014_a row00014_b ∈
    Elkies28.K28R029.datum020.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00014_05837_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 58369. -/
theorem row00014_05837_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨5837, by decide⟩).asIdeal.absNorm = 58369 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00014_ordinaryPrime_05837]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R029.datum020 ⟨5837, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00014_05837_mem : scaledRaw row00014_a row00014_b ∈ Elkies28.K28R029.datum020.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00014_05837_pow_mem

/-- Original 7037, retained 7037: p=71347, rawRoot=62150, actual exponent 1. -/
theorem row00014_07037_multiplicity : multiplicity (Elkies28.K28R035.datum020.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00014_a row00014_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R035.datum020 ⟨7037, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00014_a row00014_b
    (Or.inl (by norm_num [row00014_a]))
    (certOfDatum Elkies28.K28R035.datum020 ⟨7037, by decide⟩)
  · change ¬ (71347 : ℤ) ∣ row00014_b
    norm_num [row00014_b]
  · change (row00014_a : ZMod 71347) + (row00014_b : ZMod 71347) * (62150 : ZMod 71347) = 0
    norm_num [row00014_a, row00014_b]
    decide +kernel
  · rw [row00014_scaledNorm]
    change 71347 ^ 1 ∣ ((-9574390821793565864372509590277959521259506097705436671464550743781511495680000000) : ℤ).natAbs
    norm_num
  · rw [row00014_scaledNorm]
    change ¬ 71347 ^ (1 + 1) ∣ ((-9574390821793565864372509590277959521259506097705436671464550743781511495680000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00014_07037_pow_dvd : Elkies28.K28R035.datum020.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00014_a row00014_b} := by
  rw [← row00014_07037_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00014_07037_pow_mem : scaledRaw row00014_a row00014_b ∈
    Elkies28.K28R035.datum020.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00014_07037_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 71347. -/
theorem row00014_07037_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨7037, by decide⟩).asIdeal.absNorm = 71347 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00014_ordinaryPrime_07037]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R035.datum020 ⟨7037, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00014_07037_mem : scaledRaw row00014_a row00014_b ∈ Elkies28.K28R035.datum020.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00014_07037_pow_mem

/-- Original 13825, retained 13825: p=149143, rawRoot=108054, actual exponent 1. -/
theorem row00014_13825_multiplicity : multiplicity (Elkies28.K28R069.datum008.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00014_a row00014_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R069.datum008 ⟨13825, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00014_a row00014_b
    (Or.inl (by norm_num [row00014_a]))
    (certOfDatum Elkies28.K28R069.datum008 ⟨13825, by decide⟩)
  · change ¬ (149143 : ℤ) ∣ row00014_b
    norm_num [row00014_b]
  · change (row00014_a : ZMod 149143) + (row00014_b : ZMod 149143) * (108054 : ZMod 149143) = 0
    norm_num [row00014_a, row00014_b]
    decide +kernel
  · rw [row00014_scaledNorm]
    change 149143 ^ 1 ∣ ((-9574390821793565864372509590277959521259506097705436671464550743781511495680000000) : ℤ).natAbs
    norm_num
  · rw [row00014_scaledNorm]
    change ¬ 149143 ^ (1 + 1) ∣ ((-9574390821793565864372509590277959521259506097705436671464550743781511495680000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00014_13825_pow_dvd : Elkies28.K28R069.datum008.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00014_a row00014_b} := by
  rw [← row00014_13825_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00014_13825_pow_mem : scaledRaw row00014_a row00014_b ∈
    Elkies28.K28R069.datum008.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00014_13825_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 149143. -/
theorem row00014_13825_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨13825, by decide⟩).asIdeal.absNorm = 149143 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00014_ordinaryPrime_13825]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R069.datum008 ⟨13825, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00014_13825_mem : scaledRaw row00014_a row00014_b ∈ Elkies28.K28R069.datum008.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00014_13825_pow_mem

/-- Original 16049, retained 16049: p=175277, rawRoot=137864, actual exponent 1. -/
theorem row00014_16049_multiplicity : multiplicity (Elkies28.K28R080.datum032.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00014_a row00014_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R080.datum032 ⟨16049, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00014_a row00014_b
    (Or.inl (by norm_num [row00014_a]))
    (certOfDatum Elkies28.K28R080.datum032 ⟨16049, by decide⟩)
  · change ¬ (175277 : ℤ) ∣ row00014_b
    norm_num [row00014_b]
  · change (row00014_a : ZMod 175277) + (row00014_b : ZMod 175277) * (137864 : ZMod 175277) = 0
    norm_num [row00014_a, row00014_b]
    decide +kernel
  · rw [row00014_scaledNorm]
    change 175277 ^ 1 ∣ ((-9574390821793565864372509590277959521259506097705436671464550743781511495680000000) : ℤ).natAbs
    norm_num
  · rw [row00014_scaledNorm]
    change ¬ 175277 ^ (1 + 1) ∣ ((-9574390821793565864372509590277959521259506097705436671464550743781511495680000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00014_16049_pow_dvd : Elkies28.K28R080.datum032.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00014_a row00014_b} := by
  rw [← row00014_16049_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00014_16049_pow_mem : scaledRaw row00014_a row00014_b ∈
    Elkies28.K28R080.datum032.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00014_16049_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 175277. -/
theorem row00014_16049_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨16049, by decide⟩).asIdeal.absNorm = 175277 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00014_ordinaryPrime_16049]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R080.datum032 ⟨16049, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00014_16049_mem : scaledRaw row00014_a row00014_b ∈ Elkies28.K28R080.datum032.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00014_16049_pow_mem

/-- Original 56118, retained 56102: p=696623, rawRoot=464454, actual exponent 1. -/
theorem row00014_56102_multiplicity : multiplicity (Elkies28.K28Z008.datum701.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00014_a row00014_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z008.datum701 ⟨56118, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00014_a row00014_b
    (Or.inl (by norm_num [row00014_a]))
    (certOfDatum Elkies28.K28Z008.datum701 ⟨56118, by decide⟩)
  · change ¬ (696623 : ℤ) ∣ row00014_b
    norm_num [row00014_b]
  · change (row00014_a : ZMod 696623) + (row00014_b : ZMod 696623) * (464454 : ZMod 696623) = 0
    norm_num [row00014_a, row00014_b]
    decide +kernel
  · rw [row00014_scaledNorm]
    change 696623 ^ 1 ∣ ((-9574390821793565864372509590277959521259506097705436671464550743781511495680000000) : ℤ).natAbs
    norm_num
  · rw [row00014_scaledNorm]
    change ¬ 696623 ^ (1 + 1) ∣ ((-9574390821793565864372509590277959521259506097705436671464550743781511495680000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00014_56102_pow_dvd : Elkies28.K28Z008.datum701.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00014_a row00014_b} := by
  rw [← row00014_56102_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00014_56102_pow_mem : scaledRaw row00014_a row00014_b ∈
    Elkies28.K28Z008.datum701.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00014_56102_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 696623. -/
theorem row00014_56102_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨56102, by decide⟩).asIdeal.absNorm = 696623 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00014_ordinaryPrime_56102]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z008.datum701 ⟨56118, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00014_56102_mem : scaledRaw row00014_a row00014_b ∈ Elkies28.K28Z008.datum701.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00014_56102_pow_mem

/-- Original 86907, retained 86678: p=1116911, rawRoot=1045724, actual exponent 1. -/
theorem row00014_86678_multiplicity : multiplicity (Elkies28.K28Z039.datum490.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00014_a row00014_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z039.datum490 ⟨86907, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00014_a row00014_b
    (Or.inl (by norm_num [row00014_a]))
    (certOfDatum Elkies28.K28Z039.datum490 ⟨86907, by decide⟩)
  · change ¬ (1116911 : ℤ) ∣ row00014_b
    norm_num [row00014_b]
  · change (row00014_a : ZMod 1116911) + (row00014_b : ZMod 1116911) * (1045724 : ZMod 1116911) = 0
    norm_num [row00014_a, row00014_b]
    decide +kernel
  · rw [row00014_scaledNorm]
    change 1116911 ^ 1 ∣ ((-9574390821793565864372509590277959521259506097705436671464550743781511495680000000) : ℤ).natAbs
    norm_num
  · rw [row00014_scaledNorm]
    change ¬ 1116911 ^ (1 + 1) ∣ ((-9574390821793565864372509590277959521259506097705436671464550743781511495680000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00014_86678_pow_dvd : Elkies28.K28Z039.datum490.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00014_a row00014_b} := by
  rw [← row00014_86678_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00014_86678_pow_mem : scaledRaw row00014_a row00014_b ∈
    Elkies28.K28Z039.datum490.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00014_86678_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 1116911. -/
theorem row00014_86678_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨86678, by decide⟩).asIdeal.absNorm = 1116911 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00014_ordinaryPrime_86678]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z039.datum490 ⟨86907, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00014_86678_mem : scaledRaw row00014_a row00014_b ∈ Elkies28.K28Z039.datum490.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00014_86678_pow_mem

end
end Elkies28.NonScalar.GeneratedPilotValuations.Rows014015
