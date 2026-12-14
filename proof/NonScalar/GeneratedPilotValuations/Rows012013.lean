-- Generated independently by scripts/non-scalar/generate_pilot_valuations.py; do not edit.
-- Generic RawKummer certificates for ordinary entries in actual signed rows 12 through 12.
-- Actual b and actual norm valuation are used; no TSV-derived membership assumption is made.
import NonScalar.GeneratedLookup.Pilot000020
import NonScalar.PrimeBridge
import NonScalar.RawArithmetic
import RawKummer

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.GeneratedPilotValuations.Rows012013

noncomputable section

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open Elkies28.K28CompactRoot Elkies28.K28RowSixteen
open Elkies28.NonScalar.PrimeBridge Elkies28.NonScalar.RawArithmetic

/-- Actual coefficients of RelationInput row 12; s = a*c1-b*k. -/
def row00012_a : ℤ := (-14789589492236)
def row00012_b : ℤ := 1

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -4383393610819888814164577249). -/
theorem row00012_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00012_a row00012_b) = (-9575280240463663352074741994342632397057609276481751422379415119659970560000000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00012_a, row00012_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Original 24, retained 24: p=59, rawRoot=58, actual exponent 1. -/
theorem row00012_00024_multiplicity : multiplicity (Elkies28.K28R000.datum009.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00012_a row00012_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum009 ⟨24, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00012_a row00012_b
    (Or.inl (by norm_num [row00012_a]))
    (certOfDatum Elkies28.K28R000.datum009 ⟨24, by decide⟩)
  · change ¬ (59 : ℤ) ∣ row00012_b
    norm_num [row00012_b]
  · change (row00012_a : ZMod 59) + (row00012_b : ZMod 59) * (58 : ZMod 59) = 0
    norm_num [row00012_a, row00012_b]
    decide +kernel
  · rw [row00012_scaledNorm]
    change 59 ^ 1 ∣ ((-9575280240463663352074741994342632397057609276481751422379415119659970560000000000) : ℤ).natAbs
    norm_num
  · rw [row00012_scaledNorm]
    change ¬ 59 ^ (1 + 1) ∣ ((-9575280240463663352074741994342632397057609276481751422379415119659970560000000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00012_00024_pow_dvd : Elkies28.K28R000.datum009.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00012_a row00012_b} := by
  rw [← row00012_00024_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00012_00024_pow_mem : scaledRaw row00012_a row00012_b ∈
    Elkies28.K28R000.datum009.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00012_00024_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 59. -/
theorem row00012_00024_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨24, by decide⟩).asIdeal.absNorm = 59 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00012_ordinaryPrime_00024]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum009 ⟨24, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00012_00024_mem : scaledRaw row00012_a row00012_b ∈ Elkies28.K28R000.datum009.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00012_00024_pow_mem

/-- Original 37, retained 37: p=131, rawRoot=95, actual exponent 1. -/
theorem row00012_00037_multiplicity : multiplicity (Elkies28.K28R000.datum022.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00012_a row00012_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum022 ⟨37, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00012_a row00012_b
    (Or.inl (by norm_num [row00012_a]))
    (certOfDatum Elkies28.K28R000.datum022 ⟨37, by decide⟩)
  · change ¬ (131 : ℤ) ∣ row00012_b
    norm_num [row00012_b]
  · change (row00012_a : ZMod 131) + (row00012_b : ZMod 131) * (95 : ZMod 131) = 0
    norm_num [row00012_a, row00012_b]
    decide +kernel
  · rw [row00012_scaledNorm]
    change 131 ^ 1 ∣ ((-9575280240463663352074741994342632397057609276481751422379415119659970560000000000) : ℤ).natAbs
    norm_num
  · rw [row00012_scaledNorm]
    change ¬ 131 ^ (1 + 1) ∣ ((-9575280240463663352074741994342632397057609276481751422379415119659970560000000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00012_00037_pow_dvd : Elkies28.K28R000.datum022.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00012_a row00012_b} := by
  rw [← row00012_00037_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00012_00037_pow_mem : scaledRaw row00012_a row00012_b ∈
    Elkies28.K28R000.datum022.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00012_00037_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 131. -/
theorem row00012_00037_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨37, by decide⟩).asIdeal.absNorm = 131 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00012_ordinaryPrime_00037]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum022 ⟨37, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00012_00037_mem : scaledRaw row00012_a row00012_b ∈ Elkies28.K28R000.datum022.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00012_00037_pow_mem

/-- Original 301, retained 301: p=1901, rawRoot=951, actual exponent 1. -/
theorem row00012_00301_multiplicity : multiplicity (Elkies28.K28R001.datum086.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00012_a row00012_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum086 ⟨301, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00012_a row00012_b
    (Or.inl (by norm_num [row00012_a]))
    (certOfDatum Elkies28.K28R001.datum086 ⟨301, by decide⟩)
  · change ¬ (1901 : ℤ) ∣ row00012_b
    norm_num [row00012_b]
  · change (row00012_a : ZMod 1901) + (row00012_b : ZMod 1901) * (951 : ZMod 1901) = 0
    norm_num [row00012_a, row00012_b]
    decide +kernel
  · rw [row00012_scaledNorm]
    change 1901 ^ 1 ∣ ((-9575280240463663352074741994342632397057609276481751422379415119659970560000000000) : ℤ).natAbs
    norm_num
  · rw [row00012_scaledNorm]
    change ¬ 1901 ^ (1 + 1) ∣ ((-9575280240463663352074741994342632397057609276481751422379415119659970560000000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00012_00301_pow_dvd : Elkies28.K28R001.datum086.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00012_a row00012_b} := by
  rw [← row00012_00301_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00012_00301_pow_mem : scaledRaw row00012_a row00012_b ∈
    Elkies28.K28R001.datum086.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00012_00301_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 1901. -/
theorem row00012_00301_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨301, by decide⟩).asIdeal.absNorm = 1901 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00012_ordinaryPrime_00301]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum086 ⟨301, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00012_00301_mem : scaledRaw row00012_a row00012_b ∈ Elkies28.K28R001.datum086.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00012_00301_pow_mem

/-- Original 700, retained 700: p=5413, rawRoot=2791, actual exponent 1. -/
theorem row00012_00700_multiplicity : multiplicity (Elkies28.K28R003.datum085.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00012_a row00012_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum085 ⟨700, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00012_a row00012_b
    (Or.inl (by norm_num [row00012_a]))
    (certOfDatum Elkies28.K28R003.datum085 ⟨700, by decide⟩)
  · change ¬ (5413 : ℤ) ∣ row00012_b
    norm_num [row00012_b]
  · change (row00012_a : ZMod 5413) + (row00012_b : ZMod 5413) * (2791 : ZMod 5413) = 0
    norm_num [row00012_a, row00012_b]
    decide +kernel
  · rw [row00012_scaledNorm]
    change 5413 ^ 1 ∣ ((-9575280240463663352074741994342632397057609276481751422379415119659970560000000000) : ℤ).natAbs
    norm_num
  · rw [row00012_scaledNorm]
    change ¬ 5413 ^ (1 + 1) ∣ ((-9575280240463663352074741994342632397057609276481751422379415119659970560000000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00012_00700_pow_dvd : Elkies28.K28R003.datum085.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00012_a row00012_b} := by
  rw [← row00012_00700_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00012_00700_pow_mem : scaledRaw row00012_a row00012_b ∈
    Elkies28.K28R003.datum085.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00012_00700_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 5413. -/
theorem row00012_00700_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨700, by decide⟩).asIdeal.absNorm = 5413 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00012_ordinaryPrime_00700]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum085 ⟨700, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00012_00700_mem : scaledRaw row00012_a row00012_b ∈ Elkies28.K28R003.datum085.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00012_00700_pow_mem

/-- Original 1005, retained 1005: p=7867, rawRoot=4335, actual exponent 1. -/
theorem row00012_01005_multiplicity : multiplicity (Elkies28.K28R004.datum190.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00012_a row00012_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R004.datum190 ⟨1005, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00012_a row00012_b
    (Or.inl (by norm_num [row00012_a]))
    (certOfDatum Elkies28.K28R004.datum190 ⟨1005, by decide⟩)
  · change ¬ (7867 : ℤ) ∣ row00012_b
    norm_num [row00012_b]
  · change (row00012_a : ZMod 7867) + (row00012_b : ZMod 7867) * (4335 : ZMod 7867) = 0
    norm_num [row00012_a, row00012_b]
    decide +kernel
  · rw [row00012_scaledNorm]
    change 7867 ^ 1 ∣ ((-9575280240463663352074741994342632397057609276481751422379415119659970560000000000) : ℤ).natAbs
    norm_num
  · rw [row00012_scaledNorm]
    change ¬ 7867 ^ (1 + 1) ∣ ((-9575280240463663352074741994342632397057609276481751422379415119659970560000000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00012_01005_pow_dvd : Elkies28.K28R004.datum190.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00012_a row00012_b} := by
  rw [← row00012_01005_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00012_01005_pow_mem : scaledRaw row00012_a row00012_b ∈
    Elkies28.K28R004.datum190.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00012_01005_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 7867. -/
theorem row00012_01005_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨1005, by decide⟩).asIdeal.absNorm = 7867 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00012_ordinaryPrime_01005]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R004.datum190 ⟨1005, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00012_01005_mem : scaledRaw row00012_a row00012_b ∈ Elkies28.K28R004.datum190.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00012_01005_pow_mem

/-- Original 1974, retained 1974: p=17123, rawRoot=16308, actual exponent 1. -/
theorem row00012_01974_multiplicity : multiplicity (Elkies28.K28R009.datum159.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00012_a row00012_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R009.datum159 ⟨1974, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00012_a row00012_b
    (Or.inl (by norm_num [row00012_a]))
    (certOfDatum Elkies28.K28R009.datum159 ⟨1974, by decide⟩)
  · change ¬ (17123 : ℤ) ∣ row00012_b
    norm_num [row00012_b]
  · change (row00012_a : ZMod 17123) + (row00012_b : ZMod 17123) * (16308 : ZMod 17123) = 0
    norm_num [row00012_a, row00012_b]
    decide +kernel
  · rw [row00012_scaledNorm]
    change 17123 ^ 1 ∣ ((-9575280240463663352074741994342632397057609276481751422379415119659970560000000000) : ℤ).natAbs
    norm_num
  · rw [row00012_scaledNorm]
    change ¬ 17123 ^ (1 + 1) ∣ ((-9575280240463663352074741994342632397057609276481751422379415119659970560000000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00012_01974_pow_dvd : Elkies28.K28R009.datum159.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00012_a row00012_b} := by
  rw [← row00012_01974_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00012_01974_pow_mem : scaledRaw row00012_a row00012_b ∈
    Elkies28.K28R009.datum159.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00012_01974_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 17123. -/
theorem row00012_01974_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨1974, by decide⟩).asIdeal.absNorm = 17123 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00012_ordinaryPrime_01974]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R009.datum159 ⟨1974, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00012_01974_mem : scaledRaw row00012_a row00012_b ∈ Elkies28.K28R009.datum159.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00012_01974_pow_mem

/-- Original 2191, retained 2191: p=19309, rawRoot=5654, actual exponent 1. -/
theorem row00012_02191_multiplicity : multiplicity (Elkies28.K28R010.datum176.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00012_a row00012_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R010.datum176 ⟨2191, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00012_a row00012_b
    (Or.inl (by norm_num [row00012_a]))
    (certOfDatum Elkies28.K28R010.datum176 ⟨2191, by decide⟩)
  · change ¬ (19309 : ℤ) ∣ row00012_b
    norm_num [row00012_b]
  · change (row00012_a : ZMod 19309) + (row00012_b : ZMod 19309) * (5654 : ZMod 19309) = 0
    norm_num [row00012_a, row00012_b]
    decide +kernel
  · rw [row00012_scaledNorm]
    change 19309 ^ 1 ∣ ((-9575280240463663352074741994342632397057609276481751422379415119659970560000000000) : ℤ).natAbs
    norm_num
  · rw [row00012_scaledNorm]
    change ¬ 19309 ^ (1 + 1) ∣ ((-9575280240463663352074741994342632397057609276481751422379415119659970560000000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00012_02191_pow_dvd : Elkies28.K28R010.datum176.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00012_a row00012_b} := by
  rw [← row00012_02191_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00012_02191_pow_mem : scaledRaw row00012_a row00012_b ∈
    Elkies28.K28R010.datum176.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00012_02191_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 19309. -/
theorem row00012_02191_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨2191, by decide⟩).asIdeal.absNorm = 19309 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00012_ordinaryPrime_02191]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R010.datum176 ⟨2191, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00012_02191_mem : scaledRaw row00012_a row00012_b ∈ Elkies28.K28R010.datum176.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00012_02191_pow_mem

/-- Original 11693, retained 11693: p=124213, rawRoot=90195, actual exponent 1. -/
theorem row00012_11693_multiplicity : multiplicity (Elkies28.K28R058.datum076.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00012_a row00012_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R058.datum076 ⟨11693, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00012_a row00012_b
    (Or.inl (by norm_num [row00012_a]))
    (certOfDatum Elkies28.K28R058.datum076 ⟨11693, by decide⟩)
  · change ¬ (124213 : ℤ) ∣ row00012_b
    norm_num [row00012_b]
  · change (row00012_a : ZMod 124213) + (row00012_b : ZMod 124213) * (90195 : ZMod 124213) = 0
    norm_num [row00012_a, row00012_b]
    decide +kernel
  · rw [row00012_scaledNorm]
    change 124213 ^ 1 ∣ ((-9575280240463663352074741994342632397057609276481751422379415119659970560000000000) : ℤ).natAbs
    norm_num
  · rw [row00012_scaledNorm]
    change ¬ 124213 ^ (1 + 1) ∣ ((-9575280240463663352074741994342632397057609276481751422379415119659970560000000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00012_11693_pow_dvd : Elkies28.K28R058.datum076.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00012_a row00012_b} := by
  rw [← row00012_11693_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00012_11693_pow_mem : scaledRaw row00012_a row00012_b ∈
    Elkies28.K28R058.datum076.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00012_11693_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 124213. -/
theorem row00012_11693_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨11693, by decide⟩).asIdeal.absNorm = 124213 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00012_ordinaryPrime_11693]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R058.datum076 ⟨11693, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00012_11693_mem : scaledRaw row00012_a row00012_b ∈ Elkies28.K28R058.datum076.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00012_11693_pow_mem

/-- Original 14711, retained 14711: p=159779, rawRoot=107942, actual exponent 1. -/
theorem row00012_14711_multiplicity : multiplicity (Elkies28.K28R073.datum094.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00012_a row00012_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R073.datum094 ⟨14711, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00012_a row00012_b
    (Or.inl (by norm_num [row00012_a]))
    (certOfDatum Elkies28.K28R073.datum094 ⟨14711, by decide⟩)
  · change ¬ (159779 : ℤ) ∣ row00012_b
    norm_num [row00012_b]
  · change (row00012_a : ZMod 159779) + (row00012_b : ZMod 159779) * (107942 : ZMod 159779) = 0
    norm_num [row00012_a, row00012_b]
    decide +kernel
  · rw [row00012_scaledNorm]
    change 159779 ^ 1 ∣ ((-9575280240463663352074741994342632397057609276481751422379415119659970560000000000) : ℤ).natAbs
    norm_num
  · rw [row00012_scaledNorm]
    change ¬ 159779 ^ (1 + 1) ∣ ((-9575280240463663352074741994342632397057609276481751422379415119659970560000000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00012_14711_pow_dvd : Elkies28.K28R073.datum094.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00012_a row00012_b} := by
  rw [← row00012_14711_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00012_14711_pow_mem : scaledRaw row00012_a row00012_b ∈
    Elkies28.K28R073.datum094.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00012_14711_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 159779. -/
theorem row00012_14711_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨14711, by decide⟩).asIdeal.absNorm = 159779 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00012_ordinaryPrime_14711]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R073.datum094 ⟨14711, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00012_14711_mem : scaledRaw row00012_a row00012_b ∈ Elkies28.K28R073.datum094.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00012_14711_pow_mem

/-- Original 29300, retained 29300: p=341771, rawRoot=60317, actual exponent 1. -/
theorem row00012_29300_multiplicity : multiplicity (Elkies28.K28Q029.datum283.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00012_a row00012_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q029.datum283 ⟨29300, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00012_a row00012_b
    (Or.inl (by norm_num [row00012_a]))
    (certOfDatum Elkies28.K28Q029.datum283 ⟨29300, by decide⟩)
  · change ¬ (341771 : ℤ) ∣ row00012_b
    norm_num [row00012_b]
  · change (row00012_a : ZMod 341771) + (row00012_b : ZMod 341771) * (60317 : ZMod 341771) = 0
    norm_num [row00012_a, row00012_b]
    decide +kernel
  · rw [row00012_scaledNorm]
    change 341771 ^ 1 ∣ ((-9575280240463663352074741994342632397057609276481751422379415119659970560000000000) : ℤ).natAbs
    norm_num
  · rw [row00012_scaledNorm]
    change ¬ 341771 ^ (1 + 1) ∣ ((-9575280240463663352074741994342632397057609276481751422379415119659970560000000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00012_29300_pow_dvd : Elkies28.K28Q029.datum283.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00012_a row00012_b} := by
  rw [← row00012_29300_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00012_29300_pow_mem : scaledRaw row00012_a row00012_b ∈
    Elkies28.K28Q029.datum283.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00012_29300_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 341771. -/
theorem row00012_29300_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨29300, by decide⟩).asIdeal.absNorm = 341771 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00012_ordinaryPrime_29300]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q029.datum283 ⟨29300, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00012_29300_mem : scaledRaw row00012_a row00012_b ∈ Elkies28.K28Q029.datum283.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00012_29300_pow_mem

/-- Original 37054, retained 37054: p=442439, rawRoot=81685, actual exponent 1. -/
theorem row00012_37054_multiplicity : multiplicity (Elkies28.K28Q049.datum037.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00012_a row00012_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q049.datum037 ⟨37054, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00012_a row00012_b
    (Or.inl (by norm_num [row00012_a]))
    (certOfDatum Elkies28.K28Q049.datum037 ⟨37054, by decide⟩)
  · change ¬ (442439 : ℤ) ∣ row00012_b
    norm_num [row00012_b]
  · change (row00012_a : ZMod 442439) + (row00012_b : ZMod 442439) * (81685 : ZMod 442439) = 0
    norm_num [row00012_a, row00012_b]
    decide +kernel
  · rw [row00012_scaledNorm]
    change 442439 ^ 1 ∣ ((-9575280240463663352074741994342632397057609276481751422379415119659970560000000000) : ℤ).natAbs
    norm_num
  · rw [row00012_scaledNorm]
    change ¬ 442439 ^ (1 + 1) ∣ ((-9575280240463663352074741994342632397057609276481751422379415119659970560000000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00012_37054_pow_dvd : Elkies28.K28Q049.datum037.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00012_a row00012_b} := by
  rw [← row00012_37054_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00012_37054_pow_mem : scaledRaw row00012_a row00012_b ∈
    Elkies28.K28Q049.datum037.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00012_37054_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 442439. -/
theorem row00012_37054_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨37054, by decide⟩).asIdeal.absNorm = 442439 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00012_ordinaryPrime_37054]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q049.datum037 ⟨37054, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00012_37054_mem : scaledRaw row00012_a row00012_b ∈ Elkies28.K28Q049.datum037.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00012_37054_pow_mem

/-- Original 78716, retained 78569: p=1003411, rawRoot=695593, actual exponent 1. -/
theorem row00012_78569_multiplicity : multiplicity (Elkies28.K28Z031.datum299.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00012_a row00012_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z031.datum299 ⟨78716, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00012_a row00012_b
    (Or.inl (by norm_num [row00012_a]))
    (certOfDatum Elkies28.K28Z031.datum299 ⟨78716, by decide⟩)
  · change ¬ (1003411 : ℤ) ∣ row00012_b
    norm_num [row00012_b]
  · change (row00012_a : ZMod 1003411) + (row00012_b : ZMod 1003411) * (695593 : ZMod 1003411) = 0
    norm_num [row00012_a, row00012_b]
    decide +kernel
  · rw [row00012_scaledNorm]
    change 1003411 ^ 1 ∣ ((-9575280240463663352074741994342632397057609276481751422379415119659970560000000000) : ℤ).natAbs
    norm_num
  · rw [row00012_scaledNorm]
    change ¬ 1003411 ^ (1 + 1) ∣ ((-9575280240463663352074741994342632397057609276481751422379415119659970560000000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00012_78569_pow_dvd : Elkies28.K28Z031.datum299.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00012_a row00012_b} := by
  rw [← row00012_78569_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00012_78569_pow_mem : scaledRaw row00012_a row00012_b ∈
    Elkies28.K28Z031.datum299.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00012_78569_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 1003411. -/
theorem row00012_78569_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨78569, by decide⟩).asIdeal.absNorm = 1003411 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00012_ordinaryPrime_78569]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z031.datum299 ⟨78716, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00012_78569_mem : scaledRaw row00012_a row00012_b ∈ Elkies28.K28Z031.datum299.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00012_78569_pow_mem

end
end Elkies28.NonScalar.GeneratedPilotValuations.Rows012013
