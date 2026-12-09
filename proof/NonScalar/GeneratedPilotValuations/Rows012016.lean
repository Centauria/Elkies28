-- Generated independently by scripts/non-scalar/generate_pilot_valuations.py; do not edit.
-- Generic RawKummer certificates for ordinary entries in actual signed rows 12 through 15.
-- Actual b and actual norm valuation are used; no TSV-derived membership assumption is made.
import NonScalar.GeneratedLookup.Pilot000020
import NonScalar.PrimeBridge
import NonScalar.RawArithmetic
import RawKummer

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.GeneratedPilotValuations.Rows012016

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

/-- Actual coefficients of RelationInput row 13; s = a*c1-b*k. -/
def row00013_a : ℤ := (-14789325973497)
def row00013_b : ℤ := 4

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -14692930265513991178654212996). -/
theorem row00013_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00013_a row00013_b) = (-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00013_a, row00013_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Actual coefficients of RelationInput row 14; s = a*c1-b*k. -/
def row00014_a : ℤ := (-14788957049708)
def row00014_b : ℤ := 1

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -4383353119871492218763873249). -/
theorem row00014_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00014_a row00014_b) = (-9574390821793565864372509590277959521259506097705436671464550743781511495680000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00014_a, row00014_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Actual coefficients of RelationInput row 15; s = a*c1-b*k. -/
def row00015_a : ℤ := (-14788945354626)
def row00015_b : ℤ := 1

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -4383352371115770092576097249). -/
theorem row00015_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00015_a row00015_b) = (-9574374375133178164797963298384116289384097559160510958728652964976697180160000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00015_a, row00015_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Original 24, retained 24: p=59, rawRoot=58, actual exponent 1. -/
theorem row00012_00024_multiplicity : multiplicity (Elkies28.K28R000.datum009.primeIdeal)
    (Ideal.span {scaledRaw row00012_a row00012_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum009 ⟨24, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00012_a row00012_b
    (Or.inl (by norm_num [row00012_a]))
    (certOfDatum Elkies28.K28R000.datum009 ⟨24, by decide⟩)
  · change ¬ (59 : ℤ) ∣ row00012_b
    norm_num [row00012_b]
  · change (row00012_a : ZMod 59) + (row00012_b : ZMod 59) * (58 : ZMod 59) = 0
    norm_num [row00012_a, row00012_b]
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
theorem row00012_00037_multiplicity : multiplicity (Elkies28.K28R000.datum022.primeIdeal)
    (Ideal.span {scaledRaw row00012_a row00012_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum022 ⟨37, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00012_a row00012_b
    (Or.inl (by norm_num [row00012_a]))
    (certOfDatum Elkies28.K28R000.datum022 ⟨37, by decide⟩)
  · change ¬ (131 : ℤ) ∣ row00012_b
    norm_num [row00012_b]
  · change (row00012_a : ZMod 131) + (row00012_b : ZMod 131) * (95 : ZMod 131) = 0
    norm_num [row00012_a, row00012_b]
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
theorem row00012_00301_multiplicity : multiplicity (Elkies28.K28R001.datum086.primeIdeal)
    (Ideal.span {scaledRaw row00012_a row00012_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum086 ⟨301, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00012_a row00012_b
    (Or.inl (by norm_num [row00012_a]))
    (certOfDatum Elkies28.K28R001.datum086 ⟨301, by decide⟩)
  · change ¬ (1901 : ℤ) ∣ row00012_b
    norm_num [row00012_b]
  · change (row00012_a : ZMod 1901) + (row00012_b : ZMod 1901) * (951 : ZMod 1901) = 0
    norm_num [row00012_a, row00012_b]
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
theorem row00012_00700_multiplicity : multiplicity (Elkies28.K28R003.datum085.primeIdeal)
    (Ideal.span {scaledRaw row00012_a row00012_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum085 ⟨700, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00012_a row00012_b
    (Or.inl (by norm_num [row00012_a]))
    (certOfDatum Elkies28.K28R003.datum085 ⟨700, by decide⟩)
  · change ¬ (5413 : ℤ) ∣ row00012_b
    norm_num [row00012_b]
  · change (row00012_a : ZMod 5413) + (row00012_b : ZMod 5413) * (2791 : ZMod 5413) = 0
    norm_num [row00012_a, row00012_b]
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
theorem row00012_01005_multiplicity : multiplicity (Elkies28.K28R004.datum190.primeIdeal)
    (Ideal.span {scaledRaw row00012_a row00012_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R004.datum190 ⟨1005, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00012_a row00012_b
    (Or.inl (by norm_num [row00012_a]))
    (certOfDatum Elkies28.K28R004.datum190 ⟨1005, by decide⟩)
  · change ¬ (7867 : ℤ) ∣ row00012_b
    norm_num [row00012_b]
  · change (row00012_a : ZMod 7867) + (row00012_b : ZMod 7867) * (4335 : ZMod 7867) = 0
    norm_num [row00012_a, row00012_b]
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
theorem row00012_01974_multiplicity : multiplicity (Elkies28.K28R009.datum159.primeIdeal)
    (Ideal.span {scaledRaw row00012_a row00012_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R009.datum159 ⟨1974, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00012_a row00012_b
    (Or.inl (by norm_num [row00012_a]))
    (certOfDatum Elkies28.K28R009.datum159 ⟨1974, by decide⟩)
  · change ¬ (17123 : ℤ) ∣ row00012_b
    norm_num [row00012_b]
  · change (row00012_a : ZMod 17123) + (row00012_b : ZMod 17123) * (16308 : ZMod 17123) = 0
    norm_num [row00012_a, row00012_b]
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
theorem row00012_02191_multiplicity : multiplicity (Elkies28.K28R010.datum176.primeIdeal)
    (Ideal.span {scaledRaw row00012_a row00012_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R010.datum176 ⟨2191, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00012_a row00012_b
    (Or.inl (by norm_num [row00012_a]))
    (certOfDatum Elkies28.K28R010.datum176 ⟨2191, by decide⟩)
  · change ¬ (19309 : ℤ) ∣ row00012_b
    norm_num [row00012_b]
  · change (row00012_a : ZMod 19309) + (row00012_b : ZMod 19309) * (5654 : ZMod 19309) = 0
    norm_num [row00012_a, row00012_b]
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
theorem row00012_11693_multiplicity : multiplicity (Elkies28.K28R058.datum076.primeIdeal)
    (Ideal.span {scaledRaw row00012_a row00012_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R058.datum076 ⟨11693, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00012_a row00012_b
    (Or.inl (by norm_num [row00012_a]))
    (certOfDatum Elkies28.K28R058.datum076 ⟨11693, by decide⟩)
  · change ¬ (124213 : ℤ) ∣ row00012_b
    norm_num [row00012_b]
  · change (row00012_a : ZMod 124213) + (row00012_b : ZMod 124213) * (90195 : ZMod 124213) = 0
    norm_num [row00012_a, row00012_b]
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
theorem row00012_14711_multiplicity : multiplicity (Elkies28.K28R073.datum094.primeIdeal)
    (Ideal.span {scaledRaw row00012_a row00012_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R073.datum094 ⟨14711, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00012_a row00012_b
    (Or.inl (by norm_num [row00012_a]))
    (certOfDatum Elkies28.K28R073.datum094 ⟨14711, by decide⟩)
  · change ¬ (159779 : ℤ) ∣ row00012_b
    norm_num [row00012_b]
  · change (row00012_a : ZMod 159779) + (row00012_b : ZMod 159779) * (107942 : ZMod 159779) = 0
    norm_num [row00012_a, row00012_b]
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
theorem row00012_29300_multiplicity : multiplicity (Elkies28.K28Q029.datum283.primeIdeal)
    (Ideal.span {scaledRaw row00012_a row00012_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q029.datum283 ⟨29300, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00012_a row00012_b
    (Or.inl (by norm_num [row00012_a]))
    (certOfDatum Elkies28.K28Q029.datum283 ⟨29300, by decide⟩)
  · change ¬ (341771 : ℤ) ∣ row00012_b
    norm_num [row00012_b]
  · change (row00012_a : ZMod 341771) + (row00012_b : ZMod 341771) * (60317 : ZMod 341771) = 0
    norm_num [row00012_a, row00012_b]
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
theorem row00012_37054_multiplicity : multiplicity (Elkies28.K28Q049.datum037.primeIdeal)
    (Ideal.span {scaledRaw row00012_a row00012_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q049.datum037 ⟨37054, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00012_a row00012_b
    (Or.inl (by norm_num [row00012_a]))
    (certOfDatum Elkies28.K28Q049.datum037 ⟨37054, by decide⟩)
  · change ¬ (442439 : ℤ) ∣ row00012_b
    norm_num [row00012_b]
  · change (row00012_a : ZMod 442439) + (row00012_b : ZMod 442439) * (81685 : ZMod 442439) = 0
    norm_num [row00012_a, row00012_b]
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
theorem row00012_78569_multiplicity : multiplicity (Elkies28.K28Z031.datum299.primeIdeal)
    (Ideal.span {scaledRaw row00012_a row00012_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z031.datum299 ⟨78716, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00012_a row00012_b
    (Or.inl (by norm_num [row00012_a]))
    (certOfDatum Elkies28.K28Z031.datum299 ⟨78716, by decide⟩)
  · change ¬ (1003411 : ℤ) ∣ row00012_b
    norm_num [row00012_b]
  · change (row00012_a : ZMod 1003411) + (row00012_b : ZMod 1003411) * (695593 : ZMod 1003411) = 0
    norm_num [row00012_a, row00012_b]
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

/-- Original 1128, retained 1128: p=9187, rawRoot=1504, actual exponent 1. -/
theorem row00013_01128_multiplicity : multiplicity (Elkies28.K28R005.datum113.primeIdeal)
    (Ideal.span {scaledRaw row00013_a row00013_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R005.datum113 ⟨1128, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00013_a row00013_b
    (Or.inl (by norm_num [row00013_a]))
    (certOfDatum Elkies28.K28R005.datum113 ⟨1128, by decide⟩)
  · change ¬ (9187 : ℤ) ∣ row00013_b
    norm_num [row00013_b]
  · change (row00013_a : ZMod 9187) + (row00013_b : ZMod 9187) * (1504 : ZMod 9187) = 0
    norm_num [row00013_a, row00013_b]
  · rw [row00013_scaledNorm]
    change 9187 ^ 1 ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num
  · rw [row00013_scaledNorm]
    change ¬ 9187 ^ (1 + 1) ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00013_01128_pow_dvd : Elkies28.K28R005.datum113.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00013_a row00013_b} := by
  rw [← row00013_01128_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00013_01128_pow_mem : scaledRaw row00013_a row00013_b ∈
    Elkies28.K28R005.datum113.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00013_01128_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 9187. -/
theorem row00013_01128_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨1128, by decide⟩).asIdeal.absNorm = 9187 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00013_ordinaryPrime_01128]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R005.datum113 ⟨1128, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00013_01128_mem : scaledRaw row00013_a row00013_b ∈ Elkies28.K28R005.datum113.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00013_01128_pow_mem

/-- Original 1208, retained 1208: p=9871, rawRoot=5744, actual exponent 1. -/
theorem row00013_01208_multiplicity : multiplicity (Elkies28.K28R005.datum193.primeIdeal)
    (Ideal.span {scaledRaw row00013_a row00013_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R005.datum193 ⟨1208, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00013_a row00013_b
    (Or.inl (by norm_num [row00013_a]))
    (certOfDatum Elkies28.K28R005.datum193 ⟨1208, by decide⟩)
  · change ¬ (9871 : ℤ) ∣ row00013_b
    norm_num [row00013_b]
  · change (row00013_a : ZMod 9871) + (row00013_b : ZMod 9871) * (5744 : ZMod 9871) = 0
    norm_num [row00013_a, row00013_b]
  · rw [row00013_scaledNorm]
    change 9871 ^ 1 ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num
  · rw [row00013_scaledNorm]
    change ¬ 9871 ^ (1 + 1) ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00013_01208_pow_dvd : Elkies28.K28R005.datum193.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00013_a row00013_b} := by
  rw [← row00013_01208_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00013_01208_pow_mem : scaledRaw row00013_a row00013_b ∈
    Elkies28.K28R005.datum193.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00013_01208_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 9871. -/
theorem row00013_01208_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨1208, by decide⟩).asIdeal.absNorm = 9871 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00013_ordinaryPrime_01208]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R005.datum193 ⟨1208, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00013_01208_mem : scaledRaw row00013_a row00013_b ∈ Elkies28.K28R005.datum193.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00013_01208_pow_mem

/-- Original 10645, retained 10645: p=112663, rawRoot=112143, actual exponent 1. -/
theorem row00013_10645_multiplicity : multiplicity (Elkies28.K28R053.datum028.primeIdeal)
    (Ideal.span {scaledRaw row00013_a row00013_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R053.datum028 ⟨10645, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00013_a row00013_b
    (Or.inl (by norm_num [row00013_a]))
    (certOfDatum Elkies28.K28R053.datum028 ⟨10645, by decide⟩)
  · change ¬ (112663 : ℤ) ∣ row00013_b
    norm_num [row00013_b]
  · change (row00013_a : ZMod 112663) + (row00013_b : ZMod 112663) * (112143 : ZMod 112663) = 0
    norm_num [row00013_a, row00013_b]
  · rw [row00013_scaledNorm]
    change 112663 ^ 1 ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num
  · rw [row00013_scaledNorm]
    change ¬ 112663 ^ (1 + 1) ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00013_10645_pow_dvd : Elkies28.K28R053.datum028.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00013_a row00013_b} := by
  rw [← row00013_10645_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00013_10645_pow_mem : scaledRaw row00013_a row00013_b ∈
    Elkies28.K28R053.datum028.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00013_10645_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 112663. -/
theorem row00013_10645_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨10645, by decide⟩).asIdeal.absNorm = 112663 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00013_ordinaryPrime_10645]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R053.datum028 ⟨10645, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00013_10645_mem : scaledRaw row00013_a row00013_b ∈ Elkies28.K28R053.datum028.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00013_10645_pow_mem

/-- Original 11333, retained 11333: p=119983, rawRoot=66207, actual exponent 1. -/
theorem row00013_11333_multiplicity : multiplicity (Elkies28.K28R056.datum116.primeIdeal)
    (Ideal.span {scaledRaw row00013_a row00013_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R056.datum116 ⟨11333, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00013_a row00013_b
    (Or.inl (by norm_num [row00013_a]))
    (certOfDatum Elkies28.K28R056.datum116 ⟨11333, by decide⟩)
  · change ¬ (119983 : ℤ) ∣ row00013_b
    norm_num [row00013_b]
  · change (row00013_a : ZMod 119983) + (row00013_b : ZMod 119983) * (66207 : ZMod 119983) = 0
    norm_num [row00013_a, row00013_b]
  · rw [row00013_scaledNorm]
    change 119983 ^ 1 ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num
  · rw [row00013_scaledNorm]
    change ¬ 119983 ^ (1 + 1) ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00013_11333_pow_dvd : Elkies28.K28R056.datum116.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00013_a row00013_b} := by
  rw [← row00013_11333_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00013_11333_pow_mem : scaledRaw row00013_a row00013_b ∈
    Elkies28.K28R056.datum116.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00013_11333_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 119983. -/
theorem row00013_11333_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨11333, by decide⟩).asIdeal.absNorm = 119983 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00013_ordinaryPrime_11333]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R056.datum116 ⟨11333, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00013_11333_mem : scaledRaw row00013_a row00013_b ∈ Elkies28.K28R056.datum116.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00013_11333_pow_mem

/-- Original 20082, retained 20082: p=225503, rawRoot=146960, actual exponent 1. -/
theorem row00013_20082_multiplicity : multiplicity (Elkies28.K28Q006.datum265.primeIdeal)
    (Ideal.span {scaledRaw row00013_a row00013_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q006.datum265 ⟨20082, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00013_a row00013_b
    (Or.inl (by norm_num [row00013_a]))
    (certOfDatum Elkies28.K28Q006.datum265 ⟨20082, by decide⟩)
  · change ¬ (225503 : ℤ) ∣ row00013_b
    norm_num [row00013_b]
  · change (row00013_a : ZMod 225503) + (row00013_b : ZMod 225503) * (146960 : ZMod 225503) = 0
    norm_num [row00013_a, row00013_b]
  · rw [row00013_scaledNorm]
    change 225503 ^ 1 ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num
  · rw [row00013_scaledNorm]
    change ¬ 225503 ^ (1 + 1) ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00013_20082_pow_dvd : Elkies28.K28Q006.datum265.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00013_a row00013_b} := by
  rw [← row00013_20082_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00013_20082_pow_mem : scaledRaw row00013_a row00013_b ∈
    Elkies28.K28Q006.datum265.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00013_20082_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 225503. -/
theorem row00013_20082_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨20082, by decide⟩).asIdeal.absNorm = 225503 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00013_ordinaryPrime_20082]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q006.datum265 ⟨20082, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00013_20082_mem : scaledRaw row00013_a row00013_b ∈ Elkies28.K28Q006.datum265.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00013_20082_pow_mem

/-- Original 28801, retained 28801: p=335417, rawRoot=301824, actual exponent 1. -/
theorem row00013_28801_multiplicity : multiplicity (Elkies28.K28Q028.datum184.primeIdeal)
    (Ideal.span {scaledRaw row00013_a row00013_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q028.datum184 ⟨28801, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00013_a row00013_b
    (Or.inl (by norm_num [row00013_a]))
    (certOfDatum Elkies28.K28Q028.datum184 ⟨28801, by decide⟩)
  · change ¬ (335417 : ℤ) ∣ row00013_b
    norm_num [row00013_b]
  · change (row00013_a : ZMod 335417) + (row00013_b : ZMod 335417) * (301824 : ZMod 335417) = 0
    norm_num [row00013_a, row00013_b]
  · rw [row00013_scaledNorm]
    change 335417 ^ 1 ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num
  · rw [row00013_scaledNorm]
    change ¬ 335417 ^ (1 + 1) ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00013_28801_pow_dvd : Elkies28.K28Q028.datum184.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00013_a row00013_b} := by
  rw [← row00013_28801_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00013_28801_pow_mem : scaledRaw row00013_a row00013_b ∈
    Elkies28.K28Q028.datum184.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00013_28801_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 335417. -/
theorem row00013_28801_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨28801, by decide⟩).asIdeal.absNorm = 335417 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00013_ordinaryPrime_28801]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q028.datum184 ⟨28801, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00013_28801_mem : scaledRaw row00013_a row00013_b ∈ Elkies28.K28Q028.datum184.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00013_28801_pow_mem

/-- Original 29481, retained 29481: p=343997, rawRoot=51825, actual exponent 1. -/
theorem row00013_29481_multiplicity : multiplicity (Elkies28.K28Q030.datum064.primeIdeal)
    (Ideal.span {scaledRaw row00013_a row00013_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q030.datum064 ⟨29481, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00013_a row00013_b
    (Or.inl (by norm_num [row00013_a]))
    (certOfDatum Elkies28.K28Q030.datum064 ⟨29481, by decide⟩)
  · change ¬ (343997 : ℤ) ∣ row00013_b
    norm_num [row00013_b]
  · change (row00013_a : ZMod 343997) + (row00013_b : ZMod 343997) * (51825 : ZMod 343997) = 0
    norm_num [row00013_a, row00013_b]
  · rw [row00013_scaledNorm]
    change 343997 ^ 1 ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num
  · rw [row00013_scaledNorm]
    change ¬ 343997 ^ (1 + 1) ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00013_29481_pow_dvd : Elkies28.K28Q030.datum064.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00013_a row00013_b} := by
  rw [← row00013_29481_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00013_29481_pow_mem : scaledRaw row00013_a row00013_b ∈
    Elkies28.K28Q030.datum064.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00013_29481_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 343997. -/
theorem row00013_29481_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨29481, by decide⟩).asIdeal.absNorm = 343997 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00013_ordinaryPrime_29481]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q030.datum064 ⟨29481, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00013_29481_mem : scaledRaw row00013_a row00013_b ∈ Elkies28.K28Q030.datum064.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00013_29481_pow_mem

/-- Original 54676, retained 54665: p=677213, rawRoot=267307, actual exponent 1. -/
theorem row00013_54665_multiplicity : multiplicity (Elkies28.K28Z007.datum259.primeIdeal)
    (Ideal.span {scaledRaw row00013_a row00013_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z007.datum259 ⟨54676, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00013_a row00013_b
    (Or.inl (by norm_num [row00013_a]))
    (certOfDatum Elkies28.K28Z007.datum259 ⟨54676, by decide⟩)
  · change ¬ (677213 : ℤ) ∣ row00013_b
    norm_num [row00013_b]
  · change (row00013_a : ZMod 677213) + (row00013_b : ZMod 677213) * (267307 : ZMod 677213) = 0
    norm_num [row00013_a, row00013_b]
  · rw [row00013_scaledNorm]
    change 677213 ^ 1 ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num
  · rw [row00013_scaledNorm]
    change ¬ 677213 ^ (1 + 1) ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00013_54665_pow_dvd : Elkies28.K28Z007.datum259.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00013_a row00013_b} := by
  rw [← row00013_54665_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00013_54665_pow_mem : scaledRaw row00013_a row00013_b ∈
    Elkies28.K28Z007.datum259.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00013_54665_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 677213. -/
theorem row00013_54665_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨54665, by decide⟩).asIdeal.absNorm = 677213 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00013_ordinaryPrime_54665]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z007.datum259 ⟨54676, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00013_54665_mem : scaledRaw row00013_a row00013_b ∈ Elkies28.K28Z007.datum259.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00013_54665_pow_mem

/-- Original 68273, retained 68200: p=861293, rawRoot=249027, actual exponent 1. -/
theorem row00013_68200_multiplicity : multiplicity (Elkies28.K28Z020.datum856.primeIdeal)
    (Ideal.span {scaledRaw row00013_a row00013_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z020.datum856 ⟨68273, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00013_a row00013_b
    (Or.inl (by norm_num [row00013_a]))
    (certOfDatum Elkies28.K28Z020.datum856 ⟨68273, by decide⟩)
  · change ¬ (861293 : ℤ) ∣ row00013_b
    norm_num [row00013_b]
  · change (row00013_a : ZMod 861293) + (row00013_b : ZMod 861293) * (249027 : ZMod 861293) = 0
    norm_num [row00013_a, row00013_b]
  · rw [row00013_scaledNorm]
    change 861293 ^ 1 ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num
  · rw [row00013_scaledNorm]
    change ¬ 861293 ^ (1 + 1) ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00013_68200_pow_dvd : Elkies28.K28Z020.datum856.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00013_a row00013_b} := by
  rw [← row00013_68200_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00013_68200_pow_mem : scaledRaw row00013_a row00013_b ∈
    Elkies28.K28Z020.datum856.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00013_68200_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 861293. -/
theorem row00013_68200_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨68200, by decide⟩).asIdeal.absNorm = 861293 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00013_ordinaryPrime_68200]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z020.datum856 ⟨68273, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00013_68200_mem : scaledRaw row00013_a row00013_b ∈ Elkies28.K28Z020.datum856.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00013_68200_pow_mem

/-- Original 90184, retained 89904: p=1163137, rawRoot=158744, actual exponent 1. -/
theorem row00013_89904_multiplicity : multiplicity (Elkies28.K28Z042.datum767.primeIdeal)
    (Ideal.span {scaledRaw row00013_a row00013_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z042.datum767 ⟨90184, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00013_a row00013_b
    (Or.inl (by norm_num [row00013_a]))
    (certOfDatum Elkies28.K28Z042.datum767 ⟨90184, by decide⟩)
  · change ¬ (1163137 : ℤ) ∣ row00013_b
    norm_num [row00013_b]
  · change (row00013_a : ZMod 1163137) + (row00013_b : ZMod 1163137) * (158744 : ZMod 1163137) = 0
    norm_num [row00013_a, row00013_b]
  · rw [row00013_scaledNorm]
    change 1163137 ^ 1 ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num
  · rw [row00013_scaledNorm]
    change ¬ 1163137 ^ (1 + 1) ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00013_89904_pow_dvd : Elkies28.K28Z042.datum767.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00013_a row00013_b} := by
  rw [← row00013_89904_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00013_89904_pow_mem : scaledRaw row00013_a row00013_b ∈
    Elkies28.K28Z042.datum767.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00013_89904_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 1163137. -/
theorem row00013_89904_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨89904, by decide⟩).asIdeal.absNorm = 1163137 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00013_ordinaryPrime_89904]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z042.datum767 ⟨90184, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00013_89904_mem : scaledRaw row00013_a row00013_b ∈ Elkies28.K28Z042.datum767.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00013_89904_pow_mem

/-- Original 157, retained 157: p=821, rawRoot=128, actual exponent 1. -/
theorem row00014_00157_multiplicity : multiplicity (Elkies28.K28R000.datum142.primeIdeal)
    (Ideal.span {scaledRaw row00014_a row00014_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum142 ⟨157, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00014_a row00014_b
    (Or.inl (by norm_num [row00014_a]))
    (certOfDatum Elkies28.K28R000.datum142 ⟨157, by decide⟩)
  · change ¬ (821 : ℤ) ∣ row00014_b
    norm_num [row00014_b]
  · change (row00014_a : ZMod 821) + (row00014_b : ZMod 821) * (128 : ZMod 821) = 0
    norm_num [row00014_a, row00014_b]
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
theorem row00014_00383_multiplicity : multiplicity (Elkies28.K28R001.datum168.primeIdeal)
    (Ideal.span {scaledRaw row00014_a row00014_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum168 ⟨383, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00014_a row00014_b
    (Or.inl (by norm_num [row00014_a]))
    (certOfDatum Elkies28.K28R001.datum168 ⟨383, by decide⟩)
  · change ¬ (2657 : ℤ) ∣ row00014_b
    norm_num [row00014_b]
  · change (row00014_a : ZMod 2657) + (row00014_b : ZMod 2657) * (847 : ZMod 2657) = 0
    norm_num [row00014_a, row00014_b]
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
theorem row00014_01451_multiplicity : multiplicity (Elkies28.K28R007.datum036.primeIdeal)
    (Ideal.span {scaledRaw row00014_a row00014_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R007.datum036 ⟨1451, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00014_a row00014_b
    (Or.inl (by norm_num [row00014_a]))
    (certOfDatum Elkies28.K28R007.datum036 ⟨1451, by decide⟩)
  · change ¬ (12269 : ℤ) ∣ row00014_b
    norm_num [row00014_b]
  · change (row00014_a : ZMod 12269) + (row00014_b : ZMod 12269) * (680 : ZMod 12269) = 0
    norm_num [row00014_a, row00014_b]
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
theorem row00014_03693_multiplicity : multiplicity (Elkies28.K28R018.datum078.primeIdeal)
    (Ideal.span {scaledRaw row00014_a row00014_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R018.datum078 ⟨3693, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00014_a row00014_b
    (Or.inl (by norm_num [row00014_a]))
    (certOfDatum Elkies28.K28R018.datum078 ⟨3693, by decide⟩)
  · change ¬ (35083 : ℤ) ∣ row00014_b
    norm_num [row00014_b]
  · change (row00014_a : ZMod 35083) + (row00014_b : ZMod 35083) * (10949 : ZMod 35083) = 0
    norm_num [row00014_a, row00014_b]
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
theorem row00014_05767_multiplicity : multiplicity (Elkies28.K28R028.datum150.primeIdeal)
    (Ideal.span {scaledRaw row00014_a row00014_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R028.datum150 ⟨5767, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00014_a row00014_b
    (Or.inl (by norm_num [row00014_a]))
    (certOfDatum Elkies28.K28R028.datum150 ⟨5767, by decide⟩)
  · change ¬ (57587 : ℤ) ∣ row00014_b
    norm_num [row00014_b]
  · change (row00014_a : ZMod 57587) + (row00014_b : ZMod 57587) * (17439 : ZMod 57587) = 0
    norm_num [row00014_a, row00014_b]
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
theorem row00014_05837_multiplicity : multiplicity (Elkies28.K28R029.datum020.primeIdeal)
    (Ideal.span {scaledRaw row00014_a row00014_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R029.datum020 ⟨5837, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00014_a row00014_b
    (Or.inl (by norm_num [row00014_a]))
    (certOfDatum Elkies28.K28R029.datum020 ⟨5837, by decide⟩)
  · change ¬ (58369 : ℤ) ∣ row00014_b
    norm_num [row00014_b]
  · change (row00014_a : ZMod 58369) + (row00014_b : ZMod 58369) * (17568 : ZMod 58369) = 0
    norm_num [row00014_a, row00014_b]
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
theorem row00014_07037_multiplicity : multiplicity (Elkies28.K28R035.datum020.primeIdeal)
    (Ideal.span {scaledRaw row00014_a row00014_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R035.datum020 ⟨7037, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00014_a row00014_b
    (Or.inl (by norm_num [row00014_a]))
    (certOfDatum Elkies28.K28R035.datum020 ⟨7037, by decide⟩)
  · change ¬ (71347 : ℤ) ∣ row00014_b
    norm_num [row00014_b]
  · change (row00014_a : ZMod 71347) + (row00014_b : ZMod 71347) * (62150 : ZMod 71347) = 0
    norm_num [row00014_a, row00014_b]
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
theorem row00014_13825_multiplicity : multiplicity (Elkies28.K28R069.datum008.primeIdeal)
    (Ideal.span {scaledRaw row00014_a row00014_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R069.datum008 ⟨13825, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00014_a row00014_b
    (Or.inl (by norm_num [row00014_a]))
    (certOfDatum Elkies28.K28R069.datum008 ⟨13825, by decide⟩)
  · change ¬ (149143 : ℤ) ∣ row00014_b
    norm_num [row00014_b]
  · change (row00014_a : ZMod 149143) + (row00014_b : ZMod 149143) * (108054 : ZMod 149143) = 0
    norm_num [row00014_a, row00014_b]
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
theorem row00014_16049_multiplicity : multiplicity (Elkies28.K28R080.datum032.primeIdeal)
    (Ideal.span {scaledRaw row00014_a row00014_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R080.datum032 ⟨16049, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00014_a row00014_b
    (Or.inl (by norm_num [row00014_a]))
    (certOfDatum Elkies28.K28R080.datum032 ⟨16049, by decide⟩)
  · change ¬ (175277 : ℤ) ∣ row00014_b
    norm_num [row00014_b]
  · change (row00014_a : ZMod 175277) + (row00014_b : ZMod 175277) * (137864 : ZMod 175277) = 0
    norm_num [row00014_a, row00014_b]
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
theorem row00014_56102_multiplicity : multiplicity (Elkies28.K28Z008.datum701.primeIdeal)
    (Ideal.span {scaledRaw row00014_a row00014_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z008.datum701 ⟨56118, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00014_a row00014_b
    (Or.inl (by norm_num [row00014_a]))
    (certOfDatum Elkies28.K28Z008.datum701 ⟨56118, by decide⟩)
  · change ¬ (696623 : ℤ) ∣ row00014_b
    norm_num [row00014_b]
  · change (row00014_a : ZMod 696623) + (row00014_b : ZMod 696623) * (464454 : ZMod 696623) = 0
    norm_num [row00014_a, row00014_b]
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
theorem row00014_86678_multiplicity : multiplicity (Elkies28.K28Z039.datum490.primeIdeal)
    (Ideal.span {scaledRaw row00014_a row00014_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z039.datum490 ⟨86907, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00014_a row00014_b
    (Or.inl (by norm_num [row00014_a]))
    (certOfDatum Elkies28.K28Z039.datum490 ⟨86907, by decide⟩)
  · change ¬ (1116911 : ℤ) ∣ row00014_b
    norm_num [row00014_b]
  · change (row00014_a : ZMod 1116911) + (row00014_b : ZMod 1116911) * (1045724 : ZMod 1116911) = 0
    norm_num [row00014_a, row00014_b]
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

/-- Original 22, retained 22: p=59, rawRoot=22, actual exponent 1. -/
theorem row00015_00022_multiplicity : multiplicity (Elkies28.K28R000.datum007.primeIdeal)
    (Ideal.span {scaledRaw row00015_a row00015_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum007 ⟨22, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00015_a row00015_b
    (Or.inl (by norm_num [row00015_a]))
    (certOfDatum Elkies28.K28R000.datum007 ⟨22, by decide⟩)
  · change ¬ (59 : ℤ) ∣ row00015_b
    norm_num [row00015_b]
  · change (row00015_a : ZMod 59) + (row00015_b : ZMod 59) * (22 : ZMod 59) = 0
    norm_num [row00015_a, row00015_b]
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
theorem row00015_00042_multiplicity : multiplicity (Elkies28.K28R000.datum027.primeIdeal)
    (Ideal.span {scaledRaw row00015_a row00015_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum027 ⟨42, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00015_a row00015_b
    (Or.inl (by norm_num [row00015_a]))
    (certOfDatum Elkies28.K28R000.datum027 ⟨42, by decide⟩)
  · change ¬ (157 : ℤ) ∣ row00015_b
    norm_num [row00015_b]
  · change (row00015_a : ZMod 157) + (row00015_b : ZMod 157) * (93 : ZMod 157) = 0
    norm_num [row00015_a, row00015_b]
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
theorem row00015_00057_multiplicity : multiplicity (Elkies28.K28R000.datum042.primeIdeal)
    (Ideal.span {scaledRaw row00015_a row00015_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum042 ⟨57, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00015_a row00015_b
    (Or.inl (by norm_num [row00015_a]))
    (certOfDatum Elkies28.K28R000.datum042 ⟨57, by decide⟩)
  · change ¬ (257 : ℤ) ∣ row00015_b
    norm_num [row00015_b]
  · change (row00015_a : ZMod 257) + (row00015_b : ZMod 257) * (205 : ZMod 257) = 0
    norm_num [row00015_a, row00015_b]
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
theorem row00015_00068_multiplicity : multiplicity (Elkies28.K28R000.datum053.primeIdeal)
    (Ideal.span {scaledRaw row00015_a row00015_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum053 ⟨68, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00015_a row00015_b
    (Or.inl (by norm_num [row00015_a]))
    (certOfDatum Elkies28.K28R000.datum053 ⟨68, by decide⟩)
  · change ¬ (311 : ℤ) ∣ row00015_b
    norm_num [row00015_b]
  · change (row00015_a : ZMod 311) + (row00015_b : ZMod 311) * (243 : ZMod 311) = 0
    norm_num [row00015_a, row00015_b]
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
theorem row00015_00094_multiplicity : multiplicity (Elkies28.K28R000.datum079.primeIdeal)
    (Ideal.span {scaledRaw row00015_a row00015_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum079 ⟨94, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00015_a row00015_b
    (Or.inl (by norm_num [row00015_a]))
    (certOfDatum Elkies28.K28R000.datum079 ⟨94, by decide⟩)
  · change ¬ (457 : ℤ) ∣ row00015_b
    norm_num [row00015_b]
  · change (row00015_a : ZMod 457) + (row00015_b : ZMod 457) * (48 : ZMod 457) = 0
    norm_num [row00015_a, row00015_b]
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
theorem row00015_00124_multiplicity : multiplicity (Elkies28.K28R000.datum109.primeIdeal)
    (Ideal.span {scaledRaw row00015_a row00015_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum109 ⟨124, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00015_a row00015_b
    (Or.inl (by norm_num [row00015_a]))
    (certOfDatum Elkies28.K28R000.datum109 ⟨124, by decide⟩)
  · change ¬ (641 : ℤ) ∣ row00015_b
    norm_num [row00015_b]
  · change (row00015_a : ZMod 641) + (row00015_b : ZMod 641) * (206 : ZMod 641) = 0
    norm_num [row00015_a, row00015_b]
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
theorem row00015_00152_multiplicity : multiplicity (Elkies28.K28R000.datum137.primeIdeal)
    (Ideal.span {scaledRaw row00015_a row00015_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum137 ⟨152, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00015_a row00015_b
    (Or.inl (by norm_num [row00015_a]))
    (certOfDatum Elkies28.K28R000.datum137 ⟨152, by decide⟩)
  · change ¬ (787 : ℤ) ∣ row00015_b
    norm_num [row00015_b]
  · change (row00015_a : ZMod 787) + (row00015_b : ZMod 787) * (757 : ZMod 787) = 0
    norm_num [row00015_a, row00015_b]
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
theorem row00015_00193_multiplicity : multiplicity (Elkies28.K28R000.datum178.primeIdeal)
    (Ideal.span {scaledRaw row00015_a row00015_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum178 ⟨193, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00015_a row00015_b
    (Or.inl (by norm_num [row00015_a]))
    (certOfDatum Elkies28.K28R000.datum178 ⟨193, by decide⟩)
  · change ¬ (1019 : ℤ) ∣ row00015_b
    norm_num [row00015_b]
  · change (row00015_a : ZMod 1019) + (row00015_b : ZMod 1019) * (162 : ZMod 1019) = 0
    norm_num [row00015_a, row00015_b]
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
theorem row00015_00241_multiplicity : multiplicity (Elkies28.K28R001.datum026.primeIdeal)
    (Ideal.span {scaledRaw row00015_a row00015_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum026 ⟨241, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00015_a row00015_b
    (Or.inl (by norm_num [row00015_a]))
    (certOfDatum Elkies28.K28R001.datum026 ⟨241, by decide⟩)
  · change ¬ (1303 : ℤ) ∣ row00015_b
    norm_num [row00015_b]
  · change (row00015_a : ZMod 1303) + (row00015_b : ZMod 1303) * (1162 : ZMod 1303) = 0
    norm_num [row00015_a, row00015_b]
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
theorem row00015_06476_multiplicity : multiplicity (Elkies28.K28R032.datum059.primeIdeal)
    (Ideal.span {scaledRaw row00015_a row00015_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R032.datum059 ⟨6476, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00015_a row00015_b
    (Or.inl (by norm_num [row00015_a]))
    (certOfDatum Elkies28.K28R032.datum059 ⟨6476, by decide⟩)
  · change ¬ (65179 : ℤ) ∣ row00015_b
    norm_num [row00015_b]
  · change (row00015_a : ZMod 65179) + (row00015_b : ZMod 65179) * (45921 : ZMod 65179) = 0
    norm_num [row00015_a, row00015_b]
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
theorem row00015_06931_multiplicity : multiplicity (Elkies28.K28R034.datum114.primeIdeal)
    (Ideal.span {scaledRaw row00015_a row00015_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R034.datum114 ⟨6931, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00015_a row00015_b
    (Or.inl (by norm_num [row00015_a]))
    (certOfDatum Elkies28.K28R034.datum114 ⟨6931, by decide⟩)
  · change ¬ (70199 : ℤ) ∣ row00015_b
    norm_num [row00015_b]
  · change (row00015_a : ZMod 70199) + (row00015_b : ZMod 70199) * (18764 : ZMod 70199) = 0
    norm_num [row00015_a, row00015_b]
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
theorem row00015_29104_multiplicity : multiplicity (Elkies28.K28Q029.datum087.primeIdeal)
    (Ideal.span {scaledRaw row00015_a row00015_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q029.datum087 ⟨29104, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00015_a row00015_b
    (Or.inl (by norm_num [row00015_a]))
    (certOfDatum Elkies28.K28Q029.datum087 ⟨29104, by decide⟩)
  · change ¬ (339103 : ℤ) ∣ row00015_b
    norm_num [row00015_b]
  · change (row00015_a : ZMod 339103) + (row00015_b : ZMod 339103) * (239158 : ZMod 339103) = 0
    norm_num [row00015_a, row00015_b]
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
theorem row00015_50941_multiplicity : multiplicity (Elkies28.K28Z003.datum533.primeIdeal)
    (Ideal.span {scaledRaw row00015_a row00015_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z003.datum533 ⟨50950, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00015_a row00015_b
    (Or.inl (by norm_num [row00015_a]))
    (certOfDatum Elkies28.K28Z003.datum533 ⟨50950, by decide⟩)
  · change ¬ (626581 : ℤ) ∣ row00015_b
    norm_num [row00015_b]
  · change (row00015_a : ZMod 626581) + (row00015_b : ZMod 626581) * (257959 : ZMod 626581) = 0
    norm_num [row00015_a, row00015_b]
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
theorem row00015_85058_multiplicity : multiplicity (Elkies28.K28Z037.datum852.primeIdeal)
    (Ideal.span {scaledRaw row00015_a row00015_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z037.datum852 ⟨85269, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00015_a row00015_b
    (Or.inl (by norm_num [row00015_a]))
    (certOfDatum Elkies28.K28Z037.datum852 ⟨85269, by decide⟩)
  · change ¬ (1094089 : ℤ) ∣ row00015_b
    norm_num [row00015_b]
  · change (row00015_a : ZMod 1094089) + (row00015_b : ZMod 1094089) * (1015967 : ZMod 1094089) = 0
    norm_num [row00015_a, row00015_b]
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
end Elkies28.NonScalar.GeneratedPilotValuations.Rows012016
