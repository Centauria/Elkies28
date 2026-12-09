-- Generated independently by scripts/non-scalar/generate_pilot_valuations.py; do not edit.
-- Generic RawKummer certificates for ordinary entries in actual signed rows 3 through 3.
-- Actual b and actual norm valuation are used; no TSV-derived membership assumption is made.
import NonScalar.GeneratedLookup.Pilot000020
import NonScalar.PrimeBridge
import NonScalar.RawArithmetic
import RawKummer

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.GeneratedPilotValuations.Rows003004

noncomputable section

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open Elkies28.K28CompactRoot Elkies28.K28RowSixteen
open Elkies28.NonScalar.PrimeBridge Elkies28.NonScalar.RawArithmetic

/-- Actual coefficients of RelationInput row 3; s = a*c1-b*k. -/
def row00003_a : ℤ := (-14792316996681)
def row00003_b : ℤ := 2

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -7820086076179769171923266498). -/
theorem row00003_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00003_a row00003_b) = (-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00003_a, row00003_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Original 34, retained 34: p=109, rawRoot=97, actual exponent 1. -/
theorem row00003_00034_multiplicity : multiplicity (Elkies28.K28R000.datum019.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00003_a row00003_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum019 ⟨34, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00003_a row00003_b
    (Or.inl (by norm_num [row00003_a]))
    (certOfDatum Elkies28.K28R000.datum019 ⟨34, by decide⟩)
  · change ¬ (109 : ℤ) ∣ row00003_b
    norm_num [row00003_b]
  · change (row00003_a : ZMod 109) + (row00003_b : ZMod 109) * (97 : ZMod 109) = 0
    norm_num [row00003_a, row00003_b]
    decide +kernel
  · rw [row00003_scaledNorm]
    change 109 ^ 1 ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num
  · rw [row00003_scaledNorm]
    change ¬ 109 ^ (1 + 1) ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00003_00034_pow_dvd : Elkies28.K28R000.datum019.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00003_a row00003_b} := by
  rw [← row00003_00034_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00003_00034_pow_mem : scaledRaw row00003_a row00003_b ∈
    Elkies28.K28R000.datum019.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00003_00034_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 109. -/
theorem row00003_00034_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨34, by decide⟩).asIdeal.absNorm = 109 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00003_ordinaryPrime_00034]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum019 ⟨34, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00003_00034_mem : scaledRaw row00003_a row00003_b ∈ Elkies28.K28R000.datum019.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00003_00034_pow_mem

/-- Original 68, retained 68: p=311, rawRoot=243, actual exponent 1. -/
theorem row00003_00068_multiplicity : multiplicity (Elkies28.K28R000.datum053.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00003_a row00003_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum053 ⟨68, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00003_a row00003_b
    (Or.inl (by norm_num [row00003_a]))
    (certOfDatum Elkies28.K28R000.datum053 ⟨68, by decide⟩)
  · change ¬ (311 : ℤ) ∣ row00003_b
    norm_num [row00003_b]
  · change (row00003_a : ZMod 311) + (row00003_b : ZMod 311) * (243 : ZMod 311) = 0
    norm_num [row00003_a, row00003_b]
    decide +kernel
  · rw [row00003_scaledNorm]
    change 311 ^ 1 ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num
  · rw [row00003_scaledNorm]
    change ¬ 311 ^ (1 + 1) ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00003_00068_pow_dvd : Elkies28.K28R000.datum053.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00003_a row00003_b} := by
  rw [← row00003_00068_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00003_00068_pow_mem : scaledRaw row00003_a row00003_b ∈
    Elkies28.K28R000.datum053.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00003_00068_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 311. -/
theorem row00003_00068_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨68, by decide⟩).asIdeal.absNorm = 311 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00003_ordinaryPrime_00068]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum053 ⟨68, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00003_00068_mem : scaledRaw row00003_a row00003_b ∈ Elkies28.K28R000.datum053.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00003_00068_pow_mem

/-- Original 70, retained 70: p=331, rawRoot=193, actual exponent 1. -/
theorem row00003_00070_multiplicity : multiplicity (Elkies28.K28R000.datum055.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00003_a row00003_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum055 ⟨70, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00003_a row00003_b
    (Or.inl (by norm_num [row00003_a]))
    (certOfDatum Elkies28.K28R000.datum055 ⟨70, by decide⟩)
  · change ¬ (331 : ℤ) ∣ row00003_b
    norm_num [row00003_b]
  · change (row00003_a : ZMod 331) + (row00003_b : ZMod 331) * (193 : ZMod 331) = 0
    norm_num [row00003_a, row00003_b]
    decide +kernel
  · rw [row00003_scaledNorm]
    change 331 ^ 1 ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num
  · rw [row00003_scaledNorm]
    change ¬ 331 ^ (1 + 1) ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00003_00070_pow_dvd : Elkies28.K28R000.datum055.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00003_a row00003_b} := by
  rw [← row00003_00070_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00003_00070_pow_mem : scaledRaw row00003_a row00003_b ∈
    Elkies28.K28R000.datum055.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00003_00070_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 331. -/
theorem row00003_00070_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨70, by decide⟩).asIdeal.absNorm = 331 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00003_ordinaryPrime_00070]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum055 ⟨70, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00003_00070_mem : scaledRaw row00003_a row00003_b ∈ Elkies28.K28R000.datum055.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00003_00070_pow_mem

/-- Original 1146, retained 1146: p=9349, rawRoot=4521, actual exponent 1. -/
theorem row00003_01146_multiplicity : multiplicity (Elkies28.K28R005.datum131.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00003_a row00003_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R005.datum131 ⟨1146, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00003_a row00003_b
    (Or.inl (by norm_num [row00003_a]))
    (certOfDatum Elkies28.K28R005.datum131 ⟨1146, by decide⟩)
  · change ¬ (9349 : ℤ) ∣ row00003_b
    norm_num [row00003_b]
  · change (row00003_a : ZMod 9349) + (row00003_b : ZMod 9349) * (4521 : ZMod 9349) = 0
    norm_num [row00003_a, row00003_b]
    decide +kernel
  · rw [row00003_scaledNorm]
    change 9349 ^ 1 ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num
  · rw [row00003_scaledNorm]
    change ¬ 9349 ^ (1 + 1) ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00003_01146_pow_dvd : Elkies28.K28R005.datum131.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00003_a row00003_b} := by
  rw [← row00003_01146_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00003_01146_pow_mem : scaledRaw row00003_a row00003_b ∈
    Elkies28.K28R005.datum131.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00003_01146_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 9349. -/
theorem row00003_01146_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨1146, by decide⟩).asIdeal.absNorm = 9349 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00003_ordinaryPrime_01146]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R005.datum131 ⟨1146, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00003_01146_mem : scaledRaw row00003_a row00003_b ∈ Elkies28.K28R005.datum131.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00003_01146_pow_mem

/-- Original 2887, retained 2887: p=26501, rawRoot=13302, actual exponent 1. -/
theorem row00003_02887_multiplicity : multiplicity (Elkies28.K28R014.datum072.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00003_a row00003_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R014.datum072 ⟨2887, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00003_a row00003_b
    (Or.inl (by norm_num [row00003_a]))
    (certOfDatum Elkies28.K28R014.datum072 ⟨2887, by decide⟩)
  · change ¬ (26501 : ℤ) ∣ row00003_b
    norm_num [row00003_b]
  · change (row00003_a : ZMod 26501) + (row00003_b : ZMod 26501) * (13302 : ZMod 26501) = 0
    norm_num [row00003_a, row00003_b]
    decide +kernel
  · rw [row00003_scaledNorm]
    change 26501 ^ 1 ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num
  · rw [row00003_scaledNorm]
    change ¬ 26501 ^ (1 + 1) ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00003_02887_pow_dvd : Elkies28.K28R014.datum072.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00003_a row00003_b} := by
  rw [← row00003_02887_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00003_02887_pow_mem : scaledRaw row00003_a row00003_b ∈
    Elkies28.K28R014.datum072.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00003_02887_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 26501. -/
theorem row00003_02887_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨2887, by decide⟩).asIdeal.absNorm = 26501 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00003_ordinaryPrime_02887]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R014.datum072 ⟨2887, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00003_02887_mem : scaledRaw row00003_a row00003_b ∈ Elkies28.K28R014.datum072.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00003_02887_pow_mem

/-- Original 2898, retained 2898: p=26641, rawRoot=12665, actual exponent 1. -/
theorem row00003_02898_multiplicity : multiplicity (Elkies28.K28R014.datum083.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00003_a row00003_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R014.datum083 ⟨2898, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00003_a row00003_b
    (Or.inl (by norm_num [row00003_a]))
    (certOfDatum Elkies28.K28R014.datum083 ⟨2898, by decide⟩)
  · change ¬ (26641 : ℤ) ∣ row00003_b
    norm_num [row00003_b]
  · change (row00003_a : ZMod 26641) + (row00003_b : ZMod 26641) * (12665 : ZMod 26641) = 0
    norm_num [row00003_a, row00003_b]
    decide +kernel
  · rw [row00003_scaledNorm]
    change 26641 ^ 1 ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num
  · rw [row00003_scaledNorm]
    change ¬ 26641 ^ (1 + 1) ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00003_02898_pow_dvd : Elkies28.K28R014.datum083.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00003_a row00003_b} := by
  rw [← row00003_02898_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00003_02898_pow_mem : scaledRaw row00003_a row00003_b ∈
    Elkies28.K28R014.datum083.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00003_02898_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 26641. -/
theorem row00003_02898_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨2898, by decide⟩).asIdeal.absNorm = 26641 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00003_ordinaryPrime_02898]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R014.datum083 ⟨2898, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00003_02898_mem : scaledRaw row00003_a row00003_b ∈ Elkies28.K28R014.datum083.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00003_02898_pow_mem

/-- Original 3440, retained 3440: p=32507, rawRoot=23880, actual exponent 1. -/
theorem row00003_03440_multiplicity : multiplicity (Elkies28.K28R017.datum025.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00003_a row00003_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R017.datum025 ⟨3440, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00003_a row00003_b
    (Or.inl (by norm_num [row00003_a]))
    (certOfDatum Elkies28.K28R017.datum025 ⟨3440, by decide⟩)
  · change ¬ (32507 : ℤ) ∣ row00003_b
    norm_num [row00003_b]
  · change (row00003_a : ZMod 32507) + (row00003_b : ZMod 32507) * (23880 : ZMod 32507) = 0
    norm_num [row00003_a, row00003_b]
    decide +kernel
  · rw [row00003_scaledNorm]
    change 32507 ^ 1 ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num
  · rw [row00003_scaledNorm]
    change ¬ 32507 ^ (1 + 1) ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00003_03440_pow_dvd : Elkies28.K28R017.datum025.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00003_a row00003_b} := by
  rw [← row00003_03440_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00003_03440_pow_mem : scaledRaw row00003_a row00003_b ∈
    Elkies28.K28R017.datum025.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00003_03440_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 32507. -/
theorem row00003_03440_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨3440, by decide⟩).asIdeal.absNorm = 32507 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00003_ordinaryPrime_03440]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R017.datum025 ⟨3440, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00003_03440_mem : scaledRaw row00003_a row00003_b ∈ Elkies28.K28R017.datum025.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00003_03440_pow_mem

/-- Original 7785, retained 7785: p=79147, rawRoot=1789, actual exponent 1. -/
theorem row00003_07785_multiplicity : multiplicity (Elkies28.K28R038.datum168.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00003_a row00003_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R038.datum168 ⟨7785, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00003_a row00003_b
    (Or.inl (by norm_num [row00003_a]))
    (certOfDatum Elkies28.K28R038.datum168 ⟨7785, by decide⟩)
  · change ¬ (79147 : ℤ) ∣ row00003_b
    norm_num [row00003_b]
  · change (row00003_a : ZMod 79147) + (row00003_b : ZMod 79147) * (1789 : ZMod 79147) = 0
    norm_num [row00003_a, row00003_b]
    decide +kernel
  · rw [row00003_scaledNorm]
    change 79147 ^ 1 ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num
  · rw [row00003_scaledNorm]
    change ¬ 79147 ^ (1 + 1) ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00003_07785_pow_dvd : Elkies28.K28R038.datum168.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00003_a row00003_b} := by
  rw [← row00003_07785_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00003_07785_pow_mem : scaledRaw row00003_a row00003_b ∈
    Elkies28.K28R038.datum168.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00003_07785_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 79147. -/
theorem row00003_07785_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨7785, by decide⟩).asIdeal.absNorm = 79147 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00003_ordinaryPrime_07785]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R038.datum168 ⟨7785, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00003_07785_mem : scaledRaw row00003_a row00003_b ∈ Elkies28.K28R038.datum168.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00003_07785_pow_mem

/-- Original 31292, retained 31292: p=367163, rawRoot=39860, actual exponent 1. -/
theorem row00003_31292_multiplicity : multiplicity (Elkies28.K28Q034.datum275.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00003_a row00003_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q034.datum275 ⟨31292, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00003_a row00003_b
    (Or.inl (by norm_num [row00003_a]))
    (certOfDatum Elkies28.K28Q034.datum275 ⟨31292, by decide⟩)
  · change ¬ (367163 : ℤ) ∣ row00003_b
    norm_num [row00003_b]
  · change (row00003_a : ZMod 367163) + (row00003_b : ZMod 367163) * (39860 : ZMod 367163) = 0
    norm_num [row00003_a, row00003_b]
    decide +kernel
  · rw [row00003_scaledNorm]
    change 367163 ^ 1 ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num
  · rw [row00003_scaledNorm]
    change ¬ 367163 ^ (1 + 1) ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00003_31292_pow_dvd : Elkies28.K28Q034.datum275.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00003_a row00003_b} := by
  rw [← row00003_31292_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00003_31292_pow_mem : scaledRaw row00003_a row00003_b ∈
    Elkies28.K28Q034.datum275.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00003_31292_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 367163. -/
theorem row00003_31292_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨31292, by decide⟩).asIdeal.absNorm = 367163 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00003_ordinaryPrime_31292]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q034.datum275 ⟨31292, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00003_31292_mem : scaledRaw row00003_a row00003_b ∈ Elkies28.K28Q034.datum275.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00003_31292_pow_mem

/-- Original 49638, retained 49631: p=608527, rawRoot=547731, actual exponent 1. -/
theorem row00003_49631_multiplicity : multiplicity (Elkies28.K28Z002.datum221.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00003_a row00003_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z002.datum221 ⟨49638, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00003_a row00003_b
    (Or.inl (by norm_num [row00003_a]))
    (certOfDatum Elkies28.K28Z002.datum221 ⟨49638, by decide⟩)
  · change ¬ (608527 : ℤ) ∣ row00003_b
    norm_num [row00003_b]
  · change (row00003_a : ZMod 608527) + (row00003_b : ZMod 608527) * (547731 : ZMod 608527) = 0
    norm_num [row00003_a, row00003_b]
    decide +kernel
  · rw [row00003_scaledNorm]
    change 608527 ^ 1 ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num
  · rw [row00003_scaledNorm]
    change ¬ 608527 ^ (1 + 1) ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00003_49631_pow_dvd : Elkies28.K28Z002.datum221.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00003_a row00003_b} := by
  rw [← row00003_49631_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00003_49631_pow_mem : scaledRaw row00003_a row00003_b ∈
    Elkies28.K28Z002.datum221.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00003_49631_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 608527. -/
theorem row00003_49631_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨49631, by decide⟩).asIdeal.absNorm = 608527 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00003_ordinaryPrime_49631]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z002.datum221 ⟨49638, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00003_49631_mem : scaledRaw row00003_a row00003_b ∈ Elkies28.K28Z002.datum221.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00003_49631_pow_mem

/-- Original 62593, retained 62554: p=784451, rawRoot=290714, actual exponent 1. -/
theorem row00003_62554_multiplicity : multiplicity (Elkies28.K28Z015.datum176.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00003_a row00003_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z015.datum176 ⟨62593, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00003_a row00003_b
    (Or.inl (by norm_num [row00003_a]))
    (certOfDatum Elkies28.K28Z015.datum176 ⟨62593, by decide⟩)
  · change ¬ (784451 : ℤ) ∣ row00003_b
    norm_num [row00003_b]
  · change (row00003_a : ZMod 784451) + (row00003_b : ZMod 784451) * (290714 : ZMod 784451) = 0
    norm_num [row00003_a, row00003_b]
    decide +kernel
  · rw [row00003_scaledNorm]
    change 784451 ^ 1 ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num
  · rw [row00003_scaledNorm]
    change ¬ 784451 ^ (1 + 1) ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00003_62554_pow_dvd : Elkies28.K28Z015.datum176.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00003_a row00003_b} := by
  rw [← row00003_62554_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00003_62554_pow_mem : scaledRaw row00003_a row00003_b ∈
    Elkies28.K28Z015.datum176.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00003_62554_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 784451. -/
theorem row00003_62554_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨62554, by decide⟩).asIdeal.absNorm = 784451 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00003_ordinaryPrime_62554]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z015.datum176 ⟨62593, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00003_62554_mem : scaledRaw row00003_a row00003_b ∈ Elkies28.K28Z015.datum176.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00003_62554_pow_mem

/-- Original 62750, retained 62711: p=786151, rawRoot=755903, actual exponent 1. -/
theorem row00003_62711_multiplicity : multiplicity (Elkies28.K28Z015.datum333.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00003_a row00003_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z015.datum333 ⟨62750, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00003_a row00003_b
    (Or.inl (by norm_num [row00003_a]))
    (certOfDatum Elkies28.K28Z015.datum333 ⟨62750, by decide⟩)
  · change ¬ (786151 : ℤ) ∣ row00003_b
    norm_num [row00003_b]
  · change (row00003_a : ZMod 786151) + (row00003_b : ZMod 786151) * (755903 : ZMod 786151) = 0
    norm_num [row00003_a, row00003_b]
    decide +kernel
  · rw [row00003_scaledNorm]
    change 786151 ^ 1 ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num
  · rw [row00003_scaledNorm]
    change ¬ 786151 ^ (1 + 1) ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00003_62711_pow_dvd : Elkies28.K28Z015.datum333.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00003_a row00003_b} := by
  rw [← row00003_62711_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00003_62711_pow_mem : scaledRaw row00003_a row00003_b ∈
    Elkies28.K28Z015.datum333.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00003_62711_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 786151. -/
theorem row00003_62711_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨62711, by decide⟩).asIdeal.absNorm = 786151 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00003_ordinaryPrime_62711]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z015.datum333 ⟨62750, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00003_62711_mem : scaledRaw row00003_a row00003_b ∈ Elkies28.K28Z015.datum333.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00003_62711_pow_mem

end
end Elkies28.NonScalar.GeneratedPilotValuations.Rows003004
