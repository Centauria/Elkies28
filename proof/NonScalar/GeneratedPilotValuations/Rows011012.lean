-- Generated independently by scripts/non-scalar/generate_pilot_valuations.py; do not edit.
-- Generic RawKummer certificates for ordinary entries in actual signed rows 11 through 11.
-- Actual b and actual norm valuation are used; no TSV-derived membership assumption is made.
import NonScalar.GeneratedLookup.Pilot000020
import NonScalar.PrimeBridge
import NonScalar.RawArithmetic
import RawKummer

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.GeneratedPilotValuations.Rows011012

noncomputable section

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open Elkies28.K28CompactRoot Elkies28.K28RowSixteen
open Elkies28.NonScalar.PrimeBridge Elkies28.NonScalar.RawArithmetic

/-- Actual coefficients of RelationInput row 11; s = a*c1-b*k. -/
def row00011_a : ℤ := (-14789935487563)
def row00011_b : ℤ := 2

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -7819933604518655706405442498). -/
theorem row00011_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00011_a row00011_b) = (-16136619237022814746166292905574307766761037098590594246748149337043375849472000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00011_a, row00011_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Original 16, retained 16: p=31, rawRoot=3, actual exponent 1. -/
theorem row00011_00016_multiplicity : multiplicity (Elkies28.K28R000.datum001.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00011_a row00011_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum001 ⟨16, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00011_a row00011_b
    (Or.inl (by norm_num [row00011_a]))
    (certOfDatum Elkies28.K28R000.datum001 ⟨16, by decide⟩)
  · change ¬ (31 : ℤ) ∣ row00011_b
    norm_num [row00011_b]
  · change (row00011_a : ZMod 31) + (row00011_b : ZMod 31) * (3 : ZMod 31) = 0
    norm_num [row00011_a, row00011_b]
    decide +kernel
  · rw [row00011_scaledNorm]
    change 31 ^ 1 ∣ ((-16136619237022814746166292905574307766761037098590594246748149337043375849472000000) : ℤ).natAbs
    norm_num
  · rw [row00011_scaledNorm]
    change ¬ 31 ^ (1 + 1) ∣ ((-16136619237022814746166292905574307766761037098590594246748149337043375849472000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00011_00016_pow_dvd : Elkies28.K28R000.datum001.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00011_a row00011_b} := by
  rw [← row00011_00016_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00011_00016_pow_mem : scaledRaw row00011_a row00011_b ∈
    Elkies28.K28R000.datum001.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00011_00016_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 31. -/
theorem row00011_00016_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨16, by decide⟩).asIdeal.absNorm = 31 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00011_ordinaryPrime_00016]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum001 ⟨16, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00011_00016_mem : scaledRaw row00011_a row00011_b ∈ Elkies28.K28R000.datum001.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00011_00016_pow_mem

/-- Original 25, retained 25: p=67, rawRoot=51, actual exponent 1. -/
theorem row00011_00025_multiplicity : multiplicity (Elkies28.K28R000.datum010.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00011_a row00011_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum010 ⟨25, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00011_a row00011_b
    (Or.inl (by norm_num [row00011_a]))
    (certOfDatum Elkies28.K28R000.datum010 ⟨25, by decide⟩)
  · change ¬ (67 : ℤ) ∣ row00011_b
    norm_num [row00011_b]
  · change (row00011_a : ZMod 67) + (row00011_b : ZMod 67) * (51 : ZMod 67) = 0
    norm_num [row00011_a, row00011_b]
    decide +kernel
  · rw [row00011_scaledNorm]
    change 67 ^ 1 ∣ ((-16136619237022814746166292905574307766761037098590594246748149337043375849472000000) : ℤ).natAbs
    norm_num
  · rw [row00011_scaledNorm]
    change ¬ 67 ^ (1 + 1) ∣ ((-16136619237022814746166292905574307766761037098590594246748149337043375849472000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00011_00025_pow_dvd : Elkies28.K28R000.datum010.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00011_a row00011_b} := by
  rw [← row00011_00025_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00011_00025_pow_mem : scaledRaw row00011_a row00011_b ∈
    Elkies28.K28R000.datum010.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00011_00025_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 67. -/
theorem row00011_00025_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨25, by decide⟩).asIdeal.absNorm = 67 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00011_ordinaryPrime_00025]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum010 ⟨25, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00011_00025_mem : scaledRaw row00011_a row00011_b ∈ Elkies28.K28R000.datum010.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00011_00025_pow_mem

/-- Original 54, retained 54: p=251, rawRoot=23, actual exponent 1. -/
theorem row00011_00054_multiplicity : multiplicity (Elkies28.K28R000.datum039.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00011_a row00011_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum039 ⟨54, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00011_a row00011_b
    (Or.inl (by norm_num [row00011_a]))
    (certOfDatum Elkies28.K28R000.datum039 ⟨54, by decide⟩)
  · change ¬ (251 : ℤ) ∣ row00011_b
    norm_num [row00011_b]
  · change (row00011_a : ZMod 251) + (row00011_b : ZMod 251) * (23 : ZMod 251) = 0
    norm_num [row00011_a, row00011_b]
    decide +kernel
  · rw [row00011_scaledNorm]
    change 251 ^ 1 ∣ ((-16136619237022814746166292905574307766761037098590594246748149337043375849472000000) : ℤ).natAbs
    norm_num
  · rw [row00011_scaledNorm]
    change ¬ 251 ^ (1 + 1) ∣ ((-16136619237022814746166292905574307766761037098590594246748149337043375849472000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00011_00054_pow_dvd : Elkies28.K28R000.datum039.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00011_a row00011_b} := by
  rw [← row00011_00054_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00011_00054_pow_mem : scaledRaw row00011_a row00011_b ∈
    Elkies28.K28R000.datum039.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00011_00054_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 251. -/
theorem row00011_00054_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨54, by decide⟩).asIdeal.absNorm = 251 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00011_ordinaryPrime_00054]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum039 ⟨54, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00011_00054_mem : scaledRaw row00011_a row00011_b ∈ Elkies28.K28R000.datum039.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00011_00054_pow_mem

/-- Original 581, retained 581: p=4339, rawRoot=1166, actual exponent 1. -/
theorem row00011_00581_multiplicity : multiplicity (Elkies28.K28R002.datum166.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00011_a row00011_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R002.datum166 ⟨581, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00011_a row00011_b
    (Or.inl (by norm_num [row00011_a]))
    (certOfDatum Elkies28.K28R002.datum166 ⟨581, by decide⟩)
  · change ¬ (4339 : ℤ) ∣ row00011_b
    norm_num [row00011_b]
  · change (row00011_a : ZMod 4339) + (row00011_b : ZMod 4339) * (1166 : ZMod 4339) = 0
    norm_num [row00011_a, row00011_b]
    decide +kernel
  · rw [row00011_scaledNorm]
    change 4339 ^ 1 ∣ ((-16136619237022814746166292905574307766761037098590594246748149337043375849472000000) : ℤ).natAbs
    norm_num
  · rw [row00011_scaledNorm]
    change ¬ 4339 ^ (1 + 1) ∣ ((-16136619237022814746166292905574307766761037098590594246748149337043375849472000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00011_00581_pow_dvd : Elkies28.K28R002.datum166.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00011_a row00011_b} := by
  rw [← row00011_00581_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00011_00581_pow_mem : scaledRaw row00011_a row00011_b ∈
    Elkies28.K28R002.datum166.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00011_00581_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 4339. -/
theorem row00011_00581_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨581, by decide⟩).asIdeal.absNorm = 4339 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00011_ordinaryPrime_00581]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R002.datum166 ⟨581, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00011_00581_mem : scaledRaw row00011_a row00011_b ∈ Elkies28.K28R002.datum166.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00011_00581_pow_mem

/-- Original 653, retained 653: p=4969, rawRoot=2262, actual exponent 1. -/
theorem row00011_00653_multiplicity : multiplicity (Elkies28.K28R003.datum038.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00011_a row00011_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum038 ⟨653, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00011_a row00011_b
    (Or.inl (by norm_num [row00011_a]))
    (certOfDatum Elkies28.K28R003.datum038 ⟨653, by decide⟩)
  · change ¬ (4969 : ℤ) ∣ row00011_b
    norm_num [row00011_b]
  · change (row00011_a : ZMod 4969) + (row00011_b : ZMod 4969) * (2262 : ZMod 4969) = 0
    norm_num [row00011_a, row00011_b]
    decide +kernel
  · rw [row00011_scaledNorm]
    change 4969 ^ 1 ∣ ((-16136619237022814746166292905574307766761037098590594246748149337043375849472000000) : ℤ).natAbs
    norm_num
  · rw [row00011_scaledNorm]
    change ¬ 4969 ^ (1 + 1) ∣ ((-16136619237022814746166292905574307766761037098590594246748149337043375849472000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00011_00653_pow_dvd : Elkies28.K28R003.datum038.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00011_a row00011_b} := by
  rw [← row00011_00653_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00011_00653_pow_mem : scaledRaw row00011_a row00011_b ∈
    Elkies28.K28R003.datum038.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00011_00653_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 4969. -/
theorem row00011_00653_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨653, by decide⟩).asIdeal.absNorm = 4969 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00011_ordinaryPrime_00653]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum038 ⟨653, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00011_00653_mem : scaledRaw row00011_a row00011_b ∈ Elkies28.K28R003.datum038.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00011_00653_pow_mem

/-- Original 735, retained 735: p=5749, rawRoot=2708, actual exponent 1. -/
theorem row00011_00735_multiplicity : multiplicity (Elkies28.K28R003.datum120.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00011_a row00011_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum120 ⟨735, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00011_a row00011_b
    (Or.inl (by norm_num [row00011_a]))
    (certOfDatum Elkies28.K28R003.datum120 ⟨735, by decide⟩)
  · change ¬ (5749 : ℤ) ∣ row00011_b
    norm_num [row00011_b]
  · change (row00011_a : ZMod 5749) + (row00011_b : ZMod 5749) * (2708 : ZMod 5749) = 0
    norm_num [row00011_a, row00011_b]
    decide +kernel
  · rw [row00011_scaledNorm]
    change 5749 ^ 1 ∣ ((-16136619237022814746166292905574307766761037098590594246748149337043375849472000000) : ℤ).natAbs
    norm_num
  · rw [row00011_scaledNorm]
    change ¬ 5749 ^ (1 + 1) ∣ ((-16136619237022814746166292905574307766761037098590594246748149337043375849472000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00011_00735_pow_dvd : Elkies28.K28R003.datum120.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00011_a row00011_b} := by
  rw [← row00011_00735_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00011_00735_pow_mem : scaledRaw row00011_a row00011_b ∈
    Elkies28.K28R003.datum120.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00011_00735_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 5749. -/
theorem row00011_00735_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨735, by decide⟩).asIdeal.absNorm = 5749 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00011_ordinaryPrime_00735]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum120 ⟨735, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00011_00735_mem : scaledRaw row00011_a row00011_b ∈ Elkies28.K28R003.datum120.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00011_00735_pow_mem

/-- Original 1315, retained 1315: p=11003, rawRoot=786, actual exponent 1. -/
theorem row00011_01315_multiplicity : multiplicity (Elkies28.K28R006.datum100.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00011_a row00011_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R006.datum100 ⟨1315, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00011_a row00011_b
    (Or.inl (by norm_num [row00011_a]))
    (certOfDatum Elkies28.K28R006.datum100 ⟨1315, by decide⟩)
  · change ¬ (11003 : ℤ) ∣ row00011_b
    norm_num [row00011_b]
  · change (row00011_a : ZMod 11003) + (row00011_b : ZMod 11003) * (786 : ZMod 11003) = 0
    norm_num [row00011_a, row00011_b]
    decide +kernel
  · rw [row00011_scaledNorm]
    change 11003 ^ 1 ∣ ((-16136619237022814746166292905574307766761037098590594246748149337043375849472000000) : ℤ).natAbs
    norm_num
  · rw [row00011_scaledNorm]
    change ¬ 11003 ^ (1 + 1) ∣ ((-16136619237022814746166292905574307766761037098590594246748149337043375849472000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00011_01315_pow_dvd : Elkies28.K28R006.datum100.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00011_a row00011_b} := by
  rw [← row00011_01315_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00011_01315_pow_mem : scaledRaw row00011_a row00011_b ∈
    Elkies28.K28R006.datum100.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00011_01315_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 11003. -/
theorem row00011_01315_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨1315, by decide⟩).asIdeal.absNorm = 11003 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00011_ordinaryPrime_01315]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R006.datum100 ⟨1315, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00011_01315_mem : scaledRaw row00011_a row00011_b ∈ Elkies28.K28R006.datum100.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00011_01315_pow_mem

/-- Original 5540, retained 5540: p=55249, rawRoot=6149, actual exponent 1. -/
theorem row00011_05540_multiplicity : multiplicity (Elkies28.K28R027.datum123.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00011_a row00011_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R027.datum123 ⟨5540, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00011_a row00011_b
    (Or.inl (by norm_num [row00011_a]))
    (certOfDatum Elkies28.K28R027.datum123 ⟨5540, by decide⟩)
  · change ¬ (55249 : ℤ) ∣ row00011_b
    norm_num [row00011_b]
  · change (row00011_a : ZMod 55249) + (row00011_b : ZMod 55249) * (6149 : ZMod 55249) = 0
    norm_num [row00011_a, row00011_b]
    decide +kernel
  · rw [row00011_scaledNorm]
    change 55249 ^ 1 ∣ ((-16136619237022814746166292905574307766761037098590594246748149337043375849472000000) : ℤ).natAbs
    norm_num
  · rw [row00011_scaledNorm]
    change ¬ 55249 ^ (1 + 1) ∣ ((-16136619237022814746166292905574307766761037098590594246748149337043375849472000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00011_05540_pow_dvd : Elkies28.K28R027.datum123.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00011_a row00011_b} := by
  rw [← row00011_05540_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00011_05540_pow_mem : scaledRaw row00011_a row00011_b ∈
    Elkies28.K28R027.datum123.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00011_05540_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 55249. -/
theorem row00011_05540_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨5540, by decide⟩).asIdeal.absNorm = 55249 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00011_ordinaryPrime_05540]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R027.datum123 ⟨5540, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00011_05540_mem : scaledRaw row00011_a row00011_b ∈ Elkies28.K28R027.datum123.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00011_05540_pow_mem

/-- Original 10363, retained 10363: p=109357, rawRoot=92926, actual exponent 1. -/
theorem row00011_10363_multiplicity : multiplicity (Elkies28.K28R051.datum146.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00011_a row00011_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R051.datum146 ⟨10363, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00011_a row00011_b
    (Or.inl (by norm_num [row00011_a]))
    (certOfDatum Elkies28.K28R051.datum146 ⟨10363, by decide⟩)
  · change ¬ (109357 : ℤ) ∣ row00011_b
    norm_num [row00011_b]
  · change (row00011_a : ZMod 109357) + (row00011_b : ZMod 109357) * (92926 : ZMod 109357) = 0
    norm_num [row00011_a, row00011_b]
    decide +kernel
  · rw [row00011_scaledNorm]
    change 109357 ^ 1 ∣ ((-16136619237022814746166292905574307766761037098590594246748149337043375849472000000) : ℤ).natAbs
    norm_num
  · rw [row00011_scaledNorm]
    change ¬ 109357 ^ (1 + 1) ∣ ((-16136619237022814746166292905574307766761037098590594246748149337043375849472000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00011_10363_pow_dvd : Elkies28.K28R051.datum146.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00011_a row00011_b} := by
  rw [← row00011_10363_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00011_10363_pow_mem : scaledRaw row00011_a row00011_b ∈
    Elkies28.K28R051.datum146.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00011_10363_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 109357. -/
theorem row00011_10363_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨10363, by decide⟩).asIdeal.absNorm = 109357 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00011_ordinaryPrime_10363]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R051.datum146 ⟨10363, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00011_10363_mem : scaledRaw row00011_a row00011_b ∈ Elkies28.K28R051.datum146.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00011_10363_pow_mem

/-- Original 28379, retained 28379: p=329431, rawRoot=308659, actual exponent 1. -/
theorem row00011_28379_multiplicity : multiplicity (Elkies28.K28Q027.datum162.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00011_a row00011_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q027.datum162 ⟨28379, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00011_a row00011_b
    (Or.inl (by norm_num [row00011_a]))
    (certOfDatum Elkies28.K28Q027.datum162 ⟨28379, by decide⟩)
  · change ¬ (329431 : ℤ) ∣ row00011_b
    norm_num [row00011_b]
  · change (row00011_a : ZMod 329431) + (row00011_b : ZMod 329431) * (308659 : ZMod 329431) = 0
    norm_num [row00011_a, row00011_b]
    decide +kernel
  · rw [row00011_scaledNorm]
    change 329431 ^ 1 ∣ ((-16136619237022814746166292905574307766761037098590594246748149337043375849472000000) : ℤ).natAbs
    norm_num
  · rw [row00011_scaledNorm]
    change ¬ 329431 ^ (1 + 1) ∣ ((-16136619237022814746166292905574307766761037098590594246748149337043375849472000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00011_28379_pow_dvd : Elkies28.K28Q027.datum162.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00011_a row00011_b} := by
  rw [← row00011_28379_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00011_28379_pow_mem : scaledRaw row00011_a row00011_b ∈
    Elkies28.K28Q027.datum162.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00011_28379_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 329431. -/
theorem row00011_28379_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨28379, by decide⟩).asIdeal.absNorm = 329431 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00011_ordinaryPrime_28379]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q027.datum162 ⟨28379, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00011_28379_mem : scaledRaw row00011_a row00011_b ∈ Elkies28.K28Q027.datum162.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00011_28379_pow_mem

/-- Original 31595, retained 31595: p=371453, rawRoot=257301, actual exponent 1. -/
theorem row00011_31595_multiplicity : multiplicity (Elkies28.K28Q035.datum178.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00011_a row00011_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q035.datum178 ⟨31595, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00011_a row00011_b
    (Or.inl (by norm_num [row00011_a]))
    (certOfDatum Elkies28.K28Q035.datum178 ⟨31595, by decide⟩)
  · change ¬ (371453 : ℤ) ∣ row00011_b
    norm_num [row00011_b]
  · change (row00011_a : ZMod 371453) + (row00011_b : ZMod 371453) * (257301 : ZMod 371453) = 0
    norm_num [row00011_a, row00011_b]
    decide +kernel
  · rw [row00011_scaledNorm]
    change 371453 ^ 1 ∣ ((-16136619237022814746166292905574307766761037098590594246748149337043375849472000000) : ℤ).natAbs
    norm_num
  · rw [row00011_scaledNorm]
    change ¬ 371453 ^ (1 + 1) ∣ ((-16136619237022814746166292905574307766761037098590594246748149337043375849472000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00011_31595_pow_dvd : Elkies28.K28Q035.datum178.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00011_a row00011_b} := by
  rw [← row00011_31595_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00011_31595_pow_mem : scaledRaw row00011_a row00011_b ∈
    Elkies28.K28Q035.datum178.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00011_31595_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 371453. -/
theorem row00011_31595_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨31595, by decide⟩).asIdeal.absNorm = 371453 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00011_ordinaryPrime_31595]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q035.datum178 ⟨31595, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00011_31595_mem : scaledRaw row00011_a row00011_b ∈ Elkies28.K28Q035.datum178.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00011_31595_pow_mem

/-- Original 45914, retained 45910: p=559421, rawRoot=285385, actual exponent 1. -/
theorem row00011_45910_multiplicity : multiplicity (Elkies28.K28Q071.datum097.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00011_a row00011_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q071.datum097 ⟨45914, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00011_a row00011_b
    (Or.inl (by norm_num [row00011_a]))
    (certOfDatum Elkies28.K28Q071.datum097 ⟨45914, by decide⟩)
  · change ¬ (559421 : ℤ) ∣ row00011_b
    norm_num [row00011_b]
  · change (row00011_a : ZMod 559421) + (row00011_b : ZMod 559421) * (285385 : ZMod 559421) = 0
    norm_num [row00011_a, row00011_b]
    decide +kernel
  · rw [row00011_scaledNorm]
    change 559421 ^ 1 ∣ ((-16136619237022814746166292905574307766761037098590594246748149337043375849472000000) : ℤ).natAbs
    norm_num
  · rw [row00011_scaledNorm]
    change ¬ 559421 ^ (1 + 1) ∣ ((-16136619237022814746166292905574307766761037098590594246748149337043375849472000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00011_45910_pow_dvd : Elkies28.K28Q071.datum097.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00011_a row00011_b} := by
  rw [← row00011_45910_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00011_45910_pow_mem : scaledRaw row00011_a row00011_b ∈
    Elkies28.K28Q071.datum097.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00011_45910_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 559421. -/
theorem row00011_45910_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨45910, by decide⟩).asIdeal.absNorm = 559421 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00011_ordinaryPrime_45910]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q071.datum097 ⟨45914, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00011_45910_mem : scaledRaw row00011_a row00011_b ∈ Elkies28.K28Q071.datum097.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00011_45910_pow_mem

/-- Original 59585, retained 59556: p=743731, rawRoot=208939, actual exponent 1. -/
theorem row00011_59556_multiplicity : multiplicity (Elkies28.K28Z012.datum168.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00011_a row00011_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z012.datum168 ⟨59585, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00011_a row00011_b
    (Or.inl (by norm_num [row00011_a]))
    (certOfDatum Elkies28.K28Z012.datum168 ⟨59585, by decide⟩)
  · change ¬ (743731 : ℤ) ∣ row00011_b
    norm_num [row00011_b]
  · change (row00011_a : ZMod 743731) + (row00011_b : ZMod 743731) * (208939 : ZMod 743731) = 0
    norm_num [row00011_a, row00011_b]
    decide +kernel
  · rw [row00011_scaledNorm]
    change 743731 ^ 1 ∣ ((-16136619237022814746166292905574307766761037098590594246748149337043375849472000000) : ℤ).natAbs
    norm_num
  · rw [row00011_scaledNorm]
    change ¬ 743731 ^ (1 + 1) ∣ ((-16136619237022814746166292905574307766761037098590594246748149337043375849472000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00011_59556_pow_dvd : Elkies28.K28Z012.datum168.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00011_a row00011_b} := by
  rw [← row00011_59556_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00011_59556_pow_mem : scaledRaw row00011_a row00011_b ∈
    Elkies28.K28Z012.datum168.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00011_59556_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 743731. -/
theorem row00011_59556_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨59556, by decide⟩).asIdeal.absNorm = 743731 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00011_ordinaryPrime_59556]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z012.datum168 ⟨59585, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00011_59556_mem : scaledRaw row00011_a row00011_b ∈ Elkies28.K28Z012.datum168.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00011_59556_pow_mem

end
end Elkies28.NonScalar.GeneratedPilotValuations.Rows011012
