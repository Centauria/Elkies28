-- Generated independently by scripts/non-scalar/generate_pilot_valuations.py; do not edit.
-- Generic RawKummer certificates for ordinary entries in actual signed rows 8 through 11.
-- Actual b and actual norm valuation are used; no TSV-derived membership assumption is made.
import NonScalar.GeneratedLookup.Pilot000020
import NonScalar.PrimeBridge
import NonScalar.RawArithmetic
import RawKummer

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.GeneratedPilotValuations.Rows008012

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

/-- Actual coefficients of RelationInput row 9; s = a*c1-b*k. -/
def row00009_a : ℤ := (-14790567796487)
def row00009_b : ℤ := 2

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -7819974086913306419652674498). -/
theorem row00009_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00009_a row00009_b) = (-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00009_a, row00009_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Actual coefficients of RelationInput row 10; s = a*c1-b*k. -/
def row00010_a : ℤ := (-14790343424595)
def row00010_b : ℤ := 4

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -14692995405915025653884676996). -/
theorem row00010_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00010_a row00010_b) = (-15970459650557063679126909511909888196655986251810524016665343890013133930496000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00010_a, row00010_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Actual coefficients of RelationInput row 11; s = a*c1-b*k. -/
def row00011_a : ℤ := (-14789935487563)
def row00011_b : ℤ := 2

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -7819933604518655706405442498). -/
theorem row00011_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00011_a row00011_b) = (-16136619237022814746166292905574307766761037098590594246748149337043375849472000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00011_a, row00011_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Original 16, retained 16: p=31, rawRoot=3, actual exponent 2. -/
theorem row00008_00016_multiplicity : multiplicity (Elkies28.K28R000.datum001.primeIdeal)
    (Ideal.span {scaledRaw row00008_a row00008_b}) = 2 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum001 ⟨16, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00008_a row00008_b
    (Or.inl (by norm_num [row00008_a]))
    (certOfDatum Elkies28.K28R000.datum001 ⟨16, by decide⟩)
  · change ¬ (31 : ℤ) ∣ row00008_b
    norm_num [row00008_b]
  · change (row00008_a : ZMod 31) + (row00008_b : ZMod 31) * (3 : ZMod 31) = 0
    norm_num [row00008_a, row00008_b]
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
theorem row00008_00018_multiplicity : multiplicity (Elkies28.K28R000.datum003.primeIdeal)
    (Ideal.span {scaledRaw row00008_a row00008_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum003 ⟨18, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00008_a row00008_b
    (Or.inl (by norm_num [row00008_a]))
    (certOfDatum Elkies28.K28R000.datum003 ⟨18, by decide⟩)
  · change ¬ (41 : ℤ) ∣ row00008_b
    norm_num [row00008_b]
  · change (row00008_a : ZMod 41) + (row00008_b : ZMod 41) * (19 : ZMod 41) = 0
    norm_num [row00008_a, row00008_b]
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
theorem row00008_00068_multiplicity : multiplicity (Elkies28.K28R000.datum053.primeIdeal)
    (Ideal.span {scaledRaw row00008_a row00008_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum053 ⟨68, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00008_a row00008_b
    (Or.inl (by norm_num [row00008_a]))
    (certOfDatum Elkies28.K28R000.datum053 ⟨68, by decide⟩)
  · change ¬ (311 : ℤ) ∣ row00008_b
    norm_num [row00008_b]
  · change (row00008_a : ZMod 311) + (row00008_b : ZMod 311) * (243 : ZMod 311) = 0
    norm_num [row00008_a, row00008_b]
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
theorem row00008_00074_multiplicity : multiplicity (Elkies28.K28R000.datum059.primeIdeal)
    (Ideal.span {scaledRaw row00008_a row00008_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum059 ⟨74, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00008_a row00008_b
    (Or.inl (by norm_num [row00008_a]))
    (certOfDatum Elkies28.K28R000.datum059 ⟨74, by decide⟩)
  · change ¬ (347 : ℤ) ∣ row00008_b
    norm_num [row00008_b]
  · change (row00008_a : ZMod 347) + (row00008_b : ZMod 347) * (101 : ZMod 347) = 0
    norm_num [row00008_a, row00008_b]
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
theorem row00008_00108_multiplicity : multiplicity (Elkies28.K28R000.datum093.primeIdeal)
    (Ideal.span {scaledRaw row00008_a row00008_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum093 ⟨108, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00008_a row00008_b
    (Or.inl (by norm_num [row00008_a]))
    (certOfDatum Elkies28.K28R000.datum093 ⟨108, by decide⟩)
  · change ¬ (557 : ℤ) ∣ row00008_b
    norm_num [row00008_b]
  · change (row00008_a : ZMod 557) + (row00008_b : ZMod 557) * (67 : ZMod 557) = 0
    norm_num [row00008_a, row00008_b]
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
theorem row00008_00161_multiplicity : multiplicity (Elkies28.K28R000.datum146.primeIdeal)
    (Ideal.span {scaledRaw row00008_a row00008_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum146 ⟨161, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00008_a row00008_b
    (Or.inl (by norm_num [row00008_a]))
    (certOfDatum Elkies28.K28R000.datum146 ⟨161, by decide⟩)
  · change ¬ (827 : ℤ) ∣ row00008_b
    norm_num [row00008_b]
  · change (row00008_a : ZMod 827) + (row00008_b : ZMod 827) * (270 : ZMod 827) = 0
    norm_num [row00008_a, row00008_b]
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
theorem row00008_00234_multiplicity : multiplicity (Elkies28.K28R001.datum019.primeIdeal)
    (Ideal.span {scaledRaw row00008_a row00008_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum019 ⟨234, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00008_a row00008_b
    (Or.inl (by norm_num [row00008_a]))
    (certOfDatum Elkies28.K28R001.datum019 ⟨234, by decide⟩)
  · change ¬ (1283 : ℤ) ∣ row00008_b
    norm_num [row00008_b]
  · change (row00008_a : ZMod 1283) + (row00008_b : ZMod 1283) * (334 : ZMod 1283) = 0
    norm_num [row00008_a, row00008_b]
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
theorem row00008_01758_multiplicity : multiplicity (Elkies28.K28R008.datum143.primeIdeal)
    (Ideal.span {scaledRaw row00008_a row00008_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R008.datum143 ⟨1758, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00008_a row00008_b
    (Or.inl (by norm_num [row00008_a]))
    (certOfDatum Elkies28.K28R008.datum143 ⟨1758, by decide⟩)
  · change ¬ (14969 : ℤ) ∣ row00008_b
    norm_num [row00008_b]
  · change (row00008_a : ZMod 14969) + (row00008_b : ZMod 14969) * (10055 : ZMod 14969) = 0
    norm_num [row00008_a, row00008_b]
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
theorem row00008_02956_multiplicity : multiplicity (Elkies28.K28R014.datum141.primeIdeal)
    (Ideal.span {scaledRaw row00008_a row00008_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R014.datum141 ⟨2956, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00008_a row00008_b
    (Or.inl (by norm_num [row00008_a]))
    (certOfDatum Elkies28.K28R014.datum141 ⟨2956, by decide⟩)
  · change ¬ (27299 : ℤ) ∣ row00008_b
    norm_num [row00008_b]
  · change (row00008_a : ZMod 27299) + (row00008_b : ZMod 27299) * (11807 : ZMod 27299) = 0
    norm_num [row00008_a, row00008_b]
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
theorem row00008_10560_multiplicity : multiplicity (Elkies28.K28R052.datum143.primeIdeal)
    (Ideal.span {scaledRaw row00008_a row00008_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R052.datum143 ⟨10560, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00008_a row00008_b
    (Or.inl (by norm_num [row00008_a]))
    (certOfDatum Elkies28.K28R052.datum143 ⟨10560, by decide⟩)
  · change ¬ (111731 : ℤ) ∣ row00008_b
    norm_num [row00008_b]
  · change (row00008_a : ZMod 111731) + (row00008_b : ZMod 111731) * (58371 : ZMod 111731) = 0
    norm_num [row00008_a, row00008_b]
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
theorem row00008_10782_multiplicity : multiplicity (Elkies28.K28R053.datum165.primeIdeal)
    (Ideal.span {scaledRaw row00008_a row00008_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R053.datum165 ⟨10782, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00008_a row00008_b
    (Or.inl (by norm_num [row00008_a]))
    (certOfDatum Elkies28.K28R053.datum165 ⟨10782, by decide⟩)
  · change ¬ (114371 : ℤ) ∣ row00008_b
    norm_num [row00008_b]
  · change (row00008_a : ZMod 114371) + (row00008_b : ZMod 114371) * (104049 : ZMod 114371) = 0
    norm_num [row00008_a, row00008_b]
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
theorem row00008_14080_multiplicity : multiplicity (Elkies28.K28R070.datum063.primeIdeal)
    (Ideal.span {scaledRaw row00008_a row00008_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R070.datum063 ⟨14080, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00008_a row00008_b
    (Or.inl (by norm_num [row00008_a]))
    (certOfDatum Elkies28.K28R070.datum063 ⟨14080, by decide⟩)
  · change ¬ (151969 : ℤ) ∣ row00008_b
    norm_num [row00008_b]
  · change (row00008_a : ZMod 151969) + (row00008_b : ZMod 151969) * (147724 : ZMod 151969) = 0
    norm_num [row00008_a, row00008_b]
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
theorem row00008_22457_multiplicity : multiplicity (Elkies28.K28Q012.datum240.primeIdeal)
    (Ideal.span {scaledRaw row00008_a row00008_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q012.datum240 ⟨22457, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00008_a row00008_b
    (Or.inl (by norm_num [row00008_a]))
    (certOfDatum Elkies28.K28Q012.datum240 ⟨22457, by decide⟩)
  · change ¬ (255133 : ℤ) ∣ row00008_b
    norm_num [row00008_b]
  · change (row00008_a : ZMod 255133) + (row00008_b : ZMod 255133) * (175792 : ZMod 255133) = 0
    norm_num [row00008_a, row00008_b]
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
theorem row00008_30822_multiplicity : multiplicity (Elkies28.K28Q033.datum205.primeIdeal)
    (Ideal.span {scaledRaw row00008_a row00008_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q033.datum205 ⟨30822, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00008_a row00008_b
    (Or.inl (by norm_num [row00008_a]))
    (certOfDatum Elkies28.K28Q033.datum205 ⟨30822, by decide⟩)
  · change ¬ (361357 : ℤ) ∣ row00008_b
    norm_num [row00008_b]
  · change (row00008_a : ZMod 361357) + (row00008_b : ZMod 361357) * (145490 : ZMod 361357) = 0
    norm_num [row00008_a, row00008_b]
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

/-- Original 24, retained 24: p=59, rawRoot=58, actual exponent 1. -/
theorem row00009_00024_multiplicity : multiplicity (Elkies28.K28R000.datum009.primeIdeal)
    (Ideal.span {scaledRaw row00009_a row00009_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum009 ⟨24, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00009_a row00009_b
    (Or.inl (by norm_num [row00009_a]))
    (certOfDatum Elkies28.K28R000.datum009 ⟨24, by decide⟩)
  · change ¬ (59 : ℤ) ∣ row00009_b
    norm_num [row00009_b]
  · change (row00009_a : ZMod 59) + (row00009_b : ZMod 59) * (58 : ZMod 59) = 0
    norm_num [row00009_a, row00009_b]
  · rw [row00009_scaledNorm]
    change 59 ^ 1 ∣ ((-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) : ℤ).natAbs
    norm_num
  · rw [row00009_scaledNorm]
    change ¬ 59 ^ (1 + 1) ∣ ((-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00009_00024_pow_dvd : Elkies28.K28R000.datum009.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00009_a row00009_b} := by
  rw [← row00009_00024_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00009_00024_pow_mem : scaledRaw row00009_a row00009_b ∈
    Elkies28.K28R000.datum009.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00009_00024_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 59. -/
theorem row00009_00024_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨24, by decide⟩).asIdeal.absNorm = 59 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00009_ordinaryPrime_00024]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum009 ⟨24, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00009_00024_mem : scaledRaw row00009_a row00009_b ∈ Elkies28.K28R000.datum009.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00009_00024_pow_mem

/-- Original 42, retained 42: p=157, rawRoot=93, actual exponent 1. -/
theorem row00009_00042_multiplicity : multiplicity (Elkies28.K28R000.datum027.primeIdeal)
    (Ideal.span {scaledRaw row00009_a row00009_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum027 ⟨42, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00009_a row00009_b
    (Or.inl (by norm_num [row00009_a]))
    (certOfDatum Elkies28.K28R000.datum027 ⟨42, by decide⟩)
  · change ¬ (157 : ℤ) ∣ row00009_b
    norm_num [row00009_b]
  · change (row00009_a : ZMod 157) + (row00009_b : ZMod 157) * (93 : ZMod 157) = 0
    norm_num [row00009_a, row00009_b]
  · rw [row00009_scaledNorm]
    change 157 ^ 1 ∣ ((-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) : ℤ).natAbs
    norm_num
  · rw [row00009_scaledNorm]
    change ¬ 157 ^ (1 + 1) ∣ ((-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00009_00042_pow_dvd : Elkies28.K28R000.datum027.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00009_a row00009_b} := by
  rw [← row00009_00042_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00009_00042_pow_mem : scaledRaw row00009_a row00009_b ∈
    Elkies28.K28R000.datum027.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00009_00042_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 157. -/
theorem row00009_00042_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨42, by decide⟩).asIdeal.absNorm = 157 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00009_ordinaryPrime_00042]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum027 ⟨42, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00009_00042_mem : scaledRaw row00009_a row00009_b ∈ Elkies28.K28R000.datum027.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00009_00042_pow_mem

/-- Original 56, retained 56: p=251, rawRoot=156, actual exponent 1. -/
theorem row00009_00056_multiplicity : multiplicity (Elkies28.K28R000.datum041.primeIdeal)
    (Ideal.span {scaledRaw row00009_a row00009_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum041 ⟨56, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00009_a row00009_b
    (Or.inl (by norm_num [row00009_a]))
    (certOfDatum Elkies28.K28R000.datum041 ⟨56, by decide⟩)
  · change ¬ (251 : ℤ) ∣ row00009_b
    norm_num [row00009_b]
  · change (row00009_a : ZMod 251) + (row00009_b : ZMod 251) * (156 : ZMod 251) = 0
    norm_num [row00009_a, row00009_b]
  · rw [row00009_scaledNorm]
    change 251 ^ 1 ∣ ((-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) : ℤ).natAbs
    norm_num
  · rw [row00009_scaledNorm]
    change ¬ 251 ^ (1 + 1) ∣ ((-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00009_00056_pow_dvd : Elkies28.K28R000.datum041.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00009_a row00009_b} := by
  rw [← row00009_00056_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00009_00056_pow_mem : scaledRaw row00009_a row00009_b ∈
    Elkies28.K28R000.datum041.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00009_00056_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 251. -/
theorem row00009_00056_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨56, by decide⟩).asIdeal.absNorm = 251 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00009_ordinaryPrime_00056]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum041 ⟨56, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00009_00056_mem : scaledRaw row00009_a row00009_b ∈ Elkies28.K28R000.datum041.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00009_00056_pow_mem

/-- Original 59, retained 59: p=269, rawRoot=2, actual exponent 1. -/
theorem row00009_00059_multiplicity : multiplicity (Elkies28.K28R000.datum044.primeIdeal)
    (Ideal.span {scaledRaw row00009_a row00009_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum044 ⟨59, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00009_a row00009_b
    (Or.inl (by norm_num [row00009_a]))
    (certOfDatum Elkies28.K28R000.datum044 ⟨59, by decide⟩)
  · change ¬ (269 : ℤ) ∣ row00009_b
    norm_num [row00009_b]
  · change (row00009_a : ZMod 269) + (row00009_b : ZMod 269) * (2 : ZMod 269) = 0
    norm_num [row00009_a, row00009_b]
  · rw [row00009_scaledNorm]
    change 269 ^ 1 ∣ ((-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) : ℤ).natAbs
    norm_num
  · rw [row00009_scaledNorm]
    change ¬ 269 ^ (1 + 1) ∣ ((-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00009_00059_pow_dvd : Elkies28.K28R000.datum044.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00009_a row00009_b} := by
  rw [← row00009_00059_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00009_00059_pow_mem : scaledRaw row00009_a row00009_b ∈
    Elkies28.K28R000.datum044.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00009_00059_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 269. -/
theorem row00009_00059_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨59, by decide⟩).asIdeal.absNorm = 269 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00009_ordinaryPrime_00059]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum044 ⟨59, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00009_00059_mem : scaledRaw row00009_a row00009_b ∈ Elkies28.K28R000.datum044.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00009_00059_pow_mem

/-- Original 116, retained 116: p=593, rawRoot=256, actual exponent 1. -/
theorem row00009_00116_multiplicity : multiplicity (Elkies28.K28R000.datum101.primeIdeal)
    (Ideal.span {scaledRaw row00009_a row00009_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum101 ⟨116, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00009_a row00009_b
    (Or.inl (by norm_num [row00009_a]))
    (certOfDatum Elkies28.K28R000.datum101 ⟨116, by decide⟩)
  · change ¬ (593 : ℤ) ∣ row00009_b
    norm_num [row00009_b]
  · change (row00009_a : ZMod 593) + (row00009_b : ZMod 593) * (256 : ZMod 593) = 0
    norm_num [row00009_a, row00009_b]
  · rw [row00009_scaledNorm]
    change 593 ^ 1 ∣ ((-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) : ℤ).natAbs
    norm_num
  · rw [row00009_scaledNorm]
    change ¬ 593 ^ (1 + 1) ∣ ((-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00009_00116_pow_dvd : Elkies28.K28R000.datum101.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00009_a row00009_b} := by
  rw [← row00009_00116_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00009_00116_pow_mem : scaledRaw row00009_a row00009_b ∈
    Elkies28.K28R000.datum101.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00009_00116_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 593. -/
theorem row00009_00116_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨116, by decide⟩).asIdeal.absNorm = 593 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00009_ordinaryPrime_00116]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum101 ⟨116, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00009_00116_mem : scaledRaw row00009_a row00009_b ∈ Elkies28.K28R000.datum101.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00009_00116_pow_mem

/-- Original 141, retained 141: p=739, rawRoot=578, actual exponent 1. -/
theorem row00009_00141_multiplicity : multiplicity (Elkies28.K28R000.datum126.primeIdeal)
    (Ideal.span {scaledRaw row00009_a row00009_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum126 ⟨141, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00009_a row00009_b
    (Or.inl (by norm_num [row00009_a]))
    (certOfDatum Elkies28.K28R000.datum126 ⟨141, by decide⟩)
  · change ¬ (739 : ℤ) ∣ row00009_b
    norm_num [row00009_b]
  · change (row00009_a : ZMod 739) + (row00009_b : ZMod 739) * (578 : ZMod 739) = 0
    norm_num [row00009_a, row00009_b]
  · rw [row00009_scaledNorm]
    change 739 ^ 1 ∣ ((-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) : ℤ).natAbs
    norm_num
  · rw [row00009_scaledNorm]
    change ¬ 739 ^ (1 + 1) ∣ ((-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00009_00141_pow_dvd : Elkies28.K28R000.datum126.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00009_a row00009_b} := by
  rw [← row00009_00141_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00009_00141_pow_mem : scaledRaw row00009_a row00009_b ∈
    Elkies28.K28R000.datum126.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00009_00141_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 739. -/
theorem row00009_00141_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨141, by decide⟩).asIdeal.absNorm = 739 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00009_ordinaryPrime_00141]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum126 ⟨141, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00009_00141_mem : scaledRaw row00009_a row00009_b ∈ Elkies28.K28R000.datum126.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00009_00141_pow_mem

/-- Original 179, retained 179: p=953, rawRoot=950, actual exponent 1. -/
theorem row00009_00179_multiplicity : multiplicity (Elkies28.K28R000.datum164.primeIdeal)
    (Ideal.span {scaledRaw row00009_a row00009_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum164 ⟨179, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00009_a row00009_b
    (Or.inl (by norm_num [row00009_a]))
    (certOfDatum Elkies28.K28R000.datum164 ⟨179, by decide⟩)
  · change ¬ (953 : ℤ) ∣ row00009_b
    norm_num [row00009_b]
  · change (row00009_a : ZMod 953) + (row00009_b : ZMod 953) * (950 : ZMod 953) = 0
    norm_num [row00009_a, row00009_b]
  · rw [row00009_scaledNorm]
    change 953 ^ 1 ∣ ((-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) : ℤ).natAbs
    norm_num
  · rw [row00009_scaledNorm]
    change ¬ 953 ^ (1 + 1) ∣ ((-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00009_00179_pow_dvd : Elkies28.K28R000.datum164.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00009_a row00009_b} := by
  rw [← row00009_00179_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00009_00179_pow_mem : scaledRaw row00009_a row00009_b ∈
    Elkies28.K28R000.datum164.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00009_00179_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 953. -/
theorem row00009_00179_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨179, by decide⟩).asIdeal.absNorm = 953 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00009_ordinaryPrime_00179]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum164 ⟨179, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00009_00179_mem : scaledRaw row00009_a row00009_b ∈ Elkies28.K28R000.datum164.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00009_00179_pow_mem

/-- Original 533, retained 533: p=3931, rawRoot=586, actual exponent 1. -/
theorem row00009_00533_multiplicity : multiplicity (Elkies28.K28R002.datum118.primeIdeal)
    (Ideal.span {scaledRaw row00009_a row00009_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R002.datum118 ⟨533, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00009_a row00009_b
    (Or.inl (by norm_num [row00009_a]))
    (certOfDatum Elkies28.K28R002.datum118 ⟨533, by decide⟩)
  · change ¬ (3931 : ℤ) ∣ row00009_b
    norm_num [row00009_b]
  · change (row00009_a : ZMod 3931) + (row00009_b : ZMod 3931) * (586 : ZMod 3931) = 0
    norm_num [row00009_a, row00009_b]
  · rw [row00009_scaledNorm]
    change 3931 ^ 1 ∣ ((-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) : ℤ).natAbs
    norm_num
  · rw [row00009_scaledNorm]
    change ¬ 3931 ^ (1 + 1) ∣ ((-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00009_00533_pow_dvd : Elkies28.K28R002.datum118.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00009_a row00009_b} := by
  rw [← row00009_00533_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00009_00533_pow_mem : scaledRaw row00009_a row00009_b ∈
    Elkies28.K28R002.datum118.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00009_00533_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 3931. -/
theorem row00009_00533_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨533, by decide⟩).asIdeal.absNorm = 3931 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00009_ordinaryPrime_00533]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R002.datum118 ⟨533, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00009_00533_mem : scaledRaw row00009_a row00009_b ∈ Elkies28.K28R002.datum118.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00009_00533_pow_mem

/-- Original 799, retained 799: p=6211, rawRoot=4342, actual exponent 1. -/
theorem row00009_00799_multiplicity : multiplicity (Elkies28.K28R003.datum184.primeIdeal)
    (Ideal.span {scaledRaw row00009_a row00009_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum184 ⟨799, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00009_a row00009_b
    (Or.inl (by norm_num [row00009_a]))
    (certOfDatum Elkies28.K28R003.datum184 ⟨799, by decide⟩)
  · change ¬ (6211 : ℤ) ∣ row00009_b
    norm_num [row00009_b]
  · change (row00009_a : ZMod 6211) + (row00009_b : ZMod 6211) * (4342 : ZMod 6211) = 0
    norm_num [row00009_a, row00009_b]
  · rw [row00009_scaledNorm]
    change 6211 ^ 1 ∣ ((-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) : ℤ).natAbs
    norm_num
  · rw [row00009_scaledNorm]
    change ¬ 6211 ^ (1 + 1) ∣ ((-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00009_00799_pow_dvd : Elkies28.K28R003.datum184.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00009_a row00009_b} := by
  rw [← row00009_00799_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00009_00799_pow_mem : scaledRaw row00009_a row00009_b ∈
    Elkies28.K28R003.datum184.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00009_00799_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 6211. -/
theorem row00009_00799_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨799, by decide⟩).asIdeal.absNorm = 6211 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00009_ordinaryPrime_00799]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum184 ⟨799, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00009_00799_mem : scaledRaw row00009_a row00009_b ∈ Elkies28.K28R003.datum184.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00009_00799_pow_mem

/-- Original 1011, retained 1011: p=7919, rawRoot=6402, actual exponent 1. -/
theorem row00009_01011_multiplicity : multiplicity (Elkies28.K28R004.datum196.primeIdeal)
    (Ideal.span {scaledRaw row00009_a row00009_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R004.datum196 ⟨1011, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00009_a row00009_b
    (Or.inl (by norm_num [row00009_a]))
    (certOfDatum Elkies28.K28R004.datum196 ⟨1011, by decide⟩)
  · change ¬ (7919 : ℤ) ∣ row00009_b
    norm_num [row00009_b]
  · change (row00009_a : ZMod 7919) + (row00009_b : ZMod 7919) * (6402 : ZMod 7919) = 0
    norm_num [row00009_a, row00009_b]
  · rw [row00009_scaledNorm]
    change 7919 ^ 1 ∣ ((-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) : ℤ).natAbs
    norm_num
  · rw [row00009_scaledNorm]
    change ¬ 7919 ^ (1 + 1) ∣ ((-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00009_01011_pow_dvd : Elkies28.K28R004.datum196.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00009_a row00009_b} := by
  rw [← row00009_01011_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00009_01011_pow_mem : scaledRaw row00009_a row00009_b ∈
    Elkies28.K28R004.datum196.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00009_01011_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 7919. -/
theorem row00009_01011_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨1011, by decide⟩).asIdeal.absNorm = 7919 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00009_ordinaryPrime_01011]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R004.datum196 ⟨1011, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00009_01011_mem : scaledRaw row00009_a row00009_b ∈ Elkies28.K28R004.datum196.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00009_01011_pow_mem

/-- Original 1227, retained 1227: p=10079, rawRoot=2551, actual exponent 1. -/
theorem row00009_01227_multiplicity : multiplicity (Elkies28.K28R006.datum012.primeIdeal)
    (Ideal.span {scaledRaw row00009_a row00009_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R006.datum012 ⟨1227, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00009_a row00009_b
    (Or.inl (by norm_num [row00009_a]))
    (certOfDatum Elkies28.K28R006.datum012 ⟨1227, by decide⟩)
  · change ¬ (10079 : ℤ) ∣ row00009_b
    norm_num [row00009_b]
  · change (row00009_a : ZMod 10079) + (row00009_b : ZMod 10079) * (2551 : ZMod 10079) = 0
    norm_num [row00009_a, row00009_b]
  · rw [row00009_scaledNorm]
    change 10079 ^ 1 ∣ ((-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) : ℤ).natAbs
    norm_num
  · rw [row00009_scaledNorm]
    change ¬ 10079 ^ (1 + 1) ∣ ((-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00009_01227_pow_dvd : Elkies28.K28R006.datum012.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00009_a row00009_b} := by
  rw [← row00009_01227_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00009_01227_pow_mem : scaledRaw row00009_a row00009_b ∈
    Elkies28.K28R006.datum012.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00009_01227_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 10079. -/
theorem row00009_01227_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨1227, by decide⟩).asIdeal.absNorm = 10079 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00009_ordinaryPrime_01227]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R006.datum012 ⟨1227, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00009_01227_mem : scaledRaw row00009_a row00009_b ∈ Elkies28.K28R006.datum012.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00009_01227_pow_mem

/-- Original 2635, retained 2635: p=23627, rawRoot=21273, actual exponent 1. -/
theorem row00009_02635_multiplicity : multiplicity (Elkies28.K28R013.datum020.primeIdeal)
    (Ideal.span {scaledRaw row00009_a row00009_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R013.datum020 ⟨2635, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00009_a row00009_b
    (Or.inl (by norm_num [row00009_a]))
    (certOfDatum Elkies28.K28R013.datum020 ⟨2635, by decide⟩)
  · change ¬ (23627 : ℤ) ∣ row00009_b
    norm_num [row00009_b]
  · change (row00009_a : ZMod 23627) + (row00009_b : ZMod 23627) * (21273 : ZMod 23627) = 0
    norm_num [row00009_a, row00009_b]
  · rw [row00009_scaledNorm]
    change 23627 ^ 1 ∣ ((-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) : ℤ).natAbs
    norm_num
  · rw [row00009_scaledNorm]
    change ¬ 23627 ^ (1 + 1) ∣ ((-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00009_02635_pow_dvd : Elkies28.K28R013.datum020.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00009_a row00009_b} := by
  rw [← row00009_02635_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00009_02635_pow_mem : scaledRaw row00009_a row00009_b ∈
    Elkies28.K28R013.datum020.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00009_02635_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 23627. -/
theorem row00009_02635_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨2635, by decide⟩).asIdeal.absNorm = 23627 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00009_ordinaryPrime_02635]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R013.datum020 ⟨2635, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00009_02635_mem : scaledRaw row00009_a row00009_b ∈ Elkies28.K28R013.datum020.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00009_02635_pow_mem

/-- Original 8328, retained 8328: p=85133, rawRoot=44216, actual exponent 1. -/
theorem row00009_08328_multiplicity : multiplicity (Elkies28.K28R041.datum111.primeIdeal)
    (Ideal.span {scaledRaw row00009_a row00009_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R041.datum111 ⟨8328, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00009_a row00009_b
    (Or.inl (by norm_num [row00009_a]))
    (certOfDatum Elkies28.K28R041.datum111 ⟨8328, by decide⟩)
  · change ¬ (85133 : ℤ) ∣ row00009_b
    norm_num [row00009_b]
  · change (row00009_a : ZMod 85133) + (row00009_b : ZMod 85133) * (44216 : ZMod 85133) = 0
    norm_num [row00009_a, row00009_b]
  · rw [row00009_scaledNorm]
    change 85133 ^ 1 ∣ ((-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) : ℤ).natAbs
    norm_num
  · rw [row00009_scaledNorm]
    change ¬ 85133 ^ (1 + 1) ∣ ((-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00009_08328_pow_dvd : Elkies28.K28R041.datum111.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00009_a row00009_b} := by
  rw [← row00009_08328_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00009_08328_pow_mem : scaledRaw row00009_a row00009_b ∈
    Elkies28.K28R041.datum111.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00009_08328_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 85133. -/
theorem row00009_08328_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨8328, by decide⟩).asIdeal.absNorm = 85133 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00009_ordinaryPrime_08328]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R041.datum111 ⟨8328, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00009_08328_mem : scaledRaw row00009_a row00009_b ∈ Elkies28.K28R041.datum111.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00009_08328_pow_mem

/-- Original 10124, retained 10124: p=106411, rawRoot=57256, actual exponent 1. -/
theorem row00009_10124_multiplicity : multiplicity (Elkies28.K28R050.datum107.primeIdeal)
    (Ideal.span {scaledRaw row00009_a row00009_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R050.datum107 ⟨10124, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00009_a row00009_b
    (Or.inl (by norm_num [row00009_a]))
    (certOfDatum Elkies28.K28R050.datum107 ⟨10124, by decide⟩)
  · change ¬ (106411 : ℤ) ∣ row00009_b
    norm_num [row00009_b]
  · change (row00009_a : ZMod 106411) + (row00009_b : ZMod 106411) * (57256 : ZMod 106411) = 0
    norm_num [row00009_a, row00009_b]
  · rw [row00009_scaledNorm]
    change 106411 ^ 1 ∣ ((-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) : ℤ).natAbs
    norm_num
  · rw [row00009_scaledNorm]
    change ¬ 106411 ^ (1 + 1) ∣ ((-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00009_10124_pow_dvd : Elkies28.K28R050.datum107.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00009_a row00009_b} := by
  rw [← row00009_10124_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00009_10124_pow_mem : scaledRaw row00009_a row00009_b ∈
    Elkies28.K28R050.datum107.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00009_10124_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 106411. -/
theorem row00009_10124_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨10124, by decide⟩).asIdeal.absNorm = 106411 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00009_ordinaryPrime_10124]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R050.datum107 ⟨10124, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00009_10124_mem : scaledRaw row00009_a row00009_b ∈ Elkies28.K28R050.datum107.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00009_10124_pow_mem

/-- Original 33866, retained 33866: p=401537, rawRoot=92195, actual exponent 1. -/
theorem row00009_33866_multiplicity : multiplicity (Elkies28.K28Q041.datum049.primeIdeal)
    (Ideal.span {scaledRaw row00009_a row00009_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q041.datum049 ⟨33866, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00009_a row00009_b
    (Or.inl (by norm_num [row00009_a]))
    (certOfDatum Elkies28.K28Q041.datum049 ⟨33866, by decide⟩)
  · change ¬ (401537 : ℤ) ∣ row00009_b
    norm_num [row00009_b]
  · change (row00009_a : ZMod 401537) + (row00009_b : ZMod 401537) * (92195 : ZMod 401537) = 0
    norm_num [row00009_a, row00009_b]
  · rw [row00009_scaledNorm]
    change 401537 ^ 1 ∣ ((-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) : ℤ).natAbs
    norm_num
  · rw [row00009_scaledNorm]
    change ¬ 401537 ^ (1 + 1) ∣ ((-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00009_33866_pow_dvd : Elkies28.K28Q041.datum049.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00009_a row00009_b} := by
  rw [← row00009_33866_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00009_33866_pow_mem : scaledRaw row00009_a row00009_b ∈
    Elkies28.K28Q041.datum049.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00009_33866_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 401537. -/
theorem row00009_33866_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨33866, by decide⟩).asIdeal.absNorm = 401537 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00009_ordinaryPrime_33866]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q041.datum049 ⟨33866, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00009_33866_mem : scaledRaw row00009_a row00009_b ∈ Elkies28.K28Q041.datum049.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00009_33866_pow_mem

/-- Original 38, retained 38: p=137, rawRoot=49, actual exponent 1. -/
theorem row00010_00038_multiplicity : multiplicity (Elkies28.K28R000.datum023.primeIdeal)
    (Ideal.span {scaledRaw row00010_a row00010_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum023 ⟨38, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00010_a row00010_b
    (Or.inl (by norm_num [row00010_a]))
    (certOfDatum Elkies28.K28R000.datum023 ⟨38, by decide⟩)
  · change ¬ (137 : ℤ) ∣ row00010_b
    norm_num [row00010_b]
  · change (row00010_a : ZMod 137) + (row00010_b : ZMod 137) * (49 : ZMod 137) = 0
    norm_num [row00010_a, row00010_b]
  · rw [row00010_scaledNorm]
    change 137 ^ 1 ∣ ((-15970459650557063679126909511909888196655986251810524016665343890013133930496000000) : ℤ).natAbs
    norm_num
  · rw [row00010_scaledNorm]
    change ¬ 137 ^ (1 + 1) ∣ ((-15970459650557063679126909511909888196655986251810524016665343890013133930496000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00010_00038_pow_dvd : Elkies28.K28R000.datum023.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00010_a row00010_b} := by
  rw [← row00010_00038_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00010_00038_pow_mem : scaledRaw row00010_a row00010_b ∈
    Elkies28.K28R000.datum023.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00010_00038_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 137. -/
theorem row00010_00038_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨38, by decide⟩).asIdeal.absNorm = 137 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00010_ordinaryPrime_00038]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum023 ⟨38, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00010_00038_mem : scaledRaw row00010_a row00010_b ∈ Elkies28.K28R000.datum023.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00010_00038_pow_mem

/-- Original 41, retained 41: p=139, rawRoot=48, actual exponent 1. -/
theorem row00010_00041_multiplicity : multiplicity (Elkies28.K28R000.datum026.primeIdeal)
    (Ideal.span {scaledRaw row00010_a row00010_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum026 ⟨41, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00010_a row00010_b
    (Or.inl (by norm_num [row00010_a]))
    (certOfDatum Elkies28.K28R000.datum026 ⟨41, by decide⟩)
  · change ¬ (139 : ℤ) ∣ row00010_b
    norm_num [row00010_b]
  · change (row00010_a : ZMod 139) + (row00010_b : ZMod 139) * (48 : ZMod 139) = 0
    norm_num [row00010_a, row00010_b]
  · rw [row00010_scaledNorm]
    change 139 ^ 1 ∣ ((-15970459650557063679126909511909888196655986251810524016665343890013133930496000000) : ℤ).natAbs
    norm_num
  · rw [row00010_scaledNorm]
    change ¬ 139 ^ (1 + 1) ∣ ((-15970459650557063679126909511909888196655986251810524016665343890013133930496000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00010_00041_pow_dvd : Elkies28.K28R000.datum026.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00010_a row00010_b} := by
  rw [← row00010_00041_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00010_00041_pow_mem : scaledRaw row00010_a row00010_b ∈
    Elkies28.K28R000.datum026.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00010_00041_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 139. -/
theorem row00010_00041_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨41, by decide⟩).asIdeal.absNorm = 139 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00010_ordinaryPrime_00041]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum026 ⟨41, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00010_00041_mem : scaledRaw row00010_a row00010_b ∈ Elkies28.K28R000.datum026.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00010_00041_pow_mem

/-- Original 71, retained 71: p=337, rawRoot=98, actual exponent 1. -/
theorem row00010_00071_multiplicity : multiplicity (Elkies28.K28R000.datum056.primeIdeal)
    (Ideal.span {scaledRaw row00010_a row00010_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum056 ⟨71, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00010_a row00010_b
    (Or.inl (by norm_num [row00010_a]))
    (certOfDatum Elkies28.K28R000.datum056 ⟨71, by decide⟩)
  · change ¬ (337 : ℤ) ∣ row00010_b
    norm_num [row00010_b]
  · change (row00010_a : ZMod 337) + (row00010_b : ZMod 337) * (98 : ZMod 337) = 0
    norm_num [row00010_a, row00010_b]
  · rw [row00010_scaledNorm]
    change 337 ^ 1 ∣ ((-15970459650557063679126909511909888196655986251810524016665343890013133930496000000) : ℤ).natAbs
    norm_num
  · rw [row00010_scaledNorm]
    change ¬ 337 ^ (1 + 1) ∣ ((-15970459650557063679126909511909888196655986251810524016665343890013133930496000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00010_00071_pow_dvd : Elkies28.K28R000.datum056.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00010_a row00010_b} := by
  rw [← row00010_00071_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00010_00071_pow_mem : scaledRaw row00010_a row00010_b ∈
    Elkies28.K28R000.datum056.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00010_00071_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 337. -/
theorem row00010_00071_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨71, by decide⟩).asIdeal.absNorm = 337 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00010_ordinaryPrime_00071]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum056 ⟨71, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00010_00071_mem : scaledRaw row00010_a row00010_b ∈ Elkies28.K28R000.datum056.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00010_00071_pow_mem

/-- Original 343, retained 343: p=2293, rawRoot=201, actual exponent 1. -/
theorem row00010_00343_multiplicity : multiplicity (Elkies28.K28R001.datum128.primeIdeal)
    (Ideal.span {scaledRaw row00010_a row00010_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum128 ⟨343, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00010_a row00010_b
    (Or.inl (by norm_num [row00010_a]))
    (certOfDatum Elkies28.K28R001.datum128 ⟨343, by decide⟩)
  · change ¬ (2293 : ℤ) ∣ row00010_b
    norm_num [row00010_b]
  · change (row00010_a : ZMod 2293) + (row00010_b : ZMod 2293) * (201 : ZMod 2293) = 0
    norm_num [row00010_a, row00010_b]
  · rw [row00010_scaledNorm]
    change 2293 ^ 1 ∣ ((-15970459650557063679126909511909888196655986251810524016665343890013133930496000000) : ℤ).natAbs
    norm_num
  · rw [row00010_scaledNorm]
    change ¬ 2293 ^ (1 + 1) ∣ ((-15970459650557063679126909511909888196655986251810524016665343890013133930496000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00010_00343_pow_dvd : Elkies28.K28R001.datum128.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00010_a row00010_b} := by
  rw [← row00010_00343_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00010_00343_pow_mem : scaledRaw row00010_a row00010_b ∈
    Elkies28.K28R001.datum128.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00010_00343_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 2293. -/
theorem row00010_00343_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨343, by decide⟩).asIdeal.absNorm = 2293 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00010_ordinaryPrime_00343]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum128 ⟨343, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00010_00343_mem : scaledRaw row00010_a row00010_b ∈ Elkies28.K28R001.datum128.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00010_00343_pow_mem

/-- Original 1987, retained 1987: p=17291, rawRoot=14432, actual exponent 1. -/
theorem row00010_01987_multiplicity : multiplicity (Elkies28.K28R009.datum172.primeIdeal)
    (Ideal.span {scaledRaw row00010_a row00010_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R009.datum172 ⟨1987, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00010_a row00010_b
    (Or.inl (by norm_num [row00010_a]))
    (certOfDatum Elkies28.K28R009.datum172 ⟨1987, by decide⟩)
  · change ¬ (17291 : ℤ) ∣ row00010_b
    norm_num [row00010_b]
  · change (row00010_a : ZMod 17291) + (row00010_b : ZMod 17291) * (14432 : ZMod 17291) = 0
    norm_num [row00010_a, row00010_b]
  · rw [row00010_scaledNorm]
    change 17291 ^ 1 ∣ ((-15970459650557063679126909511909888196655986251810524016665343890013133930496000000) : ℤ).natAbs
    norm_num
  · rw [row00010_scaledNorm]
    change ¬ 17291 ^ (1 + 1) ∣ ((-15970459650557063679126909511909888196655986251810524016665343890013133930496000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00010_01987_pow_dvd : Elkies28.K28R009.datum172.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00010_a row00010_b} := by
  rw [← row00010_01987_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00010_01987_pow_mem : scaledRaw row00010_a row00010_b ∈
    Elkies28.K28R009.datum172.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00010_01987_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 17291. -/
theorem row00010_01987_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨1987, by decide⟩).asIdeal.absNorm = 17291 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00010_ordinaryPrime_01987]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R009.datum172 ⟨1987, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00010_01987_mem : scaledRaw row00010_a row00010_b ∈ Elkies28.K28R009.datum172.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00010_01987_pow_mem

/-- Original 2559, retained 2559: p=22921, rawRoot=7942, actual exponent 1. -/
theorem row00010_02559_multiplicity : multiplicity (Elkies28.K28R012.datum144.primeIdeal)
    (Ideal.span {scaledRaw row00010_a row00010_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R012.datum144 ⟨2559, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00010_a row00010_b
    (Or.inl (by norm_num [row00010_a]))
    (certOfDatum Elkies28.K28R012.datum144 ⟨2559, by decide⟩)
  · change ¬ (22921 : ℤ) ∣ row00010_b
    norm_num [row00010_b]
  · change (row00010_a : ZMod 22921) + (row00010_b : ZMod 22921) * (7942 : ZMod 22921) = 0
    norm_num [row00010_a, row00010_b]
  · rw [row00010_scaledNorm]
    change 22921 ^ 1 ∣ ((-15970459650557063679126909511909888196655986251810524016665343890013133930496000000) : ℤ).natAbs
    norm_num
  · rw [row00010_scaledNorm]
    change ¬ 22921 ^ (1 + 1) ∣ ((-15970459650557063679126909511909888196655986251810524016665343890013133930496000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00010_02559_pow_dvd : Elkies28.K28R012.datum144.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00010_a row00010_b} := by
  rw [← row00010_02559_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00010_02559_pow_mem : scaledRaw row00010_a row00010_b ∈
    Elkies28.K28R012.datum144.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00010_02559_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 22921. -/
theorem row00010_02559_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨2559, by decide⟩).asIdeal.absNorm = 22921 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00010_ordinaryPrime_02559]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R012.datum144 ⟨2559, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00010_02559_mem : scaledRaw row00010_a row00010_b ∈ Elkies28.K28R012.datum144.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00010_02559_pow_mem

/-- Original 8837, retained 8837: p=91121, rawRoot=32474, actual exponent 1. -/
theorem row00010_08837_multiplicity : multiplicity (Elkies28.K28R044.datum020.primeIdeal)
    (Ideal.span {scaledRaw row00010_a row00010_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R044.datum020 ⟨8837, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00010_a row00010_b
    (Or.inl (by norm_num [row00010_a]))
    (certOfDatum Elkies28.K28R044.datum020 ⟨8837, by decide⟩)
  · change ¬ (91121 : ℤ) ∣ row00010_b
    norm_num [row00010_b]
  · change (row00010_a : ZMod 91121) + (row00010_b : ZMod 91121) * (32474 : ZMod 91121) = 0
    norm_num [row00010_a, row00010_b]
  · rw [row00010_scaledNorm]
    change 91121 ^ 1 ∣ ((-15970459650557063679126909511909888196655986251810524016665343890013133930496000000) : ℤ).natAbs
    norm_num
  · rw [row00010_scaledNorm]
    change ¬ 91121 ^ (1 + 1) ∣ ((-15970459650557063679126909511909888196655986251810524016665343890013133930496000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00010_08837_pow_dvd : Elkies28.K28R044.datum020.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00010_a row00010_b} := by
  rw [← row00010_08837_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00010_08837_pow_mem : scaledRaw row00010_a row00010_b ∈
    Elkies28.K28R044.datum020.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00010_08837_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 91121. -/
theorem row00010_08837_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨8837, by decide⟩).asIdeal.absNorm = 91121 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00010_ordinaryPrime_08837]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R044.datum020 ⟨8837, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00010_08837_mem : scaledRaw row00010_a row00010_b ∈ Elkies28.K28R044.datum020.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00010_08837_pow_mem

/-- Original 13614, retained 13614: p=146891, rawRoot=31216, actual exponent 1. -/
theorem row00010_13614_multiplicity : multiplicity (Elkies28.K28R067.datum197.primeIdeal)
    (Ideal.span {scaledRaw row00010_a row00010_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R067.datum197 ⟨13614, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00010_a row00010_b
    (Or.inl (by norm_num [row00010_a]))
    (certOfDatum Elkies28.K28R067.datum197 ⟨13614, by decide⟩)
  · change ¬ (146891 : ℤ) ∣ row00010_b
    norm_num [row00010_b]
  · change (row00010_a : ZMod 146891) + (row00010_b : ZMod 146891) * (31216 : ZMod 146891) = 0
    norm_num [row00010_a, row00010_b]
  · rw [row00010_scaledNorm]
    change 146891 ^ 1 ∣ ((-15970459650557063679126909511909888196655986251810524016665343890013133930496000000) : ℤ).natAbs
    norm_num
  · rw [row00010_scaledNorm]
    change ¬ 146891 ^ (1 + 1) ∣ ((-15970459650557063679126909511909888196655986251810524016665343890013133930496000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00010_13614_pow_dvd : Elkies28.K28R067.datum197.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00010_a row00010_b} := by
  rw [← row00010_13614_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00010_13614_pow_mem : scaledRaw row00010_a row00010_b ∈
    Elkies28.K28R067.datum197.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00010_13614_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 146891. -/
theorem row00010_13614_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨13614, by decide⟩).asIdeal.absNorm = 146891 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00010_ordinaryPrime_13614]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R067.datum197 ⟨13614, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00010_13614_mem : scaledRaw row00010_a row00010_b ∈ Elkies28.K28R067.datum197.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00010_13614_pow_mem

/-- Original 17520, retained 17520: p=193793, rawRoot=154950, actual exponent 1. -/
theorem row00010_17520_multiplicity : multiplicity (Elkies28.K28Q000.datum103.primeIdeal)
    (Ideal.span {scaledRaw row00010_a row00010_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q000.datum103 ⟨17520, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00010_a row00010_b
    (Or.inl (by norm_num [row00010_a]))
    (certOfDatum Elkies28.K28Q000.datum103 ⟨17520, by decide⟩)
  · change ¬ (193793 : ℤ) ∣ row00010_b
    norm_num [row00010_b]
  · change (row00010_a : ZMod 193793) + (row00010_b : ZMod 193793) * (154950 : ZMod 193793) = 0
    norm_num [row00010_a, row00010_b]
  · rw [row00010_scaledNorm]
    change 193793 ^ 1 ∣ ((-15970459650557063679126909511909888196655986251810524016665343890013133930496000000) : ℤ).natAbs
    norm_num
  · rw [row00010_scaledNorm]
    change ¬ 193793 ^ (1 + 1) ∣ ((-15970459650557063679126909511909888196655986251810524016665343890013133930496000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00010_17520_pow_dvd : Elkies28.K28Q000.datum103.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00010_a row00010_b} := by
  rw [← row00010_17520_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00010_17520_pow_mem : scaledRaw row00010_a row00010_b ∈
    Elkies28.K28Q000.datum103.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00010_17520_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 193793. -/
theorem row00010_17520_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨17520, by decide⟩).asIdeal.absNorm = 193793 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00010_ordinaryPrime_17520]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q000.datum103 ⟨17520, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00010_17520_mem : scaledRaw row00010_a row00010_b ∈ Elkies28.K28Q000.datum103.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00010_17520_pow_mem

/-- Original 44274, retained 44273: p=537169, rawRoot=368349, actual exponent 1. -/
theorem row00010_44273_multiplicity : multiplicity (Elkies28.K28Q067.datum057.primeIdeal)
    (Ideal.span {scaledRaw row00010_a row00010_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q067.datum057 ⟨44274, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00010_a row00010_b
    (Or.inl (by norm_num [row00010_a]))
    (certOfDatum Elkies28.K28Q067.datum057 ⟨44274, by decide⟩)
  · change ¬ (537169 : ℤ) ∣ row00010_b
    norm_num [row00010_b]
  · change (row00010_a : ZMod 537169) + (row00010_b : ZMod 537169) * (368349 : ZMod 537169) = 0
    norm_num [row00010_a, row00010_b]
  · rw [row00010_scaledNorm]
    change 537169 ^ 1 ∣ ((-15970459650557063679126909511909888196655986251810524016665343890013133930496000000) : ℤ).natAbs
    norm_num
  · rw [row00010_scaledNorm]
    change ¬ 537169 ^ (1 + 1) ∣ ((-15970459650557063679126909511909888196655986251810524016665343890013133930496000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00010_44273_pow_dvd : Elkies28.K28Q067.datum057.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00010_a row00010_b} := by
  rw [← row00010_44273_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00010_44273_pow_mem : scaledRaw row00010_a row00010_b ∈
    Elkies28.K28Q067.datum057.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00010_44273_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 537169. -/
theorem row00010_44273_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨44273, by decide⟩).asIdeal.absNorm = 537169 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00010_ordinaryPrime_44273]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q067.datum057 ⟨44274, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00010_44273_mem : scaledRaw row00010_a row00010_b ∈ Elkies28.K28Q067.datum057.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00010_44273_pow_mem

/-- Original 51243, retained 51234: p=630493, rawRoot=548930, actual exponent 1. -/
theorem row00010_51234_multiplicity : multiplicity (Elkies28.K28Z003.datum826.primeIdeal)
    (Ideal.span {scaledRaw row00010_a row00010_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z003.datum826 ⟨51243, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00010_a row00010_b
    (Or.inl (by norm_num [row00010_a]))
    (certOfDatum Elkies28.K28Z003.datum826 ⟨51243, by decide⟩)
  · change ¬ (630493 : ℤ) ∣ row00010_b
    norm_num [row00010_b]
  · change (row00010_a : ZMod 630493) + (row00010_b : ZMod 630493) * (548930 : ZMod 630493) = 0
    norm_num [row00010_a, row00010_b]
  · rw [row00010_scaledNorm]
    change 630493 ^ 1 ∣ ((-15970459650557063679126909511909888196655986251810524016665343890013133930496000000) : ℤ).natAbs
    norm_num
  · rw [row00010_scaledNorm]
    change ¬ 630493 ^ (1 + 1) ∣ ((-15970459650557063679126909511909888196655986251810524016665343890013133930496000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00010_51234_pow_dvd : Elkies28.K28Z003.datum826.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00010_a row00010_b} := by
  rw [← row00010_51234_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00010_51234_pow_mem : scaledRaw row00010_a row00010_b ∈
    Elkies28.K28Z003.datum826.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00010_51234_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 630493. -/
theorem row00010_51234_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨51234, by decide⟩).asIdeal.absNorm = 630493 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00010_ordinaryPrime_51234]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z003.datum826 ⟨51243, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00010_51234_mem : scaledRaw row00010_a row00010_b ∈ Elkies28.K28Z003.datum826.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00010_51234_pow_mem

/-- Original 86542, retained 86318: p=1111787, rawRoot=1038241, actual exponent 1. -/
theorem row00010_86318_multiplicity : multiplicity (Elkies28.K28Z039.datum125.primeIdeal)
    (Ideal.span {scaledRaw row00010_a row00010_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z039.datum125 ⟨86542, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00010_a row00010_b
    (Or.inl (by norm_num [row00010_a]))
    (certOfDatum Elkies28.K28Z039.datum125 ⟨86542, by decide⟩)
  · change ¬ (1111787 : ℤ) ∣ row00010_b
    norm_num [row00010_b]
  · change (row00010_a : ZMod 1111787) + (row00010_b : ZMod 1111787) * (1038241 : ZMod 1111787) = 0
    norm_num [row00010_a, row00010_b]
  · rw [row00010_scaledNorm]
    change 1111787 ^ 1 ∣ ((-15970459650557063679126909511909888196655986251810524016665343890013133930496000000) : ℤ).natAbs
    norm_num
  · rw [row00010_scaledNorm]
    change ¬ 1111787 ^ (1 + 1) ∣ ((-15970459650557063679126909511909888196655986251810524016665343890013133930496000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00010_86318_pow_dvd : Elkies28.K28Z039.datum125.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00010_a row00010_b} := by
  rw [← row00010_86318_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00010_86318_pow_mem : scaledRaw row00010_a row00010_b ∈
    Elkies28.K28Z039.datum125.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00010_86318_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 1111787. -/
theorem row00010_86318_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨86318, by decide⟩).asIdeal.absNorm = 1111787 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00010_ordinaryPrime_86318]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z039.datum125 ⟨86542, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00010_86318_mem : scaledRaw row00010_a row00010_b ∈ Elkies28.K28Z039.datum125.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00010_86318_pow_mem

/-- Original 16, retained 16: p=31, rawRoot=3, actual exponent 1. -/
theorem row00011_00016_multiplicity : multiplicity (Elkies28.K28R000.datum001.primeIdeal)
    (Ideal.span {scaledRaw row00011_a row00011_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum001 ⟨16, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00011_a row00011_b
    (Or.inl (by norm_num [row00011_a]))
    (certOfDatum Elkies28.K28R000.datum001 ⟨16, by decide⟩)
  · change ¬ (31 : ℤ) ∣ row00011_b
    norm_num [row00011_b]
  · change (row00011_a : ZMod 31) + (row00011_b : ZMod 31) * (3 : ZMod 31) = 0
    norm_num [row00011_a, row00011_b]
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
theorem row00011_00025_multiplicity : multiplicity (Elkies28.K28R000.datum010.primeIdeal)
    (Ideal.span {scaledRaw row00011_a row00011_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum010 ⟨25, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00011_a row00011_b
    (Or.inl (by norm_num [row00011_a]))
    (certOfDatum Elkies28.K28R000.datum010 ⟨25, by decide⟩)
  · change ¬ (67 : ℤ) ∣ row00011_b
    norm_num [row00011_b]
  · change (row00011_a : ZMod 67) + (row00011_b : ZMod 67) * (51 : ZMod 67) = 0
    norm_num [row00011_a, row00011_b]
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
theorem row00011_00054_multiplicity : multiplicity (Elkies28.K28R000.datum039.primeIdeal)
    (Ideal.span {scaledRaw row00011_a row00011_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum039 ⟨54, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00011_a row00011_b
    (Or.inl (by norm_num [row00011_a]))
    (certOfDatum Elkies28.K28R000.datum039 ⟨54, by decide⟩)
  · change ¬ (251 : ℤ) ∣ row00011_b
    norm_num [row00011_b]
  · change (row00011_a : ZMod 251) + (row00011_b : ZMod 251) * (23 : ZMod 251) = 0
    norm_num [row00011_a, row00011_b]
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
theorem row00011_00581_multiplicity : multiplicity (Elkies28.K28R002.datum166.primeIdeal)
    (Ideal.span {scaledRaw row00011_a row00011_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R002.datum166 ⟨581, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00011_a row00011_b
    (Or.inl (by norm_num [row00011_a]))
    (certOfDatum Elkies28.K28R002.datum166 ⟨581, by decide⟩)
  · change ¬ (4339 : ℤ) ∣ row00011_b
    norm_num [row00011_b]
  · change (row00011_a : ZMod 4339) + (row00011_b : ZMod 4339) * (1166 : ZMod 4339) = 0
    norm_num [row00011_a, row00011_b]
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
theorem row00011_00653_multiplicity : multiplicity (Elkies28.K28R003.datum038.primeIdeal)
    (Ideal.span {scaledRaw row00011_a row00011_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum038 ⟨653, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00011_a row00011_b
    (Or.inl (by norm_num [row00011_a]))
    (certOfDatum Elkies28.K28R003.datum038 ⟨653, by decide⟩)
  · change ¬ (4969 : ℤ) ∣ row00011_b
    norm_num [row00011_b]
  · change (row00011_a : ZMod 4969) + (row00011_b : ZMod 4969) * (2262 : ZMod 4969) = 0
    norm_num [row00011_a, row00011_b]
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
theorem row00011_00735_multiplicity : multiplicity (Elkies28.K28R003.datum120.primeIdeal)
    (Ideal.span {scaledRaw row00011_a row00011_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum120 ⟨735, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00011_a row00011_b
    (Or.inl (by norm_num [row00011_a]))
    (certOfDatum Elkies28.K28R003.datum120 ⟨735, by decide⟩)
  · change ¬ (5749 : ℤ) ∣ row00011_b
    norm_num [row00011_b]
  · change (row00011_a : ZMod 5749) + (row00011_b : ZMod 5749) * (2708 : ZMod 5749) = 0
    norm_num [row00011_a, row00011_b]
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
theorem row00011_01315_multiplicity : multiplicity (Elkies28.K28R006.datum100.primeIdeal)
    (Ideal.span {scaledRaw row00011_a row00011_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R006.datum100 ⟨1315, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00011_a row00011_b
    (Or.inl (by norm_num [row00011_a]))
    (certOfDatum Elkies28.K28R006.datum100 ⟨1315, by decide⟩)
  · change ¬ (11003 : ℤ) ∣ row00011_b
    norm_num [row00011_b]
  · change (row00011_a : ZMod 11003) + (row00011_b : ZMod 11003) * (786 : ZMod 11003) = 0
    norm_num [row00011_a, row00011_b]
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
theorem row00011_05540_multiplicity : multiplicity (Elkies28.K28R027.datum123.primeIdeal)
    (Ideal.span {scaledRaw row00011_a row00011_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R027.datum123 ⟨5540, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00011_a row00011_b
    (Or.inl (by norm_num [row00011_a]))
    (certOfDatum Elkies28.K28R027.datum123 ⟨5540, by decide⟩)
  · change ¬ (55249 : ℤ) ∣ row00011_b
    norm_num [row00011_b]
  · change (row00011_a : ZMod 55249) + (row00011_b : ZMod 55249) * (6149 : ZMod 55249) = 0
    norm_num [row00011_a, row00011_b]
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
theorem row00011_10363_multiplicity : multiplicity (Elkies28.K28R051.datum146.primeIdeal)
    (Ideal.span {scaledRaw row00011_a row00011_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R051.datum146 ⟨10363, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00011_a row00011_b
    (Or.inl (by norm_num [row00011_a]))
    (certOfDatum Elkies28.K28R051.datum146 ⟨10363, by decide⟩)
  · change ¬ (109357 : ℤ) ∣ row00011_b
    norm_num [row00011_b]
  · change (row00011_a : ZMod 109357) + (row00011_b : ZMod 109357) * (92926 : ZMod 109357) = 0
    norm_num [row00011_a, row00011_b]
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
theorem row00011_28379_multiplicity : multiplicity (Elkies28.K28Q027.datum162.primeIdeal)
    (Ideal.span {scaledRaw row00011_a row00011_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q027.datum162 ⟨28379, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00011_a row00011_b
    (Or.inl (by norm_num [row00011_a]))
    (certOfDatum Elkies28.K28Q027.datum162 ⟨28379, by decide⟩)
  · change ¬ (329431 : ℤ) ∣ row00011_b
    norm_num [row00011_b]
  · change (row00011_a : ZMod 329431) + (row00011_b : ZMod 329431) * (308659 : ZMod 329431) = 0
    norm_num [row00011_a, row00011_b]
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
theorem row00011_31595_multiplicity : multiplicity (Elkies28.K28Q035.datum178.primeIdeal)
    (Ideal.span {scaledRaw row00011_a row00011_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q035.datum178 ⟨31595, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00011_a row00011_b
    (Or.inl (by norm_num [row00011_a]))
    (certOfDatum Elkies28.K28Q035.datum178 ⟨31595, by decide⟩)
  · change ¬ (371453 : ℤ) ∣ row00011_b
    norm_num [row00011_b]
  · change (row00011_a : ZMod 371453) + (row00011_b : ZMod 371453) * (257301 : ZMod 371453) = 0
    norm_num [row00011_a, row00011_b]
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
theorem row00011_45910_multiplicity : multiplicity (Elkies28.K28Q071.datum097.primeIdeal)
    (Ideal.span {scaledRaw row00011_a row00011_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q071.datum097 ⟨45914, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00011_a row00011_b
    (Or.inl (by norm_num [row00011_a]))
    (certOfDatum Elkies28.K28Q071.datum097 ⟨45914, by decide⟩)
  · change ¬ (559421 : ℤ) ∣ row00011_b
    norm_num [row00011_b]
  · change (row00011_a : ZMod 559421) + (row00011_b : ZMod 559421) * (285385 : ZMod 559421) = 0
    norm_num [row00011_a, row00011_b]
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
theorem row00011_59556_multiplicity : multiplicity (Elkies28.K28Z012.datum168.primeIdeal)
    (Ideal.span {scaledRaw row00011_a row00011_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z012.datum168 ⟨59585, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00011_a row00011_b
    (Or.inl (by norm_num [row00011_a]))
    (certOfDatum Elkies28.K28Z012.datum168 ⟨59585, by decide⟩)
  · change ¬ (743731 : ℤ) ∣ row00011_b
    norm_num [row00011_b]
  · change (row00011_a : ZMod 743731) + (row00011_b : ZMod 743731) * (208939 : ZMod 743731) = 0
    norm_num [row00011_a, row00011_b]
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
end Elkies28.NonScalar.GeneratedPilotValuations.Rows008012
