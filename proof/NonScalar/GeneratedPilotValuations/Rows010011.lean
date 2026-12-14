-- Generated independently by scripts/non-scalar/generate_pilot_valuations.py; do not edit.
-- Generic RawKummer certificates for ordinary entries in actual signed rows 10 through 10.
-- Actual b and actual norm valuation are used; no TSV-derived membership assumption is made.
import NonScalar.GeneratedLookup.Pilot000020
import NonScalar.PrimeBridge
import NonScalar.RawArithmetic
import RawKummer

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.GeneratedPilotValuations.Rows010011

noncomputable section

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open Elkies28.K28CompactRoot Elkies28.K28RowSixteen
open Elkies28.NonScalar.PrimeBridge Elkies28.NonScalar.RawArithmetic

/-- Actual coefficients of RelationInput row 10; s = a*c1-b*k. -/
def row00010_a : ℤ := (-14790343424595)
def row00010_b : ℤ := 4

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -14692995405915025653884676996). -/
theorem row00010_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00010_a row00010_b) = (-15970459650557063679126909511909888196655986251810524016665343890013133930496000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00010_a, row00010_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Original 38, retained 38: p=137, rawRoot=49, actual exponent 1. -/
theorem row00010_00038_multiplicity : multiplicity (Elkies28.K28R000.datum023.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00010_a row00010_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum023 ⟨38, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00010_a row00010_b
    (Or.inl (by norm_num [row00010_a]))
    (certOfDatum Elkies28.K28R000.datum023 ⟨38, by decide⟩)
  · change ¬ (137 : ℤ) ∣ row00010_b
    norm_num [row00010_b]
  · change (row00010_a : ZMod 137) + (row00010_b : ZMod 137) * (49 : ZMod 137) = 0
    norm_num [row00010_a, row00010_b]
    decide +kernel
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
theorem row00010_00041_multiplicity : multiplicity (Elkies28.K28R000.datum026.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00010_a row00010_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum026 ⟨41, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00010_a row00010_b
    (Or.inl (by norm_num [row00010_a]))
    (certOfDatum Elkies28.K28R000.datum026 ⟨41, by decide⟩)
  · change ¬ (139 : ℤ) ∣ row00010_b
    norm_num [row00010_b]
  · change (row00010_a : ZMod 139) + (row00010_b : ZMod 139) * (48 : ZMod 139) = 0
    norm_num [row00010_a, row00010_b]
    decide +kernel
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
theorem row00010_00071_multiplicity : multiplicity (Elkies28.K28R000.datum056.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00010_a row00010_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum056 ⟨71, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00010_a row00010_b
    (Or.inl (by norm_num [row00010_a]))
    (certOfDatum Elkies28.K28R000.datum056 ⟨71, by decide⟩)
  · change ¬ (337 : ℤ) ∣ row00010_b
    norm_num [row00010_b]
  · change (row00010_a : ZMod 337) + (row00010_b : ZMod 337) * (98 : ZMod 337) = 0
    norm_num [row00010_a, row00010_b]
    decide +kernel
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
theorem row00010_00343_multiplicity : multiplicity (Elkies28.K28R001.datum128.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00010_a row00010_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum128 ⟨343, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00010_a row00010_b
    (Or.inl (by norm_num [row00010_a]))
    (certOfDatum Elkies28.K28R001.datum128 ⟨343, by decide⟩)
  · change ¬ (2293 : ℤ) ∣ row00010_b
    norm_num [row00010_b]
  · change (row00010_a : ZMod 2293) + (row00010_b : ZMod 2293) * (201 : ZMod 2293) = 0
    norm_num [row00010_a, row00010_b]
    decide +kernel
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
theorem row00010_01987_multiplicity : multiplicity (Elkies28.K28R009.datum172.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00010_a row00010_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R009.datum172 ⟨1987, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00010_a row00010_b
    (Or.inl (by norm_num [row00010_a]))
    (certOfDatum Elkies28.K28R009.datum172 ⟨1987, by decide⟩)
  · change ¬ (17291 : ℤ) ∣ row00010_b
    norm_num [row00010_b]
  · change (row00010_a : ZMod 17291) + (row00010_b : ZMod 17291) * (14432 : ZMod 17291) = 0
    norm_num [row00010_a, row00010_b]
    decide +kernel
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
theorem row00010_02559_multiplicity : multiplicity (Elkies28.K28R012.datum144.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00010_a row00010_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R012.datum144 ⟨2559, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00010_a row00010_b
    (Or.inl (by norm_num [row00010_a]))
    (certOfDatum Elkies28.K28R012.datum144 ⟨2559, by decide⟩)
  · change ¬ (22921 : ℤ) ∣ row00010_b
    norm_num [row00010_b]
  · change (row00010_a : ZMod 22921) + (row00010_b : ZMod 22921) * (7942 : ZMod 22921) = 0
    norm_num [row00010_a, row00010_b]
    decide +kernel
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
theorem row00010_08837_multiplicity : multiplicity (Elkies28.K28R044.datum020.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00010_a row00010_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R044.datum020 ⟨8837, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00010_a row00010_b
    (Or.inl (by norm_num [row00010_a]))
    (certOfDatum Elkies28.K28R044.datum020 ⟨8837, by decide⟩)
  · change ¬ (91121 : ℤ) ∣ row00010_b
    norm_num [row00010_b]
  · change (row00010_a : ZMod 91121) + (row00010_b : ZMod 91121) * (32474 : ZMod 91121) = 0
    norm_num [row00010_a, row00010_b]
    decide +kernel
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
theorem row00010_13614_multiplicity : multiplicity (Elkies28.K28R067.datum197.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00010_a row00010_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R067.datum197 ⟨13614, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00010_a row00010_b
    (Or.inl (by norm_num [row00010_a]))
    (certOfDatum Elkies28.K28R067.datum197 ⟨13614, by decide⟩)
  · change ¬ (146891 : ℤ) ∣ row00010_b
    norm_num [row00010_b]
  · change (row00010_a : ZMod 146891) + (row00010_b : ZMod 146891) * (31216 : ZMod 146891) = 0
    norm_num [row00010_a, row00010_b]
    decide +kernel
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
theorem row00010_17520_multiplicity : multiplicity (Elkies28.K28Q000.datum103.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00010_a row00010_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q000.datum103 ⟨17520, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00010_a row00010_b
    (Or.inl (by norm_num [row00010_a]))
    (certOfDatum Elkies28.K28Q000.datum103 ⟨17520, by decide⟩)
  · change ¬ (193793 : ℤ) ∣ row00010_b
    norm_num [row00010_b]
  · change (row00010_a : ZMod 193793) + (row00010_b : ZMod 193793) * (154950 : ZMod 193793) = 0
    norm_num [row00010_a, row00010_b]
    decide +kernel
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
theorem row00010_44273_multiplicity : multiplicity (Elkies28.K28Q067.datum057.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00010_a row00010_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q067.datum057 ⟨44274, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00010_a row00010_b
    (Or.inl (by norm_num [row00010_a]))
    (certOfDatum Elkies28.K28Q067.datum057 ⟨44274, by decide⟩)
  · change ¬ (537169 : ℤ) ∣ row00010_b
    norm_num [row00010_b]
  · change (row00010_a : ZMod 537169) + (row00010_b : ZMod 537169) * (368349 : ZMod 537169) = 0
    norm_num [row00010_a, row00010_b]
    decide +kernel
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
theorem row00010_51234_multiplicity : multiplicity (Elkies28.K28Z003.datum826.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00010_a row00010_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z003.datum826 ⟨51243, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00010_a row00010_b
    (Or.inl (by norm_num [row00010_a]))
    (certOfDatum Elkies28.K28Z003.datum826 ⟨51243, by decide⟩)
  · change ¬ (630493 : ℤ) ∣ row00010_b
    norm_num [row00010_b]
  · change (row00010_a : ZMod 630493) + (row00010_b : ZMod 630493) * (548930 : ZMod 630493) = 0
    norm_num [row00010_a, row00010_b]
    decide +kernel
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
theorem row00010_86318_multiplicity : multiplicity (Elkies28.K28Z039.datum125.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00010_a row00010_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z039.datum125 ⟨86542, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00010_a row00010_b
    (Or.inl (by norm_num [row00010_a]))
    (certOfDatum Elkies28.K28Z039.datum125 ⟨86542, by decide⟩)
  · change ¬ (1111787 : ℤ) ∣ row00010_b
    norm_num [row00010_b]
  · change (row00010_a : ZMod 1111787) + (row00010_b : ZMod 1111787) * (1038241 : ZMod 1111787) = 0
    norm_num [row00010_a, row00010_b]
    decide +kernel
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

end
end Elkies28.NonScalar.GeneratedPilotValuations.Rows010011
