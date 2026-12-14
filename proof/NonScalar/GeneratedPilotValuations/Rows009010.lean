-- Generated independently by scripts/non-scalar/generate_pilot_valuations.py; do not edit.
-- Generic RawKummer certificates for ordinary entries in actual signed rows 9 through 9.
-- Actual b and actual norm valuation are used; no TSV-derived membership assumption is made.
import NonScalar.GeneratedLookup.Pilot000020
import NonScalar.PrimeBridge
import NonScalar.RawArithmetic
import RawKummer

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.GeneratedPilotValuations.Rows009010

noncomputable section

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open Elkies28.K28CompactRoot Elkies28.K28RowSixteen
open Elkies28.NonScalar.PrimeBridge Elkies28.NonScalar.RawArithmetic

/-- Actual coefficients of RelationInput row 9; s = a*c1-b*k. -/
def row00009_a : ℤ := (-14790567796487)
def row00009_b : ℤ := 2

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -7819974086913306419652674498). -/
theorem row00009_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00009_a row00009_b) = (-16138268932907623759881660045441761308979668851389519612703976874259125207040000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00009_a, row00009_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Original 24, retained 24: p=59, rawRoot=58, actual exponent 1. -/
theorem row00009_00024_multiplicity : multiplicity (Elkies28.K28R000.datum009.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00009_a row00009_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum009 ⟨24, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00009_a row00009_b
    (Or.inl (by norm_num [row00009_a]))
    (certOfDatum Elkies28.K28R000.datum009 ⟨24, by decide⟩)
  · change ¬ (59 : ℤ) ∣ row00009_b
    norm_num [row00009_b]
  · change (row00009_a : ZMod 59) + (row00009_b : ZMod 59) * (58 : ZMod 59) = 0
    norm_num [row00009_a, row00009_b]
    decide +kernel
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
theorem row00009_00042_multiplicity : multiplicity (Elkies28.K28R000.datum027.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00009_a row00009_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum027 ⟨42, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00009_a row00009_b
    (Or.inl (by norm_num [row00009_a]))
    (certOfDatum Elkies28.K28R000.datum027 ⟨42, by decide⟩)
  · change ¬ (157 : ℤ) ∣ row00009_b
    norm_num [row00009_b]
  · change (row00009_a : ZMod 157) + (row00009_b : ZMod 157) * (93 : ZMod 157) = 0
    norm_num [row00009_a, row00009_b]
    decide +kernel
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
theorem row00009_00056_multiplicity : multiplicity (Elkies28.K28R000.datum041.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00009_a row00009_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum041 ⟨56, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00009_a row00009_b
    (Or.inl (by norm_num [row00009_a]))
    (certOfDatum Elkies28.K28R000.datum041 ⟨56, by decide⟩)
  · change ¬ (251 : ℤ) ∣ row00009_b
    norm_num [row00009_b]
  · change (row00009_a : ZMod 251) + (row00009_b : ZMod 251) * (156 : ZMod 251) = 0
    norm_num [row00009_a, row00009_b]
    decide +kernel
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
theorem row00009_00059_multiplicity : multiplicity (Elkies28.K28R000.datum044.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00009_a row00009_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum044 ⟨59, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00009_a row00009_b
    (Or.inl (by norm_num [row00009_a]))
    (certOfDatum Elkies28.K28R000.datum044 ⟨59, by decide⟩)
  · change ¬ (269 : ℤ) ∣ row00009_b
    norm_num [row00009_b]
  · change (row00009_a : ZMod 269) + (row00009_b : ZMod 269) * (2 : ZMod 269) = 0
    norm_num [row00009_a, row00009_b]
    decide +kernel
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
theorem row00009_00116_multiplicity : multiplicity (Elkies28.K28R000.datum101.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00009_a row00009_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum101 ⟨116, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00009_a row00009_b
    (Or.inl (by norm_num [row00009_a]))
    (certOfDatum Elkies28.K28R000.datum101 ⟨116, by decide⟩)
  · change ¬ (593 : ℤ) ∣ row00009_b
    norm_num [row00009_b]
  · change (row00009_a : ZMod 593) + (row00009_b : ZMod 593) * (256 : ZMod 593) = 0
    norm_num [row00009_a, row00009_b]
    decide +kernel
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
theorem row00009_00141_multiplicity : multiplicity (Elkies28.K28R000.datum126.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00009_a row00009_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum126 ⟨141, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00009_a row00009_b
    (Or.inl (by norm_num [row00009_a]))
    (certOfDatum Elkies28.K28R000.datum126 ⟨141, by decide⟩)
  · change ¬ (739 : ℤ) ∣ row00009_b
    norm_num [row00009_b]
  · change (row00009_a : ZMod 739) + (row00009_b : ZMod 739) * (578 : ZMod 739) = 0
    norm_num [row00009_a, row00009_b]
    decide +kernel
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
theorem row00009_00179_multiplicity : multiplicity (Elkies28.K28R000.datum164.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00009_a row00009_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum164 ⟨179, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00009_a row00009_b
    (Or.inl (by norm_num [row00009_a]))
    (certOfDatum Elkies28.K28R000.datum164 ⟨179, by decide⟩)
  · change ¬ (953 : ℤ) ∣ row00009_b
    norm_num [row00009_b]
  · change (row00009_a : ZMod 953) + (row00009_b : ZMod 953) * (950 : ZMod 953) = 0
    norm_num [row00009_a, row00009_b]
    decide +kernel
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
theorem row00009_00533_multiplicity : multiplicity (Elkies28.K28R002.datum118.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00009_a row00009_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R002.datum118 ⟨533, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00009_a row00009_b
    (Or.inl (by norm_num [row00009_a]))
    (certOfDatum Elkies28.K28R002.datum118 ⟨533, by decide⟩)
  · change ¬ (3931 : ℤ) ∣ row00009_b
    norm_num [row00009_b]
  · change (row00009_a : ZMod 3931) + (row00009_b : ZMod 3931) * (586 : ZMod 3931) = 0
    norm_num [row00009_a, row00009_b]
    decide +kernel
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
theorem row00009_00799_multiplicity : multiplicity (Elkies28.K28R003.datum184.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00009_a row00009_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum184 ⟨799, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00009_a row00009_b
    (Or.inl (by norm_num [row00009_a]))
    (certOfDatum Elkies28.K28R003.datum184 ⟨799, by decide⟩)
  · change ¬ (6211 : ℤ) ∣ row00009_b
    norm_num [row00009_b]
  · change (row00009_a : ZMod 6211) + (row00009_b : ZMod 6211) * (4342 : ZMod 6211) = 0
    norm_num [row00009_a, row00009_b]
    decide +kernel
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
theorem row00009_01011_multiplicity : multiplicity (Elkies28.K28R004.datum196.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00009_a row00009_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R004.datum196 ⟨1011, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00009_a row00009_b
    (Or.inl (by norm_num [row00009_a]))
    (certOfDatum Elkies28.K28R004.datum196 ⟨1011, by decide⟩)
  · change ¬ (7919 : ℤ) ∣ row00009_b
    norm_num [row00009_b]
  · change (row00009_a : ZMod 7919) + (row00009_b : ZMod 7919) * (6402 : ZMod 7919) = 0
    norm_num [row00009_a, row00009_b]
    decide +kernel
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
theorem row00009_01227_multiplicity : multiplicity (Elkies28.K28R006.datum012.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00009_a row00009_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R006.datum012 ⟨1227, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00009_a row00009_b
    (Or.inl (by norm_num [row00009_a]))
    (certOfDatum Elkies28.K28R006.datum012 ⟨1227, by decide⟩)
  · change ¬ (10079 : ℤ) ∣ row00009_b
    norm_num [row00009_b]
  · change (row00009_a : ZMod 10079) + (row00009_b : ZMod 10079) * (2551 : ZMod 10079) = 0
    norm_num [row00009_a, row00009_b]
    decide +kernel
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
theorem row00009_02635_multiplicity : multiplicity (Elkies28.K28R013.datum020.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00009_a row00009_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R013.datum020 ⟨2635, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00009_a row00009_b
    (Or.inl (by norm_num [row00009_a]))
    (certOfDatum Elkies28.K28R013.datum020 ⟨2635, by decide⟩)
  · change ¬ (23627 : ℤ) ∣ row00009_b
    norm_num [row00009_b]
  · change (row00009_a : ZMod 23627) + (row00009_b : ZMod 23627) * (21273 : ZMod 23627) = 0
    norm_num [row00009_a, row00009_b]
    decide +kernel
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
theorem row00009_08328_multiplicity : multiplicity (Elkies28.K28R041.datum111.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00009_a row00009_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R041.datum111 ⟨8328, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00009_a row00009_b
    (Or.inl (by norm_num [row00009_a]))
    (certOfDatum Elkies28.K28R041.datum111 ⟨8328, by decide⟩)
  · change ¬ (85133 : ℤ) ∣ row00009_b
    norm_num [row00009_b]
  · change (row00009_a : ZMod 85133) + (row00009_b : ZMod 85133) * (44216 : ZMod 85133) = 0
    norm_num [row00009_a, row00009_b]
    decide +kernel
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
theorem row00009_10124_multiplicity : multiplicity (Elkies28.K28R050.datum107.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00009_a row00009_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R050.datum107 ⟨10124, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00009_a row00009_b
    (Or.inl (by norm_num [row00009_a]))
    (certOfDatum Elkies28.K28R050.datum107 ⟨10124, by decide⟩)
  · change ¬ (106411 : ℤ) ∣ row00009_b
    norm_num [row00009_b]
  · change (row00009_a : ZMod 106411) + (row00009_b : ZMod 106411) * (57256 : ZMod 106411) = 0
    norm_num [row00009_a, row00009_b]
    decide +kernel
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
theorem row00009_33866_multiplicity : multiplicity (Elkies28.K28Q041.datum049.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00009_a row00009_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q041.datum049 ⟨33866, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00009_a row00009_b
    (Or.inl (by norm_num [row00009_a]))
    (certOfDatum Elkies28.K28Q041.datum049 ⟨33866, by decide⟩)
  · change ¬ (401537 : ℤ) ∣ row00009_b
    norm_num [row00009_b]
  · change (row00009_a : ZMod 401537) + (row00009_b : ZMod 401537) * (92195 : ZMod 401537) = 0
    norm_num [row00009_a, row00009_b]
    decide +kernel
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

end
end Elkies28.NonScalar.GeneratedPilotValuations.Rows009010
