-- Generated independently by scripts/non-scalar/generate_pilot_valuations.py; do not edit.
-- Generic RawKummer certificates for ordinary entries in actual signed rows 17 through 17.
-- Actual b and actual norm valuation are used; no TSV-derived membership assumption is made.
import NonScalar.GeneratedLookup.Pilot000020
import NonScalar.PrimeBridge
import NonScalar.RawArithmetic
import RawKummer

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.GeneratedPilotValuations.Rows017018

noncomputable section

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open Elkies28.K28CompactRoot Elkies28.K28RowSixteen
open Elkies28.NonScalar.PrimeBridge Elkies28.NonScalar.RawArithmetic

/-- Actual coefficients of RelationInput row 17; s = a*c1-b*k. -/
def row00017_a : ℤ := (-14787967296737)
def row00017_b : ℤ := 4

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -14692843278779005492438532996). -/
theorem row00017_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00017_a row00017_b) = (-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00017_a, row00017_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Original 25, retained 25: p=67, rawRoot=51, actual exponent 1. -/
theorem row00017_00025_multiplicity : multiplicity (Elkies28.K28R000.datum010.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00017_a row00017_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum010 ⟨25, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00017_a row00017_b
    (Or.inl (by norm_num [row00017_a]))
    (certOfDatum Elkies28.K28R000.datum010 ⟨25, by decide⟩)
  · change ¬ (67 : ℤ) ∣ row00017_b
    norm_num [row00017_b]
  · change (row00017_a : ZMod 67) + (row00017_b : ZMod 67) * (51 : ZMod 67) = 0
    norm_num [row00017_a, row00017_b]
    decide +kernel
  · rw [row00017_scaledNorm]
    change 67 ^ 1 ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num
  · rw [row00017_scaledNorm]
    change ¬ 67 ^ (1 + 1) ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00017_00025_pow_dvd : Elkies28.K28R000.datum010.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00017_a row00017_b} := by
  rw [← row00017_00025_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00017_00025_pow_mem : scaledRaw row00017_a row00017_b ∈
    Elkies28.K28R000.datum010.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00017_00025_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 67. -/
theorem row00017_00025_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨25, by decide⟩).asIdeal.absNorm = 67 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00017_ordinaryPrime_00025]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum010 ⟨25, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00017_00025_mem : scaledRaw row00017_a row00017_b ∈ Elkies28.K28R000.datum010.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00017_00025_pow_mem

/-- Original 126, retained 126: p=641, rawRoot=638, actual exponent 1. -/
theorem row00017_00126_multiplicity : multiplicity (Elkies28.K28R000.datum111.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00017_a row00017_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum111 ⟨126, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00017_a row00017_b
    (Or.inl (by norm_num [row00017_a]))
    (certOfDatum Elkies28.K28R000.datum111 ⟨126, by decide⟩)
  · change ¬ (641 : ℤ) ∣ row00017_b
    norm_num [row00017_b]
  · change (row00017_a : ZMod 641) + (row00017_b : ZMod 641) * (638 : ZMod 641) = 0
    norm_num [row00017_a, row00017_b]
    decide +kernel
  · rw [row00017_scaledNorm]
    change 641 ^ 1 ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num
  · rw [row00017_scaledNorm]
    change ¬ 641 ^ (1 + 1) ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00017_00126_pow_dvd : Elkies28.K28R000.datum111.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00017_a row00017_b} := by
  rw [← row00017_00126_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00017_00126_pow_mem : scaledRaw row00017_a row00017_b ∈
    Elkies28.K28R000.datum111.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00017_00126_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 641. -/
theorem row00017_00126_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨126, by decide⟩).asIdeal.absNorm = 641 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00017_ordinaryPrime_00126]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum111 ⟨126, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00017_00126_mem : scaledRaw row00017_a row00017_b ∈ Elkies28.K28R000.datum111.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00017_00126_pow_mem

/-- Original 370, retained 370: p=2551, rawRoot=483, actual exponent 1. -/
theorem row00017_00370_multiplicity : multiplicity (Elkies28.K28R001.datum155.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00017_a row00017_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum155 ⟨370, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00017_a row00017_b
    (Or.inl (by norm_num [row00017_a]))
    (certOfDatum Elkies28.K28R001.datum155 ⟨370, by decide⟩)
  · change ¬ (2551 : ℤ) ∣ row00017_b
    norm_num [row00017_b]
  · change (row00017_a : ZMod 2551) + (row00017_b : ZMod 2551) * (483 : ZMod 2551) = 0
    norm_num [row00017_a, row00017_b]
    decide +kernel
  · rw [row00017_scaledNorm]
    change 2551 ^ 1 ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num
  · rw [row00017_scaledNorm]
    change ¬ 2551 ^ (1 + 1) ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00017_00370_pow_dvd : Elkies28.K28R001.datum155.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00017_a row00017_b} := by
  rw [← row00017_00370_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00017_00370_pow_mem : scaledRaw row00017_a row00017_b ∈
    Elkies28.K28R001.datum155.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00017_00370_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 2551. -/
theorem row00017_00370_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨370, by decide⟩).asIdeal.absNorm = 2551 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00017_ordinaryPrime_00370]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum155 ⟨370, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00017_00370_mem : scaledRaw row00017_a row00017_b ∈ Elkies28.K28R001.datum155.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00017_00370_pow_mem

/-- Original 799, retained 799: p=6211, rawRoot=4342, actual exponent 1. -/
theorem row00017_00799_multiplicity : multiplicity (Elkies28.K28R003.datum184.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00017_a row00017_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum184 ⟨799, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00017_a row00017_b
    (Or.inl (by norm_num [row00017_a]))
    (certOfDatum Elkies28.K28R003.datum184 ⟨799, by decide⟩)
  · change ¬ (6211 : ℤ) ∣ row00017_b
    norm_num [row00017_b]
  · change (row00017_a : ZMod 6211) + (row00017_b : ZMod 6211) * (4342 : ZMod 6211) = 0
    norm_num [row00017_a, row00017_b]
    decide +kernel
  · rw [row00017_scaledNorm]
    change 6211 ^ 1 ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num
  · rw [row00017_scaledNorm]
    change ¬ 6211 ^ (1 + 1) ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00017_00799_pow_dvd : Elkies28.K28R003.datum184.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00017_a row00017_b} := by
  rw [← row00017_00799_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00017_00799_pow_mem : scaledRaw row00017_a row00017_b ∈
    Elkies28.K28R003.datum184.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00017_00799_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 6211. -/
theorem row00017_00799_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨799, by decide⟩).asIdeal.absNorm = 6211 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00017_ordinaryPrime_00799]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum184 ⟨799, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00017_00799_mem : scaledRaw row00017_a row00017_b ∈ Elkies28.K28R003.datum184.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00017_00799_pow_mem

/-- Original 1125, retained 1125: p=9151, rawRoot=6453, actual exponent 1. -/
theorem row00017_01125_multiplicity : multiplicity (Elkies28.K28R005.datum110.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00017_a row00017_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R005.datum110 ⟨1125, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00017_a row00017_b
    (Or.inl (by norm_num [row00017_a]))
    (certOfDatum Elkies28.K28R005.datum110 ⟨1125, by decide⟩)
  · change ¬ (9151 : ℤ) ∣ row00017_b
    norm_num [row00017_b]
  · change (row00017_a : ZMod 9151) + (row00017_b : ZMod 9151) * (6453 : ZMod 9151) = 0
    norm_num [row00017_a, row00017_b]
    decide +kernel
  · rw [row00017_scaledNorm]
    change 9151 ^ 1 ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num
  · rw [row00017_scaledNorm]
    change ¬ 9151 ^ (1 + 1) ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00017_01125_pow_dvd : Elkies28.K28R005.datum110.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00017_a row00017_b} := by
  rw [← row00017_01125_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00017_01125_pow_mem : scaledRaw row00017_a row00017_b ∈
    Elkies28.K28R005.datum110.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00017_01125_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 9151. -/
theorem row00017_01125_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨1125, by decide⟩).asIdeal.absNorm = 9151 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00017_ordinaryPrime_01125]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R005.datum110 ⟨1125, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00017_01125_mem : scaledRaw row00017_a row00017_b ∈ Elkies28.K28R005.datum110.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00017_01125_pow_mem

/-- Original 1664, retained 1664: p=14159, rawRoot=1877, actual exponent 1. -/
theorem row00017_01664_multiplicity : multiplicity (Elkies28.K28R008.datum049.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00017_a row00017_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R008.datum049 ⟨1664, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00017_a row00017_b
    (Or.inl (by norm_num [row00017_a]))
    (certOfDatum Elkies28.K28R008.datum049 ⟨1664, by decide⟩)
  · change ¬ (14159 : ℤ) ∣ row00017_b
    norm_num [row00017_b]
  · change (row00017_a : ZMod 14159) + (row00017_b : ZMod 14159) * (1877 : ZMod 14159) = 0
    norm_num [row00017_a, row00017_b]
    decide +kernel
  · rw [row00017_scaledNorm]
    change 14159 ^ 1 ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num
  · rw [row00017_scaledNorm]
    change ¬ 14159 ^ (1 + 1) ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00017_01664_pow_dvd : Elkies28.K28R008.datum049.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00017_a row00017_b} := by
  rw [← row00017_01664_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00017_01664_pow_mem : scaledRaw row00017_a row00017_b ∈
    Elkies28.K28R008.datum049.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00017_01664_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 14159. -/
theorem row00017_01664_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨1664, by decide⟩).asIdeal.absNorm = 14159 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00017_ordinaryPrime_01664]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R008.datum049 ⟨1664, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00017_01664_mem : scaledRaw row00017_a row00017_b ∈ Elkies28.K28R008.datum049.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00017_01664_pow_mem

/-- Original 5327, retained 5327: p=52951, rawRoot=37910, actual exponent 1. -/
theorem row00017_05327_multiplicity : multiplicity (Elkies28.K28R026.datum110.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00017_a row00017_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R026.datum110 ⟨5327, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00017_a row00017_b
    (Or.inl (by norm_num [row00017_a]))
    (certOfDatum Elkies28.K28R026.datum110 ⟨5327, by decide⟩)
  · change ¬ (52951 : ℤ) ∣ row00017_b
    norm_num [row00017_b]
  · change (row00017_a : ZMod 52951) + (row00017_b : ZMod 52951) * (37910 : ZMod 52951) = 0
    norm_num [row00017_a, row00017_b]
    decide +kernel
  · rw [row00017_scaledNorm]
    change 52951 ^ 1 ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num
  · rw [row00017_scaledNorm]
    change ¬ 52951 ^ (1 + 1) ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00017_05327_pow_dvd : Elkies28.K28R026.datum110.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00017_a row00017_b} := by
  rw [← row00017_05327_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00017_05327_pow_mem : scaledRaw row00017_a row00017_b ∈
    Elkies28.K28R026.datum110.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00017_05327_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 52951. -/
theorem row00017_05327_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨5327, by decide⟩).asIdeal.absNorm = 52951 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00017_ordinaryPrime_05327]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R026.datum110 ⟨5327, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00017_05327_mem : scaledRaw row00017_a row00017_b ∈ Elkies28.K28R026.datum110.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00017_05327_pow_mem

/-- Original 5712, retained 5712: p=56989, rawRoot=34201, actual exponent 1. -/
theorem row00017_05712_multiplicity : multiplicity (Elkies28.K28R028.datum095.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00017_a row00017_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R028.datum095 ⟨5712, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00017_a row00017_b
    (Or.inl (by norm_num [row00017_a]))
    (certOfDatum Elkies28.K28R028.datum095 ⟨5712, by decide⟩)
  · change ¬ (56989 : ℤ) ∣ row00017_b
    norm_num [row00017_b]
  · change (row00017_a : ZMod 56989) + (row00017_b : ZMod 56989) * (34201 : ZMod 56989) = 0
    norm_num [row00017_a, row00017_b]
    decide +kernel
  · rw [row00017_scaledNorm]
    change 56989 ^ 1 ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num
  · rw [row00017_scaledNorm]
    change ¬ 56989 ^ (1 + 1) ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00017_05712_pow_dvd : Elkies28.K28R028.datum095.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00017_a row00017_b} := by
  rw [← row00017_05712_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00017_05712_pow_mem : scaledRaw row00017_a row00017_b ∈
    Elkies28.K28R028.datum095.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00017_05712_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 56989. -/
theorem row00017_05712_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨5712, by decide⟩).asIdeal.absNorm = 56989 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00017_ordinaryPrime_05712]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R028.datum095 ⟨5712, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00017_05712_mem : scaledRaw row00017_a row00017_b ∈ Elkies28.K28R028.datum095.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00017_05712_pow_mem

/-- Original 9030, retained 9030: p=93491, rawRoot=10991, actual exponent 1. -/
theorem row00017_09030_multiplicity : multiplicity (Elkies28.K28R045.datum013.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00017_a row00017_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R045.datum013 ⟨9030, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00017_a row00017_b
    (Or.inl (by norm_num [row00017_a]))
    (certOfDatum Elkies28.K28R045.datum013 ⟨9030, by decide⟩)
  · change ¬ (93491 : ℤ) ∣ row00017_b
    norm_num [row00017_b]
  · change (row00017_a : ZMod 93491) + (row00017_b : ZMod 93491) * (10991 : ZMod 93491) = 0
    norm_num [row00017_a, row00017_b]
    decide +kernel
  · rw [row00017_scaledNorm]
    change 93491 ^ 1 ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num
  · rw [row00017_scaledNorm]
    change ¬ 93491 ^ (1 + 1) ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00017_09030_pow_dvd : Elkies28.K28R045.datum013.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00017_a row00017_b} := by
  rw [← row00017_09030_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00017_09030_pow_mem : scaledRaw row00017_a row00017_b ∈
    Elkies28.K28R045.datum013.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00017_09030_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 93491. -/
theorem row00017_09030_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨9030, by decide⟩).asIdeal.absNorm = 93491 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00017_ordinaryPrime_09030]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R045.datum013 ⟨9030, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00017_09030_mem : scaledRaw row00017_a row00017_b ∈ Elkies28.K28R045.datum013.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00017_09030_pow_mem

/-- Original 50161, retained 50153: p=615607, rawRoot=460399, actual exponent 1. -/
theorem row00017_50153_multiplicity : multiplicity (Elkies28.K28Z002.datum744.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00017_a row00017_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z002.datum744 ⟨50161, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00017_a row00017_b
    (Or.inl (by norm_num [row00017_a]))
    (certOfDatum Elkies28.K28Z002.datum744 ⟨50161, by decide⟩)
  · change ¬ (615607 : ℤ) ∣ row00017_b
    norm_num [row00017_b]
  · change (row00017_a : ZMod 615607) + (row00017_b : ZMod 615607) * (460399 : ZMod 615607) = 0
    norm_num [row00017_a, row00017_b]
    decide +kernel
  · rw [row00017_scaledNorm]
    change 615607 ^ 1 ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num
  · rw [row00017_scaledNorm]
    change ¬ 615607 ^ (1 + 1) ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00017_50153_pow_dvd : Elkies28.K28Z002.datum744.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00017_a row00017_b} := by
  rw [← row00017_50153_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00017_50153_pow_mem : scaledRaw row00017_a row00017_b ∈
    Elkies28.K28Z002.datum744.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00017_50153_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 615607. -/
theorem row00017_50153_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨50153, by decide⟩).asIdeal.absNorm = 615607 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00017_ordinaryPrime_50153]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z002.datum744 ⟨50161, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00017_50153_mem : scaledRaw row00017_a row00017_b ∈ Elkies28.K28Z002.datum744.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00017_50153_pow_mem

/-- Original 59332, retained 59305: p=740171, rawRoot=701847, actual exponent 1. -/
theorem row00017_59305_multiplicity : multiplicity (Elkies28.K28Z011.datum915.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00017_a row00017_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z011.datum915 ⟨59332, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00017_a row00017_b
    (Or.inl (by norm_num [row00017_a]))
    (certOfDatum Elkies28.K28Z011.datum915 ⟨59332, by decide⟩)
  · change ¬ (740171 : ℤ) ∣ row00017_b
    norm_num [row00017_b]
  · change (row00017_a : ZMod 740171) + (row00017_b : ZMod 740171) * (701847 : ZMod 740171) = 0
    norm_num [row00017_a, row00017_b]
    decide +kernel
  · rw [row00017_scaledNorm]
    change 740171 ^ 1 ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num
  · rw [row00017_scaledNorm]
    change ¬ 740171 ^ (1 + 1) ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00017_59305_pow_dvd : Elkies28.K28Z011.datum915.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00017_a row00017_b} := by
  rw [← row00017_59305_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00017_59305_pow_mem : scaledRaw row00017_a row00017_b ∈
    Elkies28.K28Z011.datum915.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00017_59305_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 740171. -/
theorem row00017_59305_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨59305, by decide⟩).asIdeal.absNorm = 740171 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00017_ordinaryPrime_59305]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z011.datum915 ⟨59332, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00017_59305_mem : scaledRaw row00017_a row00017_b ∈ Elkies28.K28Z011.datum915.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00017_59305_pow_mem

/-- Original 88806, retained 88552: p=1145059, rawRoot=805276, actual exponent 1. -/
theorem row00017_88552_multiplicity : multiplicity (Elkies28.K28Z041.datum389.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00017_a row00017_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z041.datum389 ⟨88806, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00017_a row00017_b
    (Or.inl (by norm_num [row00017_a]))
    (certOfDatum Elkies28.K28Z041.datum389 ⟨88806, by decide⟩)
  · change ¬ (1145059 : ℤ) ∣ row00017_b
    norm_num [row00017_b]
  · change (row00017_a : ZMod 1145059) + (row00017_b : ZMod 1145059) * (805276 : ZMod 1145059) = 0
    norm_num [row00017_a, row00017_b]
    decide +kernel
  · rw [row00017_scaledNorm]
    change 1145059 ^ 1 ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num
  · rw [row00017_scaledNorm]
    change ¬ 1145059 ^ (1 + 1) ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00017_88552_pow_dvd : Elkies28.K28Z041.datum389.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00017_a row00017_b} := by
  rw [← row00017_88552_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00017_88552_pow_mem : scaledRaw row00017_a row00017_b ∈
    Elkies28.K28Z041.datum389.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00017_88552_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 1145059. -/
theorem row00017_88552_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨88552, by decide⟩).asIdeal.absNorm = 1145059 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00017_ordinaryPrime_88552]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z041.datum389 ⟨88806, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00017_88552_mem : scaledRaw row00017_a row00017_b ∈ Elkies28.K28Z041.datum389.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00017_88552_pow_mem

end
end Elkies28.NonScalar.GeneratedPilotValuations.Rows017018
