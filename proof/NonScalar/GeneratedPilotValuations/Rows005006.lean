-- Generated independently by scripts/non-scalar/generate_pilot_valuations.py; do not edit.
-- Generic RawKummer certificates for ordinary entries in actual signed rows 5 through 5.
-- Actual b and actual norm valuation are used; no TSV-derived membership assumption is made.
import NonScalar.GeneratedLookup.Pilot000020
import NonScalar.PrimeBridge
import NonScalar.RawArithmetic
import RawKummer

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.GeneratedPilotValuations.Rows005006

noncomputable section

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open Elkies28.K28CompactRoot Elkies28.K28RowSixteen
open Elkies28.NonScalar.PrimeBridge Elkies28.NonScalar.RawArithmetic

/-- Actual coefficients of RelationInput row 5; s = a*c1-b*k. -/
def row00005_a : ℤ := (-14792122940638)
def row00005_b : ℤ := 5

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -18129627178092890976537830245). -/
theorem row00005_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00005_a row00005_b) = (-5856549408649861162663365665743766783370301861488838198011263030411852021760000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00005_a, row00005_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Original 59, retained 59: p=269, rawRoot=2, actual exponent 1. -/
theorem row00005_00059_multiplicity : multiplicity (Elkies28.K28R000.datum044.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00005_a row00005_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum044 ⟨59, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00005_a row00005_b
    (Or.inl (by norm_num [row00005_a]))
    (certOfDatum Elkies28.K28R000.datum044 ⟨59, by decide⟩)
  · change ¬ (269 : ℤ) ∣ row00005_b
    norm_num [row00005_b]
  · change (row00005_a : ZMod 269) + (row00005_b : ZMod 269) * (2 : ZMod 269) = 0
    norm_num [row00005_a, row00005_b]
    decide +kernel
  · rw [row00005_scaledNorm]
    change 269 ^ 1 ∣ ((-5856549408649861162663365665743766783370301861488838198011263030411852021760000000) : ℤ).natAbs
    norm_num
  · rw [row00005_scaledNorm]
    change ¬ 269 ^ (1 + 1) ∣ ((-5856549408649861162663365665743766783370301861488838198011263030411852021760000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00005_00059_pow_dvd : Elkies28.K28R000.datum044.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00005_a row00005_b} := by
  rw [← row00005_00059_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00005_00059_pow_mem : scaledRaw row00005_a row00005_b ∈
    Elkies28.K28R000.datum044.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00005_00059_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 269. -/
theorem row00005_00059_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨59, by decide⟩).asIdeal.absNorm = 269 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00005_ordinaryPrime_00059]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum044 ⟨59, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00005_00059_mem : scaledRaw row00005_a row00005_b ∈ Elkies28.K28R000.datum044.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00005_00059_pow_mem

/-- Original 758, retained 758: p=5881, rawRoot=2319, actual exponent 1. -/
theorem row00005_00758_multiplicity : multiplicity (Elkies28.K28R003.datum143.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00005_a row00005_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum143 ⟨758, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00005_a row00005_b
    (Or.inl (by norm_num [row00005_a]))
    (certOfDatum Elkies28.K28R003.datum143 ⟨758, by decide⟩)
  · change ¬ (5881 : ℤ) ∣ row00005_b
    norm_num [row00005_b]
  · change (row00005_a : ZMod 5881) + (row00005_b : ZMod 5881) * (2319 : ZMod 5881) = 0
    norm_num [row00005_a, row00005_b]
    decide +kernel
  · rw [row00005_scaledNorm]
    change 5881 ^ 1 ∣ ((-5856549408649861162663365665743766783370301861488838198011263030411852021760000000) : ℤ).natAbs
    norm_num
  · rw [row00005_scaledNorm]
    change ¬ 5881 ^ (1 + 1) ∣ ((-5856549408649861162663365665743766783370301861488838198011263030411852021760000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00005_00758_pow_dvd : Elkies28.K28R003.datum143.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00005_a row00005_b} := by
  rw [← row00005_00758_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00005_00758_pow_mem : scaledRaw row00005_a row00005_b ∈
    Elkies28.K28R003.datum143.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00005_00758_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 5881. -/
theorem row00005_00758_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨758, by decide⟩).asIdeal.absNorm = 5881 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00005_ordinaryPrime_00758]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum143 ⟨758, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00005_00758_mem : scaledRaw row00005_a row00005_b ∈ Elkies28.K28R003.datum143.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00005_00758_pow_mem

/-- Original 809, retained 809: p=6287, rawRoot=263, actual exponent 1. -/
theorem row00005_00809_multiplicity : multiplicity (Elkies28.K28R003.datum194.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00005_a row00005_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum194 ⟨809, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00005_a row00005_b
    (Or.inl (by norm_num [row00005_a]))
    (certOfDatum Elkies28.K28R003.datum194 ⟨809, by decide⟩)
  · change ¬ (6287 : ℤ) ∣ row00005_b
    norm_num [row00005_b]
  · change (row00005_a : ZMod 6287) + (row00005_b : ZMod 6287) * (263 : ZMod 6287) = 0
    norm_num [row00005_a, row00005_b]
    decide +kernel
  · rw [row00005_scaledNorm]
    change 6287 ^ 1 ∣ ((-5856549408649861162663365665743766783370301861488838198011263030411852021760000000) : ℤ).natAbs
    norm_num
  · rw [row00005_scaledNorm]
    change ¬ 6287 ^ (1 + 1) ∣ ((-5856549408649861162663365665743766783370301861488838198011263030411852021760000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00005_00809_pow_dvd : Elkies28.K28R003.datum194.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00005_a row00005_b} := by
  rw [← row00005_00809_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00005_00809_pow_mem : scaledRaw row00005_a row00005_b ∈
    Elkies28.K28R003.datum194.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00005_00809_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 6287. -/
theorem row00005_00809_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨809, by decide⟩).asIdeal.absNorm = 6287 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00005_ordinaryPrime_00809]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum194 ⟨809, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00005_00809_mem : scaledRaw row00005_a row00005_b ∈ Elkies28.K28R003.datum194.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00005_00809_pow_mem

/-- Original 1195, retained 1195: p=9749, rawRoot=5014, actual exponent 1. -/
theorem row00005_01195_multiplicity : multiplicity (Elkies28.K28R005.datum180.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00005_a row00005_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R005.datum180 ⟨1195, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00005_a row00005_b
    (Or.inl (by norm_num [row00005_a]))
    (certOfDatum Elkies28.K28R005.datum180 ⟨1195, by decide⟩)
  · change ¬ (9749 : ℤ) ∣ row00005_b
    norm_num [row00005_b]
  · change (row00005_a : ZMod 9749) + (row00005_b : ZMod 9749) * (5014 : ZMod 9749) = 0
    norm_num [row00005_a, row00005_b]
    decide +kernel
  · rw [row00005_scaledNorm]
    change 9749 ^ 1 ∣ ((-5856549408649861162663365665743766783370301861488838198011263030411852021760000000) : ℤ).natAbs
    norm_num
  · rw [row00005_scaledNorm]
    change ¬ 9749 ^ (1 + 1) ∣ ((-5856549408649861162663365665743766783370301861488838198011263030411852021760000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00005_01195_pow_dvd : Elkies28.K28R005.datum180.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00005_a row00005_b} := by
  rw [← row00005_01195_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00005_01195_pow_mem : scaledRaw row00005_a row00005_b ∈
    Elkies28.K28R005.datum180.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00005_01195_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 9749. -/
theorem row00005_01195_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨1195, by decide⟩).asIdeal.absNorm = 9749 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00005_ordinaryPrime_01195]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R005.datum180 ⟨1195, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00005_01195_mem : scaledRaw row00005_a row00005_b ∈ Elkies28.K28R005.datum180.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00005_01195_pow_mem

/-- Original 8206, retained 8206: p=83857, rawRoot=42956, actual exponent 1. -/
theorem row00005_08206_multiplicity : multiplicity (Elkies28.K28R040.datum189.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00005_a row00005_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R040.datum189 ⟨8206, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00005_a row00005_b
    (Or.inl (by norm_num [row00005_a]))
    (certOfDatum Elkies28.K28R040.datum189 ⟨8206, by decide⟩)
  · change ¬ (83857 : ℤ) ∣ row00005_b
    norm_num [row00005_b]
  · change (row00005_a : ZMod 83857) + (row00005_b : ZMod 83857) * (42956 : ZMod 83857) = 0
    norm_num [row00005_a, row00005_b]
    decide +kernel
  · rw [row00005_scaledNorm]
    change 83857 ^ 1 ∣ ((-5856549408649861162663365665743766783370301861488838198011263030411852021760000000) : ℤ).natAbs
    norm_num
  · rw [row00005_scaledNorm]
    change ¬ 83857 ^ (1 + 1) ∣ ((-5856549408649861162663365665743766783370301861488838198011263030411852021760000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00005_08206_pow_dvd : Elkies28.K28R040.datum189.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00005_a row00005_b} := by
  rw [← row00005_08206_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00005_08206_pow_mem : scaledRaw row00005_a row00005_b ∈
    Elkies28.K28R040.datum189.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00005_08206_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 83857. -/
theorem row00005_08206_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨8206, by decide⟩).asIdeal.absNorm = 83857 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00005_ordinaryPrime_08206]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R040.datum189 ⟨8206, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00005_08206_mem : scaledRaw row00005_a row00005_b ∈ Elkies28.K28R040.datum189.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00005_08206_pow_mem

/-- Original 8333, retained 8333: p=85213, rawRoot=63150, actual exponent 1. -/
theorem row00005_08333_multiplicity : multiplicity (Elkies28.K28R041.datum116.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00005_a row00005_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R041.datum116 ⟨8333, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00005_a row00005_b
    (Or.inl (by norm_num [row00005_a]))
    (certOfDatum Elkies28.K28R041.datum116 ⟨8333, by decide⟩)
  · change ¬ (85213 : ℤ) ∣ row00005_b
    norm_num [row00005_b]
  · change (row00005_a : ZMod 85213) + (row00005_b : ZMod 85213) * (63150 : ZMod 85213) = 0
    norm_num [row00005_a, row00005_b]
    decide +kernel
  · rw [row00005_scaledNorm]
    change 85213 ^ 1 ∣ ((-5856549408649861162663365665743766783370301861488838198011263030411852021760000000) : ℤ).natAbs
    norm_num
  · rw [row00005_scaledNorm]
    change ¬ 85213 ^ (1 + 1) ∣ ((-5856549408649861162663365665743766783370301861488838198011263030411852021760000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00005_08333_pow_dvd : Elkies28.K28R041.datum116.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00005_a row00005_b} := by
  rw [← row00005_08333_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00005_08333_pow_mem : scaledRaw row00005_a row00005_b ∈
    Elkies28.K28R041.datum116.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00005_08333_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 85213. -/
theorem row00005_08333_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨8333, by decide⟩).asIdeal.absNorm = 85213 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00005_ordinaryPrime_08333]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R041.datum116 ⟨8333, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00005_08333_mem : scaledRaw row00005_a row00005_b ∈ Elkies28.K28R041.datum116.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00005_08333_pow_mem

/-- Original 8878, retained 8878: p=91573, rawRoot=17231, actual exponent 1. -/
theorem row00005_08878_multiplicity : multiplicity (Elkies28.K28R044.datum061.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00005_a row00005_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R044.datum061 ⟨8878, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00005_a row00005_b
    (Or.inl (by norm_num [row00005_a]))
    (certOfDatum Elkies28.K28R044.datum061 ⟨8878, by decide⟩)
  · change ¬ (91573 : ℤ) ∣ row00005_b
    norm_num [row00005_b]
  · change (row00005_a : ZMod 91573) + (row00005_b : ZMod 91573) * (17231 : ZMod 91573) = 0
    norm_num [row00005_a, row00005_b]
    decide +kernel
  · rw [row00005_scaledNorm]
    change 91573 ^ 1 ∣ ((-5856549408649861162663365665743766783370301861488838198011263030411852021760000000) : ℤ).natAbs
    norm_num
  · rw [row00005_scaledNorm]
    change ¬ 91573 ^ (1 + 1) ∣ ((-5856549408649861162663365665743766783370301861488838198011263030411852021760000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00005_08878_pow_dvd : Elkies28.K28R044.datum061.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00005_a row00005_b} := by
  rw [← row00005_08878_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00005_08878_pow_mem : scaledRaw row00005_a row00005_b ∈
    Elkies28.K28R044.datum061.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00005_08878_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 91573. -/
theorem row00005_08878_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨8878, by decide⟩).asIdeal.absNorm = 91573 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00005_ordinaryPrime_08878]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R044.datum061 ⟨8878, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00005_08878_mem : scaledRaw row00005_a row00005_b ∈ Elkies28.K28R044.datum061.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00005_08878_pow_mem

/-- Original 19392, retained 19392: p=217339, rawRoot=165039, actual exponent 1. -/
theorem row00005_19392_multiplicity : multiplicity (Elkies28.K28Q004.datum375.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00005_a row00005_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q004.datum375 ⟨19392, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00005_a row00005_b
    (Or.inl (by norm_num [row00005_a]))
    (certOfDatum Elkies28.K28Q004.datum375 ⟨19392, by decide⟩)
  · change ¬ (217339 : ℤ) ∣ row00005_b
    norm_num [row00005_b]
  · change (row00005_a : ZMod 217339) + (row00005_b : ZMod 217339) * (165039 : ZMod 217339) = 0
    norm_num [row00005_a, row00005_b]
    decide +kernel
  · rw [row00005_scaledNorm]
    change 217339 ^ 1 ∣ ((-5856549408649861162663365665743766783370301861488838198011263030411852021760000000) : ℤ).natAbs
    norm_num
  · rw [row00005_scaledNorm]
    change ¬ 217339 ^ (1 + 1) ∣ ((-5856549408649861162663365665743766783370301861488838198011263030411852021760000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00005_19392_pow_dvd : Elkies28.K28Q004.datum375.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00005_a row00005_b} := by
  rw [← row00005_19392_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00005_19392_pow_mem : scaledRaw row00005_a row00005_b ∈
    Elkies28.K28Q004.datum375.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00005_19392_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 217339. -/
theorem row00005_19392_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨19392, by decide⟩).asIdeal.absNorm = 217339 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00005_ordinaryPrime_19392]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q004.datum375 ⟨19392, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00005_19392_mem : scaledRaw row00005_a row00005_b ∈ Elkies28.K28Q004.datum375.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00005_19392_pow_mem

/-- Original 24315, retained 24315: p=278491, rawRoot=46501, actual exponent 1. -/
theorem row00005_24315_multiplicity : multiplicity (Elkies28.K28Q017.datum098.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00005_a row00005_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q017.datum098 ⟨24315, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00005_a row00005_b
    (Or.inl (by norm_num [row00005_a]))
    (certOfDatum Elkies28.K28Q017.datum098 ⟨24315, by decide⟩)
  · change ¬ (278491 : ℤ) ∣ row00005_b
    norm_num [row00005_b]
  · change (row00005_a : ZMod 278491) + (row00005_b : ZMod 278491) * (46501 : ZMod 278491) = 0
    norm_num [row00005_a, row00005_b]
    decide +kernel
  · rw [row00005_scaledNorm]
    change 278491 ^ 1 ∣ ((-5856549408649861162663365665743766783370301861488838198011263030411852021760000000) : ℤ).natAbs
    norm_num
  · rw [row00005_scaledNorm]
    change ¬ 278491 ^ (1 + 1) ∣ ((-5856549408649861162663365665743766783370301861488838198011263030411852021760000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00005_24315_pow_dvd : Elkies28.K28Q017.datum098.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00005_a row00005_b} := by
  rw [← row00005_24315_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00005_24315_pow_mem : scaledRaw row00005_a row00005_b ∈
    Elkies28.K28Q017.datum098.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00005_24315_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 278491. -/
theorem row00005_24315_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨24315, by decide⟩).asIdeal.absNorm = 278491 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00005_ordinaryPrime_24315]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q017.datum098 ⟨24315, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00005_24315_mem : scaledRaw row00005_a row00005_b ∈ Elkies28.K28Q017.datum098.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00005_24315_pow_mem

/-- Original 46663, retained 46659: p=569161, rawRoot=497883, actual exponent 1. -/
theorem row00005_46659_multiplicity : multiplicity (Elkies28.K28Q073.datum046.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00005_a row00005_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q073.datum046 ⟨46663, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00005_a row00005_b
    (Or.inl (by norm_num [row00005_a]))
    (certOfDatum Elkies28.K28Q073.datum046 ⟨46663, by decide⟩)
  · change ¬ (569161 : ℤ) ∣ row00005_b
    norm_num [row00005_b]
  · change (row00005_a : ZMod 569161) + (row00005_b : ZMod 569161) * (497883 : ZMod 569161) = 0
    norm_num [row00005_a, row00005_b]
    decide +kernel
  · rw [row00005_scaledNorm]
    change 569161 ^ 1 ∣ ((-5856549408649861162663365665743766783370301861488838198011263030411852021760000000) : ℤ).natAbs
    norm_num
  · rw [row00005_scaledNorm]
    change ¬ 569161 ^ (1 + 1) ∣ ((-5856549408649861162663365665743766783370301861488838198011263030411852021760000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00005_46659_pow_dvd : Elkies28.K28Q073.datum046.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00005_a row00005_b} := by
  rw [← row00005_46659_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00005_46659_pow_mem : scaledRaw row00005_a row00005_b ∈
    Elkies28.K28Q073.datum046.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00005_46659_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 569161. -/
theorem row00005_46659_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨46659, by decide⟩).asIdeal.absNorm = 569161 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00005_ordinaryPrime_46659]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q073.datum046 ⟨46663, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00005_46659_mem : scaledRaw row00005_a row00005_b ∈ Elkies28.K28Q073.datum046.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00005_46659_pow_mem

/-- Original 64264, retained 64217: p=807011, rawRoot=57988, actual exponent 1. -/
theorem row00005_64217_multiplicity : multiplicity (Elkies28.K28Z016.datum847.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00005_a row00005_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z016.datum847 ⟨64264, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00005_a row00005_b
    (Or.inl (by norm_num [row00005_a]))
    (certOfDatum Elkies28.K28Z016.datum847 ⟨64264, by decide⟩)
  · change ¬ (807011 : ℤ) ∣ row00005_b
    norm_num [row00005_b]
  · change (row00005_a : ZMod 807011) + (row00005_b : ZMod 807011) * (57988 : ZMod 807011) = 0
    norm_num [row00005_a, row00005_b]
    decide +kernel
  · rw [row00005_scaledNorm]
    change 807011 ^ 1 ∣ ((-5856549408649861162663365665743766783370301861488838198011263030411852021760000000) : ℤ).natAbs
    norm_num
  · rw [row00005_scaledNorm]
    change ¬ 807011 ^ (1 + 1) ∣ ((-5856549408649861162663365665743766783370301861488838198011263030411852021760000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00005_64217_pow_dvd : Elkies28.K28Z016.datum847.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00005_a row00005_b} := by
  rw [← row00005_64217_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00005_64217_pow_mem : scaledRaw row00005_a row00005_b ∈
    Elkies28.K28Z016.datum847.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00005_64217_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 807011. -/
theorem row00005_64217_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨64217, by decide⟩).asIdeal.absNorm = 807011 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00005_ordinaryPrime_64217]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z016.datum847 ⟨64264, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00005_64217_mem : scaledRaw row00005_a row00005_b ∈ Elkies28.K28Z016.datum847.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00005_64217_pow_mem

end
end Elkies28.NonScalar.GeneratedPilotValuations.Rows005006
