-- Generated independently by scripts/non-scalar/generate_pilot_valuations.py; do not edit.
-- Generic RawKummer certificates for ordinary entries in actual signed rows 1 through 1.
-- Actual b and actual norm valuation are used; no TSV-derived membership assumption is made.
import NonScalar.GeneratedLookup.Pilot000020
import NonScalar.PrimeBridge
import NonScalar.RawArithmetic
import RawKummer

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.GeneratedPilotValuations.Rows001002

noncomputable section

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open Elkies28.K28CompactRoot Elkies28.K28RowSixteen
open Elkies28.NonScalar.PrimeBridge Elkies28.NonScalar.RawArithmetic

/-- Actual coefficients of RelationInput row 1; s = a*c1-b*k. -/
def row00001_a : ℤ := (-14792492632496)
def row00001_b : ℤ := 5

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -18129650846921728684735974245). -/
theorem row00001_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00001_a row00001_b) = (-5858777849722217153498372585265173206354709253699123890529952675383704125440000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00001_a, row00001_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Original 25, retained 25: p=67, rawRoot=51, actual exponent 1. -/
theorem row00001_00025_multiplicity : multiplicity (Elkies28.K28R000.datum010.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00001_a row00001_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum010 ⟨25, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00001_a row00001_b
    (Or.inl (by norm_num [row00001_a]))
    (certOfDatum Elkies28.K28R000.datum010 ⟨25, by decide⟩)
  · change ¬ (67 : ℤ) ∣ row00001_b
    norm_num [row00001_b]
  · change (row00001_a : ZMod 67) + (row00001_b : ZMod 67) * (51 : ZMod 67) = 0
    norm_num [row00001_a, row00001_b]
    decide +kernel
  · rw [row00001_scaledNorm]
    change 67 ^ 1 ∣ ((-5858777849722217153498372585265173206354709253699123890529952675383704125440000000) : ℤ).natAbs
    norm_num
  · rw [row00001_scaledNorm]
    change ¬ 67 ^ (1 + 1) ∣ ((-5858777849722217153498372585265173206354709253699123890529952675383704125440000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00001_00025_pow_dvd : Elkies28.K28R000.datum010.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00001_a row00001_b} := by
  rw [← row00001_00025_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00001_00025_pow_mem : scaledRaw row00001_a row00001_b ∈
    Elkies28.K28R000.datum010.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00001_00025_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 67. -/
theorem row00001_00025_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨25, by decide⟩).asIdeal.absNorm = 67 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00001_ordinaryPrime_00025]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum010 ⟨25, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00001_00025_mem : scaledRaw row00001_a row00001_b ∈ Elkies28.K28R000.datum010.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00001_00025_pow_mem

/-- Original 41, retained 41: p=139, rawRoot=48, actual exponent 1. -/
theorem row00001_00041_multiplicity : multiplicity (Elkies28.K28R000.datum026.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00001_a row00001_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum026 ⟨41, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00001_a row00001_b
    (Or.inl (by norm_num [row00001_a]))
    (certOfDatum Elkies28.K28R000.datum026 ⟨41, by decide⟩)
  · change ¬ (139 : ℤ) ∣ row00001_b
    norm_num [row00001_b]
  · change (row00001_a : ZMod 139) + (row00001_b : ZMod 139) * (48 : ZMod 139) = 0
    norm_num [row00001_a, row00001_b]
    decide +kernel
  · rw [row00001_scaledNorm]
    change 139 ^ 1 ∣ ((-5858777849722217153498372585265173206354709253699123890529952675383704125440000000) : ℤ).natAbs
    norm_num
  · rw [row00001_scaledNorm]
    change ¬ 139 ^ (1 + 1) ∣ ((-5858777849722217153498372585265173206354709253699123890529952675383704125440000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00001_00041_pow_dvd : Elkies28.K28R000.datum026.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00001_a row00001_b} := by
  rw [← row00001_00041_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00001_00041_pow_mem : scaledRaw row00001_a row00001_b ∈
    Elkies28.K28R000.datum026.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00001_00041_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 139. -/
theorem row00001_00041_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨41, by decide⟩).asIdeal.absNorm = 139 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00001_ordinaryPrime_00041]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum026 ⟨41, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00001_00041_mem : scaledRaw row00001_a row00001_b ∈ Elkies28.K28R000.datum026.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00001_00041_pow_mem

/-- Original 92, retained 92: p=433, rawRoot=428, actual exponent 1. -/
theorem row00001_00092_multiplicity : multiplicity (Elkies28.K28R000.datum077.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00001_a row00001_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum077 ⟨92, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00001_a row00001_b
    (Or.inl (by norm_num [row00001_a]))
    (certOfDatum Elkies28.K28R000.datum077 ⟨92, by decide⟩)
  · change ¬ (433 : ℤ) ∣ row00001_b
    norm_num [row00001_b]
  · change (row00001_a : ZMod 433) + (row00001_b : ZMod 433) * (428 : ZMod 433) = 0
    norm_num [row00001_a, row00001_b]
    decide +kernel
  · rw [row00001_scaledNorm]
    change 433 ^ 1 ∣ ((-5858777849722217153498372585265173206354709253699123890529952675383704125440000000) : ℤ).natAbs
    norm_num
  · rw [row00001_scaledNorm]
    change ¬ 433 ^ (1 + 1) ∣ ((-5858777849722217153498372585265173206354709253699123890529952675383704125440000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00001_00092_pow_dvd : Elkies28.K28R000.datum077.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00001_a row00001_b} := by
  rw [← row00001_00092_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00001_00092_pow_mem : scaledRaw row00001_a row00001_b ∈
    Elkies28.K28R000.datum077.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00001_00092_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 433. -/
theorem row00001_00092_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨92, by decide⟩).asIdeal.absNorm = 433 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00001_ordinaryPrime_00092]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum077 ⟨92, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00001_00092_mem : scaledRaw row00001_a row00001_b ∈ Elkies28.K28R000.datum077.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00001_00092_pow_mem

/-- Original 113, retained 113: p=577, rawRoot=156, actual exponent 1. -/
theorem row00001_00113_multiplicity : multiplicity (Elkies28.K28R000.datum098.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00001_a row00001_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum098 ⟨113, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00001_a row00001_b
    (Or.inl (by norm_num [row00001_a]))
    (certOfDatum Elkies28.K28R000.datum098 ⟨113, by decide⟩)
  · change ¬ (577 : ℤ) ∣ row00001_b
    norm_num [row00001_b]
  · change (row00001_a : ZMod 577) + (row00001_b : ZMod 577) * (156 : ZMod 577) = 0
    norm_num [row00001_a, row00001_b]
    decide +kernel
  · rw [row00001_scaledNorm]
    change 577 ^ 1 ∣ ((-5858777849722217153498372585265173206354709253699123890529952675383704125440000000) : ℤ).natAbs
    norm_num
  · rw [row00001_scaledNorm]
    change ¬ 577 ^ (1 + 1) ∣ ((-5858777849722217153498372585265173206354709253699123890529952675383704125440000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00001_00113_pow_dvd : Elkies28.K28R000.datum098.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00001_a row00001_b} := by
  rw [← row00001_00113_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00001_00113_pow_mem : scaledRaw row00001_a row00001_b ∈
    Elkies28.K28R000.datum098.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00001_00113_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 577. -/
theorem row00001_00113_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨113, by decide⟩).asIdeal.absNorm = 577 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00001_ordinaryPrime_00113]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum098 ⟨113, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00001_00113_mem : scaledRaw row00001_a row00001_b ∈ Elkies28.K28R000.datum098.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00001_00113_pow_mem

/-- Original 215, retained 215: p=1153, rawRoot=1113, actual exponent 1. -/
theorem row00001_00215_multiplicity : multiplicity (Elkies28.K28R001.datum000.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00001_a row00001_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum000 ⟨215, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00001_a row00001_b
    (Or.inl (by norm_num [row00001_a]))
    (certOfDatum Elkies28.K28R001.datum000 ⟨215, by decide⟩)
  · change ¬ (1153 : ℤ) ∣ row00001_b
    norm_num [row00001_b]
  · change (row00001_a : ZMod 1153) + (row00001_b : ZMod 1153) * (1113 : ZMod 1153) = 0
    norm_num [row00001_a, row00001_b]
    decide +kernel
  · rw [row00001_scaledNorm]
    change 1153 ^ 1 ∣ ((-5858777849722217153498372585265173206354709253699123890529952675383704125440000000) : ℤ).natAbs
    norm_num
  · rw [row00001_scaledNorm]
    change ¬ 1153 ^ (1 + 1) ∣ ((-5858777849722217153498372585265173206354709253699123890529952675383704125440000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00001_00215_pow_dvd : Elkies28.K28R001.datum000.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00001_a row00001_b} := by
  rw [← row00001_00215_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00001_00215_pow_mem : scaledRaw row00001_a row00001_b ∈
    Elkies28.K28R001.datum000.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00001_00215_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 1153. -/
theorem row00001_00215_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨215, by decide⟩).asIdeal.absNorm = 1153 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00001_ordinaryPrime_00215]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum000 ⟨215, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00001_00215_mem : scaledRaw row00001_a row00001_b ∈ Elkies28.K28R001.datum000.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00001_00215_pow_mem

/-- Original 355, retained 355: p=2357, rawRoot=2179, actual exponent 1. -/
theorem row00001_00355_multiplicity : multiplicity (Elkies28.K28R001.datum140.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00001_a row00001_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum140 ⟨355, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00001_a row00001_b
    (Or.inl (by norm_num [row00001_a]))
    (certOfDatum Elkies28.K28R001.datum140 ⟨355, by decide⟩)
  · change ¬ (2357 : ℤ) ∣ row00001_b
    norm_num [row00001_b]
  · change (row00001_a : ZMod 2357) + (row00001_b : ZMod 2357) * (2179 : ZMod 2357) = 0
    norm_num [row00001_a, row00001_b]
    decide +kernel
  · rw [row00001_scaledNorm]
    change 2357 ^ 1 ∣ ((-5858777849722217153498372585265173206354709253699123890529952675383704125440000000) : ℤ).natAbs
    norm_num
  · rw [row00001_scaledNorm]
    change ¬ 2357 ^ (1 + 1) ∣ ((-5858777849722217153498372585265173206354709253699123890529952675383704125440000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00001_00355_pow_dvd : Elkies28.K28R001.datum140.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00001_a row00001_b} := by
  rw [← row00001_00355_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00001_00355_pow_mem : scaledRaw row00001_a row00001_b ∈
    Elkies28.K28R001.datum140.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00001_00355_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 2357. -/
theorem row00001_00355_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨355, by decide⟩).asIdeal.absNorm = 2357 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00001_ordinaryPrime_00355]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum140 ⟨355, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00001_00355_mem : scaledRaw row00001_a row00001_b ∈ Elkies28.K28R001.datum140.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00001_00355_pow_mem

/-- Original 1387, retained 1387: p=11719, rawRoot=5398, actual exponent 1. -/
theorem row00001_01387_multiplicity : multiplicity (Elkies28.K28R006.datum172.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00001_a row00001_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R006.datum172 ⟨1387, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00001_a row00001_b
    (Or.inl (by norm_num [row00001_a]))
    (certOfDatum Elkies28.K28R006.datum172 ⟨1387, by decide⟩)
  · change ¬ (11719 : ℤ) ∣ row00001_b
    norm_num [row00001_b]
  · change (row00001_a : ZMod 11719) + (row00001_b : ZMod 11719) * (5398 : ZMod 11719) = 0
    norm_num [row00001_a, row00001_b]
    decide +kernel
  · rw [row00001_scaledNorm]
    change 11719 ^ 1 ∣ ((-5858777849722217153498372585265173206354709253699123890529952675383704125440000000) : ℤ).natAbs
    norm_num
  · rw [row00001_scaledNorm]
    change ¬ 11719 ^ (1 + 1) ∣ ((-5858777849722217153498372585265173206354709253699123890529952675383704125440000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00001_01387_pow_dvd : Elkies28.K28R006.datum172.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00001_a row00001_b} := by
  rw [← row00001_01387_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00001_01387_pow_mem : scaledRaw row00001_a row00001_b ∈
    Elkies28.K28R006.datum172.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00001_01387_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 11719. -/
theorem row00001_01387_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨1387, by decide⟩).asIdeal.absNorm = 11719 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00001_ordinaryPrime_01387]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R006.datum172 ⟨1387, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00001_01387_mem : scaledRaw row00001_a row00001_b ∈ Elkies28.K28R006.datum172.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00001_01387_pow_mem

/-- Original 2909, retained 2909: p=26737, rawRoot=23744, actual exponent 1. -/
theorem row00001_02909_multiplicity : multiplicity (Elkies28.K28R014.datum094.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00001_a row00001_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R014.datum094 ⟨2909, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00001_a row00001_b
    (Or.inl (by norm_num [row00001_a]))
    (certOfDatum Elkies28.K28R014.datum094 ⟨2909, by decide⟩)
  · change ¬ (26737 : ℤ) ∣ row00001_b
    norm_num [row00001_b]
  · change (row00001_a : ZMod 26737) + (row00001_b : ZMod 26737) * (23744 : ZMod 26737) = 0
    norm_num [row00001_a, row00001_b]
    decide +kernel
  · rw [row00001_scaledNorm]
    change 26737 ^ 1 ∣ ((-5858777849722217153498372585265173206354709253699123890529952675383704125440000000) : ℤ).natAbs
    norm_num
  · rw [row00001_scaledNorm]
    change ¬ 26737 ^ (1 + 1) ∣ ((-5858777849722217153498372585265173206354709253699123890529952675383704125440000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00001_02909_pow_dvd : Elkies28.K28R014.datum094.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00001_a row00001_b} := by
  rw [← row00001_02909_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00001_02909_pow_mem : scaledRaw row00001_a row00001_b ∈
    Elkies28.K28R014.datum094.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00001_02909_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 26737. -/
theorem row00001_02909_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨2909, by decide⟩).asIdeal.absNorm = 26737 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00001_ordinaryPrime_02909]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R014.datum094 ⟨2909, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00001_02909_mem : scaledRaw row00001_a row00001_b ∈ Elkies28.K28R014.datum094.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00001_02909_pow_mem

/-- Original 13346, retained 13346: p=143629, rawRoot=118312, actual exponent 1. -/
theorem row00001_13346_multiplicity : multiplicity (Elkies28.K28R066.datum129.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00001_a row00001_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R066.datum129 ⟨13346, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00001_a row00001_b
    (Or.inl (by norm_num [row00001_a]))
    (certOfDatum Elkies28.K28R066.datum129 ⟨13346, by decide⟩)
  · change ¬ (143629 : ℤ) ∣ row00001_b
    norm_num [row00001_b]
  · change (row00001_a : ZMod 143629) + (row00001_b : ZMod 143629) * (118312 : ZMod 143629) = 0
    norm_num [row00001_a, row00001_b]
    decide +kernel
  · rw [row00001_scaledNorm]
    change 143629 ^ 1 ∣ ((-5858777849722217153498372585265173206354709253699123890529952675383704125440000000) : ℤ).natAbs
    norm_num
  · rw [row00001_scaledNorm]
    change ¬ 143629 ^ (1 + 1) ∣ ((-5858777849722217153498372585265173206354709253699123890529952675383704125440000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00001_13346_pow_dvd : Elkies28.K28R066.datum129.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00001_a row00001_b} := by
  rw [← row00001_13346_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00001_13346_pow_mem : scaledRaw row00001_a row00001_b ∈
    Elkies28.K28R066.datum129.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00001_13346_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 143629. -/
theorem row00001_13346_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨13346, by decide⟩).asIdeal.absNorm = 143629 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00001_ordinaryPrime_13346]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R066.datum129 ⟨13346, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00001_13346_mem : scaledRaw row00001_a row00001_b ∈ Elkies28.K28R066.datum129.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00001_13346_pow_mem

/-- Original 15644, retained 15644: p=170497, rawRoot=39807, actual exponent 1. -/
theorem row00001_15644_multiplicity : multiplicity (Elkies28.K28R078.datum027.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00001_a row00001_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R078.datum027 ⟨15644, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00001_a row00001_b
    (Or.inl (by norm_num [row00001_a]))
    (certOfDatum Elkies28.K28R078.datum027 ⟨15644, by decide⟩)
  · change ¬ (170497 : ℤ) ∣ row00001_b
    norm_num [row00001_b]
  · change (row00001_a : ZMod 170497) + (row00001_b : ZMod 170497) * (39807 : ZMod 170497) = 0
    norm_num [row00001_a, row00001_b]
    decide +kernel
  · rw [row00001_scaledNorm]
    change 170497 ^ 1 ∣ ((-5858777849722217153498372585265173206354709253699123890529952675383704125440000000) : ℤ).natAbs
    norm_num
  · rw [row00001_scaledNorm]
    change ¬ 170497 ^ (1 + 1) ∣ ((-5858777849722217153498372585265173206354709253699123890529952675383704125440000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00001_15644_pow_dvd : Elkies28.K28R078.datum027.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00001_a row00001_b} := by
  rw [← row00001_15644_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00001_15644_pow_mem : scaledRaw row00001_a row00001_b ∈
    Elkies28.K28R078.datum027.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00001_15644_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 170497. -/
theorem row00001_15644_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨15644, by decide⟩).asIdeal.absNorm = 170497 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00001_ordinaryPrime_15644]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R078.datum027 ⟨15644, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00001_15644_mem : scaledRaw row00001_a row00001_b ∈ Elkies28.K28R078.datum027.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00001_15644_pow_mem

/-- Original 19120, retained 19120: p=214031, rawRoot=194257, actual exponent 1. -/
theorem row00001_19120_multiplicity : multiplicity (Elkies28.K28Q004.datum103.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00001_a row00001_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q004.datum103 ⟨19120, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00001_a row00001_b
    (Or.inl (by norm_num [row00001_a]))
    (certOfDatum Elkies28.K28Q004.datum103 ⟨19120, by decide⟩)
  · change ¬ (214031 : ℤ) ∣ row00001_b
    norm_num [row00001_b]
  · change (row00001_a : ZMod 214031) + (row00001_b : ZMod 214031) * (194257 : ZMod 214031) = 0
    norm_num [row00001_a, row00001_b]
    decide +kernel
  · rw [row00001_scaledNorm]
    change 214031 ^ 1 ∣ ((-5858777849722217153498372585265173206354709253699123890529952675383704125440000000) : ℤ).natAbs
    norm_num
  · rw [row00001_scaledNorm]
    change ¬ 214031 ^ (1 + 1) ∣ ((-5858777849722217153498372585265173206354709253699123890529952675383704125440000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00001_19120_pow_dvd : Elkies28.K28Q004.datum103.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00001_a row00001_b} := by
  rw [← row00001_19120_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00001_19120_pow_mem : scaledRaw row00001_a row00001_b ∈
    Elkies28.K28Q004.datum103.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00001_19120_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 214031. -/
theorem row00001_19120_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨19120, by decide⟩).asIdeal.absNorm = 214031 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00001_ordinaryPrime_19120]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q004.datum103 ⟨19120, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00001_19120_mem : scaledRaw row00001_a row00001_b ∈ Elkies28.K28Q004.datum103.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00001_19120_pow_mem

/-- Original 32092, retained 32092: p=377963, rawRoot=174111, actual exponent 1. -/
theorem row00001_32092_multiplicity : multiplicity (Elkies28.K28Q036.datum275.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00001_a row00001_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q036.datum275 ⟨32092, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00001_a row00001_b
    (Or.inl (by norm_num [row00001_a]))
    (certOfDatum Elkies28.K28Q036.datum275 ⟨32092, by decide⟩)
  · change ¬ (377963 : ℤ) ∣ row00001_b
    norm_num [row00001_b]
  · change (row00001_a : ZMod 377963) + (row00001_b : ZMod 377963) * (174111 : ZMod 377963) = 0
    norm_num [row00001_a, row00001_b]
    decide +kernel
  · rw [row00001_scaledNorm]
    change 377963 ^ 1 ∣ ((-5858777849722217153498372585265173206354709253699123890529952675383704125440000000) : ℤ).natAbs
    norm_num
  · rw [row00001_scaledNorm]
    change ¬ 377963 ^ (1 + 1) ∣ ((-5858777849722217153498372585265173206354709253699123890529952675383704125440000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00001_32092_pow_dvd : Elkies28.K28Q036.datum275.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00001_a row00001_b} := by
  rw [← row00001_32092_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00001_32092_pow_mem : scaledRaw row00001_a row00001_b ∈
    Elkies28.K28Q036.datum275.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00001_32092_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 377963. -/
theorem row00001_32092_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨32092, by decide⟩).asIdeal.absNorm = 377963 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00001_ordinaryPrime_32092]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q036.datum275 ⟨32092, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00001_32092_mem : scaledRaw row00001_a row00001_b ∈ Elkies28.K28Q036.datum275.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00001_32092_pow_mem

/-- Original 51875, retained 51866: p=638893, rawRoot=94883, actual exponent 1. -/
theorem row00001_51866_multiplicity : multiplicity (Elkies28.K28Z004.datum458.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00001_a row00001_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z004.datum458 ⟨51875, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00001_a row00001_b
    (Or.inl (by norm_num [row00001_a]))
    (certOfDatum Elkies28.K28Z004.datum458 ⟨51875, by decide⟩)
  · change ¬ (638893 : ℤ) ∣ row00001_b
    norm_num [row00001_b]
  · change (row00001_a : ZMod 638893) + (row00001_b : ZMod 638893) * (94883 : ZMod 638893) = 0
    norm_num [row00001_a, row00001_b]
    decide +kernel
  · rw [row00001_scaledNorm]
    change 638893 ^ 1 ∣ ((-5858777849722217153498372585265173206354709253699123890529952675383704125440000000) : ℤ).natAbs
    norm_num
  · rw [row00001_scaledNorm]
    change ¬ 638893 ^ (1 + 1) ∣ ((-5858777849722217153498372585265173206354709253699123890529952675383704125440000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00001_51866_pow_dvd : Elkies28.K28Z004.datum458.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00001_a row00001_b} := by
  rw [← row00001_51866_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00001_51866_pow_mem : scaledRaw row00001_a row00001_b ∈
    Elkies28.K28Z004.datum458.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00001_51866_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 638893. -/
theorem row00001_51866_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨51866, by decide⟩).asIdeal.absNorm = 638893 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00001_ordinaryPrime_51866]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z004.datum458 ⟨51875, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00001_51866_mem : scaledRaw row00001_a row00001_b ∈ Elkies28.K28Z004.datum458.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00001_51866_pow_mem

end
end Elkies28.NonScalar.GeneratedPilotValuations.Rows001002
