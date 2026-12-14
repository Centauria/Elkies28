-- Generated independently by scripts/non-scalar/generate_pilot_valuations.py; do not edit.
-- Generic RawKummer certificates for ordinary entries in actual signed rows 4 through 4.
-- Actual b and actual norm valuation are used; no TSV-derived membership assumption is made.
import NonScalar.GeneratedLookup.Pilot000020
import NonScalar.PrimeBridge
import NonScalar.RawArithmetic
import RawKummer

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.GeneratedPilotValuations.Rows004005

noncomputable section

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open Elkies28.K28CompactRoot Elkies28.K28RowSixteen
open Elkies28.NonScalar.PrimeBridge Elkies28.NonScalar.RawArithmetic

/-- Actual coefficients of RelationInput row 4; s = a*c1-b*k. -/
def row00004_a : ℤ := (-14792177722501)
def row00004_b : ℤ := 5

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -18129630685399072325491814245). -/
theorem row00004_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00004_a row00004_b) = (-5856879620768573279257080467407759956631324596485922054124836981401581731840000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00004_a, row00004_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Original 16, retained 16: p=31, rawRoot=3, actual exponent 1. -/
theorem row00004_00016_multiplicity : multiplicity (Elkies28.K28R000.datum001.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00004_a row00004_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum001 ⟨16, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00004_a row00004_b
    (Or.inl (by norm_num [row00004_a]))
    (certOfDatum Elkies28.K28R000.datum001 ⟨16, by decide⟩)
  · change ¬ (31 : ℤ) ∣ row00004_b
    norm_num [row00004_b]
  · change (row00004_a : ZMod 31) + (row00004_b : ZMod 31) * (3 : ZMod 31) = 0
    norm_num [row00004_a, row00004_b]
    decide +kernel
  · rw [row00004_scaledNorm]
    change 31 ^ 1 ∣ ((-5856879620768573279257080467407759956631324596485922054124836981401581731840000000) : ℤ).natAbs
    norm_num
  · rw [row00004_scaledNorm]
    change ¬ 31 ^ (1 + 1) ∣ ((-5856879620768573279257080467407759956631324596485922054124836981401581731840000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00004_00016_pow_dvd : Elkies28.K28R000.datum001.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00004_a row00004_b} := by
  rw [← row00004_00016_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00004_00016_pow_mem : scaledRaw row00004_a row00004_b ∈
    Elkies28.K28R000.datum001.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00004_00016_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 31. -/
theorem row00004_00016_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨16, by decide⟩).asIdeal.absNorm = 31 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00004_ordinaryPrime_00016]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum001 ⟨16, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00004_00016_mem : scaledRaw row00004_a row00004_b ∈ Elkies28.K28R000.datum001.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00004_00016_pow_mem

/-- Original 23, retained 23: p=59, rawRoot=42, actual exponent 1. -/
theorem row00004_00023_multiplicity : multiplicity (Elkies28.K28R000.datum008.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00004_a row00004_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum008 ⟨23, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00004_a row00004_b
    (Or.inl (by norm_num [row00004_a]))
    (certOfDatum Elkies28.K28R000.datum008 ⟨23, by decide⟩)
  · change ¬ (59 : ℤ) ∣ row00004_b
    norm_num [row00004_b]
  · change (row00004_a : ZMod 59) + (row00004_b : ZMod 59) * (42 : ZMod 59) = 0
    norm_num [row00004_a, row00004_b]
    decide +kernel
  · rw [row00004_scaledNorm]
    change 59 ^ 1 ∣ ((-5856879620768573279257080467407759956631324596485922054124836981401581731840000000) : ℤ).natAbs
    norm_num
  · rw [row00004_scaledNorm]
    change ¬ 59 ^ (1 + 1) ∣ ((-5856879620768573279257080467407759956631324596485922054124836981401581731840000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00004_00023_pow_dvd : Elkies28.K28R000.datum008.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00004_a row00004_b} := by
  rw [← row00004_00023_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00004_00023_pow_mem : scaledRaw row00004_a row00004_b ∈
    Elkies28.K28R000.datum008.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00004_00023_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 59. -/
theorem row00004_00023_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨23, by decide⟩).asIdeal.absNorm = 59 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00004_ordinaryPrime_00023]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum008 ⟨23, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00004_00023_mem : scaledRaw row00004_a row00004_b ∈ Elkies28.K28R000.datum008.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00004_00023_pow_mem

/-- Original 56, retained 56: p=251, rawRoot=156, actual exponent 1. -/
theorem row00004_00056_multiplicity : multiplicity (Elkies28.K28R000.datum041.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00004_a row00004_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum041 ⟨56, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00004_a row00004_b
    (Or.inl (by norm_num [row00004_a]))
    (certOfDatum Elkies28.K28R000.datum041 ⟨56, by decide⟩)
  · change ¬ (251 : ℤ) ∣ row00004_b
    norm_num [row00004_b]
  · change (row00004_a : ZMod 251) + (row00004_b : ZMod 251) * (156 : ZMod 251) = 0
    norm_num [row00004_a, row00004_b]
    decide +kernel
  · rw [row00004_scaledNorm]
    change 251 ^ 1 ∣ ((-5856879620768573279257080467407759956631324596485922054124836981401581731840000000) : ℤ).natAbs
    norm_num
  · rw [row00004_scaledNorm]
    change ¬ 251 ^ (1 + 1) ∣ ((-5856879620768573279257080467407759956631324596485922054124836981401581731840000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00004_00056_pow_dvd : Elkies28.K28R000.datum041.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00004_a row00004_b} := by
  rw [← row00004_00056_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00004_00056_pow_mem : scaledRaw row00004_a row00004_b ∈
    Elkies28.K28R000.datum041.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00004_00056_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 251. -/
theorem row00004_00056_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨56, by decide⟩).asIdeal.absNorm = 251 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00004_ordinaryPrime_00056]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum041 ⟨56, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00004_00056_mem : scaledRaw row00004_a row00004_b ∈ Elkies28.K28R000.datum041.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00004_00056_pow_mem

/-- Original 186, retained 186: p=997, rawRoot=570, actual exponent 1. -/
theorem row00004_00186_multiplicity : multiplicity (Elkies28.K28R000.datum171.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00004_a row00004_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum171 ⟨186, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00004_a row00004_b
    (Or.inl (by norm_num [row00004_a]))
    (certOfDatum Elkies28.K28R000.datum171 ⟨186, by decide⟩)
  · change ¬ (997 : ℤ) ∣ row00004_b
    norm_num [row00004_b]
  · change (row00004_a : ZMod 997) + (row00004_b : ZMod 997) * (570 : ZMod 997) = 0
    norm_num [row00004_a, row00004_b]
    decide +kernel
  · rw [row00004_scaledNorm]
    change 997 ^ 1 ∣ ((-5856879620768573279257080467407759956631324596485922054124836981401581731840000000) : ℤ).natAbs
    norm_num
  · rw [row00004_scaledNorm]
    change ¬ 997 ^ (1 + 1) ∣ ((-5856879620768573279257080467407759956631324596485922054124836981401581731840000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00004_00186_pow_dvd : Elkies28.K28R000.datum171.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00004_a row00004_b} := by
  rw [← row00004_00186_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00004_00186_pow_mem : scaledRaw row00004_a row00004_b ∈
    Elkies28.K28R000.datum171.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00004_00186_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 997. -/
theorem row00004_00186_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨186, by decide⟩).asIdeal.absNorm = 997 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00004_ordinaryPrime_00186]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum171 ⟨186, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00004_00186_mem : scaledRaw row00004_a row00004_b ∈ Elkies28.K28R000.datum171.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00004_00186_pow_mem

/-- Original 441, retained 441: p=3137, rawRoot=920, actual exponent 1. -/
theorem row00004_00441_multiplicity : multiplicity (Elkies28.K28R002.datum026.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00004_a row00004_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R002.datum026 ⟨441, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00004_a row00004_b
    (Or.inl (by norm_num [row00004_a]))
    (certOfDatum Elkies28.K28R002.datum026 ⟨441, by decide⟩)
  · change ¬ (3137 : ℤ) ∣ row00004_b
    norm_num [row00004_b]
  · change (row00004_a : ZMod 3137) + (row00004_b : ZMod 3137) * (920 : ZMod 3137) = 0
    norm_num [row00004_a, row00004_b]
    decide +kernel
  · rw [row00004_scaledNorm]
    change 3137 ^ 1 ∣ ((-5856879620768573279257080467407759956631324596485922054124836981401581731840000000) : ℤ).natAbs
    norm_num
  · rw [row00004_scaledNorm]
    change ¬ 3137 ^ (1 + 1) ∣ ((-5856879620768573279257080467407759956631324596485922054124836981401581731840000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00004_00441_pow_dvd : Elkies28.K28R002.datum026.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00004_a row00004_b} := by
  rw [← row00004_00441_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00004_00441_pow_mem : scaledRaw row00004_a row00004_b ∈
    Elkies28.K28R002.datum026.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00004_00441_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 3137. -/
theorem row00004_00441_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨441, by decide⟩).asIdeal.absNorm = 3137 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00004_ordinaryPrime_00441]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R002.datum026 ⟨441, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00004_00441_mem : scaledRaw row00004_a row00004_b ∈ Elkies28.K28R002.datum026.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00004_00441_pow_mem

/-- Original 708, retained 708: p=5443, rawRoot=5120, actual exponent 1. -/
theorem row00004_00708_multiplicity : multiplicity (Elkies28.K28R003.datum093.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00004_a row00004_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum093 ⟨708, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00004_a row00004_b
    (Or.inl (by norm_num [row00004_a]))
    (certOfDatum Elkies28.K28R003.datum093 ⟨708, by decide⟩)
  · change ¬ (5443 : ℤ) ∣ row00004_b
    norm_num [row00004_b]
  · change (row00004_a : ZMod 5443) + (row00004_b : ZMod 5443) * (5120 : ZMod 5443) = 0
    norm_num [row00004_a, row00004_b]
    decide +kernel
  · rw [row00004_scaledNorm]
    change 5443 ^ 1 ∣ ((-5856879620768573279257080467407759956631324596485922054124836981401581731840000000) : ℤ).natAbs
    norm_num
  · rw [row00004_scaledNorm]
    change ¬ 5443 ^ (1 + 1) ∣ ((-5856879620768573279257080467407759956631324596485922054124836981401581731840000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00004_00708_pow_dvd : Elkies28.K28R003.datum093.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00004_a row00004_b} := by
  rw [← row00004_00708_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00004_00708_pow_mem : scaledRaw row00004_a row00004_b ∈
    Elkies28.K28R003.datum093.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00004_00708_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 5443. -/
theorem row00004_00708_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨708, by decide⟩).asIdeal.absNorm = 5443 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00004_ordinaryPrime_00708]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum093 ⟨708, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00004_00708_mem : scaledRaw row00004_a row00004_b ∈ Elkies28.K28R003.datum093.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00004_00708_pow_mem

/-- Original 817, retained 817: p=6317, rawRoot=3261, actual exponent 1. -/
theorem row00004_00817_multiplicity : multiplicity (Elkies28.K28R004.datum002.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00004_a row00004_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R004.datum002 ⟨817, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00004_a row00004_b
    (Or.inl (by norm_num [row00004_a]))
    (certOfDatum Elkies28.K28R004.datum002 ⟨817, by decide⟩)
  · change ¬ (6317 : ℤ) ∣ row00004_b
    norm_num [row00004_b]
  · change (row00004_a : ZMod 6317) + (row00004_b : ZMod 6317) * (3261 : ZMod 6317) = 0
    norm_num [row00004_a, row00004_b]
    decide +kernel
  · rw [row00004_scaledNorm]
    change 6317 ^ 1 ∣ ((-5856879620768573279257080467407759956631324596485922054124836981401581731840000000) : ℤ).natAbs
    norm_num
  · rw [row00004_scaledNorm]
    change ¬ 6317 ^ (1 + 1) ∣ ((-5856879620768573279257080467407759956631324596485922054124836981401581731840000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00004_00817_pow_dvd : Elkies28.K28R004.datum002.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00004_a row00004_b} := by
  rw [← row00004_00817_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00004_00817_pow_mem : scaledRaw row00004_a row00004_b ∈
    Elkies28.K28R004.datum002.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00004_00817_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 6317. -/
theorem row00004_00817_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨817, by decide⟩).asIdeal.absNorm = 6317 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00004_ordinaryPrime_00817]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R004.datum002 ⟨817, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00004_00817_mem : scaledRaw row00004_a row00004_b ∈ Elkies28.K28R004.datum002.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00004_00817_pow_mem

/-- Original 14499, retained 14499: p=157217, rawRoot=150594, actual exponent 1. -/
theorem row00004_14499_multiplicity : multiplicity (Elkies28.K28R072.datum082.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00004_a row00004_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R072.datum082 ⟨14499, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00004_a row00004_b
    (Or.inl (by norm_num [row00004_a]))
    (certOfDatum Elkies28.K28R072.datum082 ⟨14499, by decide⟩)
  · change ¬ (157217 : ℤ) ∣ row00004_b
    norm_num [row00004_b]
  · change (row00004_a : ZMod 157217) + (row00004_b : ZMod 157217) * (150594 : ZMod 157217) = 0
    norm_num [row00004_a, row00004_b]
    decide +kernel
  · rw [row00004_scaledNorm]
    change 157217 ^ 1 ∣ ((-5856879620768573279257080467407759956631324596485922054124836981401581731840000000) : ℤ).natAbs
    norm_num
  · rw [row00004_scaledNorm]
    change ¬ 157217 ^ (1 + 1) ∣ ((-5856879620768573279257080467407759956631324596485922054124836981401581731840000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00004_14499_pow_dvd : Elkies28.K28R072.datum082.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00004_a row00004_b} := by
  rw [← row00004_14499_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00004_14499_pow_mem : scaledRaw row00004_a row00004_b ∈
    Elkies28.K28R072.datum082.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00004_14499_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 157217. -/
theorem row00004_14499_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨14499, by decide⟩).asIdeal.absNorm = 157217 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00004_ordinaryPrime_14499]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R072.datum082 ⟨14499, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00004_14499_mem : scaledRaw row00004_a row00004_b ∈ Elkies28.K28R072.datum082.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00004_14499_pow_mem

/-- Original 16985, retained 16985: p=186889, rawRoot=92555, actual exponent 1. -/
theorem row00004_16985_multiplicity : multiplicity (Elkies28.K28R084.datum168.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00004_a row00004_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R084.datum168 ⟨16985, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00004_a row00004_b
    (Or.inl (by norm_num [row00004_a]))
    (certOfDatum Elkies28.K28R084.datum168 ⟨16985, by decide⟩)
  · change ¬ (186889 : ℤ) ∣ row00004_b
    norm_num [row00004_b]
  · change (row00004_a : ZMod 186889) + (row00004_b : ZMod 186889) * (92555 : ZMod 186889) = 0
    norm_num [row00004_a, row00004_b]
    decide +kernel
  · rw [row00004_scaledNorm]
    change 186889 ^ 1 ∣ ((-5856879620768573279257080467407759956631324596485922054124836981401581731840000000) : ℤ).natAbs
    norm_num
  · rw [row00004_scaledNorm]
    change ¬ 186889 ^ (1 + 1) ∣ ((-5856879620768573279257080467407759956631324596485922054124836981401581731840000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00004_16985_pow_dvd : Elkies28.K28R084.datum168.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00004_a row00004_b} := by
  rw [← row00004_16985_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00004_16985_pow_mem : scaledRaw row00004_a row00004_b ∈
    Elkies28.K28R084.datum168.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00004_16985_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 186889. -/
theorem row00004_16985_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨16985, by decide⟩).asIdeal.absNorm = 186889 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00004_ordinaryPrime_16985]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R084.datum168 ⟨16985, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00004_16985_mem : scaledRaw row00004_a row00004_b ∈ Elkies28.K28R084.datum168.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00004_16985_pow_mem

/-- Original 29583, retained 29583: p=345379, rawRoot=263641, actual exponent 1. -/
theorem row00004_29583_multiplicity : multiplicity (Elkies28.K28Q030.datum166.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00004_a row00004_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q030.datum166 ⟨29583, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00004_a row00004_b
    (Or.inl (by norm_num [row00004_a]))
    (certOfDatum Elkies28.K28Q030.datum166 ⟨29583, by decide⟩)
  · change ¬ (345379 : ℤ) ∣ row00004_b
    norm_num [row00004_b]
  · change (row00004_a : ZMod 345379) + (row00004_b : ZMod 345379) * (263641 : ZMod 345379) = 0
    norm_num [row00004_a, row00004_b]
    decide +kernel
  · rw [row00004_scaledNorm]
    change 345379 ^ 1 ∣ ((-5856879620768573279257080467407759956631324596485922054124836981401581731840000000) : ℤ).natAbs
    norm_num
  · rw [row00004_scaledNorm]
    change ¬ 345379 ^ (1 + 1) ∣ ((-5856879620768573279257080467407759956631324596485922054124836981401581731840000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00004_29583_pow_dvd : Elkies28.K28Q030.datum166.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00004_a row00004_b} := by
  rw [← row00004_29583_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00004_29583_pow_mem : scaledRaw row00004_a row00004_b ∈
    Elkies28.K28Q030.datum166.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00004_29583_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 345379. -/
theorem row00004_29583_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨29583, by decide⟩).asIdeal.absNorm = 345379 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00004_ordinaryPrime_29583]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q030.datum166 ⟨29583, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00004_29583_mem : scaledRaw row00004_a row00004_b ∈ Elkies28.K28Q030.datum166.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00004_29583_pow_mem

/-- Original 35427, retained 35427: p=421699, rawRoot=390554, actual exponent 1. -/
theorem row00004_35427_multiplicity : multiplicity (Elkies28.K28Q045.datum010.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00004_a row00004_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q045.datum010 ⟨35427, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00004_a row00004_b
    (Or.inl (by norm_num [row00004_a]))
    (certOfDatum Elkies28.K28Q045.datum010 ⟨35427, by decide⟩)
  · change ¬ (421699 : ℤ) ∣ row00004_b
    norm_num [row00004_b]
  · change (row00004_a : ZMod 421699) + (row00004_b : ZMod 421699) * (390554 : ZMod 421699) = 0
    norm_num [row00004_a, row00004_b]
    decide +kernel
  · rw [row00004_scaledNorm]
    change 421699 ^ 1 ∣ ((-5856879620768573279257080467407759956631324596485922054124836981401581731840000000) : ℤ).natAbs
    norm_num
  · rw [row00004_scaledNorm]
    change ¬ 421699 ^ (1 + 1) ∣ ((-5856879620768573279257080467407759956631324596485922054124836981401581731840000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00004_35427_pow_dvd : Elkies28.K28Q045.datum010.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00004_a row00004_b} := by
  rw [← row00004_35427_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00004_35427_pow_mem : scaledRaw row00004_a row00004_b ∈
    Elkies28.K28Q045.datum010.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00004_35427_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 421699. -/
theorem row00004_35427_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨35427, by decide⟩).asIdeal.absNorm = 421699 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00004_ordinaryPrime_35427]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q045.datum010 ⟨35427, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00004_35427_mem : scaledRaw row00004_a row00004_b ∈ Elkies28.K28Q045.datum010.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00004_35427_pow_mem

/-- Original 41761, retained 41761: p=504523, rawRoot=257693, actual exponent 1. -/
theorem row00004_41761_multiplicity : multiplicity (Elkies28.K28Q060.datum344.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00004_a row00004_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q060.datum344 ⟨41761, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00004_a row00004_b
    (Or.inl (by norm_num [row00004_a]))
    (certOfDatum Elkies28.K28Q060.datum344 ⟨41761, by decide⟩)
  · change ¬ (504523 : ℤ) ∣ row00004_b
    norm_num [row00004_b]
  · change (row00004_a : ZMod 504523) + (row00004_b : ZMod 504523) * (257693 : ZMod 504523) = 0
    norm_num [row00004_a, row00004_b]
    decide +kernel
  · rw [row00004_scaledNorm]
    change 504523 ^ 1 ∣ ((-5856879620768573279257080467407759956631324596485922054124836981401581731840000000) : ℤ).natAbs
    norm_num
  · rw [row00004_scaledNorm]
    change ¬ 504523 ^ (1 + 1) ∣ ((-5856879620768573279257080467407759956631324596485922054124836981401581731840000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00004_41761_pow_dvd : Elkies28.K28Q060.datum344.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00004_a row00004_b} := by
  rw [← row00004_41761_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00004_41761_pow_mem : scaledRaw row00004_a row00004_b ∈
    Elkies28.K28Q060.datum344.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00004_41761_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 504523. -/
theorem row00004_41761_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨41761, by decide⟩).asIdeal.absNorm = 504523 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00004_ordinaryPrime_41761]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q060.datum344 ⟨41761, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00004_41761_mem : scaledRaw row00004_a row00004_b ∈ Elkies28.K28Q060.datum344.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00004_41761_pow_mem

/-- Original 70694, retained 70608: p=893701, rawRoot=858842, actual exponent 1. -/
theorem row00004_70608_multiplicity : multiplicity (Elkies28.K28Z023.datum277.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00004_a row00004_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z023.datum277 ⟨70694, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00004_a row00004_b
    (Or.inl (by norm_num [row00004_a]))
    (certOfDatum Elkies28.K28Z023.datum277 ⟨70694, by decide⟩)
  · change ¬ (893701 : ℤ) ∣ row00004_b
    norm_num [row00004_b]
  · change (row00004_a : ZMod 893701) + (row00004_b : ZMod 893701) * (858842 : ZMod 893701) = 0
    norm_num [row00004_a, row00004_b]
    decide +kernel
  · rw [row00004_scaledNorm]
    change 893701 ^ 1 ∣ ((-5856879620768573279257080467407759956631324596485922054124836981401581731840000000) : ℤ).natAbs
    norm_num
  · rw [row00004_scaledNorm]
    change ¬ 893701 ^ (1 + 1) ∣ ((-5856879620768573279257080467407759956631324596485922054124836981401581731840000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00004_70608_pow_dvd : Elkies28.K28Z023.datum277.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00004_a row00004_b} := by
  rw [← row00004_70608_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00004_70608_pow_mem : scaledRaw row00004_a row00004_b ∈
    Elkies28.K28Z023.datum277.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00004_70608_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 893701. -/
theorem row00004_70608_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨70608, by decide⟩).asIdeal.absNorm = 893701 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00004_ordinaryPrime_70608]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z023.datum277 ⟨70694, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00004_70608_mem : scaledRaw row00004_a row00004_b ∈ Elkies28.K28Z023.datum277.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00004_70608_pow_mem

end
end Elkies28.NonScalar.GeneratedPilotValuations.Rows004005
