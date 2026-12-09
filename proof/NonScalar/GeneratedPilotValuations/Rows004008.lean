-- Generated independently by scripts/non-scalar/generate_pilot_valuations.py; do not edit.
-- Generic RawKummer certificates for ordinary entries in actual signed rows 4 through 7.
-- Actual b and actual norm valuation are used; no TSV-derived membership assumption is made.
import NonScalar.GeneratedLookup.Pilot000020
import NonScalar.PrimeBridge
import NonScalar.RawArithmetic
import RawKummer

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.GeneratedPilotValuations.Rows004008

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

/-- Actual coefficients of RelationInput row 5; s = a*c1-b*k. -/
def row00005_a : ℤ := (-14792122940638)
def row00005_b : ℤ := 5

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -18129627178092890976537830245). -/
theorem row00005_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00005_a row00005_b) = (-5856549408649861162663365665743766783370301861488838198011263030411852021760000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00005_a, row00005_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Actual coefficients of RelationInput row 6; s = a*c1-b*k. -/
def row00006_a : ℤ := (-14791498826392)
def row00006_b : ℤ := 1

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -4383515852363364608114785249). -/
theorem row00006_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00006_a row00006_b) = (-9577965643189893443692040777483536198562235107891618821470378469492104855552000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00006_a, row00006_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Actual coefficients of RelationInput row 7; s = a*c1-b*k. -/
def row00007_a : ℤ := (-14791362685713)
def row00007_b : ℤ := 2

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -7820024978207307090744642498). -/
theorem row00007_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00007_a row00007_b) = (-16140342910381045374819829569586261100790179098917710790735692332450892316672000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00007_a, row00007_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Original 16, retained 16: p=31, rawRoot=3, actual exponent 1. -/
theorem row00004_00016_multiplicity : multiplicity (Elkies28.K28R000.datum001.primeIdeal)
    (Ideal.span {scaledRaw row00004_a row00004_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum001 ⟨16, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00004_a row00004_b
    (Or.inl (by norm_num [row00004_a]))
    (certOfDatum Elkies28.K28R000.datum001 ⟨16, by decide⟩)
  · change ¬ (31 : ℤ) ∣ row00004_b
    norm_num [row00004_b]
  · change (row00004_a : ZMod 31) + (row00004_b : ZMod 31) * (3 : ZMod 31) = 0
    norm_num [row00004_a, row00004_b]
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
theorem row00004_00023_multiplicity : multiplicity (Elkies28.K28R000.datum008.primeIdeal)
    (Ideal.span {scaledRaw row00004_a row00004_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum008 ⟨23, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00004_a row00004_b
    (Or.inl (by norm_num [row00004_a]))
    (certOfDatum Elkies28.K28R000.datum008 ⟨23, by decide⟩)
  · change ¬ (59 : ℤ) ∣ row00004_b
    norm_num [row00004_b]
  · change (row00004_a : ZMod 59) + (row00004_b : ZMod 59) * (42 : ZMod 59) = 0
    norm_num [row00004_a, row00004_b]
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
theorem row00004_00056_multiplicity : multiplicity (Elkies28.K28R000.datum041.primeIdeal)
    (Ideal.span {scaledRaw row00004_a row00004_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum041 ⟨56, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00004_a row00004_b
    (Or.inl (by norm_num [row00004_a]))
    (certOfDatum Elkies28.K28R000.datum041 ⟨56, by decide⟩)
  · change ¬ (251 : ℤ) ∣ row00004_b
    norm_num [row00004_b]
  · change (row00004_a : ZMod 251) + (row00004_b : ZMod 251) * (156 : ZMod 251) = 0
    norm_num [row00004_a, row00004_b]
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
theorem row00004_00186_multiplicity : multiplicity (Elkies28.K28R000.datum171.primeIdeal)
    (Ideal.span {scaledRaw row00004_a row00004_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum171 ⟨186, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00004_a row00004_b
    (Or.inl (by norm_num [row00004_a]))
    (certOfDatum Elkies28.K28R000.datum171 ⟨186, by decide⟩)
  · change ¬ (997 : ℤ) ∣ row00004_b
    norm_num [row00004_b]
  · change (row00004_a : ZMod 997) + (row00004_b : ZMod 997) * (570 : ZMod 997) = 0
    norm_num [row00004_a, row00004_b]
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
theorem row00004_00441_multiplicity : multiplicity (Elkies28.K28R002.datum026.primeIdeal)
    (Ideal.span {scaledRaw row00004_a row00004_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R002.datum026 ⟨441, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00004_a row00004_b
    (Or.inl (by norm_num [row00004_a]))
    (certOfDatum Elkies28.K28R002.datum026 ⟨441, by decide⟩)
  · change ¬ (3137 : ℤ) ∣ row00004_b
    norm_num [row00004_b]
  · change (row00004_a : ZMod 3137) + (row00004_b : ZMod 3137) * (920 : ZMod 3137) = 0
    norm_num [row00004_a, row00004_b]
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
theorem row00004_00708_multiplicity : multiplicity (Elkies28.K28R003.datum093.primeIdeal)
    (Ideal.span {scaledRaw row00004_a row00004_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum093 ⟨708, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00004_a row00004_b
    (Or.inl (by norm_num [row00004_a]))
    (certOfDatum Elkies28.K28R003.datum093 ⟨708, by decide⟩)
  · change ¬ (5443 : ℤ) ∣ row00004_b
    norm_num [row00004_b]
  · change (row00004_a : ZMod 5443) + (row00004_b : ZMod 5443) * (5120 : ZMod 5443) = 0
    norm_num [row00004_a, row00004_b]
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
theorem row00004_00817_multiplicity : multiplicity (Elkies28.K28R004.datum002.primeIdeal)
    (Ideal.span {scaledRaw row00004_a row00004_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R004.datum002 ⟨817, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00004_a row00004_b
    (Or.inl (by norm_num [row00004_a]))
    (certOfDatum Elkies28.K28R004.datum002 ⟨817, by decide⟩)
  · change ¬ (6317 : ℤ) ∣ row00004_b
    norm_num [row00004_b]
  · change (row00004_a : ZMod 6317) + (row00004_b : ZMod 6317) * (3261 : ZMod 6317) = 0
    norm_num [row00004_a, row00004_b]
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
theorem row00004_14499_multiplicity : multiplicity (Elkies28.K28R072.datum082.primeIdeal)
    (Ideal.span {scaledRaw row00004_a row00004_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R072.datum082 ⟨14499, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00004_a row00004_b
    (Or.inl (by norm_num [row00004_a]))
    (certOfDatum Elkies28.K28R072.datum082 ⟨14499, by decide⟩)
  · change ¬ (157217 : ℤ) ∣ row00004_b
    norm_num [row00004_b]
  · change (row00004_a : ZMod 157217) + (row00004_b : ZMod 157217) * (150594 : ZMod 157217) = 0
    norm_num [row00004_a, row00004_b]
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
theorem row00004_16985_multiplicity : multiplicity (Elkies28.K28R084.datum168.primeIdeal)
    (Ideal.span {scaledRaw row00004_a row00004_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R084.datum168 ⟨16985, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00004_a row00004_b
    (Or.inl (by norm_num [row00004_a]))
    (certOfDatum Elkies28.K28R084.datum168 ⟨16985, by decide⟩)
  · change ¬ (186889 : ℤ) ∣ row00004_b
    norm_num [row00004_b]
  · change (row00004_a : ZMod 186889) + (row00004_b : ZMod 186889) * (92555 : ZMod 186889) = 0
    norm_num [row00004_a, row00004_b]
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
theorem row00004_29583_multiplicity : multiplicity (Elkies28.K28Q030.datum166.primeIdeal)
    (Ideal.span {scaledRaw row00004_a row00004_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q030.datum166 ⟨29583, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00004_a row00004_b
    (Or.inl (by norm_num [row00004_a]))
    (certOfDatum Elkies28.K28Q030.datum166 ⟨29583, by decide⟩)
  · change ¬ (345379 : ℤ) ∣ row00004_b
    norm_num [row00004_b]
  · change (row00004_a : ZMod 345379) + (row00004_b : ZMod 345379) * (263641 : ZMod 345379) = 0
    norm_num [row00004_a, row00004_b]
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
theorem row00004_35427_multiplicity : multiplicity (Elkies28.K28Q045.datum010.primeIdeal)
    (Ideal.span {scaledRaw row00004_a row00004_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q045.datum010 ⟨35427, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00004_a row00004_b
    (Or.inl (by norm_num [row00004_a]))
    (certOfDatum Elkies28.K28Q045.datum010 ⟨35427, by decide⟩)
  · change ¬ (421699 : ℤ) ∣ row00004_b
    norm_num [row00004_b]
  · change (row00004_a : ZMod 421699) + (row00004_b : ZMod 421699) * (390554 : ZMod 421699) = 0
    norm_num [row00004_a, row00004_b]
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
theorem row00004_41761_multiplicity : multiplicity (Elkies28.K28Q060.datum344.primeIdeal)
    (Ideal.span {scaledRaw row00004_a row00004_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q060.datum344 ⟨41761, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00004_a row00004_b
    (Or.inl (by norm_num [row00004_a]))
    (certOfDatum Elkies28.K28Q060.datum344 ⟨41761, by decide⟩)
  · change ¬ (504523 : ℤ) ∣ row00004_b
    norm_num [row00004_b]
  · change (row00004_a : ZMod 504523) + (row00004_b : ZMod 504523) * (257693 : ZMod 504523) = 0
    norm_num [row00004_a, row00004_b]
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
theorem row00004_70608_multiplicity : multiplicity (Elkies28.K28Z023.datum277.primeIdeal)
    (Ideal.span {scaledRaw row00004_a row00004_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z023.datum277 ⟨70694, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00004_a row00004_b
    (Or.inl (by norm_num [row00004_a]))
    (certOfDatum Elkies28.K28Z023.datum277 ⟨70694, by decide⟩)
  · change ¬ (893701 : ℤ) ∣ row00004_b
    norm_num [row00004_b]
  · change (row00004_a : ZMod 893701) + (row00004_b : ZMod 893701) * (858842 : ZMod 893701) = 0
    norm_num [row00004_a, row00004_b]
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

/-- Original 59, retained 59: p=269, rawRoot=2, actual exponent 1. -/
theorem row00005_00059_multiplicity : multiplicity (Elkies28.K28R000.datum044.primeIdeal)
    (Ideal.span {scaledRaw row00005_a row00005_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum044 ⟨59, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00005_a row00005_b
    (Or.inl (by norm_num [row00005_a]))
    (certOfDatum Elkies28.K28R000.datum044 ⟨59, by decide⟩)
  · change ¬ (269 : ℤ) ∣ row00005_b
    norm_num [row00005_b]
  · change (row00005_a : ZMod 269) + (row00005_b : ZMod 269) * (2 : ZMod 269) = 0
    norm_num [row00005_a, row00005_b]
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
theorem row00005_00758_multiplicity : multiplicity (Elkies28.K28R003.datum143.primeIdeal)
    (Ideal.span {scaledRaw row00005_a row00005_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum143 ⟨758, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00005_a row00005_b
    (Or.inl (by norm_num [row00005_a]))
    (certOfDatum Elkies28.K28R003.datum143 ⟨758, by decide⟩)
  · change ¬ (5881 : ℤ) ∣ row00005_b
    norm_num [row00005_b]
  · change (row00005_a : ZMod 5881) + (row00005_b : ZMod 5881) * (2319 : ZMod 5881) = 0
    norm_num [row00005_a, row00005_b]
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
theorem row00005_00809_multiplicity : multiplicity (Elkies28.K28R003.datum194.primeIdeal)
    (Ideal.span {scaledRaw row00005_a row00005_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum194 ⟨809, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00005_a row00005_b
    (Or.inl (by norm_num [row00005_a]))
    (certOfDatum Elkies28.K28R003.datum194 ⟨809, by decide⟩)
  · change ¬ (6287 : ℤ) ∣ row00005_b
    norm_num [row00005_b]
  · change (row00005_a : ZMod 6287) + (row00005_b : ZMod 6287) * (263 : ZMod 6287) = 0
    norm_num [row00005_a, row00005_b]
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
theorem row00005_01195_multiplicity : multiplicity (Elkies28.K28R005.datum180.primeIdeal)
    (Ideal.span {scaledRaw row00005_a row00005_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R005.datum180 ⟨1195, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00005_a row00005_b
    (Or.inl (by norm_num [row00005_a]))
    (certOfDatum Elkies28.K28R005.datum180 ⟨1195, by decide⟩)
  · change ¬ (9749 : ℤ) ∣ row00005_b
    norm_num [row00005_b]
  · change (row00005_a : ZMod 9749) + (row00005_b : ZMod 9749) * (5014 : ZMod 9749) = 0
    norm_num [row00005_a, row00005_b]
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
theorem row00005_08206_multiplicity : multiplicity (Elkies28.K28R040.datum189.primeIdeal)
    (Ideal.span {scaledRaw row00005_a row00005_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R040.datum189 ⟨8206, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00005_a row00005_b
    (Or.inl (by norm_num [row00005_a]))
    (certOfDatum Elkies28.K28R040.datum189 ⟨8206, by decide⟩)
  · change ¬ (83857 : ℤ) ∣ row00005_b
    norm_num [row00005_b]
  · change (row00005_a : ZMod 83857) + (row00005_b : ZMod 83857) * (42956 : ZMod 83857) = 0
    norm_num [row00005_a, row00005_b]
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
theorem row00005_08333_multiplicity : multiplicity (Elkies28.K28R041.datum116.primeIdeal)
    (Ideal.span {scaledRaw row00005_a row00005_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R041.datum116 ⟨8333, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00005_a row00005_b
    (Or.inl (by norm_num [row00005_a]))
    (certOfDatum Elkies28.K28R041.datum116 ⟨8333, by decide⟩)
  · change ¬ (85213 : ℤ) ∣ row00005_b
    norm_num [row00005_b]
  · change (row00005_a : ZMod 85213) + (row00005_b : ZMod 85213) * (63150 : ZMod 85213) = 0
    norm_num [row00005_a, row00005_b]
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
theorem row00005_08878_multiplicity : multiplicity (Elkies28.K28R044.datum061.primeIdeal)
    (Ideal.span {scaledRaw row00005_a row00005_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R044.datum061 ⟨8878, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00005_a row00005_b
    (Or.inl (by norm_num [row00005_a]))
    (certOfDatum Elkies28.K28R044.datum061 ⟨8878, by decide⟩)
  · change ¬ (91573 : ℤ) ∣ row00005_b
    norm_num [row00005_b]
  · change (row00005_a : ZMod 91573) + (row00005_b : ZMod 91573) * (17231 : ZMod 91573) = 0
    norm_num [row00005_a, row00005_b]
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
theorem row00005_19392_multiplicity : multiplicity (Elkies28.K28Q004.datum375.primeIdeal)
    (Ideal.span {scaledRaw row00005_a row00005_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q004.datum375 ⟨19392, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00005_a row00005_b
    (Or.inl (by norm_num [row00005_a]))
    (certOfDatum Elkies28.K28Q004.datum375 ⟨19392, by decide⟩)
  · change ¬ (217339 : ℤ) ∣ row00005_b
    norm_num [row00005_b]
  · change (row00005_a : ZMod 217339) + (row00005_b : ZMod 217339) * (165039 : ZMod 217339) = 0
    norm_num [row00005_a, row00005_b]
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
theorem row00005_24315_multiplicity : multiplicity (Elkies28.K28Q017.datum098.primeIdeal)
    (Ideal.span {scaledRaw row00005_a row00005_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q017.datum098 ⟨24315, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00005_a row00005_b
    (Or.inl (by norm_num [row00005_a]))
    (certOfDatum Elkies28.K28Q017.datum098 ⟨24315, by decide⟩)
  · change ¬ (278491 : ℤ) ∣ row00005_b
    norm_num [row00005_b]
  · change (row00005_a : ZMod 278491) + (row00005_b : ZMod 278491) * (46501 : ZMod 278491) = 0
    norm_num [row00005_a, row00005_b]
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
theorem row00005_46659_multiplicity : multiplicity (Elkies28.K28Q073.datum046.primeIdeal)
    (Ideal.span {scaledRaw row00005_a row00005_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q073.datum046 ⟨46663, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00005_a row00005_b
    (Or.inl (by norm_num [row00005_a]))
    (certOfDatum Elkies28.K28Q073.datum046 ⟨46663, by decide⟩)
  · change ¬ (569161 : ℤ) ∣ row00005_b
    norm_num [row00005_b]
  · change (row00005_a : ZMod 569161) + (row00005_b : ZMod 569161) * (497883 : ZMod 569161) = 0
    norm_num [row00005_a, row00005_b]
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
theorem row00005_64217_multiplicity : multiplicity (Elkies28.K28Z016.datum847.primeIdeal)
    (Ideal.span {scaledRaw row00005_a row00005_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z016.datum847 ⟨64264, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00005_a row00005_b
    (Or.inl (by norm_num [row00005_a]))
    (certOfDatum Elkies28.K28Z016.datum847 ⟨64264, by decide⟩)
  · change ¬ (807011 : ℤ) ∣ row00005_b
    norm_num [row00005_b]
  · change (row00005_a : ZMod 807011) + (row00005_b : ZMod 807011) * (57988 : ZMod 807011) = 0
    norm_num [row00005_a, row00005_b]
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

/-- Original 91, retained 91: p=433, rawRoot=316, actual exponent 1. -/
theorem row00006_00091_multiplicity : multiplicity (Elkies28.K28R000.datum076.primeIdeal)
    (Ideal.span {scaledRaw row00006_a row00006_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum076 ⟨91, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00006_a row00006_b
    (Or.inl (by norm_num [row00006_a]))
    (certOfDatum Elkies28.K28R000.datum076 ⟨91, by decide⟩)
  · change ¬ (433 : ℤ) ∣ row00006_b
    norm_num [row00006_b]
  · change (row00006_a : ZMod 433) + (row00006_b : ZMod 433) * (316 : ZMod 433) = 0
    norm_num [row00006_a, row00006_b]
  · rw [row00006_scaledNorm]
    change 433 ^ 1 ∣ ((-9577965643189893443692040777483536198562235107891618821470378469492104855552000000) : ℤ).natAbs
    norm_num
  · rw [row00006_scaledNorm]
    change ¬ 433 ^ (1 + 1) ∣ ((-9577965643189893443692040777483536198562235107891618821470378469492104855552000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00006_00091_pow_dvd : Elkies28.K28R000.datum076.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00006_a row00006_b} := by
  rw [← row00006_00091_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00006_00091_pow_mem : scaledRaw row00006_a row00006_b ∈
    Elkies28.K28R000.datum076.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00006_00091_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 433. -/
theorem row00006_00091_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨91, by decide⟩).asIdeal.absNorm = 433 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00006_ordinaryPrime_00091]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum076 ⟨91, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00006_00091_mem : scaledRaw row00006_a row00006_b ∈ Elkies28.K28R000.datum076.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00006_00091_pow_mem

/-- Original 544, retained 544: p=4021, rawRoot=3058, actual exponent 1. -/
theorem row00006_00544_multiplicity : multiplicity (Elkies28.K28R002.datum129.primeIdeal)
    (Ideal.span {scaledRaw row00006_a row00006_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R002.datum129 ⟨544, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00006_a row00006_b
    (Or.inl (by norm_num [row00006_a]))
    (certOfDatum Elkies28.K28R002.datum129 ⟨544, by decide⟩)
  · change ¬ (4021 : ℤ) ∣ row00006_b
    norm_num [row00006_b]
  · change (row00006_a : ZMod 4021) + (row00006_b : ZMod 4021) * (3058 : ZMod 4021) = 0
    norm_num [row00006_a, row00006_b]
  · rw [row00006_scaledNorm]
    change 4021 ^ 1 ∣ ((-9577965643189893443692040777483536198562235107891618821470378469492104855552000000) : ℤ).natAbs
    norm_num
  · rw [row00006_scaledNorm]
    change ¬ 4021 ^ (1 + 1) ∣ ((-9577965643189893443692040777483536198562235107891618821470378469492104855552000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00006_00544_pow_dvd : Elkies28.K28R002.datum129.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00006_a row00006_b} := by
  rw [← row00006_00544_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00006_00544_pow_mem : scaledRaw row00006_a row00006_b ∈
    Elkies28.K28R002.datum129.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00006_00544_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 4021. -/
theorem row00006_00544_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨544, by decide⟩).asIdeal.absNorm = 4021 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00006_ordinaryPrime_00544]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R002.datum129 ⟨544, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00006_00544_mem : scaledRaw row00006_a row00006_b ∈ Elkies28.K28R002.datum129.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00006_00544_pow_mem

/-- Original 545, retained 545: p=4027, rawRoot=403, actual exponent 1. -/
theorem row00006_00545_multiplicity : multiplicity (Elkies28.K28R002.datum130.primeIdeal)
    (Ideal.span {scaledRaw row00006_a row00006_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R002.datum130 ⟨545, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00006_a row00006_b
    (Or.inl (by norm_num [row00006_a]))
    (certOfDatum Elkies28.K28R002.datum130 ⟨545, by decide⟩)
  · change ¬ (4027 : ℤ) ∣ row00006_b
    norm_num [row00006_b]
  · change (row00006_a : ZMod 4027) + (row00006_b : ZMod 4027) * (403 : ZMod 4027) = 0
    norm_num [row00006_a, row00006_b]
  · rw [row00006_scaledNorm]
    change 4027 ^ 1 ∣ ((-9577965643189893443692040777483536198562235107891618821470378469492104855552000000) : ℤ).natAbs
    norm_num
  · rw [row00006_scaledNorm]
    change ¬ 4027 ^ (1 + 1) ∣ ((-9577965643189893443692040777483536198562235107891618821470378469492104855552000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00006_00545_pow_dvd : Elkies28.K28R002.datum130.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00006_a row00006_b} := by
  rw [← row00006_00545_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00006_00545_pow_mem : scaledRaw row00006_a row00006_b ∈
    Elkies28.K28R002.datum130.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00006_00545_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 4027. -/
theorem row00006_00545_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨545, by decide⟩).asIdeal.absNorm = 4027 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00006_ordinaryPrime_00545]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R002.datum130 ⟨545, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00006_00545_mem : scaledRaw row00006_a row00006_b ∈ Elkies28.K28R002.datum130.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00006_00545_pow_mem

/-- Original 785, retained 785: p=6091, rawRoot=866, actual exponent 1. -/
theorem row00006_00785_multiplicity : multiplicity (Elkies28.K28R003.datum170.primeIdeal)
    (Ideal.span {scaledRaw row00006_a row00006_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum170 ⟨785, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00006_a row00006_b
    (Or.inl (by norm_num [row00006_a]))
    (certOfDatum Elkies28.K28R003.datum170 ⟨785, by decide⟩)
  · change ¬ (6091 : ℤ) ∣ row00006_b
    norm_num [row00006_b]
  · change (row00006_a : ZMod 6091) + (row00006_b : ZMod 6091) * (866 : ZMod 6091) = 0
    norm_num [row00006_a, row00006_b]
  · rw [row00006_scaledNorm]
    change 6091 ^ 1 ∣ ((-9577965643189893443692040777483536198562235107891618821470378469492104855552000000) : ℤ).natAbs
    norm_num
  · rw [row00006_scaledNorm]
    change ¬ 6091 ^ (1 + 1) ∣ ((-9577965643189893443692040777483536198562235107891618821470378469492104855552000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00006_00785_pow_dvd : Elkies28.K28R003.datum170.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00006_a row00006_b} := by
  rw [← row00006_00785_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00006_00785_pow_mem : scaledRaw row00006_a row00006_b ∈
    Elkies28.K28R003.datum170.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00006_00785_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 6091. -/
theorem row00006_00785_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨785, by decide⟩).asIdeal.absNorm = 6091 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00006_ordinaryPrime_00785]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum170 ⟨785, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00006_00785_mem : scaledRaw row00006_a row00006_b ∈ Elkies28.K28R003.datum170.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00006_00785_pow_mem

/-- Original 900, retained 900: p=6947, rawRoot=1656, actual exponent 1. -/
theorem row00006_00900_multiplicity : multiplicity (Elkies28.K28R004.datum085.primeIdeal)
    (Ideal.span {scaledRaw row00006_a row00006_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R004.datum085 ⟨900, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00006_a row00006_b
    (Or.inl (by norm_num [row00006_a]))
    (certOfDatum Elkies28.K28R004.datum085 ⟨900, by decide⟩)
  · change ¬ (6947 : ℤ) ∣ row00006_b
    norm_num [row00006_b]
  · change (row00006_a : ZMod 6947) + (row00006_b : ZMod 6947) * (1656 : ZMod 6947) = 0
    norm_num [row00006_a, row00006_b]
  · rw [row00006_scaledNorm]
    change 6947 ^ 1 ∣ ((-9577965643189893443692040777483536198562235107891618821470378469492104855552000000) : ℤ).natAbs
    norm_num
  · rw [row00006_scaledNorm]
    change ¬ 6947 ^ (1 + 1) ∣ ((-9577965643189893443692040777483536198562235107891618821470378469492104855552000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00006_00900_pow_dvd : Elkies28.K28R004.datum085.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00006_a row00006_b} := by
  rw [← row00006_00900_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00006_00900_pow_mem : scaledRaw row00006_a row00006_b ∈
    Elkies28.K28R004.datum085.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00006_00900_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 6947. -/
theorem row00006_00900_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨900, by decide⟩).asIdeal.absNorm = 6947 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00006_ordinaryPrime_00900]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R004.datum085 ⟨900, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00006_00900_mem : scaledRaw row00006_a row00006_b ∈ Elkies28.K28R004.datum085.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00006_00900_pow_mem

/-- Original 1229, retained 1229: p=10103, rawRoot=306, actual exponent 1. -/
theorem row00006_01229_multiplicity : multiplicity (Elkies28.K28R006.datum014.primeIdeal)
    (Ideal.span {scaledRaw row00006_a row00006_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R006.datum014 ⟨1229, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00006_a row00006_b
    (Or.inl (by norm_num [row00006_a]))
    (certOfDatum Elkies28.K28R006.datum014 ⟨1229, by decide⟩)
  · change ¬ (10103 : ℤ) ∣ row00006_b
    norm_num [row00006_b]
  · change (row00006_a : ZMod 10103) + (row00006_b : ZMod 10103) * (306 : ZMod 10103) = 0
    norm_num [row00006_a, row00006_b]
  · rw [row00006_scaledNorm]
    change 10103 ^ 1 ∣ ((-9577965643189893443692040777483536198562235107891618821470378469492104855552000000) : ℤ).natAbs
    norm_num
  · rw [row00006_scaledNorm]
    change ¬ 10103 ^ (1 + 1) ∣ ((-9577965643189893443692040777483536198562235107891618821470378469492104855552000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00006_01229_pow_dvd : Elkies28.K28R006.datum014.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00006_a row00006_b} := by
  rw [← row00006_01229_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00006_01229_pow_mem : scaledRaw row00006_a row00006_b ∈
    Elkies28.K28R006.datum014.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00006_01229_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 10103. -/
theorem row00006_01229_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨1229, by decide⟩).asIdeal.absNorm = 10103 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00006_ordinaryPrime_01229]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R006.datum014 ⟨1229, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00006_01229_mem : scaledRaw row00006_a row00006_b ∈ Elkies28.K28R006.datum014.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00006_01229_pow_mem

/-- Original 3342, retained 3342: p=31481, rawRoot=24997, actual exponent 1. -/
theorem row00006_03342_multiplicity : multiplicity (Elkies28.K28R016.datum127.primeIdeal)
    (Ideal.span {scaledRaw row00006_a row00006_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R016.datum127 ⟨3342, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00006_a row00006_b
    (Or.inl (by norm_num [row00006_a]))
    (certOfDatum Elkies28.K28R016.datum127 ⟨3342, by decide⟩)
  · change ¬ (31481 : ℤ) ∣ row00006_b
    norm_num [row00006_b]
  · change (row00006_a : ZMod 31481) + (row00006_b : ZMod 31481) * (24997 : ZMod 31481) = 0
    norm_num [row00006_a, row00006_b]
  · rw [row00006_scaledNorm]
    change 31481 ^ 1 ∣ ((-9577965643189893443692040777483536198562235107891618821470378469492104855552000000) : ℤ).natAbs
    norm_num
  · rw [row00006_scaledNorm]
    change ¬ 31481 ^ (1 + 1) ∣ ((-9577965643189893443692040777483536198562235107891618821470378469492104855552000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00006_03342_pow_dvd : Elkies28.K28R016.datum127.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00006_a row00006_b} := by
  rw [← row00006_03342_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00006_03342_pow_mem : scaledRaw row00006_a row00006_b ∈
    Elkies28.K28R016.datum127.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00006_03342_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 31481. -/
theorem row00006_03342_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨3342, by decide⟩).asIdeal.absNorm = 31481 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00006_ordinaryPrime_03342]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R016.datum127 ⟨3342, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00006_03342_mem : scaledRaw row00006_a row00006_b ∈ Elkies28.K28R016.datum127.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00006_03342_pow_mem

/-- Original 3383, retained 3383: p=31891, rawRoot=14737, actual exponent 1. -/
theorem row00006_03383_multiplicity : multiplicity (Elkies28.K28R016.datum168.primeIdeal)
    (Ideal.span {scaledRaw row00006_a row00006_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R016.datum168 ⟨3383, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00006_a row00006_b
    (Or.inl (by norm_num [row00006_a]))
    (certOfDatum Elkies28.K28R016.datum168 ⟨3383, by decide⟩)
  · change ¬ (31891 : ℤ) ∣ row00006_b
    norm_num [row00006_b]
  · change (row00006_a : ZMod 31891) + (row00006_b : ZMod 31891) * (14737 : ZMod 31891) = 0
    norm_num [row00006_a, row00006_b]
  · rw [row00006_scaledNorm]
    change 31891 ^ 1 ∣ ((-9577965643189893443692040777483536198562235107891618821470378469492104855552000000) : ℤ).natAbs
    norm_num
  · rw [row00006_scaledNorm]
    change ¬ 31891 ^ (1 + 1) ∣ ((-9577965643189893443692040777483536198562235107891618821470378469492104855552000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00006_03383_pow_dvd : Elkies28.K28R016.datum168.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00006_a row00006_b} := by
  rw [← row00006_03383_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00006_03383_pow_mem : scaledRaw row00006_a row00006_b ∈
    Elkies28.K28R016.datum168.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00006_03383_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 31891. -/
theorem row00006_03383_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨3383, by decide⟩).asIdeal.absNorm = 31891 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00006_ordinaryPrime_03383]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R016.datum168 ⟨3383, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00006_03383_mem : scaledRaw row00006_a row00006_b ∈ Elkies28.K28R016.datum168.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00006_03383_pow_mem

/-- Original 23912, retained 23912: p=273067, rawRoot=109052, actual exponent 1. -/
theorem row00006_23912_multiplicity : multiplicity (Elkies28.K28Q016.datum095.primeIdeal)
    (Ideal.span {scaledRaw row00006_a row00006_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q016.datum095 ⟨23912, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00006_a row00006_b
    (Or.inl (by norm_num [row00006_a]))
    (certOfDatum Elkies28.K28Q016.datum095 ⟨23912, by decide⟩)
  · change ¬ (273067 : ℤ) ∣ row00006_b
    norm_num [row00006_b]
  · change (row00006_a : ZMod 273067) + (row00006_b : ZMod 273067) * (109052 : ZMod 273067) = 0
    norm_num [row00006_a, row00006_b]
  · rw [row00006_scaledNorm]
    change 273067 ^ 1 ∣ ((-9577965643189893443692040777483536198562235107891618821470378469492104855552000000) : ℤ).natAbs
    norm_num
  · rw [row00006_scaledNorm]
    change ¬ 273067 ^ (1 + 1) ∣ ((-9577965643189893443692040777483536198562235107891618821470378469492104855552000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00006_23912_pow_dvd : Elkies28.K28Q016.datum095.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00006_a row00006_b} := by
  rw [← row00006_23912_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00006_23912_pow_mem : scaledRaw row00006_a row00006_b ∈
    Elkies28.K28Q016.datum095.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00006_23912_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 273067. -/
theorem row00006_23912_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨23912, by decide⟩).asIdeal.absNorm = 273067 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00006_ordinaryPrime_23912]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q016.datum095 ⟨23912, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00006_23912_mem : scaledRaw row00006_a row00006_b ∈ Elkies28.K28Q016.datum095.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00006_23912_pow_mem

/-- Original 38142, retained 38142: p=456877, rawRoot=412805, actual exponent 1. -/
theorem row00006_38142_multiplicity : multiplicity (Elkies28.K28Q051.datum325.primeIdeal)
    (Ideal.span {scaledRaw row00006_a row00006_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q051.datum325 ⟨38142, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00006_a row00006_b
    (Or.inl (by norm_num [row00006_a]))
    (certOfDatum Elkies28.K28Q051.datum325 ⟨38142, by decide⟩)
  · change ¬ (456877 : ℤ) ∣ row00006_b
    norm_num [row00006_b]
  · change (row00006_a : ZMod 456877) + (row00006_b : ZMod 456877) * (412805 : ZMod 456877) = 0
    norm_num [row00006_a, row00006_b]
  · rw [row00006_scaledNorm]
    change 456877 ^ 1 ∣ ((-9577965643189893443692040777483536198562235107891618821470378469492104855552000000) : ℤ).natAbs
    norm_num
  · rw [row00006_scaledNorm]
    change ¬ 456877 ^ (1 + 1) ∣ ((-9577965643189893443692040777483536198562235107891618821470378469492104855552000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00006_38142_pow_dvd : Elkies28.K28Q051.datum325.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00006_a row00006_b} := by
  rw [← row00006_38142_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00006_38142_pow_mem : scaledRaw row00006_a row00006_b ∈
    Elkies28.K28Q051.datum325.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00006_38142_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 456877. -/
theorem row00006_38142_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨38142, by decide⟩).asIdeal.absNorm = 456877 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00006_ordinaryPrime_38142]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q051.datum325 ⟨38142, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00006_38142_mem : scaledRaw row00006_a row00006_b ∈ Elkies28.K28Q051.datum325.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00006_38142_pow_mem

/-- Original 69106, retained 69028: p=872203, rawRoot=34052, actual exponent 1. -/
theorem row00006_69028_multiplicity : multiplicity (Elkies28.K28Z021.datum689.primeIdeal)
    (Ideal.span {scaledRaw row00006_a row00006_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z021.datum689 ⟨69106, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00006_a row00006_b
    (Or.inl (by norm_num [row00006_a]))
    (certOfDatum Elkies28.K28Z021.datum689 ⟨69106, by decide⟩)
  · change ¬ (872203 : ℤ) ∣ row00006_b
    norm_num [row00006_b]
  · change (row00006_a : ZMod 872203) + (row00006_b : ZMod 872203) * (34052 : ZMod 872203) = 0
    norm_num [row00006_a, row00006_b]
  · rw [row00006_scaledNorm]
    change 872203 ^ 1 ∣ ((-9577965643189893443692040777483536198562235107891618821470378469492104855552000000) : ℤ).natAbs
    norm_num
  · rw [row00006_scaledNorm]
    change ¬ 872203 ^ (1 + 1) ∣ ((-9577965643189893443692040777483536198562235107891618821470378469492104855552000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00006_69028_pow_dvd : Elkies28.K28Z021.datum689.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00006_a row00006_b} := by
  rw [← row00006_69028_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00006_69028_pow_mem : scaledRaw row00006_a row00006_b ∈
    Elkies28.K28Z021.datum689.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00006_69028_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 872203. -/
theorem row00006_69028_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨69028, by decide⟩).asIdeal.absNorm = 872203 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00006_ordinaryPrime_69028]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z021.datum689 ⟨69106, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00006_69028_mem : scaledRaw row00006_a row00006_b ∈ Elkies28.K28Z021.datum689.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00006_69028_pow_mem

/-- Original 92020, retained 91724: p=1189339, rawRoot=100871, actual exponent 1. -/
theorem row00006_91724_multiplicity : multiplicity (Elkies28.K28Z044.datum603.primeIdeal)
    (Ideal.span {scaledRaw row00006_a row00006_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z044.datum603 ⟨92020, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00006_a row00006_b
    (Or.inl (by norm_num [row00006_a]))
    (certOfDatum Elkies28.K28Z044.datum603 ⟨92020, by decide⟩)
  · change ¬ (1189339 : ℤ) ∣ row00006_b
    norm_num [row00006_b]
  · change (row00006_a : ZMod 1189339) + (row00006_b : ZMod 1189339) * (100871 : ZMod 1189339) = 0
    norm_num [row00006_a, row00006_b]
  · rw [row00006_scaledNorm]
    change 1189339 ^ 1 ∣ ((-9577965643189893443692040777483536198562235107891618821470378469492104855552000000) : ℤ).natAbs
    norm_num
  · rw [row00006_scaledNorm]
    change ¬ 1189339 ^ (1 + 1) ∣ ((-9577965643189893443692040777483536198562235107891618821470378469492104855552000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00006_91724_pow_dvd : Elkies28.K28Z044.datum603.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00006_a row00006_b} := by
  rw [← row00006_91724_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00006_91724_pow_mem : scaledRaw row00006_a row00006_b ∈
    Elkies28.K28Z044.datum603.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00006_91724_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 1189339. -/
theorem row00006_91724_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨91724, by decide⟩).asIdeal.absNorm = 1189339 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00006_ordinaryPrime_91724]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z044.datum603 ⟨92020, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00006_91724_mem : scaledRaw row00006_a row00006_b ∈ Elkies28.K28Z044.datum603.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00006_91724_pow_mem

/-- Original 16, retained 16: p=31, rawRoot=3, actual exponent 1. -/
theorem row00007_00016_multiplicity : multiplicity (Elkies28.K28R000.datum001.primeIdeal)
    (Ideal.span {scaledRaw row00007_a row00007_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum001 ⟨16, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00007_a row00007_b
    (Or.inl (by norm_num [row00007_a]))
    (certOfDatum Elkies28.K28R000.datum001 ⟨16, by decide⟩)
  · change ¬ (31 : ℤ) ∣ row00007_b
    norm_num [row00007_b]
  · change (row00007_a : ZMod 31) + (row00007_b : ZMod 31) * (3 : ZMod 31) = 0
    norm_num [row00007_a, row00007_b]
  · rw [row00007_scaledNorm]
    change 31 ^ 1 ∣ ((-16140342910381045374819829569586261100790179098917710790735692332450892316672000000) : ℤ).natAbs
    norm_num
  · rw [row00007_scaledNorm]
    change ¬ 31 ^ (1 + 1) ∣ ((-16140342910381045374819829569586261100790179098917710790735692332450892316672000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00007_00016_pow_dvd : Elkies28.K28R000.datum001.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00007_a row00007_b} := by
  rw [← row00007_00016_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00007_00016_pow_mem : scaledRaw row00007_a row00007_b ∈
    Elkies28.K28R000.datum001.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00007_00016_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 31. -/
theorem row00007_00016_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨16, by decide⟩).asIdeal.absNorm = 31 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00007_ordinaryPrime_00016]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum001 ⟨16, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00007_00016_mem : scaledRaw row00007_a row00007_b ∈ Elkies28.K28R000.datum001.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00007_00016_pow_mem

/-- Original 29, retained 29: p=101, rawRoot=56, actual exponent 1. -/
theorem row00007_00029_multiplicity : multiplicity (Elkies28.K28R000.datum014.primeIdeal)
    (Ideal.span {scaledRaw row00007_a row00007_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum014 ⟨29, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00007_a row00007_b
    (Or.inl (by norm_num [row00007_a]))
    (certOfDatum Elkies28.K28R000.datum014 ⟨29, by decide⟩)
  · change ¬ (101 : ℤ) ∣ row00007_b
    norm_num [row00007_b]
  · change (row00007_a : ZMod 101) + (row00007_b : ZMod 101) * (56 : ZMod 101) = 0
    norm_num [row00007_a, row00007_b]
  · rw [row00007_scaledNorm]
    change 101 ^ 1 ∣ ((-16140342910381045374819829569586261100790179098917710790735692332450892316672000000) : ℤ).natAbs
    norm_num
  · rw [row00007_scaledNorm]
    change ¬ 101 ^ (1 + 1) ∣ ((-16140342910381045374819829569586261100790179098917710790735692332450892316672000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00007_00029_pow_dvd : Elkies28.K28R000.datum014.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00007_a row00007_b} := by
  rw [← row00007_00029_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00007_00029_pow_mem : scaledRaw row00007_a row00007_b ∈
    Elkies28.K28R000.datum014.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00007_00029_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 101. -/
theorem row00007_00029_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨29, by decide⟩).asIdeal.absNorm = 101 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00007_ordinaryPrime_00029]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum014 ⟨29, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00007_00029_mem : scaledRaw row00007_a row00007_b ∈ Elkies28.K28R000.datum014.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00007_00029_pow_mem

/-- Original 156, retained 156: p=809, rawRoot=644, actual exponent 1. -/
theorem row00007_00156_multiplicity : multiplicity (Elkies28.K28R000.datum141.primeIdeal)
    (Ideal.span {scaledRaw row00007_a row00007_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum141 ⟨156, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00007_a row00007_b
    (Or.inl (by norm_num [row00007_a]))
    (certOfDatum Elkies28.K28R000.datum141 ⟨156, by decide⟩)
  · change ¬ (809 : ℤ) ∣ row00007_b
    norm_num [row00007_b]
  · change (row00007_a : ZMod 809) + (row00007_b : ZMod 809) * (644 : ZMod 809) = 0
    norm_num [row00007_a, row00007_b]
  · rw [row00007_scaledNorm]
    change 809 ^ 1 ∣ ((-16140342910381045374819829569586261100790179098917710790735692332450892316672000000) : ℤ).natAbs
    norm_num
  · rw [row00007_scaledNorm]
    change ¬ 809 ^ (1 + 1) ∣ ((-16140342910381045374819829569586261100790179098917710790735692332450892316672000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00007_00156_pow_dvd : Elkies28.K28R000.datum141.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00007_a row00007_b} := by
  rw [← row00007_00156_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00007_00156_pow_mem : scaledRaw row00007_a row00007_b ∈
    Elkies28.K28R000.datum141.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00007_00156_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 809. -/
theorem row00007_00156_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨156, by decide⟩).asIdeal.absNorm = 809 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00007_ordinaryPrime_00156]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum141 ⟨156, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00007_00156_mem : scaledRaw row00007_a row00007_b ∈ Elkies28.K28R000.datum141.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00007_00156_pow_mem

/-- Original 462, retained 462: p=3331, rawRoot=1218, actual exponent 1. -/
theorem row00007_00462_multiplicity : multiplicity (Elkies28.K28R002.datum047.primeIdeal)
    (Ideal.span {scaledRaw row00007_a row00007_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R002.datum047 ⟨462, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00007_a row00007_b
    (Or.inl (by norm_num [row00007_a]))
    (certOfDatum Elkies28.K28R002.datum047 ⟨462, by decide⟩)
  · change ¬ (3331 : ℤ) ∣ row00007_b
    norm_num [row00007_b]
  · change (row00007_a : ZMod 3331) + (row00007_b : ZMod 3331) * (1218 : ZMod 3331) = 0
    norm_num [row00007_a, row00007_b]
  · rw [row00007_scaledNorm]
    change 3331 ^ 1 ∣ ((-16140342910381045374819829569586261100790179098917710790735692332450892316672000000) : ℤ).natAbs
    norm_num
  · rw [row00007_scaledNorm]
    change ¬ 3331 ^ (1 + 1) ∣ ((-16140342910381045374819829569586261100790179098917710790735692332450892316672000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00007_00462_pow_dvd : Elkies28.K28R002.datum047.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00007_a row00007_b} := by
  rw [← row00007_00462_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00007_00462_pow_mem : scaledRaw row00007_a row00007_b ∈
    Elkies28.K28R002.datum047.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00007_00462_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 3331. -/
theorem row00007_00462_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨462, by decide⟩).asIdeal.absNorm = 3331 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00007_ordinaryPrime_00462]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R002.datum047 ⟨462, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00007_00462_mem : scaledRaw row00007_a row00007_b ∈ Elkies28.K28R002.datum047.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00007_00462_pow_mem

/-- Original 637, retained 637: p=4801, rawRoot=3237, actual exponent 1. -/
theorem row00007_00637_multiplicity : multiplicity (Elkies28.K28R003.datum022.primeIdeal)
    (Ideal.span {scaledRaw row00007_a row00007_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum022 ⟨637, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00007_a row00007_b
    (Or.inl (by norm_num [row00007_a]))
    (certOfDatum Elkies28.K28R003.datum022 ⟨637, by decide⟩)
  · change ¬ (4801 : ℤ) ∣ row00007_b
    norm_num [row00007_b]
  · change (row00007_a : ZMod 4801) + (row00007_b : ZMod 4801) * (3237 : ZMod 4801) = 0
    norm_num [row00007_a, row00007_b]
  · rw [row00007_scaledNorm]
    change 4801 ^ 1 ∣ ((-16140342910381045374819829569586261100790179098917710790735692332450892316672000000) : ℤ).natAbs
    norm_num
  · rw [row00007_scaledNorm]
    change ¬ 4801 ^ (1 + 1) ∣ ((-16140342910381045374819829569586261100790179098917710790735692332450892316672000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00007_00637_pow_dvd : Elkies28.K28R003.datum022.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00007_a row00007_b} := by
  rw [← row00007_00637_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00007_00637_pow_mem : scaledRaw row00007_a row00007_b ∈
    Elkies28.K28R003.datum022.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00007_00637_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 4801. -/
theorem row00007_00637_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨637, by decide⟩).asIdeal.absNorm = 4801 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00007_ordinaryPrime_00637]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum022 ⟨637, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00007_00637_mem : scaledRaw row00007_a row00007_b ∈ Elkies28.K28R003.datum022.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00007_00637_pow_mem

/-- Original 2679, retained 2679: p=24097, rawRoot=22852, actual exponent 1. -/
theorem row00007_02679_multiplicity : multiplicity (Elkies28.K28R013.datum064.primeIdeal)
    (Ideal.span {scaledRaw row00007_a row00007_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R013.datum064 ⟨2679, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00007_a row00007_b
    (Or.inl (by norm_num [row00007_a]))
    (certOfDatum Elkies28.K28R013.datum064 ⟨2679, by decide⟩)
  · change ¬ (24097 : ℤ) ∣ row00007_b
    norm_num [row00007_b]
  · change (row00007_a : ZMod 24097) + (row00007_b : ZMod 24097) * (22852 : ZMod 24097) = 0
    norm_num [row00007_a, row00007_b]
  · rw [row00007_scaledNorm]
    change 24097 ^ 1 ∣ ((-16140342910381045374819829569586261100790179098917710790735692332450892316672000000) : ℤ).natAbs
    norm_num
  · rw [row00007_scaledNorm]
    change ¬ 24097 ^ (1 + 1) ∣ ((-16140342910381045374819829569586261100790179098917710790735692332450892316672000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00007_02679_pow_dvd : Elkies28.K28R013.datum064.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00007_a row00007_b} := by
  rw [← row00007_02679_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00007_02679_pow_mem : scaledRaw row00007_a row00007_b ∈
    Elkies28.K28R013.datum064.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00007_02679_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 24097. -/
theorem row00007_02679_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨2679, by decide⟩).asIdeal.absNorm = 24097 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00007_ordinaryPrime_02679]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R013.datum064 ⟨2679, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00007_02679_mem : scaledRaw row00007_a row00007_b ∈ Elkies28.K28R013.datum064.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00007_02679_pow_mem

/-- Original 2792, retained 2792: p=25409, rawRoot=22554, actual exponent 1. -/
theorem row00007_02792_multiplicity : multiplicity (Elkies28.K28R013.datum177.primeIdeal)
    (Ideal.span {scaledRaw row00007_a row00007_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R013.datum177 ⟨2792, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00007_a row00007_b
    (Or.inl (by norm_num [row00007_a]))
    (certOfDatum Elkies28.K28R013.datum177 ⟨2792, by decide⟩)
  · change ¬ (25409 : ℤ) ∣ row00007_b
    norm_num [row00007_b]
  · change (row00007_a : ZMod 25409) + (row00007_b : ZMod 25409) * (22554 : ZMod 25409) = 0
    norm_num [row00007_a, row00007_b]
  · rw [row00007_scaledNorm]
    change 25409 ^ 1 ∣ ((-16140342910381045374819829569586261100790179098917710790735692332450892316672000000) : ℤ).natAbs
    norm_num
  · rw [row00007_scaledNorm]
    change ¬ 25409 ^ (1 + 1) ∣ ((-16140342910381045374819829569586261100790179098917710790735692332450892316672000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00007_02792_pow_dvd : Elkies28.K28R013.datum177.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00007_a row00007_b} := by
  rw [← row00007_02792_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00007_02792_pow_mem : scaledRaw row00007_a row00007_b ∈
    Elkies28.K28R013.datum177.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00007_02792_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 25409. -/
theorem row00007_02792_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨2792, by decide⟩).asIdeal.absNorm = 25409 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00007_ordinaryPrime_02792]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R013.datum177 ⟨2792, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00007_02792_mem : scaledRaw row00007_a row00007_b ∈ Elkies28.K28R013.datum177.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00007_02792_pow_mem

/-- Original 4975, retained 4975: p=49171, rawRoot=36291, actual exponent 1. -/
theorem row00007_04975_multiplicity : multiplicity (Elkies28.K28R024.datum158.primeIdeal)
    (Ideal.span {scaledRaw row00007_a row00007_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R024.datum158 ⟨4975, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00007_a row00007_b
    (Or.inl (by norm_num [row00007_a]))
    (certOfDatum Elkies28.K28R024.datum158 ⟨4975, by decide⟩)
  · change ¬ (49171 : ℤ) ∣ row00007_b
    norm_num [row00007_b]
  · change (row00007_a : ZMod 49171) + (row00007_b : ZMod 49171) * (36291 : ZMod 49171) = 0
    norm_num [row00007_a, row00007_b]
  · rw [row00007_scaledNorm]
    change 49171 ^ 1 ∣ ((-16140342910381045374819829569586261100790179098917710790735692332450892316672000000) : ℤ).natAbs
    norm_num
  · rw [row00007_scaledNorm]
    change ¬ 49171 ^ (1 + 1) ∣ ((-16140342910381045374819829569586261100790179098917710790735692332450892316672000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00007_04975_pow_dvd : Elkies28.K28R024.datum158.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00007_a row00007_b} := by
  rw [← row00007_04975_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00007_04975_pow_mem : scaledRaw row00007_a row00007_b ∈
    Elkies28.K28R024.datum158.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00007_04975_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 49171. -/
theorem row00007_04975_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨4975, by decide⟩).asIdeal.absNorm = 49171 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00007_ordinaryPrime_04975]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R024.datum158 ⟨4975, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00007_04975_mem : scaledRaw row00007_a row00007_b ∈ Elkies28.K28R024.datum158.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00007_04975_pow_mem

/-- Original 7509, retained 7509: p=76163, rawRoot=1170, actual exponent 1. -/
theorem row00007_07509_multiplicity : multiplicity (Elkies28.K28R037.datum092.primeIdeal)
    (Ideal.span {scaledRaw row00007_a row00007_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R037.datum092 ⟨7509, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00007_a row00007_b
    (Or.inl (by norm_num [row00007_a]))
    (certOfDatum Elkies28.K28R037.datum092 ⟨7509, by decide⟩)
  · change ¬ (76163 : ℤ) ∣ row00007_b
    norm_num [row00007_b]
  · change (row00007_a : ZMod 76163) + (row00007_b : ZMod 76163) * (1170 : ZMod 76163) = 0
    norm_num [row00007_a, row00007_b]
  · rw [row00007_scaledNorm]
    change 76163 ^ 1 ∣ ((-16140342910381045374819829569586261100790179098917710790735692332450892316672000000) : ℤ).natAbs
    norm_num
  · rw [row00007_scaledNorm]
    change ¬ 76163 ^ (1 + 1) ∣ ((-16140342910381045374819829569586261100790179098917710790735692332450892316672000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00007_07509_pow_dvd : Elkies28.K28R037.datum092.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00007_a row00007_b} := by
  rw [← row00007_07509_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00007_07509_pow_mem : scaledRaw row00007_a row00007_b ∈
    Elkies28.K28R037.datum092.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00007_07509_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 76163. -/
theorem row00007_07509_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨7509, by decide⟩).asIdeal.absNorm = 76163 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00007_ordinaryPrime_07509]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R037.datum092 ⟨7509, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00007_07509_mem : scaledRaw row00007_a row00007_b ∈ Elkies28.K28R037.datum092.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00007_07509_pow_mem

/-- Original 12284, retained 12284: p=131249, rawRoot=19459, actual exponent 1. -/
theorem row00007_12284_multiplicity : multiplicity (Elkies28.K28R061.datum067.primeIdeal)
    (Ideal.span {scaledRaw row00007_a row00007_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R061.datum067 ⟨12284, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00007_a row00007_b
    (Or.inl (by norm_num [row00007_a]))
    (certOfDatum Elkies28.K28R061.datum067 ⟨12284, by decide⟩)
  · change ¬ (131249 : ℤ) ∣ row00007_b
    norm_num [row00007_b]
  · change (row00007_a : ZMod 131249) + (row00007_b : ZMod 131249) * (19459 : ZMod 131249) = 0
    norm_num [row00007_a, row00007_b]
  · rw [row00007_scaledNorm]
    change 131249 ^ 1 ∣ ((-16140342910381045374819829569586261100790179098917710790735692332450892316672000000) : ℤ).natAbs
    norm_num
  · rw [row00007_scaledNorm]
    change ¬ 131249 ^ (1 + 1) ∣ ((-16140342910381045374819829569586261100790179098917710790735692332450892316672000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00007_12284_pow_dvd : Elkies28.K28R061.datum067.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00007_a row00007_b} := by
  rw [← row00007_12284_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00007_12284_pow_mem : scaledRaw row00007_a row00007_b ∈
    Elkies28.K28R061.datum067.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00007_12284_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 131249. -/
theorem row00007_12284_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨12284, by decide⟩).asIdeal.absNorm = 131249 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00007_ordinaryPrime_12284]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R061.datum067 ⟨12284, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00007_12284_mem : scaledRaw row00007_a row00007_b ∈ Elkies28.K28R061.datum067.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00007_12284_pow_mem

/-- Original 15312, retained 15312: p=166931, rawRoot=116040, actual exponent 1. -/
theorem row00007_15312_multiplicity : multiplicity (Elkies28.K28R076.datum095.primeIdeal)
    (Ideal.span {scaledRaw row00007_a row00007_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R076.datum095 ⟨15312, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00007_a row00007_b
    (Or.inl (by norm_num [row00007_a]))
    (certOfDatum Elkies28.K28R076.datum095 ⟨15312, by decide⟩)
  · change ¬ (166931 : ℤ) ∣ row00007_b
    norm_num [row00007_b]
  · change (row00007_a : ZMod 166931) + (row00007_b : ZMod 166931) * (116040 : ZMod 166931) = 0
    norm_num [row00007_a, row00007_b]
  · rw [row00007_scaledNorm]
    change 166931 ^ 1 ∣ ((-16140342910381045374819829569586261100790179098917710790735692332450892316672000000) : ℤ).natAbs
    norm_num
  · rw [row00007_scaledNorm]
    change ¬ 166931 ^ (1 + 1) ∣ ((-16140342910381045374819829569586261100790179098917710790735692332450892316672000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00007_15312_pow_dvd : Elkies28.K28R076.datum095.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00007_a row00007_b} := by
  rw [← row00007_15312_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00007_15312_pow_mem : scaledRaw row00007_a row00007_b ∈
    Elkies28.K28R076.datum095.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00007_15312_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 166931. -/
theorem row00007_15312_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨15312, by decide⟩).asIdeal.absNorm = 166931 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00007_ordinaryPrime_15312]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R076.datum095 ⟨15312, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00007_15312_mem : scaledRaw row00007_a row00007_b ∈ Elkies28.K28R076.datum095.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00007_15312_pow_mem

/-- Original 35201, retained 35201: p=418657, rawRoot=145621, actual exponent 1. -/
theorem row00007_35201_multiplicity : multiplicity (Elkies28.K28Q044.datum184.primeIdeal)
    (Ideal.span {scaledRaw row00007_a row00007_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q044.datum184 ⟨35201, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00007_a row00007_b
    (Or.inl (by norm_num [row00007_a]))
    (certOfDatum Elkies28.K28Q044.datum184 ⟨35201, by decide⟩)
  · change ¬ (418657 : ℤ) ∣ row00007_b
    norm_num [row00007_b]
  · change (row00007_a : ZMod 418657) + (row00007_b : ZMod 418657) * (145621 : ZMod 418657) = 0
    norm_num [row00007_a, row00007_b]
  · rw [row00007_scaledNorm]
    change 418657 ^ 1 ∣ ((-16140342910381045374819829569586261100790179098917710790735692332450892316672000000) : ℤ).natAbs
    norm_num
  · rw [row00007_scaledNorm]
    change ¬ 418657 ^ (1 + 1) ∣ ((-16140342910381045374819829569586261100790179098917710790735692332450892316672000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00007_35201_pow_dvd : Elkies28.K28Q044.datum184.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00007_a row00007_b} := by
  rw [← row00007_35201_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00007_35201_pow_mem : scaledRaw row00007_a row00007_b ∈
    Elkies28.K28Q044.datum184.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00007_35201_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 418657. -/
theorem row00007_35201_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨35201, by decide⟩).asIdeal.absNorm = 418657 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00007_ordinaryPrime_35201]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q044.datum184 ⟨35201, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00007_35201_mem : scaledRaw row00007_a row00007_b ∈ Elkies28.K28Q044.datum184.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00007_35201_pow_mem

/-- Original 61507, retained 61471: p=770291, rawRoot=752770, actual exponent 1. -/
theorem row00007_61471_multiplicity : multiplicity (Elkies28.K28Z014.datum090.primeIdeal)
    (Ideal.span {scaledRaw row00007_a row00007_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z014.datum090 ⟨61507, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00007_a row00007_b
    (Or.inl (by norm_num [row00007_a]))
    (certOfDatum Elkies28.K28Z014.datum090 ⟨61507, by decide⟩)
  · change ¬ (770291 : ℤ) ∣ row00007_b
    norm_num [row00007_b]
  · change (row00007_a : ZMod 770291) + (row00007_b : ZMod 770291) * (752770 : ZMod 770291) = 0
    norm_num [row00007_a, row00007_b]
  · rw [row00007_scaledNorm]
    change 770291 ^ 1 ∣ ((-16140342910381045374819829569586261100790179098917710790735692332450892316672000000) : ℤ).natAbs
    norm_num
  · rw [row00007_scaledNorm]
    change ¬ 770291 ^ (1 + 1) ∣ ((-16140342910381045374819829569586261100790179098917710790735692332450892316672000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00007_61471_pow_dvd : Elkies28.K28Z014.datum090.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00007_a row00007_b} := by
  rw [← row00007_61471_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00007_61471_pow_mem : scaledRaw row00007_a row00007_b ∈
    Elkies28.K28Z014.datum090.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00007_61471_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 770291. -/
theorem row00007_61471_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨61471, by decide⟩).asIdeal.absNorm = 770291 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00007_ordinaryPrime_61471]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z014.datum090 ⟨61507, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00007_61471_mem : scaledRaw row00007_a row00007_b ∈ Elkies28.K28Z014.datum090.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00007_61471_pow_mem

end
end Elkies28.NonScalar.GeneratedPilotValuations.Rows004008
