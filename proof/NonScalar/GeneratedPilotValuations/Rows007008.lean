-- Generated independently by scripts/non-scalar/generate_pilot_valuations.py; do not edit.
-- Generic RawKummer certificates for ordinary entries in actual signed rows 7 through 7.
-- Actual b and actual norm valuation are used; no TSV-derived membership assumption is made.
import NonScalar.GeneratedLookup.Pilot000020
import NonScalar.PrimeBridge
import NonScalar.RawArithmetic
import RawKummer

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.GeneratedPilotValuations.Rows007008

noncomputable section

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open Elkies28.K28CompactRoot Elkies28.K28RowSixteen
open Elkies28.NonScalar.PrimeBridge Elkies28.NonScalar.RawArithmetic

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
theorem row00007_00016_multiplicity : multiplicity (Elkies28.K28R000.datum001.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00007_a row00007_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum001 ⟨16, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00007_a row00007_b
    (Or.inl (by norm_num [row00007_a]))
    (certOfDatum Elkies28.K28R000.datum001 ⟨16, by decide⟩)
  · change ¬ (31 : ℤ) ∣ row00007_b
    norm_num [row00007_b]
  · change (row00007_a : ZMod 31) + (row00007_b : ZMod 31) * (3 : ZMod 31) = 0
    norm_num [row00007_a, row00007_b]
    decide +kernel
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
theorem row00007_00029_multiplicity : multiplicity (Elkies28.K28R000.datum014.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00007_a row00007_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum014 ⟨29, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00007_a row00007_b
    (Or.inl (by norm_num [row00007_a]))
    (certOfDatum Elkies28.K28R000.datum014 ⟨29, by decide⟩)
  · change ¬ (101 : ℤ) ∣ row00007_b
    norm_num [row00007_b]
  · change (row00007_a : ZMod 101) + (row00007_b : ZMod 101) * (56 : ZMod 101) = 0
    norm_num [row00007_a, row00007_b]
    decide +kernel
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
theorem row00007_00156_multiplicity : multiplicity (Elkies28.K28R000.datum141.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00007_a row00007_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum141 ⟨156, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00007_a row00007_b
    (Or.inl (by norm_num [row00007_a]))
    (certOfDatum Elkies28.K28R000.datum141 ⟨156, by decide⟩)
  · change ¬ (809 : ℤ) ∣ row00007_b
    norm_num [row00007_b]
  · change (row00007_a : ZMod 809) + (row00007_b : ZMod 809) * (644 : ZMod 809) = 0
    norm_num [row00007_a, row00007_b]
    decide +kernel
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
theorem row00007_00462_multiplicity : multiplicity (Elkies28.K28R002.datum047.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00007_a row00007_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R002.datum047 ⟨462, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00007_a row00007_b
    (Or.inl (by norm_num [row00007_a]))
    (certOfDatum Elkies28.K28R002.datum047 ⟨462, by decide⟩)
  · change ¬ (3331 : ℤ) ∣ row00007_b
    norm_num [row00007_b]
  · change (row00007_a : ZMod 3331) + (row00007_b : ZMod 3331) * (1218 : ZMod 3331) = 0
    norm_num [row00007_a, row00007_b]
    decide +kernel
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
theorem row00007_00637_multiplicity : multiplicity (Elkies28.K28R003.datum022.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00007_a row00007_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum022 ⟨637, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00007_a row00007_b
    (Or.inl (by norm_num [row00007_a]))
    (certOfDatum Elkies28.K28R003.datum022 ⟨637, by decide⟩)
  · change ¬ (4801 : ℤ) ∣ row00007_b
    norm_num [row00007_b]
  · change (row00007_a : ZMod 4801) + (row00007_b : ZMod 4801) * (3237 : ZMod 4801) = 0
    norm_num [row00007_a, row00007_b]
    decide +kernel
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
theorem row00007_02679_multiplicity : multiplicity (Elkies28.K28R013.datum064.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00007_a row00007_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R013.datum064 ⟨2679, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00007_a row00007_b
    (Or.inl (by norm_num [row00007_a]))
    (certOfDatum Elkies28.K28R013.datum064 ⟨2679, by decide⟩)
  · change ¬ (24097 : ℤ) ∣ row00007_b
    norm_num [row00007_b]
  · change (row00007_a : ZMod 24097) + (row00007_b : ZMod 24097) * (22852 : ZMod 24097) = 0
    norm_num [row00007_a, row00007_b]
    decide +kernel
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
theorem row00007_02792_multiplicity : multiplicity (Elkies28.K28R013.datum177.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00007_a row00007_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R013.datum177 ⟨2792, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00007_a row00007_b
    (Or.inl (by norm_num [row00007_a]))
    (certOfDatum Elkies28.K28R013.datum177 ⟨2792, by decide⟩)
  · change ¬ (25409 : ℤ) ∣ row00007_b
    norm_num [row00007_b]
  · change (row00007_a : ZMod 25409) + (row00007_b : ZMod 25409) * (22554 : ZMod 25409) = 0
    norm_num [row00007_a, row00007_b]
    decide +kernel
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
theorem row00007_04975_multiplicity : multiplicity (Elkies28.K28R024.datum158.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00007_a row00007_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R024.datum158 ⟨4975, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00007_a row00007_b
    (Or.inl (by norm_num [row00007_a]))
    (certOfDatum Elkies28.K28R024.datum158 ⟨4975, by decide⟩)
  · change ¬ (49171 : ℤ) ∣ row00007_b
    norm_num [row00007_b]
  · change (row00007_a : ZMod 49171) + (row00007_b : ZMod 49171) * (36291 : ZMod 49171) = 0
    norm_num [row00007_a, row00007_b]
    decide +kernel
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
theorem row00007_07509_multiplicity : multiplicity (Elkies28.K28R037.datum092.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00007_a row00007_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R037.datum092 ⟨7509, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00007_a row00007_b
    (Or.inl (by norm_num [row00007_a]))
    (certOfDatum Elkies28.K28R037.datum092 ⟨7509, by decide⟩)
  · change ¬ (76163 : ℤ) ∣ row00007_b
    norm_num [row00007_b]
  · change (row00007_a : ZMod 76163) + (row00007_b : ZMod 76163) * (1170 : ZMod 76163) = 0
    norm_num [row00007_a, row00007_b]
    decide +kernel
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
theorem row00007_12284_multiplicity : multiplicity (Elkies28.K28R061.datum067.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00007_a row00007_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R061.datum067 ⟨12284, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00007_a row00007_b
    (Or.inl (by norm_num [row00007_a]))
    (certOfDatum Elkies28.K28R061.datum067 ⟨12284, by decide⟩)
  · change ¬ (131249 : ℤ) ∣ row00007_b
    norm_num [row00007_b]
  · change (row00007_a : ZMod 131249) + (row00007_b : ZMod 131249) * (19459 : ZMod 131249) = 0
    norm_num [row00007_a, row00007_b]
    decide +kernel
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
theorem row00007_15312_multiplicity : multiplicity (Elkies28.K28R076.datum095.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00007_a row00007_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R076.datum095 ⟨15312, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00007_a row00007_b
    (Or.inl (by norm_num [row00007_a]))
    (certOfDatum Elkies28.K28R076.datum095 ⟨15312, by decide⟩)
  · change ¬ (166931 : ℤ) ∣ row00007_b
    norm_num [row00007_b]
  · change (row00007_a : ZMod 166931) + (row00007_b : ZMod 166931) * (116040 : ZMod 166931) = 0
    norm_num [row00007_a, row00007_b]
    decide +kernel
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
theorem row00007_35201_multiplicity : multiplicity (Elkies28.K28Q044.datum184.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00007_a row00007_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q044.datum184 ⟨35201, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00007_a row00007_b
    (Or.inl (by norm_num [row00007_a]))
    (certOfDatum Elkies28.K28Q044.datum184 ⟨35201, by decide⟩)
  · change ¬ (418657 : ℤ) ∣ row00007_b
    norm_num [row00007_b]
  · change (row00007_a : ZMod 418657) + (row00007_b : ZMod 418657) * (145621 : ZMod 418657) = 0
    norm_num [row00007_a, row00007_b]
    decide +kernel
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
theorem row00007_61471_multiplicity : multiplicity (Elkies28.K28Z014.datum090.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00007_a row00007_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z014.datum090 ⟨61507, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00007_a row00007_b
    (Or.inl (by norm_num [row00007_a]))
    (certOfDatum Elkies28.K28Z014.datum090 ⟨61507, by decide⟩)
  · change ¬ (770291 : ℤ) ∣ row00007_b
    norm_num [row00007_b]
  · change (row00007_a : ZMod 770291) + (row00007_b : ZMod 770291) * (752770 : ZMod 770291) = 0
    norm_num [row00007_a, row00007_b]
    decide +kernel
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
end Elkies28.NonScalar.GeneratedPilotValuations.Rows007008
