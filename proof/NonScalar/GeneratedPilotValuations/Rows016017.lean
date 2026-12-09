-- Generated independently by scripts/non-scalar/generate_pilot_valuations.py; do not edit.
-- Generic RawKummer certificates for ordinary entries in actual signed rows 16 through 16.
-- Actual b and actual norm valuation are used; no TSV-derived membership assumption is made.
import NonScalar.GeneratedLookup.Pilot000020
import NonScalar.PrimeBridge
import NonScalar.RawArithmetic
import RawKummer

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.GeneratedPilotValuations.Rows016017

noncomputable section

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open Elkies28.K28CompactRoot Elkies28.K28RowSixteen
open Elkies28.NonScalar.PrimeBridge Elkies28.NonScalar.RawArithmetic

/-- Actual coefficients of RelationInput row 16; s = a*c1-b*k. -/
def row00016_a : ℤ := (-14788602452739)
def row00016_b : ℤ := 1

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -4383330417464652544410081249). -/
theorem row00016_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00016_a row00016_b) = (-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00016_a, row00016_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Original 19, retained 19: p=41, rawRoot=21, actual exponent 1. -/
theorem row00016_00019_multiplicity : multiplicity (Elkies28.K28R000.datum004.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00016_a row00016_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum004 ⟨19, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00016_a row00016_b
    (Or.inl (by norm_num [row00016_a]))
    (certOfDatum Elkies28.K28R000.datum004 ⟨19, by decide⟩)
  · change ¬ (41 : ℤ) ∣ row00016_b
    norm_num [row00016_b]
  · change (row00016_a : ZMod 41) + (row00016_b : ZMod 41) * (21 : ZMod 41) = 0
    norm_num [row00016_a, row00016_b]
    decide +kernel
  · rw [row00016_scaledNorm]
    change 41 ^ 1 ∣ ((-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) : ℤ).natAbs
    norm_num
  · rw [row00016_scaledNorm]
    change ¬ 41 ^ (1 + 1) ∣ ((-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00016_00019_pow_dvd : Elkies28.K28R000.datum004.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00016_a row00016_b} := by
  rw [← row00016_00019_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00016_00019_pow_mem : scaledRaw row00016_a row00016_b ∈
    Elkies28.K28R000.datum004.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00016_00019_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 41. -/
theorem row00016_00019_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨19, by decide⟩).asIdeal.absNorm = 41 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00016_ordinaryPrime_00019]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum004 ⟨19, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00016_00019_mem : scaledRaw row00016_a row00016_b ∈ Elkies28.K28R000.datum004.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00016_00019_pow_mem

/-- Original 24, retained 24: p=59, rawRoot=58, actual exponent 1. -/
theorem row00016_00024_multiplicity : multiplicity (Elkies28.K28R000.datum009.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00016_a row00016_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum009 ⟨24, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00016_a row00016_b
    (Or.inl (by norm_num [row00016_a]))
    (certOfDatum Elkies28.K28R000.datum009 ⟨24, by decide⟩)
  · change ¬ (59 : ℤ) ∣ row00016_b
    norm_num [row00016_b]
  · change (row00016_a : ZMod 59) + (row00016_b : ZMod 59) * (58 : ZMod 59) = 0
    norm_num [row00016_a, row00016_b]
    decide +kernel
  · rw [row00016_scaledNorm]
    change 59 ^ 1 ∣ ((-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) : ℤ).natAbs
    norm_num
  · rw [row00016_scaledNorm]
    change ¬ 59 ^ (1 + 1) ∣ ((-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00016_00024_pow_dvd : Elkies28.K28R000.datum009.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00016_a row00016_b} := by
  rw [← row00016_00024_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00016_00024_pow_mem : scaledRaw row00016_a row00016_b ∈
    Elkies28.K28R000.datum009.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00016_00024_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 59. -/
theorem row00016_00024_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨24, by decide⟩).asIdeal.absNorm = 59 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00016_ordinaryPrime_00024]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum009 ⟨24, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00016_00024_mem : scaledRaw row00016_a row00016_b ∈ Elkies28.K28R000.datum009.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00016_00024_pow_mem

/-- Original 60, retained 60: p=269, rawRoot=115, actual exponent 1. -/
theorem row00016_00060_multiplicity : multiplicity (Elkies28.K28R000.datum045.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00016_a row00016_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum045 ⟨60, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00016_a row00016_b
    (Or.inl (by norm_num [row00016_a]))
    (certOfDatum Elkies28.K28R000.datum045 ⟨60, by decide⟩)
  · change ¬ (269 : ℤ) ∣ row00016_b
    norm_num [row00016_b]
  · change (row00016_a : ZMod 269) + (row00016_b : ZMod 269) * (115 : ZMod 269) = 0
    norm_num [row00016_a, row00016_b]
    decide +kernel
  · rw [row00016_scaledNorm]
    change 269 ^ 1 ∣ ((-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) : ℤ).natAbs
    norm_num
  · rw [row00016_scaledNorm]
    change ¬ 269 ^ (1 + 1) ∣ ((-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00016_00060_pow_dvd : Elkies28.K28R000.datum045.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00016_a row00016_b} := by
  rw [← row00016_00060_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00016_00060_pow_mem : scaledRaw row00016_a row00016_b ∈
    Elkies28.K28R000.datum045.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00016_00060_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 269. -/
theorem row00016_00060_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨60, by decide⟩).asIdeal.absNorm = 269 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00016_ordinaryPrime_00060]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum045 ⟨60, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00016_00060_mem : scaledRaw row00016_a row00016_b ∈ Elkies28.K28R000.datum045.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00016_00060_pow_mem

/-- Original 131, retained 131: p=659, rawRoot=229, actual exponent 1. -/
theorem row00016_00131_multiplicity : multiplicity (Elkies28.K28R000.datum116.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00016_a row00016_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum116 ⟨131, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00016_a row00016_b
    (Or.inl (by norm_num [row00016_a]))
    (certOfDatum Elkies28.K28R000.datum116 ⟨131, by decide⟩)
  · change ¬ (659 : ℤ) ∣ row00016_b
    norm_num [row00016_b]
  · change (row00016_a : ZMod 659) + (row00016_b : ZMod 659) * (229 : ZMod 659) = 0
    norm_num [row00016_a, row00016_b]
    decide +kernel
  · rw [row00016_scaledNorm]
    change 659 ^ 1 ∣ ((-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) : ℤ).natAbs
    norm_num
  · rw [row00016_scaledNorm]
    change ¬ 659 ^ (1 + 1) ∣ ((-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00016_00131_pow_dvd : Elkies28.K28R000.datum116.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00016_a row00016_b} := by
  rw [← row00016_00131_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00016_00131_pow_mem : scaledRaw row00016_a row00016_b ∈
    Elkies28.K28R000.datum116.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00016_00131_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 659. -/
theorem row00016_00131_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨131, by decide⟩).asIdeal.absNorm = 659 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00016_ordinaryPrime_00131]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum116 ⟨131, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00016_00131_mem : scaledRaw row00016_a row00016_b ∈ Elkies28.K28R000.datum116.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00016_00131_pow_mem

/-- Original 170, retained 170: p=907, rawRoot=434, actual exponent 1. -/
theorem row00016_00170_multiplicity : multiplicity (Elkies28.K28R000.datum155.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00016_a row00016_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum155 ⟨170, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00016_a row00016_b
    (Or.inl (by norm_num [row00016_a]))
    (certOfDatum Elkies28.K28R000.datum155 ⟨170, by decide⟩)
  · change ¬ (907 : ℤ) ∣ row00016_b
    norm_num [row00016_b]
  · change (row00016_a : ZMod 907) + (row00016_b : ZMod 907) * (434 : ZMod 907) = 0
    norm_num [row00016_a, row00016_b]
    decide +kernel
  · rw [row00016_scaledNorm]
    change 907 ^ 1 ∣ ((-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) : ℤ).natAbs
    norm_num
  · rw [row00016_scaledNorm]
    change ¬ 907 ^ (1 + 1) ∣ ((-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00016_00170_pow_dvd : Elkies28.K28R000.datum155.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00016_a row00016_b} := by
  rw [← row00016_00170_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00016_00170_pow_mem : scaledRaw row00016_a row00016_b ∈
    Elkies28.K28R000.datum155.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00016_00170_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 907. -/
theorem row00016_00170_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨170, by decide⟩).asIdeal.absNorm = 907 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00016_ordinaryPrime_00170]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum155 ⟨170, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00016_00170_mem : scaledRaw row00016_a row00016_b ∈ Elkies28.K28R000.datum155.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00016_00170_pow_mem

/-- Original 326, retained 326: p=2113, rawRoot=1997, actual exponent 1. -/
theorem row00016_00326_multiplicity : multiplicity (Elkies28.K28R001.datum111.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00016_a row00016_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum111 ⟨326, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00016_a row00016_b
    (Or.inl (by norm_num [row00016_a]))
    (certOfDatum Elkies28.K28R001.datum111 ⟨326, by decide⟩)
  · change ¬ (2113 : ℤ) ∣ row00016_b
    norm_num [row00016_b]
  · change (row00016_a : ZMod 2113) + (row00016_b : ZMod 2113) * (1997 : ZMod 2113) = 0
    norm_num [row00016_a, row00016_b]
    decide +kernel
  · rw [row00016_scaledNorm]
    change 2113 ^ 1 ∣ ((-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) : ℤ).natAbs
    norm_num
  · rw [row00016_scaledNorm]
    change ¬ 2113 ^ (1 + 1) ∣ ((-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00016_00326_pow_dvd : Elkies28.K28R001.datum111.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00016_a row00016_b} := by
  rw [← row00016_00326_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00016_00326_pow_mem : scaledRaw row00016_a row00016_b ∈
    Elkies28.K28R001.datum111.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00016_00326_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 2113. -/
theorem row00016_00326_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨326, by decide⟩).asIdeal.absNorm = 2113 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00016_ordinaryPrime_00326]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum111 ⟨326, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00016_00326_mem : scaledRaw row00016_a row00016_b ∈ Elkies28.K28R001.datum111.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00016_00326_pow_mem

/-- Original 337, retained 337: p=2267, rawRoot=2170, actual exponent 1. -/
theorem row00016_00337_multiplicity : multiplicity (Elkies28.K28R001.datum122.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00016_a row00016_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum122 ⟨337, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00016_a row00016_b
    (Or.inl (by norm_num [row00016_a]))
    (certOfDatum Elkies28.K28R001.datum122 ⟨337, by decide⟩)
  · change ¬ (2267 : ℤ) ∣ row00016_b
    norm_num [row00016_b]
  · change (row00016_a : ZMod 2267) + (row00016_b : ZMod 2267) * (2170 : ZMod 2267) = 0
    norm_num [row00016_a, row00016_b]
    decide +kernel
  · rw [row00016_scaledNorm]
    change 2267 ^ 1 ∣ ((-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) : ℤ).natAbs
    norm_num
  · rw [row00016_scaledNorm]
    change ¬ 2267 ^ (1 + 1) ∣ ((-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00016_00337_pow_dvd : Elkies28.K28R001.datum122.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00016_a row00016_b} := by
  rw [← row00016_00337_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00016_00337_pow_mem : scaledRaw row00016_a row00016_b ∈
    Elkies28.K28R001.datum122.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00016_00337_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 2267. -/
theorem row00016_00337_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨337, by decide⟩).asIdeal.absNorm = 2267 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00016_ordinaryPrime_00337]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum122 ⟨337, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00016_00337_mem : scaledRaw row00016_a row00016_b ∈ Elkies28.K28R001.datum122.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00016_00337_pow_mem

/-- Original 523, retained 523: p=3823, rawRoot=3358, actual exponent 1. -/
theorem row00016_00523_multiplicity : multiplicity (Elkies28.K28R002.datum108.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00016_a row00016_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R002.datum108 ⟨523, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00016_a row00016_b
    (Or.inl (by norm_num [row00016_a]))
    (certOfDatum Elkies28.K28R002.datum108 ⟨523, by decide⟩)
  · change ¬ (3823 : ℤ) ∣ row00016_b
    norm_num [row00016_b]
  · change (row00016_a : ZMod 3823) + (row00016_b : ZMod 3823) * (3358 : ZMod 3823) = 0
    norm_num [row00016_a, row00016_b]
    decide +kernel
  · rw [row00016_scaledNorm]
    change 3823 ^ 1 ∣ ((-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) : ℤ).natAbs
    norm_num
  · rw [row00016_scaledNorm]
    change ¬ 3823 ^ (1 + 1) ∣ ((-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00016_00523_pow_dvd : Elkies28.K28R002.datum108.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00016_a row00016_b} := by
  rw [← row00016_00523_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00016_00523_pow_mem : scaledRaw row00016_a row00016_b ∈
    Elkies28.K28R002.datum108.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00016_00523_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 3823. -/
theorem row00016_00523_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨523, by decide⟩).asIdeal.absNorm = 3823 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00016_ordinaryPrime_00523]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R002.datum108 ⟨523, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00016_00523_mem : scaledRaw row00016_a row00016_b ∈ Elkies28.K28R002.datum108.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00016_00523_pow_mem

/-- Original 704, retained 704: p=5437, rawRoot=661, actual exponent 1. -/
theorem row00016_00704_multiplicity : multiplicity (Elkies28.K28R003.datum089.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00016_a row00016_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum089 ⟨704, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00016_a row00016_b
    (Or.inl (by norm_num [row00016_a]))
    (certOfDatum Elkies28.K28R003.datum089 ⟨704, by decide⟩)
  · change ¬ (5437 : ℤ) ∣ row00016_b
    norm_num [row00016_b]
  · change (row00016_a : ZMod 5437) + (row00016_b : ZMod 5437) * (661 : ZMod 5437) = 0
    norm_num [row00016_a, row00016_b]
    decide +kernel
  · rw [row00016_scaledNorm]
    change 5437 ^ 1 ∣ ((-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) : ℤ).natAbs
    norm_num
  · rw [row00016_scaledNorm]
    change ¬ 5437 ^ (1 + 1) ∣ ((-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00016_00704_pow_dvd : Elkies28.K28R003.datum089.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00016_a row00016_b} := by
  rw [← row00016_00704_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00016_00704_pow_mem : scaledRaw row00016_a row00016_b ∈
    Elkies28.K28R003.datum089.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00016_00704_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 5437. -/
theorem row00016_00704_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨704, by decide⟩).asIdeal.absNorm = 5437 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00016_ordinaryPrime_00704]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum089 ⟨704, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00016_00704_mem : scaledRaw row00016_a row00016_b ∈ Elkies28.K28R003.datum089.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00016_00704_pow_mem

/-- Original 743, retained 743: p=5827, rawRoot=2741, actual exponent 1. -/
theorem row00016_00743_multiplicity : multiplicity (Elkies28.K28R003.datum128.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00016_a row00016_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum128 ⟨743, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00016_a row00016_b
    (Or.inl (by norm_num [row00016_a]))
    (certOfDatum Elkies28.K28R003.datum128 ⟨743, by decide⟩)
  · change ¬ (5827 : ℤ) ∣ row00016_b
    norm_num [row00016_b]
  · change (row00016_a : ZMod 5827) + (row00016_b : ZMod 5827) * (2741 : ZMod 5827) = 0
    norm_num [row00016_a, row00016_b]
    decide +kernel
  · rw [row00016_scaledNorm]
    change 5827 ^ 1 ∣ ((-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) : ℤ).natAbs
    norm_num
  · rw [row00016_scaledNorm]
    change ¬ 5827 ^ (1 + 1) ∣ ((-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00016_00743_pow_dvd : Elkies28.K28R003.datum128.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00016_a row00016_b} := by
  rw [← row00016_00743_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00016_00743_pow_mem : scaledRaw row00016_a row00016_b ∈
    Elkies28.K28R003.datum128.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00016_00743_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 5827. -/
theorem row00016_00743_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨743, by decide⟩).asIdeal.absNorm = 5827 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00016_ordinaryPrime_00743]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum128 ⟨743, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00016_00743_mem : scaledRaw row00016_a row00016_b ∈ Elkies28.K28R003.datum128.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00016_00743_pow_mem

/-- Original 1614, retained 1614: p=13697, rawRoot=12725, actual exponent 1. -/
theorem row00016_01614_multiplicity : multiplicity (Elkies28.K28R007.datum199.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00016_a row00016_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R007.datum199 ⟨1614, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00016_a row00016_b
    (Or.inl (by norm_num [row00016_a]))
    (certOfDatum Elkies28.K28R007.datum199 ⟨1614, by decide⟩)
  · change ¬ (13697 : ℤ) ∣ row00016_b
    norm_num [row00016_b]
  · change (row00016_a : ZMod 13697) + (row00016_b : ZMod 13697) * (12725 : ZMod 13697) = 0
    norm_num [row00016_a, row00016_b]
    decide +kernel
  · rw [row00016_scaledNorm]
    change 13697 ^ 1 ∣ ((-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) : ℤ).natAbs
    norm_num
  · rw [row00016_scaledNorm]
    change ¬ 13697 ^ (1 + 1) ∣ ((-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00016_01614_pow_dvd : Elkies28.K28R007.datum199.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00016_a row00016_b} := by
  rw [← row00016_01614_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00016_01614_pow_mem : scaledRaw row00016_a row00016_b ∈
    Elkies28.K28R007.datum199.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00016_01614_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 13697. -/
theorem row00016_01614_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨1614, by decide⟩).asIdeal.absNorm = 13697 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00016_ordinaryPrime_01614]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R007.datum199 ⟨1614, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00016_01614_mem : scaledRaw row00016_a row00016_b ∈ Elkies28.K28R007.datum199.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00016_01614_pow_mem

/-- Original 4455, retained 4455: p=43543, rawRoot=6547, actual exponent 1. -/
theorem row00016_04455_multiplicity : multiplicity (Elkies28.K28R022.datum040.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00016_a row00016_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R022.datum040 ⟨4455, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00016_a row00016_b
    (Or.inl (by norm_num [row00016_a]))
    (certOfDatum Elkies28.K28R022.datum040 ⟨4455, by decide⟩)
  · change ¬ (43543 : ℤ) ∣ row00016_b
    norm_num [row00016_b]
  · change (row00016_a : ZMod 43543) + (row00016_b : ZMod 43543) * (6547 : ZMod 43543) = 0
    norm_num [row00016_a, row00016_b]
    decide +kernel
  · rw [row00016_scaledNorm]
    change 43543 ^ 1 ∣ ((-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) : ℤ).natAbs
    norm_num
  · rw [row00016_scaledNorm]
    change ¬ 43543 ^ (1 + 1) ∣ ((-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00016_04455_pow_dvd : Elkies28.K28R022.datum040.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00016_a row00016_b} := by
  rw [← row00016_04455_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00016_04455_pow_mem : scaledRaw row00016_a row00016_b ∈
    Elkies28.K28R022.datum040.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00016_04455_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 43543. -/
theorem row00016_04455_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨4455, by decide⟩).asIdeal.absNorm = 43543 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00016_ordinaryPrime_04455]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R022.datum040 ⟨4455, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00016_04455_mem : scaledRaw row00016_a row00016_b ∈ Elkies28.K28R022.datum040.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00016_04455_pow_mem

/-- Original 10860, retained 10860: p=115151, rawRoot=73178, actual exponent 1. -/
theorem row00016_10860_multiplicity : multiplicity (Elkies28.K28R054.datum043.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00016_a row00016_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R054.datum043 ⟨10860, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00016_a row00016_b
    (Or.inl (by norm_num [row00016_a]))
    (certOfDatum Elkies28.K28R054.datum043 ⟨10860, by decide⟩)
  · change ¬ (115151 : ℤ) ∣ row00016_b
    norm_num [row00016_b]
  · change (row00016_a : ZMod 115151) + (row00016_b : ZMod 115151) * (73178 : ZMod 115151) = 0
    norm_num [row00016_a, row00016_b]
    decide +kernel
  · rw [row00016_scaledNorm]
    change 115151 ^ 1 ∣ ((-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) : ℤ).natAbs
    norm_num
  · rw [row00016_scaledNorm]
    change ¬ 115151 ^ (1 + 1) ∣ ((-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00016_10860_pow_dvd : Elkies28.K28R054.datum043.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00016_a row00016_b} := by
  rw [← row00016_10860_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00016_10860_pow_mem : scaledRaw row00016_a row00016_b ∈
    Elkies28.K28R054.datum043.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00016_10860_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 115151. -/
theorem row00016_10860_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨10860, by decide⟩).asIdeal.absNorm = 115151 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00016_ordinaryPrime_10860]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R054.datum043 ⟨10860, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00016_10860_mem : scaledRaw row00016_a row00016_b ∈ Elkies28.K28R054.datum043.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00016_10860_pow_mem

/-- Original 16025, retained 16025: p=175013, rawRoot=102453, actual exponent 1. -/
theorem row00016_16025_multiplicity : multiplicity (Elkies28.K28R080.datum008.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00016_a row00016_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R080.datum008 ⟨16025, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00016_a row00016_b
    (Or.inl (by norm_num [row00016_a]))
    (certOfDatum Elkies28.K28R080.datum008 ⟨16025, by decide⟩)
  · change ¬ (175013 : ℤ) ∣ row00016_b
    norm_num [row00016_b]
  · change (row00016_a : ZMod 175013) + (row00016_b : ZMod 175013) * (102453 : ZMod 175013) = 0
    norm_num [row00016_a, row00016_b]
    decide +kernel
  · rw [row00016_scaledNorm]
    change 175013 ^ 1 ∣ ((-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) : ℤ).natAbs
    norm_num
  · rw [row00016_scaledNorm]
    change ¬ 175013 ^ (1 + 1) ∣ ((-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00016_16025_pow_dvd : Elkies28.K28R080.datum008.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00016_a row00016_b} := by
  rw [← row00016_16025_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00016_16025_pow_mem : scaledRaw row00016_a row00016_b ∈
    Elkies28.K28R080.datum008.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00016_16025_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 175013. -/
theorem row00016_16025_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨16025, by decide⟩).asIdeal.absNorm = 175013 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00016_ordinaryPrime_16025]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R080.datum008 ⟨16025, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00016_16025_mem : scaledRaw row00016_a row00016_b ∈ Elkies28.K28R080.datum008.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00016_16025_pow_mem

/-- Original 25010, retained 25010: p=287059, rawRoot=231979, actual exponent 1. -/
theorem row00016_25010_multiplicity : multiplicity (Elkies28.K28Q018.datum393.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00016_a row00016_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q018.datum393 ⟨25010, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00016_a row00016_b
    (Or.inl (by norm_num [row00016_a]))
    (certOfDatum Elkies28.K28Q018.datum393 ⟨25010, by decide⟩)
  · change ¬ (287059 : ℤ) ∣ row00016_b
    norm_num [row00016_b]
  · change (row00016_a : ZMod 287059) + (row00016_b : ZMod 287059) * (231979 : ZMod 287059) = 0
    norm_num [row00016_a, row00016_b]
    decide +kernel
  · rw [row00016_scaledNorm]
    change 287059 ^ 1 ∣ ((-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) : ℤ).natAbs
    norm_num
  · rw [row00016_scaledNorm]
    change ¬ 287059 ^ (1 + 1) ∣ ((-9573892162675636542849780708703598082962368406887195964236369684784499277824000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00016_25010_pow_dvd : Elkies28.K28Q018.datum393.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00016_a row00016_b} := by
  rw [← row00016_25010_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00016_25010_pow_mem : scaledRaw row00016_a row00016_b ∈
    Elkies28.K28Q018.datum393.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00016_25010_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 287059. -/
theorem row00016_25010_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨25010, by decide⟩).asIdeal.absNorm = 287059 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00016_ordinaryPrime_25010]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q018.datum393 ⟨25010, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00016_25010_mem : scaledRaw row00016_a row00016_b ∈ Elkies28.K28Q018.datum393.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00016_25010_pow_mem

end
end Elkies28.NonScalar.GeneratedPilotValuations.Rows016017
