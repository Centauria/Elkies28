-- Generated independently by scripts/non-scalar/generate_pilot_valuations.py; do not edit.
-- Generic RawKummer certificates for ordinary entries in actual signed rows 2 through 2.
-- Actual b and actual norm valuation are used; no TSV-derived membership assumption is made.
import NonScalar.GeneratedLookup.Pilot000020
import NonScalar.PrimeBridge
import NonScalar.RawArithmetic
import RawKummer

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.GeneratedPilotValuations.Rows002003

noncomputable section

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open Elkies28.K28CompactRoot Elkies28.K28RowSixteen
open Elkies28.NonScalar.PrimeBridge Elkies28.NonScalar.RawArithmetic

/-- Actual coefficients of RelationInput row 2; s = a*c1-b*k. -/
def row00002_a : ℤ := (-14792407431942)
def row00002_b : ℤ := 5

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -18129645392115825158684902245). -/
theorem row00002_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00002_a row00002_b) = (-5858264269540407257630395014530212294202961988825438405724053524985647759360000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00002_a, row00002_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Original 18, retained 18: p=41, rawRoot=19, actual exponent 1. -/
theorem row00002_00018_multiplicity : multiplicity (Elkies28.K28R000.datum003.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00002_a row00002_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum003 ⟨18, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00002_a row00002_b
    (Or.inl (by norm_num [row00002_a]))
    (certOfDatum Elkies28.K28R000.datum003 ⟨18, by decide⟩)
  · change ¬ (41 : ℤ) ∣ row00002_b
    norm_num [row00002_b]
  · change (row00002_a : ZMod 41) + (row00002_b : ZMod 41) * (19 : ZMod 41) = 0
    norm_num [row00002_a, row00002_b]
    decide +kernel
  · rw [row00002_scaledNorm]
    change 41 ^ 1 ∣ ((-5858264269540407257630395014530212294202961988825438405724053524985647759360000000) : ℤ).natAbs
    norm_num
  · rw [row00002_scaledNorm]
    change ¬ 41 ^ (1 + 1) ∣ ((-5858264269540407257630395014530212294202961988825438405724053524985647759360000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00002_00018_pow_dvd : Elkies28.K28R000.datum003.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00002_a row00002_b} := by
  rw [← row00002_00018_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00002_00018_pow_mem : scaledRaw row00002_a row00002_b ∈
    Elkies28.K28R000.datum003.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00002_00018_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 41. -/
theorem row00002_00018_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨18, by decide⟩).asIdeal.absNorm = 41 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00002_ordinaryPrime_00018]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum003 ⟨18, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00002_00018_mem : scaledRaw row00002_a row00002_b ∈ Elkies28.K28R000.datum003.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00002_00018_pow_mem

/-- Original 24, retained 24: p=59, rawRoot=58, actual exponent 1. -/
theorem row00002_00024_multiplicity : multiplicity (Elkies28.K28R000.datum009.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00002_a row00002_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum009 ⟨24, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00002_a row00002_b
    (Or.inl (by norm_num [row00002_a]))
    (certOfDatum Elkies28.K28R000.datum009 ⟨24, by decide⟩)
  · change ¬ (59 : ℤ) ∣ row00002_b
    norm_num [row00002_b]
  · change (row00002_a : ZMod 59) + (row00002_b : ZMod 59) * (58 : ZMod 59) = 0
    norm_num [row00002_a, row00002_b]
    decide +kernel
  · rw [row00002_scaledNorm]
    change 59 ^ 1 ∣ ((-5858264269540407257630395014530212294202961988825438405724053524985647759360000000) : ℤ).natAbs
    norm_num
  · rw [row00002_scaledNorm]
    change ¬ 59 ^ (1 + 1) ∣ ((-5858264269540407257630395014530212294202961988825438405724053524985647759360000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00002_00024_pow_dvd : Elkies28.K28R000.datum009.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00002_a row00002_b} := by
  rw [← row00002_00024_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00002_00024_pow_mem : scaledRaw row00002_a row00002_b ∈
    Elkies28.K28R000.datum009.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00002_00024_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 59. -/
theorem row00002_00024_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨24, by decide⟩).asIdeal.absNorm = 59 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00002_ordinaryPrime_00024]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum009 ⟨24, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00002_00024_mem : scaledRaw row00002_a row00002_b ∈ Elkies28.K28R000.datum009.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00002_00024_pow_mem

/-- Original 33, retained 33: p=107, rawRoot=72, actual exponent 1. -/
theorem row00002_00033_multiplicity : multiplicity (Elkies28.K28R000.datum018.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00002_a row00002_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum018 ⟨33, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00002_a row00002_b
    (Or.inl (by norm_num [row00002_a]))
    (certOfDatum Elkies28.K28R000.datum018 ⟨33, by decide⟩)
  · change ¬ (107 : ℤ) ∣ row00002_b
    norm_num [row00002_b]
  · change (row00002_a : ZMod 107) + (row00002_b : ZMod 107) * (72 : ZMod 107) = 0
    norm_num [row00002_a, row00002_b]
    decide +kernel
  · rw [row00002_scaledNorm]
    change 107 ^ 1 ∣ ((-5858264269540407257630395014530212294202961988825438405724053524985647759360000000) : ℤ).natAbs
    norm_num
  · rw [row00002_scaledNorm]
    change ¬ 107 ^ (1 + 1) ∣ ((-5858264269540407257630395014530212294202961988825438405724053524985647759360000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00002_00033_pow_dvd : Elkies28.K28R000.datum018.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00002_a row00002_b} := by
  rw [← row00002_00033_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00002_00033_pow_mem : scaledRaw row00002_a row00002_b ∈
    Elkies28.K28R000.datum018.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00002_00033_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 107. -/
theorem row00002_00033_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨33, by decide⟩).asIdeal.absNorm = 107 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00002_ordinaryPrime_00033]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum018 ⟨33, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00002_00033_mem : scaledRaw row00002_a row00002_b ∈ Elkies28.K28R000.datum018.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00002_00033_pow_mem

/-- Original 85, retained 85: p=409, rawRoot=149, actual exponent 1. -/
theorem row00002_00085_multiplicity : multiplicity (Elkies28.K28R000.datum070.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00002_a row00002_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum070 ⟨85, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00002_a row00002_b
    (Or.inl (by norm_num [row00002_a]))
    (certOfDatum Elkies28.K28R000.datum070 ⟨85, by decide⟩)
  · change ¬ (409 : ℤ) ∣ row00002_b
    norm_num [row00002_b]
  · change (row00002_a : ZMod 409) + (row00002_b : ZMod 409) * (149 : ZMod 409) = 0
    norm_num [row00002_a, row00002_b]
    decide +kernel
  · rw [row00002_scaledNorm]
    change 409 ^ 1 ∣ ((-5858264269540407257630395014530212294202961988825438405724053524985647759360000000) : ℤ).natAbs
    norm_num
  · rw [row00002_scaledNorm]
    change ¬ 409 ^ (1 + 1) ∣ ((-5858264269540407257630395014530212294202961988825438405724053524985647759360000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00002_00085_pow_dvd : Elkies28.K28R000.datum070.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00002_a row00002_b} := by
  rw [← row00002_00085_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00002_00085_pow_mem : scaledRaw row00002_a row00002_b ∈
    Elkies28.K28R000.datum070.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00002_00085_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 409. -/
theorem row00002_00085_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨85, by decide⟩).asIdeal.absNorm = 409 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00002_ordinaryPrime_00085]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum070 ⟨85, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00002_00085_mem : scaledRaw row00002_a row00002_b ∈ Elkies28.K28R000.datum070.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00002_00085_pow_mem

/-- Original 126, retained 126: p=641, rawRoot=638, actual exponent 1. -/
theorem row00002_00126_multiplicity : multiplicity (Elkies28.K28R000.datum111.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00002_a row00002_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum111 ⟨126, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00002_a row00002_b
    (Or.inl (by norm_num [row00002_a]))
    (certOfDatum Elkies28.K28R000.datum111 ⟨126, by decide⟩)
  · change ¬ (641 : ℤ) ∣ row00002_b
    norm_num [row00002_b]
  · change (row00002_a : ZMod 641) + (row00002_b : ZMod 641) * (638 : ZMod 641) = 0
    norm_num [row00002_a, row00002_b]
    decide +kernel
  · rw [row00002_scaledNorm]
    change 641 ^ 1 ∣ ((-5858264269540407257630395014530212294202961988825438405724053524985647759360000000) : ℤ).natAbs
    norm_num
  · rw [row00002_scaledNorm]
    change ¬ 641 ^ (1 + 1) ∣ ((-5858264269540407257630395014530212294202961988825438405724053524985647759360000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00002_00126_pow_dvd : Elkies28.K28R000.datum111.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00002_a row00002_b} := by
  rw [← row00002_00126_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00002_00126_pow_mem : scaledRaw row00002_a row00002_b ∈
    Elkies28.K28R000.datum111.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00002_00126_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 641. -/
theorem row00002_00126_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨126, by decide⟩).asIdeal.absNorm = 641 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00002_ordinaryPrime_00126]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum111 ⟨126, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00002_00126_mem : scaledRaw row00002_a row00002_b ∈ Elkies28.K28R000.datum111.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00002_00126_pow_mem

/-- Original 201, retained 201: p=1063, rawRoot=314, actual exponent 1. -/
theorem row00002_00201_multiplicity : multiplicity (Elkies28.K28R000.datum186.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00002_a row00002_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum186 ⟨201, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00002_a row00002_b
    (Or.inl (by norm_num [row00002_a]))
    (certOfDatum Elkies28.K28R000.datum186 ⟨201, by decide⟩)
  · change ¬ (1063 : ℤ) ∣ row00002_b
    norm_num [row00002_b]
  · change (row00002_a : ZMod 1063) + (row00002_b : ZMod 1063) * (314 : ZMod 1063) = 0
    norm_num [row00002_a, row00002_b]
    decide +kernel
  · rw [row00002_scaledNorm]
    change 1063 ^ 1 ∣ ((-5858264269540407257630395014530212294202961988825438405724053524985647759360000000) : ℤ).natAbs
    norm_num
  · rw [row00002_scaledNorm]
    change ¬ 1063 ^ (1 + 1) ∣ ((-5858264269540407257630395014530212294202961988825438405724053524985647759360000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00002_00201_pow_dvd : Elkies28.K28R000.datum186.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00002_a row00002_b} := by
  rw [← row00002_00201_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00002_00201_pow_mem : scaledRaw row00002_a row00002_b ∈
    Elkies28.K28R000.datum186.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00002_00201_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 1063. -/
theorem row00002_00201_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨201, by decide⟩).asIdeal.absNorm = 1063 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00002_ordinaryPrime_00201]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum186 ⟨201, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00002_00201_mem : scaledRaw row00002_a row00002_b ∈ Elkies28.K28R000.datum186.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00002_00201_pow_mem

/-- Original 253, retained 253: p=1459, rawRoot=22, actual exponent 1. -/
theorem row00002_00253_multiplicity : multiplicity (Elkies28.K28R001.datum038.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00002_a row00002_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum038 ⟨253, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00002_a row00002_b
    (Or.inl (by norm_num [row00002_a]))
    (certOfDatum Elkies28.K28R001.datum038 ⟨253, by decide⟩)
  · change ¬ (1459 : ℤ) ∣ row00002_b
    norm_num [row00002_b]
  · change (row00002_a : ZMod 1459) + (row00002_b : ZMod 1459) * (22 : ZMod 1459) = 0
    norm_num [row00002_a, row00002_b]
    decide +kernel
  · rw [row00002_scaledNorm]
    change 1459 ^ 1 ∣ ((-5858264269540407257630395014530212294202961988825438405724053524985647759360000000) : ℤ).natAbs
    norm_num
  · rw [row00002_scaledNorm]
    change ¬ 1459 ^ (1 + 1) ∣ ((-5858264269540407257630395014530212294202961988825438405724053524985647759360000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00002_00253_pow_dvd : Elkies28.K28R001.datum038.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00002_a row00002_b} := by
  rw [← row00002_00253_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00002_00253_pow_mem : scaledRaw row00002_a row00002_b ∈
    Elkies28.K28R001.datum038.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00002_00253_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 1459. -/
theorem row00002_00253_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨253, by decide⟩).asIdeal.absNorm = 1459 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00002_ordinaryPrime_00253]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum038 ⟨253, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00002_00253_mem : scaledRaw row00002_a row00002_b ∈ Elkies28.K28R001.datum038.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00002_00253_pow_mem

/-- Original 567, retained 567: p=4211, rawRoot=2450, actual exponent 1. -/
theorem row00002_00567_multiplicity : multiplicity (Elkies28.K28R002.datum152.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00002_a row00002_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R002.datum152 ⟨567, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00002_a row00002_b
    (Or.inl (by norm_num [row00002_a]))
    (certOfDatum Elkies28.K28R002.datum152 ⟨567, by decide⟩)
  · change ¬ (4211 : ℤ) ∣ row00002_b
    norm_num [row00002_b]
  · change (row00002_a : ZMod 4211) + (row00002_b : ZMod 4211) * (2450 : ZMod 4211) = 0
    norm_num [row00002_a, row00002_b]
    decide +kernel
  · rw [row00002_scaledNorm]
    change 4211 ^ 1 ∣ ((-5858264269540407257630395014530212294202961988825438405724053524985647759360000000) : ℤ).natAbs
    norm_num
  · rw [row00002_scaledNorm]
    change ¬ 4211 ^ (1 + 1) ∣ ((-5858264269540407257630395014530212294202961988825438405724053524985647759360000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00002_00567_pow_dvd : Elkies28.K28R002.datum152.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00002_a row00002_b} := by
  rw [← row00002_00567_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00002_00567_pow_mem : scaledRaw row00002_a row00002_b ∈
    Elkies28.K28R002.datum152.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00002_00567_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 4211. -/
theorem row00002_00567_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨567, by decide⟩).asIdeal.absNorm = 4211 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00002_ordinaryPrime_00567]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R002.datum152 ⟨567, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00002_00567_mem : scaledRaw row00002_a row00002_b ∈ Elkies28.K28R002.datum152.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00002_00567_pow_mem

/-- Original 864, retained 864: p=6679, rawRoot=5020, actual exponent 1. -/
theorem row00002_00864_multiplicity : multiplicity (Elkies28.K28R004.datum049.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00002_a row00002_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R004.datum049 ⟨864, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00002_a row00002_b
    (Or.inl (by norm_num [row00002_a]))
    (certOfDatum Elkies28.K28R004.datum049 ⟨864, by decide⟩)
  · change ¬ (6679 : ℤ) ∣ row00002_b
    norm_num [row00002_b]
  · change (row00002_a : ZMod 6679) + (row00002_b : ZMod 6679) * (5020 : ZMod 6679) = 0
    norm_num [row00002_a, row00002_b]
    decide +kernel
  · rw [row00002_scaledNorm]
    change 6679 ^ 1 ∣ ((-5858264269540407257630395014530212294202961988825438405724053524985647759360000000) : ℤ).natAbs
    norm_num
  · rw [row00002_scaledNorm]
    change ¬ 6679 ^ (1 + 1) ∣ ((-5858264269540407257630395014530212294202961988825438405724053524985647759360000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00002_00864_pow_dvd : Elkies28.K28R004.datum049.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00002_a row00002_b} := by
  rw [← row00002_00864_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00002_00864_pow_mem : scaledRaw row00002_a row00002_b ∈
    Elkies28.K28R004.datum049.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00002_00864_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 6679. -/
theorem row00002_00864_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨864, by decide⟩).asIdeal.absNorm = 6679 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00002_ordinaryPrime_00864]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R004.datum049 ⟨864, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00002_00864_mem : scaledRaw row00002_a row00002_b ∈ Elkies28.K28R004.datum049.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00002_00864_pow_mem

/-- Original 6318, retained 6318: p=63649, rawRoot=58591, actual exponent 1. -/
theorem row00002_06318_multiplicity : multiplicity (Elkies28.K28R031.datum101.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00002_a row00002_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R031.datum101 ⟨6318, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00002_a row00002_b
    (Or.inl (by norm_num [row00002_a]))
    (certOfDatum Elkies28.K28R031.datum101 ⟨6318, by decide⟩)
  · change ¬ (63649 : ℤ) ∣ row00002_b
    norm_num [row00002_b]
  · change (row00002_a : ZMod 63649) + (row00002_b : ZMod 63649) * (58591 : ZMod 63649) = 0
    norm_num [row00002_a, row00002_b]
    decide +kernel
  · rw [row00002_scaledNorm]
    change 63649 ^ 1 ∣ ((-5858264269540407257630395014530212294202961988825438405724053524985647759360000000) : ℤ).natAbs
    norm_num
  · rw [row00002_scaledNorm]
    change ¬ 63649 ^ (1 + 1) ∣ ((-5858264269540407257630395014530212294202961988825438405724053524985647759360000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00002_06318_pow_dvd : Elkies28.K28R031.datum101.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00002_a row00002_b} := by
  rw [← row00002_06318_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00002_06318_pow_mem : scaledRaw row00002_a row00002_b ∈
    Elkies28.K28R031.datum101.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00002_06318_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 63649. -/
theorem row00002_06318_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨6318, by decide⟩).asIdeal.absNorm = 63649 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00002_ordinaryPrime_06318]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R031.datum101 ⟨6318, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00002_06318_mem : scaledRaw row00002_a row00002_b ∈ Elkies28.K28R031.datum101.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00002_06318_pow_mem

/-- Original 15665, retained 15665: p=170669, rawRoot=147221, actual exponent 1. -/
theorem row00002_15665_multiplicity : multiplicity (Elkies28.K28R078.datum048.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00002_a row00002_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R078.datum048 ⟨15665, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00002_a row00002_b
    (Or.inl (by norm_num [row00002_a]))
    (certOfDatum Elkies28.K28R078.datum048 ⟨15665, by decide⟩)
  · change ¬ (170669 : ℤ) ∣ row00002_b
    norm_num [row00002_b]
  · change (row00002_a : ZMod 170669) + (row00002_b : ZMod 170669) * (147221 : ZMod 170669) = 0
    norm_num [row00002_a, row00002_b]
    decide +kernel
  · rw [row00002_scaledNorm]
    change 170669 ^ 1 ∣ ((-5858264269540407257630395014530212294202961988825438405724053524985647759360000000) : ℤ).natAbs
    norm_num
  · rw [row00002_scaledNorm]
    change ¬ 170669 ^ (1 + 1) ∣ ((-5858264269540407257630395014530212294202961988825438405724053524985647759360000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00002_15665_pow_dvd : Elkies28.K28R078.datum048.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00002_a row00002_b} := by
  rw [← row00002_15665_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00002_15665_pow_mem : scaledRaw row00002_a row00002_b ∈
    Elkies28.K28R078.datum048.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00002_15665_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 170669. -/
theorem row00002_15665_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨15665, by decide⟩).asIdeal.absNorm = 170669 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00002_ordinaryPrime_15665]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R078.datum048 ⟨15665, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00002_15665_mem : scaledRaw row00002_a row00002_b ∈ Elkies28.K28R078.datum048.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00002_15665_pow_mem

/-- Original 56406, retained 56388: p=700471, rawRoot=609911, actual exponent 1. -/
theorem row00002_56388_multiplicity : multiplicity (Elkies28.K28Z008.datum989.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00002_a row00002_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z008.datum989 ⟨56406, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00002_a row00002_b
    (Or.inl (by norm_num [row00002_a]))
    (certOfDatum Elkies28.K28Z008.datum989 ⟨56406, by decide⟩)
  · change ¬ (700471 : ℤ) ∣ row00002_b
    norm_num [row00002_b]
  · change (row00002_a : ZMod 700471) + (row00002_b : ZMod 700471) * (609911 : ZMod 700471) = 0
    norm_num [row00002_a, row00002_b]
    decide +kernel
  · rw [row00002_scaledNorm]
    change 700471 ^ 1 ∣ ((-5858264269540407257630395014530212294202961988825438405724053524985647759360000000) : ℤ).natAbs
    norm_num
  · rw [row00002_scaledNorm]
    change ¬ 700471 ^ (1 + 1) ∣ ((-5858264269540407257630395014530212294202961988825438405724053524985647759360000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00002_56388_pow_dvd : Elkies28.K28Z008.datum989.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00002_a row00002_b} := by
  rw [← row00002_56388_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00002_56388_pow_mem : scaledRaw row00002_a row00002_b ∈
    Elkies28.K28Z008.datum989.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00002_56388_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 700471. -/
theorem row00002_56388_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨56388, by decide⟩).asIdeal.absNorm = 700471 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00002_ordinaryPrime_56388]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z008.datum989 ⟨56406, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00002_56388_mem : scaledRaw row00002_a row00002_b ∈ Elkies28.K28Z008.datum989.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00002_56388_pow_mem

/-- Original 63083, retained 63043: p=790693, rawRoot=204244, actual exponent 1. -/
theorem row00002_63043_multiplicity : multiplicity (Elkies28.K28Z015.datum666.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00002_a row00002_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z015.datum666 ⟨63083, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00002_a row00002_b
    (Or.inl (by norm_num [row00002_a]))
    (certOfDatum Elkies28.K28Z015.datum666 ⟨63083, by decide⟩)
  · change ¬ (790693 : ℤ) ∣ row00002_b
    norm_num [row00002_b]
  · change (row00002_a : ZMod 790693) + (row00002_b : ZMod 790693) * (204244 : ZMod 790693) = 0
    norm_num [row00002_a, row00002_b]
    decide +kernel
  · rw [row00002_scaledNorm]
    change 790693 ^ 1 ∣ ((-5858264269540407257630395014530212294202961988825438405724053524985647759360000000) : ℤ).natAbs
    norm_num
  · rw [row00002_scaledNorm]
    change ¬ 790693 ^ (1 + 1) ∣ ((-5858264269540407257630395014530212294202961988825438405724053524985647759360000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00002_63043_pow_dvd : Elkies28.K28Z015.datum666.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00002_a row00002_b} := by
  rw [← row00002_63043_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00002_63043_pow_mem : scaledRaw row00002_a row00002_b ∈
    Elkies28.K28Z015.datum666.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00002_63043_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 790693. -/
theorem row00002_63043_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨63043, by decide⟩).asIdeal.absNorm = 790693 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00002_ordinaryPrime_63043]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z015.datum666 ⟨63083, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00002_63043_mem : scaledRaw row00002_a row00002_b ∈ Elkies28.K28Z015.datum666.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00002_63043_pow_mem

/-- Original 70561, retained 70476: p=891707, rawRoot=791243, actual exponent 1. -/
theorem row00002_70476_multiplicity : multiplicity (Elkies28.K28Z023.datum144.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00002_a row00002_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z023.datum144 ⟨70561, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00002_a row00002_b
    (Or.inl (by norm_num [row00002_a]))
    (certOfDatum Elkies28.K28Z023.datum144 ⟨70561, by decide⟩)
  · change ¬ (891707 : ℤ) ∣ row00002_b
    norm_num [row00002_b]
  · change (row00002_a : ZMod 891707) + (row00002_b : ZMod 891707) * (791243 : ZMod 891707) = 0
    norm_num [row00002_a, row00002_b]
    decide +kernel
  · rw [row00002_scaledNorm]
    change 891707 ^ 1 ∣ ((-5858264269540407257630395014530212294202961988825438405724053524985647759360000000) : ℤ).natAbs
    norm_num
  · rw [row00002_scaledNorm]
    change ¬ 891707 ^ (1 + 1) ∣ ((-5858264269540407257630395014530212294202961988825438405724053524985647759360000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00002_70476_pow_dvd : Elkies28.K28Z023.datum144.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00002_a row00002_b} := by
  rw [← row00002_70476_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00002_70476_pow_mem : scaledRaw row00002_a row00002_b ∈
    Elkies28.K28Z023.datum144.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00002_70476_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 891707. -/
theorem row00002_70476_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨70476, by decide⟩).asIdeal.absNorm = 891707 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00002_ordinaryPrime_70476]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z023.datum144 ⟨70561, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00002_70476_mem : scaledRaw row00002_a row00002_b ∈ Elkies28.K28Z023.datum144.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00002_70476_pow_mem

end
end Elkies28.NonScalar.GeneratedPilotValuations.Rows002003
