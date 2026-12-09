-- Generated independently by scripts/non-scalar/generate_pilot_valuations.py; do not edit.
-- Generic RawKummer certificates for ordinary entries in actual signed rows 0 through 0.
-- Actual b and actual norm valuation are used; no TSV-derived membership assumption is made.
import NonScalar.GeneratedLookup.Pilot000020
import NonScalar.PrimeBridge
import NonScalar.RawArithmetic
import RawKummer

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.GeneratedPilotValuations.Rows000001

noncomputable section

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open Elkies28.K28CompactRoot Elkies28.K28RowSixteen
open Elkies28.NonScalar.PrimeBridge Elkies28.NonScalar.RawArithmetic

/-- Actual coefficients of RelationInput row 0; s = a*c1-b*k. -/
def row00000_a : ℤ := (-14793034398038)
def row00000_b : ℤ := 3

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -11256649848454025716187171747). -/
theorem row00000_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00000_a row00000_b) = (-18845240886659289236527952644600195671330851540558138237138146904772691066880000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00000_a, row00000_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Original 121, retained 121: p=619, rawRoot=116, actual exponent 1. -/
theorem row00000_00121_multiplicity : multiplicity (Elkies28.K28R000.datum106.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00000_a row00000_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum106 ⟨121, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00000_a row00000_b
    (Or.inl (by norm_num [row00000_a]))
    (certOfDatum Elkies28.K28R000.datum106 ⟨121, by decide⟩)
  · change ¬ (619 : ℤ) ∣ row00000_b
    norm_num [row00000_b]
  · change (row00000_a : ZMod 619) + (row00000_b : ZMod 619) * (116 : ZMod 619) = 0
    norm_num [row00000_a, row00000_b]
    decide +kernel
  · rw [row00000_scaledNorm]
    change 619 ^ 1 ∣ ((-18845240886659289236527952644600195671330851540558138237138146904772691066880000000) : ℤ).natAbs
    norm_num
  · rw [row00000_scaledNorm]
    change ¬ 619 ^ (1 + 1) ∣ ((-18845240886659289236527952644600195671330851540558138237138146904772691066880000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00000_00121_pow_dvd : Elkies28.K28R000.datum106.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00000_a row00000_b} := by
  rw [← row00000_00121_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00000_00121_pow_mem : scaledRaw row00000_a row00000_b ∈
    Elkies28.K28R000.datum106.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00000_00121_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 619. -/
theorem row00000_00121_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨121, by decide⟩).asIdeal.absNorm = 619 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00000_ordinaryPrime_00121]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum106 ⟨121, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00000_00121_mem : scaledRaw row00000_a row00000_b ∈ Elkies28.K28R000.datum106.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00000_00121_pow_mem

/-- Original 331, retained 331: p=2203, rawRoot=1353, actual exponent 1. -/
theorem row00000_00331_multiplicity : multiplicity (Elkies28.K28R001.datum116.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00000_a row00000_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum116 ⟨331, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00000_a row00000_b
    (Or.inl (by norm_num [row00000_a]))
    (certOfDatum Elkies28.K28R001.datum116 ⟨331, by decide⟩)
  · change ¬ (2203 : ℤ) ∣ row00000_b
    norm_num [row00000_b]
  · change (row00000_a : ZMod 2203) + (row00000_b : ZMod 2203) * (1353 : ZMod 2203) = 0
    norm_num [row00000_a, row00000_b]
    decide +kernel
  · rw [row00000_scaledNorm]
    change 2203 ^ 1 ∣ ((-18845240886659289236527952644600195671330851540558138237138146904772691066880000000) : ℤ).natAbs
    norm_num
  · rw [row00000_scaledNorm]
    change ¬ 2203 ^ (1 + 1) ∣ ((-18845240886659289236527952644600195671330851540558138237138146904772691066880000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00000_00331_pow_dvd : Elkies28.K28R001.datum116.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00000_a row00000_b} := by
  rw [← row00000_00331_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00000_00331_pow_mem : scaledRaw row00000_a row00000_b ∈
    Elkies28.K28R001.datum116.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00000_00331_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 2203. -/
theorem row00000_00331_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨331, by decide⟩).asIdeal.absNorm = 2203 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00000_ordinaryPrime_00331]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum116 ⟨331, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00000_00331_mem : scaledRaw row00000_a row00000_b ∈ Elkies28.K28R001.datum116.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00000_00331_pow_mem

/-- Original 928, retained 928: p=7193, rawRoot=7138, actual exponent 1. -/
theorem row00000_00928_multiplicity : multiplicity (Elkies28.K28R004.datum113.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00000_a row00000_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R004.datum113 ⟨928, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00000_a row00000_b
    (Or.inl (by norm_num [row00000_a]))
    (certOfDatum Elkies28.K28R004.datum113 ⟨928, by decide⟩)
  · change ¬ (7193 : ℤ) ∣ row00000_b
    norm_num [row00000_b]
  · change (row00000_a : ZMod 7193) + (row00000_b : ZMod 7193) * (7138 : ZMod 7193) = 0
    norm_num [row00000_a, row00000_b]
    decide +kernel
  · rw [row00000_scaledNorm]
    change 7193 ^ 1 ∣ ((-18845240886659289236527952644600195671330851540558138237138146904772691066880000000) : ℤ).natAbs
    norm_num
  · rw [row00000_scaledNorm]
    change ¬ 7193 ^ (1 + 1) ∣ ((-18845240886659289236527952644600195671330851540558138237138146904772691066880000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00000_00928_pow_dvd : Elkies28.K28R004.datum113.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00000_a row00000_b} := by
  rw [← row00000_00928_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00000_00928_pow_mem : scaledRaw row00000_a row00000_b ∈
    Elkies28.K28R004.datum113.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00000_00928_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 7193. -/
theorem row00000_00928_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨928, by decide⟩).asIdeal.absNorm = 7193 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00000_ordinaryPrime_00928]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R004.datum113 ⟨928, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00000_00928_mem : scaledRaw row00000_a row00000_b ∈ Elkies28.K28R004.datum113.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00000_00928_pow_mem

/-- Original 933, retained 933: p=7283, rawRoot=1429, actual exponent 1. -/
theorem row00000_00933_multiplicity : multiplicity (Elkies28.K28R004.datum118.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00000_a row00000_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R004.datum118 ⟨933, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00000_a row00000_b
    (Or.inl (by norm_num [row00000_a]))
    (certOfDatum Elkies28.K28R004.datum118 ⟨933, by decide⟩)
  · change ¬ (7283 : ℤ) ∣ row00000_b
    norm_num [row00000_b]
  · change (row00000_a : ZMod 7283) + (row00000_b : ZMod 7283) * (1429 : ZMod 7283) = 0
    norm_num [row00000_a, row00000_b]
    decide +kernel
  · rw [row00000_scaledNorm]
    change 7283 ^ 1 ∣ ((-18845240886659289236527952644600195671330851540558138237138146904772691066880000000) : ℤ).natAbs
    norm_num
  · rw [row00000_scaledNorm]
    change ¬ 7283 ^ (1 + 1) ∣ ((-18845240886659289236527952644600195671330851540558138237138146904772691066880000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00000_00933_pow_dvd : Elkies28.K28R004.datum118.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00000_a row00000_b} := by
  rw [← row00000_00933_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00000_00933_pow_mem : scaledRaw row00000_a row00000_b ∈
    Elkies28.K28R004.datum118.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00000_00933_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 7283. -/
theorem row00000_00933_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨933, by decide⟩).asIdeal.absNorm = 7283 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00000_ordinaryPrime_00933]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R004.datum118 ⟨933, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00000_00933_mem : scaledRaw row00000_a row00000_b ∈ Elkies28.K28R004.datum118.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00000_00933_pow_mem

/-- Original 1090, retained 1090: p=8747, rawRoot=5441, actual exponent 1. -/
theorem row00000_01090_multiplicity : multiplicity (Elkies28.K28R005.datum075.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00000_a row00000_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R005.datum075 ⟨1090, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00000_a row00000_b
    (Or.inl (by norm_num [row00000_a]))
    (certOfDatum Elkies28.K28R005.datum075 ⟨1090, by decide⟩)
  · change ¬ (8747 : ℤ) ∣ row00000_b
    norm_num [row00000_b]
  · change (row00000_a : ZMod 8747) + (row00000_b : ZMod 8747) * (5441 : ZMod 8747) = 0
    norm_num [row00000_a, row00000_b]
    decide +kernel
  · rw [row00000_scaledNorm]
    change 8747 ^ 1 ∣ ((-18845240886659289236527952644600195671330851540558138237138146904772691066880000000) : ℤ).natAbs
    norm_num
  · rw [row00000_scaledNorm]
    change ¬ 8747 ^ (1 + 1) ∣ ((-18845240886659289236527952644600195671330851540558138237138146904772691066880000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00000_01090_pow_dvd : Elkies28.K28R005.datum075.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00000_a row00000_b} := by
  rw [← row00000_01090_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00000_01090_pow_mem : scaledRaw row00000_a row00000_b ∈
    Elkies28.K28R005.datum075.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00000_01090_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 8747. -/
theorem row00000_01090_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨1090, by decide⟩).asIdeal.absNorm = 8747 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00000_ordinaryPrime_01090]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R005.datum075 ⟨1090, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00000_01090_mem : scaledRaw row00000_a row00000_b ∈ Elkies28.K28R005.datum075.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00000_01090_pow_mem

/-- Original 1917, retained 1917: p=16607, rawRoot=6359, actual exponent 1. -/
theorem row00000_01917_multiplicity : multiplicity (Elkies28.K28R009.datum102.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00000_a row00000_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R009.datum102 ⟨1917, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00000_a row00000_b
    (Or.inl (by norm_num [row00000_a]))
    (certOfDatum Elkies28.K28R009.datum102 ⟨1917, by decide⟩)
  · change ¬ (16607 : ℤ) ∣ row00000_b
    norm_num [row00000_b]
  · change (row00000_a : ZMod 16607) + (row00000_b : ZMod 16607) * (6359 : ZMod 16607) = 0
    norm_num [row00000_a, row00000_b]
    decide +kernel
  · rw [row00000_scaledNorm]
    change 16607 ^ 1 ∣ ((-18845240886659289236527952644600195671330851540558138237138146904772691066880000000) : ℤ).natAbs
    norm_num
  · rw [row00000_scaledNorm]
    change ¬ 16607 ^ (1 + 1) ∣ ((-18845240886659289236527952644600195671330851540558138237138146904772691066880000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00000_01917_pow_dvd : Elkies28.K28R009.datum102.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00000_a row00000_b} := by
  rw [← row00000_01917_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00000_01917_pow_mem : scaledRaw row00000_a row00000_b ∈
    Elkies28.K28R009.datum102.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00000_01917_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 16607. -/
theorem row00000_01917_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨1917, by decide⟩).asIdeal.absNorm = 16607 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00000_ordinaryPrime_01917]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R009.datum102 ⟨1917, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00000_01917_mem : scaledRaw row00000_a row00000_b ∈ Elkies28.K28R009.datum102.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00000_01917_pow_mem

/-- Original 2779, retained 2779: p=25153, rawRoot=23980, actual exponent 1. -/
theorem row00000_02779_multiplicity : multiplicity (Elkies28.K28R013.datum164.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00000_a row00000_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R013.datum164 ⟨2779, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00000_a row00000_b
    (Or.inl (by norm_num [row00000_a]))
    (certOfDatum Elkies28.K28R013.datum164 ⟨2779, by decide⟩)
  · change ¬ (25153 : ℤ) ∣ row00000_b
    norm_num [row00000_b]
  · change (row00000_a : ZMod 25153) + (row00000_b : ZMod 25153) * (23980 : ZMod 25153) = 0
    norm_num [row00000_a, row00000_b]
    decide +kernel
  · rw [row00000_scaledNorm]
    change 25153 ^ 1 ∣ ((-18845240886659289236527952644600195671330851540558138237138146904772691066880000000) : ℤ).natAbs
    norm_num
  · rw [row00000_scaledNorm]
    change ¬ 25153 ^ (1 + 1) ∣ ((-18845240886659289236527952644600195671330851540558138237138146904772691066880000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00000_02779_pow_dvd : Elkies28.K28R013.datum164.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00000_a row00000_b} := by
  rw [← row00000_02779_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00000_02779_pow_mem : scaledRaw row00000_a row00000_b ∈
    Elkies28.K28R013.datum164.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00000_02779_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 25153. -/
theorem row00000_02779_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨2779, by decide⟩).asIdeal.absNorm = 25153 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00000_ordinaryPrime_02779]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R013.datum164 ⟨2779, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00000_02779_mem : scaledRaw row00000_a row00000_b ∈ Elkies28.K28R013.datum164.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00000_02779_pow_mem

/-- Original 10643, retained 10643: p=112663, rawRoot=77493, actual exponent 1. -/
theorem row00000_10643_multiplicity : multiplicity (Elkies28.K28R053.datum026.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00000_a row00000_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R053.datum026 ⟨10643, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00000_a row00000_b
    (Or.inl (by norm_num [row00000_a]))
    (certOfDatum Elkies28.K28R053.datum026 ⟨10643, by decide⟩)
  · change ¬ (112663 : ℤ) ∣ row00000_b
    norm_num [row00000_b]
  · change (row00000_a : ZMod 112663) + (row00000_b : ZMod 112663) * (77493 : ZMod 112663) = 0
    norm_num [row00000_a, row00000_b]
    decide +kernel
  · rw [row00000_scaledNorm]
    change 112663 ^ 1 ∣ ((-18845240886659289236527952644600195671330851540558138237138146904772691066880000000) : ℤ).natAbs
    norm_num
  · rw [row00000_scaledNorm]
    change ¬ 112663 ^ (1 + 1) ∣ ((-18845240886659289236527952644600195671330851540558138237138146904772691066880000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00000_10643_pow_dvd : Elkies28.K28R053.datum026.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00000_a row00000_b} := by
  rw [← row00000_10643_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00000_10643_pow_mem : scaledRaw row00000_a row00000_b ∈
    Elkies28.K28R053.datum026.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00000_10643_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 112663. -/
theorem row00000_10643_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨10643, by decide⟩).asIdeal.absNorm = 112663 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00000_ordinaryPrime_10643]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R053.datum026 ⟨10643, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00000_10643_mem : scaledRaw row00000_a row00000_b ∈ Elkies28.K28R053.datum026.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00000_10643_pow_mem

/-- Original 22557, retained 22557: p=256181, rawRoot=40745, actual exponent 1. -/
theorem row00000_22557_multiplicity : multiplicity (Elkies28.K28Q012.datum340.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00000_a row00000_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q012.datum340 ⟨22557, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00000_a row00000_b
    (Or.inl (by norm_num [row00000_a]))
    (certOfDatum Elkies28.K28Q012.datum340 ⟨22557, by decide⟩)
  · change ¬ (256181 : ℤ) ∣ row00000_b
    norm_num [row00000_b]
  · change (row00000_a : ZMod 256181) + (row00000_b : ZMod 256181) * (40745 : ZMod 256181) = 0
    norm_num [row00000_a, row00000_b]
    decide +kernel
  · rw [row00000_scaledNorm]
    change 256181 ^ 1 ∣ ((-18845240886659289236527952644600195671330851540558138237138146904772691066880000000) : ℤ).natAbs
    norm_num
  · rw [row00000_scaledNorm]
    change ¬ 256181 ^ (1 + 1) ∣ ((-18845240886659289236527952644600195671330851540558138237138146904772691066880000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00000_22557_pow_dvd : Elkies28.K28Q012.datum340.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00000_a row00000_b} := by
  rw [← row00000_22557_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00000_22557_pow_mem : scaledRaw row00000_a row00000_b ∈
    Elkies28.K28Q012.datum340.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00000_22557_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 256181. -/
theorem row00000_22557_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨22557, by decide⟩).asIdeal.absNorm = 256181 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00000_ordinaryPrime_22557]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q012.datum340 ⟨22557, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00000_22557_mem : scaledRaw row00000_a row00000_b ∈ Elkies28.K28Q012.datum340.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00000_22557_pow_mem

/-- Original 24269, retained 24269: p=277883, rawRoot=46908, actual exponent 1. -/
theorem row00000_24269_multiplicity : multiplicity (Elkies28.K28Q017.datum052.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00000_a row00000_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q017.datum052 ⟨24269, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00000_a row00000_b
    (Or.inl (by norm_num [row00000_a]))
    (certOfDatum Elkies28.K28Q017.datum052 ⟨24269, by decide⟩)
  · change ¬ (277883 : ℤ) ∣ row00000_b
    norm_num [row00000_b]
  · change (row00000_a : ZMod 277883) + (row00000_b : ZMod 277883) * (46908 : ZMod 277883) = 0
    norm_num [row00000_a, row00000_b]
    decide +kernel
  · rw [row00000_scaledNorm]
    change 277883 ^ 1 ∣ ((-18845240886659289236527952644600195671330851540558138237138146904772691066880000000) : ℤ).natAbs
    norm_num
  · rw [row00000_scaledNorm]
    change ¬ 277883 ^ (1 + 1) ∣ ((-18845240886659289236527952644600195671330851540558138237138146904772691066880000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00000_24269_pow_dvd : Elkies28.K28Q017.datum052.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00000_a row00000_b} := by
  rw [← row00000_24269_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00000_24269_pow_mem : scaledRaw row00000_a row00000_b ∈
    Elkies28.K28Q017.datum052.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00000_24269_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 277883. -/
theorem row00000_24269_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨24269, by decide⟩).asIdeal.absNorm = 277883 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00000_ordinaryPrime_24269]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q017.datum052 ⟨24269, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00000_24269_mem : scaledRaw row00000_a row00000_b ∈ Elkies28.K28Q017.datum052.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00000_24269_pow_mem

/-- Original 32632, retained 32632: p=385141, rawRoot=147640, actual exponent 1. -/
theorem row00000_32632_multiplicity : multiplicity (Elkies28.K28Q038.datum015.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00000_a row00000_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q038.datum015 ⟨32632, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00000_a row00000_b
    (Or.inl (by norm_num [row00000_a]))
    (certOfDatum Elkies28.K28Q038.datum015 ⟨32632, by decide⟩)
  · change ¬ (385141 : ℤ) ∣ row00000_b
    norm_num [row00000_b]
  · change (row00000_a : ZMod 385141) + (row00000_b : ZMod 385141) * (147640 : ZMod 385141) = 0
    norm_num [row00000_a, row00000_b]
    decide +kernel
  · rw [row00000_scaledNorm]
    change 385141 ^ 1 ∣ ((-18845240886659289236527952644600195671330851540558138237138146904772691066880000000) : ℤ).natAbs
    norm_num
  · rw [row00000_scaledNorm]
    change ¬ 385141 ^ (1 + 1) ∣ ((-18845240886659289236527952644600195671330851540558138237138146904772691066880000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00000_32632_pow_dvd : Elkies28.K28Q038.datum015.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00000_a row00000_b} := by
  rw [← row00000_32632_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00000_32632_pow_mem : scaledRaw row00000_a row00000_b ∈
    Elkies28.K28Q038.datum015.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00000_32632_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 385141. -/
theorem row00000_32632_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨32632, by decide⟩).asIdeal.absNorm = 385141 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00000_ordinaryPrime_32632]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q038.datum015 ⟨32632, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00000_32632_mem : scaledRaw row00000_a row00000_b ∈ Elkies28.K28Q038.datum015.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00000_32632_pow_mem

/-- Original 46754, retained 46750: p=570233, rawRoot=100589, actual exponent 1. -/
theorem row00000_46750_multiplicity : multiplicity (Elkies28.K28Q073.datum137.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00000_a row00000_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q073.datum137 ⟨46754, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00000_a row00000_b
    (Or.inl (by norm_num [row00000_a]))
    (certOfDatum Elkies28.K28Q073.datum137 ⟨46754, by decide⟩)
  · change ¬ (570233 : ℤ) ∣ row00000_b
    norm_num [row00000_b]
  · change (row00000_a : ZMod 570233) + (row00000_b : ZMod 570233) * (100589 : ZMod 570233) = 0
    norm_num [row00000_a, row00000_b]
    decide +kernel
  · rw [row00000_scaledNorm]
    change 570233 ^ 1 ∣ ((-18845240886659289236527952644600195671330851540558138237138146904772691066880000000) : ℤ).natAbs
    norm_num
  · rw [row00000_scaledNorm]
    change ¬ 570233 ^ (1 + 1) ∣ ((-18845240886659289236527952644600195671330851540558138237138146904772691066880000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00000_46750_pow_dvd : Elkies28.K28Q073.datum137.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00000_a row00000_b} := by
  rw [← row00000_46750_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00000_46750_pow_mem : scaledRaw row00000_a row00000_b ∈
    Elkies28.K28Q073.datum137.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00000_46750_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 570233. -/
theorem row00000_46750_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨46750, by decide⟩).asIdeal.absNorm = 570233 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00000_ordinaryPrime_46750]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q073.datum137 ⟨46754, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00000_46750_mem : scaledRaw row00000_a row00000_b ∈ Elkies28.K28Q073.datum137.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00000_46750_pow_mem

end
end Elkies28.NonScalar.GeneratedPilotValuations.Rows000001
