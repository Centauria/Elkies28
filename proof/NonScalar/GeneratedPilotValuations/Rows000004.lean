-- Generated independently by scripts/non-scalar/generate_pilot_valuations.py; do not edit.
-- Generic RawKummer certificates for ordinary entries in actual signed rows 0 through 3.
-- Actual b and actual norm valuation are used; no TSV-derived membership assumption is made.
import NonScalar.GeneratedLookup.Pilot000020
import NonScalar.PrimeBridge
import NonScalar.RawArithmetic
import RawKummer

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.GeneratedPilotValuations.Rows000004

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

/-- Actual coefficients of RelationInput row 1; s = a*c1-b*k. -/
def row00001_a : ℤ := (-14792492632496)
def row00001_b : ℤ := 5

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -18129650846921728684735974245). -/
theorem row00001_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00001_a row00001_b) = (-5858777849722217153498372585265173206354709253699123890529952675383704125440000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00001_a, row00001_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Actual coefficients of RelationInput row 2; s = a*c1-b*k. -/
def row00002_a : ℤ := (-14792407431942)
def row00002_b : ℤ := 5

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -18129645392115825158684902245). -/
theorem row00002_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00002_a row00002_b) = (-5858264269540407257630395014530212294202961988825438405724053524985647759360000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00002_a, row00002_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Actual coefficients of RelationInput row 3; s = a*c1-b*k. -/
def row00003_a : ℤ := (-14792316996681)
def row00003_b : ℤ := 2

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -7820086076179769171923266498). -/
theorem row00003_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00003_a row00003_b) = (-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00003_a, row00003_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Original 121, retained 121: p=619, rawRoot=116, actual exponent 1. -/
theorem row00000_00121_multiplicity : multiplicity (Elkies28.K28R000.datum106.primeIdeal)
    (Ideal.span {scaledRaw row00000_a row00000_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum106 ⟨121, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00000_a row00000_b
    (Or.inl (by norm_num [row00000_a]))
    (certOfDatum Elkies28.K28R000.datum106 ⟨121, by decide⟩)
  · change ¬ (619 : ℤ) ∣ row00000_b
    norm_num [row00000_b]
  · change (row00000_a : ZMod 619) + (row00000_b : ZMod 619) * (116 : ZMod 619) = 0
    norm_num [row00000_a, row00000_b]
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
theorem row00000_00331_multiplicity : multiplicity (Elkies28.K28R001.datum116.primeIdeal)
    (Ideal.span {scaledRaw row00000_a row00000_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum116 ⟨331, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00000_a row00000_b
    (Or.inl (by norm_num [row00000_a]))
    (certOfDatum Elkies28.K28R001.datum116 ⟨331, by decide⟩)
  · change ¬ (2203 : ℤ) ∣ row00000_b
    norm_num [row00000_b]
  · change (row00000_a : ZMod 2203) + (row00000_b : ZMod 2203) * (1353 : ZMod 2203) = 0
    norm_num [row00000_a, row00000_b]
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
theorem row00000_00928_multiplicity : multiplicity (Elkies28.K28R004.datum113.primeIdeal)
    (Ideal.span {scaledRaw row00000_a row00000_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R004.datum113 ⟨928, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00000_a row00000_b
    (Or.inl (by norm_num [row00000_a]))
    (certOfDatum Elkies28.K28R004.datum113 ⟨928, by decide⟩)
  · change ¬ (7193 : ℤ) ∣ row00000_b
    norm_num [row00000_b]
  · change (row00000_a : ZMod 7193) + (row00000_b : ZMod 7193) * (7138 : ZMod 7193) = 0
    norm_num [row00000_a, row00000_b]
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
theorem row00000_00933_multiplicity : multiplicity (Elkies28.K28R004.datum118.primeIdeal)
    (Ideal.span {scaledRaw row00000_a row00000_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R004.datum118 ⟨933, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00000_a row00000_b
    (Or.inl (by norm_num [row00000_a]))
    (certOfDatum Elkies28.K28R004.datum118 ⟨933, by decide⟩)
  · change ¬ (7283 : ℤ) ∣ row00000_b
    norm_num [row00000_b]
  · change (row00000_a : ZMod 7283) + (row00000_b : ZMod 7283) * (1429 : ZMod 7283) = 0
    norm_num [row00000_a, row00000_b]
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
theorem row00000_01090_multiplicity : multiplicity (Elkies28.K28R005.datum075.primeIdeal)
    (Ideal.span {scaledRaw row00000_a row00000_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R005.datum075 ⟨1090, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00000_a row00000_b
    (Or.inl (by norm_num [row00000_a]))
    (certOfDatum Elkies28.K28R005.datum075 ⟨1090, by decide⟩)
  · change ¬ (8747 : ℤ) ∣ row00000_b
    norm_num [row00000_b]
  · change (row00000_a : ZMod 8747) + (row00000_b : ZMod 8747) * (5441 : ZMod 8747) = 0
    norm_num [row00000_a, row00000_b]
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
theorem row00000_01917_multiplicity : multiplicity (Elkies28.K28R009.datum102.primeIdeal)
    (Ideal.span {scaledRaw row00000_a row00000_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R009.datum102 ⟨1917, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00000_a row00000_b
    (Or.inl (by norm_num [row00000_a]))
    (certOfDatum Elkies28.K28R009.datum102 ⟨1917, by decide⟩)
  · change ¬ (16607 : ℤ) ∣ row00000_b
    norm_num [row00000_b]
  · change (row00000_a : ZMod 16607) + (row00000_b : ZMod 16607) * (6359 : ZMod 16607) = 0
    norm_num [row00000_a, row00000_b]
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
theorem row00000_02779_multiplicity : multiplicity (Elkies28.K28R013.datum164.primeIdeal)
    (Ideal.span {scaledRaw row00000_a row00000_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R013.datum164 ⟨2779, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00000_a row00000_b
    (Or.inl (by norm_num [row00000_a]))
    (certOfDatum Elkies28.K28R013.datum164 ⟨2779, by decide⟩)
  · change ¬ (25153 : ℤ) ∣ row00000_b
    norm_num [row00000_b]
  · change (row00000_a : ZMod 25153) + (row00000_b : ZMod 25153) * (23980 : ZMod 25153) = 0
    norm_num [row00000_a, row00000_b]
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
theorem row00000_10643_multiplicity : multiplicity (Elkies28.K28R053.datum026.primeIdeal)
    (Ideal.span {scaledRaw row00000_a row00000_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R053.datum026 ⟨10643, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00000_a row00000_b
    (Or.inl (by norm_num [row00000_a]))
    (certOfDatum Elkies28.K28R053.datum026 ⟨10643, by decide⟩)
  · change ¬ (112663 : ℤ) ∣ row00000_b
    norm_num [row00000_b]
  · change (row00000_a : ZMod 112663) + (row00000_b : ZMod 112663) * (77493 : ZMod 112663) = 0
    norm_num [row00000_a, row00000_b]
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
theorem row00000_22557_multiplicity : multiplicity (Elkies28.K28Q012.datum340.primeIdeal)
    (Ideal.span {scaledRaw row00000_a row00000_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q012.datum340 ⟨22557, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00000_a row00000_b
    (Or.inl (by norm_num [row00000_a]))
    (certOfDatum Elkies28.K28Q012.datum340 ⟨22557, by decide⟩)
  · change ¬ (256181 : ℤ) ∣ row00000_b
    norm_num [row00000_b]
  · change (row00000_a : ZMod 256181) + (row00000_b : ZMod 256181) * (40745 : ZMod 256181) = 0
    norm_num [row00000_a, row00000_b]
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
theorem row00000_24269_multiplicity : multiplicity (Elkies28.K28Q017.datum052.primeIdeal)
    (Ideal.span {scaledRaw row00000_a row00000_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q017.datum052 ⟨24269, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00000_a row00000_b
    (Or.inl (by norm_num [row00000_a]))
    (certOfDatum Elkies28.K28Q017.datum052 ⟨24269, by decide⟩)
  · change ¬ (277883 : ℤ) ∣ row00000_b
    norm_num [row00000_b]
  · change (row00000_a : ZMod 277883) + (row00000_b : ZMod 277883) * (46908 : ZMod 277883) = 0
    norm_num [row00000_a, row00000_b]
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
theorem row00000_32632_multiplicity : multiplicity (Elkies28.K28Q038.datum015.primeIdeal)
    (Ideal.span {scaledRaw row00000_a row00000_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q038.datum015 ⟨32632, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00000_a row00000_b
    (Or.inl (by norm_num [row00000_a]))
    (certOfDatum Elkies28.K28Q038.datum015 ⟨32632, by decide⟩)
  · change ¬ (385141 : ℤ) ∣ row00000_b
    norm_num [row00000_b]
  · change (row00000_a : ZMod 385141) + (row00000_b : ZMod 385141) * (147640 : ZMod 385141) = 0
    norm_num [row00000_a, row00000_b]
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
theorem row00000_46750_multiplicity : multiplicity (Elkies28.K28Q073.datum137.primeIdeal)
    (Ideal.span {scaledRaw row00000_a row00000_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q073.datum137 ⟨46754, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00000_a row00000_b
    (Or.inl (by norm_num [row00000_a]))
    (certOfDatum Elkies28.K28Q073.datum137 ⟨46754, by decide⟩)
  · change ¬ (570233 : ℤ) ∣ row00000_b
    norm_num [row00000_b]
  · change (row00000_a : ZMod 570233) + (row00000_b : ZMod 570233) * (100589 : ZMod 570233) = 0
    norm_num [row00000_a, row00000_b]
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

/-- Original 25, retained 25: p=67, rawRoot=51, actual exponent 1. -/
theorem row00001_00025_multiplicity : multiplicity (Elkies28.K28R000.datum010.primeIdeal)
    (Ideal.span {scaledRaw row00001_a row00001_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum010 ⟨25, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00001_a row00001_b
    (Or.inl (by norm_num [row00001_a]))
    (certOfDatum Elkies28.K28R000.datum010 ⟨25, by decide⟩)
  · change ¬ (67 : ℤ) ∣ row00001_b
    norm_num [row00001_b]
  · change (row00001_a : ZMod 67) + (row00001_b : ZMod 67) * (51 : ZMod 67) = 0
    norm_num [row00001_a, row00001_b]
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
theorem row00001_00041_multiplicity : multiplicity (Elkies28.K28R000.datum026.primeIdeal)
    (Ideal.span {scaledRaw row00001_a row00001_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum026 ⟨41, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00001_a row00001_b
    (Or.inl (by norm_num [row00001_a]))
    (certOfDatum Elkies28.K28R000.datum026 ⟨41, by decide⟩)
  · change ¬ (139 : ℤ) ∣ row00001_b
    norm_num [row00001_b]
  · change (row00001_a : ZMod 139) + (row00001_b : ZMod 139) * (48 : ZMod 139) = 0
    norm_num [row00001_a, row00001_b]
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
theorem row00001_00092_multiplicity : multiplicity (Elkies28.K28R000.datum077.primeIdeal)
    (Ideal.span {scaledRaw row00001_a row00001_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum077 ⟨92, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00001_a row00001_b
    (Or.inl (by norm_num [row00001_a]))
    (certOfDatum Elkies28.K28R000.datum077 ⟨92, by decide⟩)
  · change ¬ (433 : ℤ) ∣ row00001_b
    norm_num [row00001_b]
  · change (row00001_a : ZMod 433) + (row00001_b : ZMod 433) * (428 : ZMod 433) = 0
    norm_num [row00001_a, row00001_b]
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
theorem row00001_00113_multiplicity : multiplicity (Elkies28.K28R000.datum098.primeIdeal)
    (Ideal.span {scaledRaw row00001_a row00001_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum098 ⟨113, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00001_a row00001_b
    (Or.inl (by norm_num [row00001_a]))
    (certOfDatum Elkies28.K28R000.datum098 ⟨113, by decide⟩)
  · change ¬ (577 : ℤ) ∣ row00001_b
    norm_num [row00001_b]
  · change (row00001_a : ZMod 577) + (row00001_b : ZMod 577) * (156 : ZMod 577) = 0
    norm_num [row00001_a, row00001_b]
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
theorem row00001_00215_multiplicity : multiplicity (Elkies28.K28R001.datum000.primeIdeal)
    (Ideal.span {scaledRaw row00001_a row00001_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum000 ⟨215, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00001_a row00001_b
    (Or.inl (by norm_num [row00001_a]))
    (certOfDatum Elkies28.K28R001.datum000 ⟨215, by decide⟩)
  · change ¬ (1153 : ℤ) ∣ row00001_b
    norm_num [row00001_b]
  · change (row00001_a : ZMod 1153) + (row00001_b : ZMod 1153) * (1113 : ZMod 1153) = 0
    norm_num [row00001_a, row00001_b]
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
theorem row00001_00355_multiplicity : multiplicity (Elkies28.K28R001.datum140.primeIdeal)
    (Ideal.span {scaledRaw row00001_a row00001_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum140 ⟨355, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00001_a row00001_b
    (Or.inl (by norm_num [row00001_a]))
    (certOfDatum Elkies28.K28R001.datum140 ⟨355, by decide⟩)
  · change ¬ (2357 : ℤ) ∣ row00001_b
    norm_num [row00001_b]
  · change (row00001_a : ZMod 2357) + (row00001_b : ZMod 2357) * (2179 : ZMod 2357) = 0
    norm_num [row00001_a, row00001_b]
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
theorem row00001_01387_multiplicity : multiplicity (Elkies28.K28R006.datum172.primeIdeal)
    (Ideal.span {scaledRaw row00001_a row00001_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R006.datum172 ⟨1387, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00001_a row00001_b
    (Or.inl (by norm_num [row00001_a]))
    (certOfDatum Elkies28.K28R006.datum172 ⟨1387, by decide⟩)
  · change ¬ (11719 : ℤ) ∣ row00001_b
    norm_num [row00001_b]
  · change (row00001_a : ZMod 11719) + (row00001_b : ZMod 11719) * (5398 : ZMod 11719) = 0
    norm_num [row00001_a, row00001_b]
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
theorem row00001_02909_multiplicity : multiplicity (Elkies28.K28R014.datum094.primeIdeal)
    (Ideal.span {scaledRaw row00001_a row00001_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R014.datum094 ⟨2909, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00001_a row00001_b
    (Or.inl (by norm_num [row00001_a]))
    (certOfDatum Elkies28.K28R014.datum094 ⟨2909, by decide⟩)
  · change ¬ (26737 : ℤ) ∣ row00001_b
    norm_num [row00001_b]
  · change (row00001_a : ZMod 26737) + (row00001_b : ZMod 26737) * (23744 : ZMod 26737) = 0
    norm_num [row00001_a, row00001_b]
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
theorem row00001_13346_multiplicity : multiplicity (Elkies28.K28R066.datum129.primeIdeal)
    (Ideal.span {scaledRaw row00001_a row00001_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R066.datum129 ⟨13346, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00001_a row00001_b
    (Or.inl (by norm_num [row00001_a]))
    (certOfDatum Elkies28.K28R066.datum129 ⟨13346, by decide⟩)
  · change ¬ (143629 : ℤ) ∣ row00001_b
    norm_num [row00001_b]
  · change (row00001_a : ZMod 143629) + (row00001_b : ZMod 143629) * (118312 : ZMod 143629) = 0
    norm_num [row00001_a, row00001_b]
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
theorem row00001_15644_multiplicity : multiplicity (Elkies28.K28R078.datum027.primeIdeal)
    (Ideal.span {scaledRaw row00001_a row00001_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R078.datum027 ⟨15644, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00001_a row00001_b
    (Or.inl (by norm_num [row00001_a]))
    (certOfDatum Elkies28.K28R078.datum027 ⟨15644, by decide⟩)
  · change ¬ (170497 : ℤ) ∣ row00001_b
    norm_num [row00001_b]
  · change (row00001_a : ZMod 170497) + (row00001_b : ZMod 170497) * (39807 : ZMod 170497) = 0
    norm_num [row00001_a, row00001_b]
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
theorem row00001_19120_multiplicity : multiplicity (Elkies28.K28Q004.datum103.primeIdeal)
    (Ideal.span {scaledRaw row00001_a row00001_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q004.datum103 ⟨19120, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00001_a row00001_b
    (Or.inl (by norm_num [row00001_a]))
    (certOfDatum Elkies28.K28Q004.datum103 ⟨19120, by decide⟩)
  · change ¬ (214031 : ℤ) ∣ row00001_b
    norm_num [row00001_b]
  · change (row00001_a : ZMod 214031) + (row00001_b : ZMod 214031) * (194257 : ZMod 214031) = 0
    norm_num [row00001_a, row00001_b]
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
theorem row00001_32092_multiplicity : multiplicity (Elkies28.K28Q036.datum275.primeIdeal)
    (Ideal.span {scaledRaw row00001_a row00001_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q036.datum275 ⟨32092, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00001_a row00001_b
    (Or.inl (by norm_num [row00001_a]))
    (certOfDatum Elkies28.K28Q036.datum275 ⟨32092, by decide⟩)
  · change ¬ (377963 : ℤ) ∣ row00001_b
    norm_num [row00001_b]
  · change (row00001_a : ZMod 377963) + (row00001_b : ZMod 377963) * (174111 : ZMod 377963) = 0
    norm_num [row00001_a, row00001_b]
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
theorem row00001_51866_multiplicity : multiplicity (Elkies28.K28Z004.datum458.primeIdeal)
    (Ideal.span {scaledRaw row00001_a row00001_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z004.datum458 ⟨51875, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00001_a row00001_b
    (Or.inl (by norm_num [row00001_a]))
    (certOfDatum Elkies28.K28Z004.datum458 ⟨51875, by decide⟩)
  · change ¬ (638893 : ℤ) ∣ row00001_b
    norm_num [row00001_b]
  · change (row00001_a : ZMod 638893) + (row00001_b : ZMod 638893) * (94883 : ZMod 638893) = 0
    norm_num [row00001_a, row00001_b]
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

/-- Original 18, retained 18: p=41, rawRoot=19, actual exponent 1. -/
theorem row00002_00018_multiplicity : multiplicity (Elkies28.K28R000.datum003.primeIdeal)
    (Ideal.span {scaledRaw row00002_a row00002_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum003 ⟨18, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00002_a row00002_b
    (Or.inl (by norm_num [row00002_a]))
    (certOfDatum Elkies28.K28R000.datum003 ⟨18, by decide⟩)
  · change ¬ (41 : ℤ) ∣ row00002_b
    norm_num [row00002_b]
  · change (row00002_a : ZMod 41) + (row00002_b : ZMod 41) * (19 : ZMod 41) = 0
    norm_num [row00002_a, row00002_b]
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
theorem row00002_00024_multiplicity : multiplicity (Elkies28.K28R000.datum009.primeIdeal)
    (Ideal.span {scaledRaw row00002_a row00002_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum009 ⟨24, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00002_a row00002_b
    (Or.inl (by norm_num [row00002_a]))
    (certOfDatum Elkies28.K28R000.datum009 ⟨24, by decide⟩)
  · change ¬ (59 : ℤ) ∣ row00002_b
    norm_num [row00002_b]
  · change (row00002_a : ZMod 59) + (row00002_b : ZMod 59) * (58 : ZMod 59) = 0
    norm_num [row00002_a, row00002_b]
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
theorem row00002_00033_multiplicity : multiplicity (Elkies28.K28R000.datum018.primeIdeal)
    (Ideal.span {scaledRaw row00002_a row00002_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum018 ⟨33, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00002_a row00002_b
    (Or.inl (by norm_num [row00002_a]))
    (certOfDatum Elkies28.K28R000.datum018 ⟨33, by decide⟩)
  · change ¬ (107 : ℤ) ∣ row00002_b
    norm_num [row00002_b]
  · change (row00002_a : ZMod 107) + (row00002_b : ZMod 107) * (72 : ZMod 107) = 0
    norm_num [row00002_a, row00002_b]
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
theorem row00002_00085_multiplicity : multiplicity (Elkies28.K28R000.datum070.primeIdeal)
    (Ideal.span {scaledRaw row00002_a row00002_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum070 ⟨85, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00002_a row00002_b
    (Or.inl (by norm_num [row00002_a]))
    (certOfDatum Elkies28.K28R000.datum070 ⟨85, by decide⟩)
  · change ¬ (409 : ℤ) ∣ row00002_b
    norm_num [row00002_b]
  · change (row00002_a : ZMod 409) + (row00002_b : ZMod 409) * (149 : ZMod 409) = 0
    norm_num [row00002_a, row00002_b]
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
theorem row00002_00126_multiplicity : multiplicity (Elkies28.K28R000.datum111.primeIdeal)
    (Ideal.span {scaledRaw row00002_a row00002_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum111 ⟨126, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00002_a row00002_b
    (Or.inl (by norm_num [row00002_a]))
    (certOfDatum Elkies28.K28R000.datum111 ⟨126, by decide⟩)
  · change ¬ (641 : ℤ) ∣ row00002_b
    norm_num [row00002_b]
  · change (row00002_a : ZMod 641) + (row00002_b : ZMod 641) * (638 : ZMod 641) = 0
    norm_num [row00002_a, row00002_b]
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
theorem row00002_00201_multiplicity : multiplicity (Elkies28.K28R000.datum186.primeIdeal)
    (Ideal.span {scaledRaw row00002_a row00002_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum186 ⟨201, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00002_a row00002_b
    (Or.inl (by norm_num [row00002_a]))
    (certOfDatum Elkies28.K28R000.datum186 ⟨201, by decide⟩)
  · change ¬ (1063 : ℤ) ∣ row00002_b
    norm_num [row00002_b]
  · change (row00002_a : ZMod 1063) + (row00002_b : ZMod 1063) * (314 : ZMod 1063) = 0
    norm_num [row00002_a, row00002_b]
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
theorem row00002_00253_multiplicity : multiplicity (Elkies28.K28R001.datum038.primeIdeal)
    (Ideal.span {scaledRaw row00002_a row00002_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum038 ⟨253, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00002_a row00002_b
    (Or.inl (by norm_num [row00002_a]))
    (certOfDatum Elkies28.K28R001.datum038 ⟨253, by decide⟩)
  · change ¬ (1459 : ℤ) ∣ row00002_b
    norm_num [row00002_b]
  · change (row00002_a : ZMod 1459) + (row00002_b : ZMod 1459) * (22 : ZMod 1459) = 0
    norm_num [row00002_a, row00002_b]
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
theorem row00002_00567_multiplicity : multiplicity (Elkies28.K28R002.datum152.primeIdeal)
    (Ideal.span {scaledRaw row00002_a row00002_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R002.datum152 ⟨567, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00002_a row00002_b
    (Or.inl (by norm_num [row00002_a]))
    (certOfDatum Elkies28.K28R002.datum152 ⟨567, by decide⟩)
  · change ¬ (4211 : ℤ) ∣ row00002_b
    norm_num [row00002_b]
  · change (row00002_a : ZMod 4211) + (row00002_b : ZMod 4211) * (2450 : ZMod 4211) = 0
    norm_num [row00002_a, row00002_b]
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
theorem row00002_00864_multiplicity : multiplicity (Elkies28.K28R004.datum049.primeIdeal)
    (Ideal.span {scaledRaw row00002_a row00002_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R004.datum049 ⟨864, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00002_a row00002_b
    (Or.inl (by norm_num [row00002_a]))
    (certOfDatum Elkies28.K28R004.datum049 ⟨864, by decide⟩)
  · change ¬ (6679 : ℤ) ∣ row00002_b
    norm_num [row00002_b]
  · change (row00002_a : ZMod 6679) + (row00002_b : ZMod 6679) * (5020 : ZMod 6679) = 0
    norm_num [row00002_a, row00002_b]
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
theorem row00002_06318_multiplicity : multiplicity (Elkies28.K28R031.datum101.primeIdeal)
    (Ideal.span {scaledRaw row00002_a row00002_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R031.datum101 ⟨6318, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00002_a row00002_b
    (Or.inl (by norm_num [row00002_a]))
    (certOfDatum Elkies28.K28R031.datum101 ⟨6318, by decide⟩)
  · change ¬ (63649 : ℤ) ∣ row00002_b
    norm_num [row00002_b]
  · change (row00002_a : ZMod 63649) + (row00002_b : ZMod 63649) * (58591 : ZMod 63649) = 0
    norm_num [row00002_a, row00002_b]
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
theorem row00002_15665_multiplicity : multiplicity (Elkies28.K28R078.datum048.primeIdeal)
    (Ideal.span {scaledRaw row00002_a row00002_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R078.datum048 ⟨15665, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00002_a row00002_b
    (Or.inl (by norm_num [row00002_a]))
    (certOfDatum Elkies28.K28R078.datum048 ⟨15665, by decide⟩)
  · change ¬ (170669 : ℤ) ∣ row00002_b
    norm_num [row00002_b]
  · change (row00002_a : ZMod 170669) + (row00002_b : ZMod 170669) * (147221 : ZMod 170669) = 0
    norm_num [row00002_a, row00002_b]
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
theorem row00002_56388_multiplicity : multiplicity (Elkies28.K28Z008.datum989.primeIdeal)
    (Ideal.span {scaledRaw row00002_a row00002_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z008.datum989 ⟨56406, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00002_a row00002_b
    (Or.inl (by norm_num [row00002_a]))
    (certOfDatum Elkies28.K28Z008.datum989 ⟨56406, by decide⟩)
  · change ¬ (700471 : ℤ) ∣ row00002_b
    norm_num [row00002_b]
  · change (row00002_a : ZMod 700471) + (row00002_b : ZMod 700471) * (609911 : ZMod 700471) = 0
    norm_num [row00002_a, row00002_b]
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
theorem row00002_63043_multiplicity : multiplicity (Elkies28.K28Z015.datum666.primeIdeal)
    (Ideal.span {scaledRaw row00002_a row00002_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z015.datum666 ⟨63083, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00002_a row00002_b
    (Or.inl (by norm_num [row00002_a]))
    (certOfDatum Elkies28.K28Z015.datum666 ⟨63083, by decide⟩)
  · change ¬ (790693 : ℤ) ∣ row00002_b
    norm_num [row00002_b]
  · change (row00002_a : ZMod 790693) + (row00002_b : ZMod 790693) * (204244 : ZMod 790693) = 0
    norm_num [row00002_a, row00002_b]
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
theorem row00002_70476_multiplicity : multiplicity (Elkies28.K28Z023.datum144.primeIdeal)
    (Ideal.span {scaledRaw row00002_a row00002_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z023.datum144 ⟨70561, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00002_a row00002_b
    (Or.inl (by norm_num [row00002_a]))
    (certOfDatum Elkies28.K28Z023.datum144 ⟨70561, by decide⟩)
  · change ¬ (891707 : ℤ) ∣ row00002_b
    norm_num [row00002_b]
  · change (row00002_a : ZMod 891707) + (row00002_b : ZMod 891707) * (791243 : ZMod 891707) = 0
    norm_num [row00002_a, row00002_b]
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

/-- Original 34, retained 34: p=109, rawRoot=97, actual exponent 1. -/
theorem row00003_00034_multiplicity : multiplicity (Elkies28.K28R000.datum019.primeIdeal)
    (Ideal.span {scaledRaw row00003_a row00003_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum019 ⟨34, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00003_a row00003_b
    (Or.inl (by norm_num [row00003_a]))
    (certOfDatum Elkies28.K28R000.datum019 ⟨34, by decide⟩)
  · change ¬ (109 : ℤ) ∣ row00003_b
    norm_num [row00003_b]
  · change (row00003_a : ZMod 109) + (row00003_b : ZMod 109) * (97 : ZMod 109) = 0
    norm_num [row00003_a, row00003_b]
  · rw [row00003_scaledNorm]
    change 109 ^ 1 ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num
  · rw [row00003_scaledNorm]
    change ¬ 109 ^ (1 + 1) ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00003_00034_pow_dvd : Elkies28.K28R000.datum019.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00003_a row00003_b} := by
  rw [← row00003_00034_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00003_00034_pow_mem : scaledRaw row00003_a row00003_b ∈
    Elkies28.K28R000.datum019.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00003_00034_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 109. -/
theorem row00003_00034_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨34, by decide⟩).asIdeal.absNorm = 109 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00003_ordinaryPrime_00034]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum019 ⟨34, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00003_00034_mem : scaledRaw row00003_a row00003_b ∈ Elkies28.K28R000.datum019.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00003_00034_pow_mem

/-- Original 68, retained 68: p=311, rawRoot=243, actual exponent 1. -/
theorem row00003_00068_multiplicity : multiplicity (Elkies28.K28R000.datum053.primeIdeal)
    (Ideal.span {scaledRaw row00003_a row00003_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum053 ⟨68, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00003_a row00003_b
    (Or.inl (by norm_num [row00003_a]))
    (certOfDatum Elkies28.K28R000.datum053 ⟨68, by decide⟩)
  · change ¬ (311 : ℤ) ∣ row00003_b
    norm_num [row00003_b]
  · change (row00003_a : ZMod 311) + (row00003_b : ZMod 311) * (243 : ZMod 311) = 0
    norm_num [row00003_a, row00003_b]
  · rw [row00003_scaledNorm]
    change 311 ^ 1 ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num
  · rw [row00003_scaledNorm]
    change ¬ 311 ^ (1 + 1) ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00003_00068_pow_dvd : Elkies28.K28R000.datum053.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00003_a row00003_b} := by
  rw [← row00003_00068_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00003_00068_pow_mem : scaledRaw row00003_a row00003_b ∈
    Elkies28.K28R000.datum053.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00003_00068_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 311. -/
theorem row00003_00068_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨68, by decide⟩).asIdeal.absNorm = 311 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00003_ordinaryPrime_00068]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum053 ⟨68, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00003_00068_mem : scaledRaw row00003_a row00003_b ∈ Elkies28.K28R000.datum053.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00003_00068_pow_mem

/-- Original 70, retained 70: p=331, rawRoot=193, actual exponent 1. -/
theorem row00003_00070_multiplicity : multiplicity (Elkies28.K28R000.datum055.primeIdeal)
    (Ideal.span {scaledRaw row00003_a row00003_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum055 ⟨70, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00003_a row00003_b
    (Or.inl (by norm_num [row00003_a]))
    (certOfDatum Elkies28.K28R000.datum055 ⟨70, by decide⟩)
  · change ¬ (331 : ℤ) ∣ row00003_b
    norm_num [row00003_b]
  · change (row00003_a : ZMod 331) + (row00003_b : ZMod 331) * (193 : ZMod 331) = 0
    norm_num [row00003_a, row00003_b]
  · rw [row00003_scaledNorm]
    change 331 ^ 1 ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num
  · rw [row00003_scaledNorm]
    change ¬ 331 ^ (1 + 1) ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00003_00070_pow_dvd : Elkies28.K28R000.datum055.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00003_a row00003_b} := by
  rw [← row00003_00070_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00003_00070_pow_mem : scaledRaw row00003_a row00003_b ∈
    Elkies28.K28R000.datum055.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00003_00070_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 331. -/
theorem row00003_00070_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨70, by decide⟩).asIdeal.absNorm = 331 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00003_ordinaryPrime_00070]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum055 ⟨70, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00003_00070_mem : scaledRaw row00003_a row00003_b ∈ Elkies28.K28R000.datum055.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00003_00070_pow_mem

/-- Original 1146, retained 1146: p=9349, rawRoot=4521, actual exponent 1. -/
theorem row00003_01146_multiplicity : multiplicity (Elkies28.K28R005.datum131.primeIdeal)
    (Ideal.span {scaledRaw row00003_a row00003_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R005.datum131 ⟨1146, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00003_a row00003_b
    (Or.inl (by norm_num [row00003_a]))
    (certOfDatum Elkies28.K28R005.datum131 ⟨1146, by decide⟩)
  · change ¬ (9349 : ℤ) ∣ row00003_b
    norm_num [row00003_b]
  · change (row00003_a : ZMod 9349) + (row00003_b : ZMod 9349) * (4521 : ZMod 9349) = 0
    norm_num [row00003_a, row00003_b]
  · rw [row00003_scaledNorm]
    change 9349 ^ 1 ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num
  · rw [row00003_scaledNorm]
    change ¬ 9349 ^ (1 + 1) ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00003_01146_pow_dvd : Elkies28.K28R005.datum131.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00003_a row00003_b} := by
  rw [← row00003_01146_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00003_01146_pow_mem : scaledRaw row00003_a row00003_b ∈
    Elkies28.K28R005.datum131.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00003_01146_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 9349. -/
theorem row00003_01146_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨1146, by decide⟩).asIdeal.absNorm = 9349 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00003_ordinaryPrime_01146]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R005.datum131 ⟨1146, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00003_01146_mem : scaledRaw row00003_a row00003_b ∈ Elkies28.K28R005.datum131.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00003_01146_pow_mem

/-- Original 2887, retained 2887: p=26501, rawRoot=13302, actual exponent 1. -/
theorem row00003_02887_multiplicity : multiplicity (Elkies28.K28R014.datum072.primeIdeal)
    (Ideal.span {scaledRaw row00003_a row00003_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R014.datum072 ⟨2887, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00003_a row00003_b
    (Or.inl (by norm_num [row00003_a]))
    (certOfDatum Elkies28.K28R014.datum072 ⟨2887, by decide⟩)
  · change ¬ (26501 : ℤ) ∣ row00003_b
    norm_num [row00003_b]
  · change (row00003_a : ZMod 26501) + (row00003_b : ZMod 26501) * (13302 : ZMod 26501) = 0
    norm_num [row00003_a, row00003_b]
  · rw [row00003_scaledNorm]
    change 26501 ^ 1 ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num
  · rw [row00003_scaledNorm]
    change ¬ 26501 ^ (1 + 1) ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00003_02887_pow_dvd : Elkies28.K28R014.datum072.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00003_a row00003_b} := by
  rw [← row00003_02887_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00003_02887_pow_mem : scaledRaw row00003_a row00003_b ∈
    Elkies28.K28R014.datum072.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00003_02887_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 26501. -/
theorem row00003_02887_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨2887, by decide⟩).asIdeal.absNorm = 26501 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00003_ordinaryPrime_02887]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R014.datum072 ⟨2887, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00003_02887_mem : scaledRaw row00003_a row00003_b ∈ Elkies28.K28R014.datum072.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00003_02887_pow_mem

/-- Original 2898, retained 2898: p=26641, rawRoot=12665, actual exponent 1. -/
theorem row00003_02898_multiplicity : multiplicity (Elkies28.K28R014.datum083.primeIdeal)
    (Ideal.span {scaledRaw row00003_a row00003_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R014.datum083 ⟨2898, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00003_a row00003_b
    (Or.inl (by norm_num [row00003_a]))
    (certOfDatum Elkies28.K28R014.datum083 ⟨2898, by decide⟩)
  · change ¬ (26641 : ℤ) ∣ row00003_b
    norm_num [row00003_b]
  · change (row00003_a : ZMod 26641) + (row00003_b : ZMod 26641) * (12665 : ZMod 26641) = 0
    norm_num [row00003_a, row00003_b]
  · rw [row00003_scaledNorm]
    change 26641 ^ 1 ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num
  · rw [row00003_scaledNorm]
    change ¬ 26641 ^ (1 + 1) ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00003_02898_pow_dvd : Elkies28.K28R014.datum083.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00003_a row00003_b} := by
  rw [← row00003_02898_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00003_02898_pow_mem : scaledRaw row00003_a row00003_b ∈
    Elkies28.K28R014.datum083.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00003_02898_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 26641. -/
theorem row00003_02898_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨2898, by decide⟩).asIdeal.absNorm = 26641 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00003_ordinaryPrime_02898]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R014.datum083 ⟨2898, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00003_02898_mem : scaledRaw row00003_a row00003_b ∈ Elkies28.K28R014.datum083.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00003_02898_pow_mem

/-- Original 3440, retained 3440: p=32507, rawRoot=23880, actual exponent 1. -/
theorem row00003_03440_multiplicity : multiplicity (Elkies28.K28R017.datum025.primeIdeal)
    (Ideal.span {scaledRaw row00003_a row00003_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R017.datum025 ⟨3440, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00003_a row00003_b
    (Or.inl (by norm_num [row00003_a]))
    (certOfDatum Elkies28.K28R017.datum025 ⟨3440, by decide⟩)
  · change ¬ (32507 : ℤ) ∣ row00003_b
    norm_num [row00003_b]
  · change (row00003_a : ZMod 32507) + (row00003_b : ZMod 32507) * (23880 : ZMod 32507) = 0
    norm_num [row00003_a, row00003_b]
  · rw [row00003_scaledNorm]
    change 32507 ^ 1 ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num
  · rw [row00003_scaledNorm]
    change ¬ 32507 ^ (1 + 1) ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00003_03440_pow_dvd : Elkies28.K28R017.datum025.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00003_a row00003_b} := by
  rw [← row00003_03440_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00003_03440_pow_mem : scaledRaw row00003_a row00003_b ∈
    Elkies28.K28R017.datum025.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00003_03440_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 32507. -/
theorem row00003_03440_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨3440, by decide⟩).asIdeal.absNorm = 32507 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00003_ordinaryPrime_03440]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R017.datum025 ⟨3440, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00003_03440_mem : scaledRaw row00003_a row00003_b ∈ Elkies28.K28R017.datum025.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00003_03440_pow_mem

/-- Original 7785, retained 7785: p=79147, rawRoot=1789, actual exponent 1. -/
theorem row00003_07785_multiplicity : multiplicity (Elkies28.K28R038.datum168.primeIdeal)
    (Ideal.span {scaledRaw row00003_a row00003_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R038.datum168 ⟨7785, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00003_a row00003_b
    (Or.inl (by norm_num [row00003_a]))
    (certOfDatum Elkies28.K28R038.datum168 ⟨7785, by decide⟩)
  · change ¬ (79147 : ℤ) ∣ row00003_b
    norm_num [row00003_b]
  · change (row00003_a : ZMod 79147) + (row00003_b : ZMod 79147) * (1789 : ZMod 79147) = 0
    norm_num [row00003_a, row00003_b]
  · rw [row00003_scaledNorm]
    change 79147 ^ 1 ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num
  · rw [row00003_scaledNorm]
    change ¬ 79147 ^ (1 + 1) ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00003_07785_pow_dvd : Elkies28.K28R038.datum168.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00003_a row00003_b} := by
  rw [← row00003_07785_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00003_07785_pow_mem : scaledRaw row00003_a row00003_b ∈
    Elkies28.K28R038.datum168.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00003_07785_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 79147. -/
theorem row00003_07785_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨7785, by decide⟩).asIdeal.absNorm = 79147 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00003_ordinaryPrime_07785]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R038.datum168 ⟨7785, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00003_07785_mem : scaledRaw row00003_a row00003_b ∈ Elkies28.K28R038.datum168.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00003_07785_pow_mem

/-- Original 31292, retained 31292: p=367163, rawRoot=39860, actual exponent 1. -/
theorem row00003_31292_multiplicity : multiplicity (Elkies28.K28Q034.datum275.primeIdeal)
    (Ideal.span {scaledRaw row00003_a row00003_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q034.datum275 ⟨31292, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00003_a row00003_b
    (Or.inl (by norm_num [row00003_a]))
    (certOfDatum Elkies28.K28Q034.datum275 ⟨31292, by decide⟩)
  · change ¬ (367163 : ℤ) ∣ row00003_b
    norm_num [row00003_b]
  · change (row00003_a : ZMod 367163) + (row00003_b : ZMod 367163) * (39860 : ZMod 367163) = 0
    norm_num [row00003_a, row00003_b]
  · rw [row00003_scaledNorm]
    change 367163 ^ 1 ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num
  · rw [row00003_scaledNorm]
    change ¬ 367163 ^ (1 + 1) ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00003_31292_pow_dvd : Elkies28.K28Q034.datum275.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00003_a row00003_b} := by
  rw [← row00003_31292_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00003_31292_pow_mem : scaledRaw row00003_a row00003_b ∈
    Elkies28.K28Q034.datum275.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00003_31292_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 367163. -/
theorem row00003_31292_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨31292, by decide⟩).asIdeal.absNorm = 367163 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00003_ordinaryPrime_31292]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q034.datum275 ⟨31292, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00003_31292_mem : scaledRaw row00003_a row00003_b ∈ Elkies28.K28Q034.datum275.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00003_31292_pow_mem

/-- Original 49638, retained 49631: p=608527, rawRoot=547731, actual exponent 1. -/
theorem row00003_49631_multiplicity : multiplicity (Elkies28.K28Z002.datum221.primeIdeal)
    (Ideal.span {scaledRaw row00003_a row00003_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z002.datum221 ⟨49638, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00003_a row00003_b
    (Or.inl (by norm_num [row00003_a]))
    (certOfDatum Elkies28.K28Z002.datum221 ⟨49638, by decide⟩)
  · change ¬ (608527 : ℤ) ∣ row00003_b
    norm_num [row00003_b]
  · change (row00003_a : ZMod 608527) + (row00003_b : ZMod 608527) * (547731 : ZMod 608527) = 0
    norm_num [row00003_a, row00003_b]
  · rw [row00003_scaledNorm]
    change 608527 ^ 1 ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num
  · rw [row00003_scaledNorm]
    change ¬ 608527 ^ (1 + 1) ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00003_49631_pow_dvd : Elkies28.K28Z002.datum221.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00003_a row00003_b} := by
  rw [← row00003_49631_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00003_49631_pow_mem : scaledRaw row00003_a row00003_b ∈
    Elkies28.K28Z002.datum221.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00003_49631_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 608527. -/
theorem row00003_49631_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨49631, by decide⟩).asIdeal.absNorm = 608527 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00003_ordinaryPrime_49631]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z002.datum221 ⟨49638, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00003_49631_mem : scaledRaw row00003_a row00003_b ∈ Elkies28.K28Z002.datum221.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00003_49631_pow_mem

/-- Original 62593, retained 62554: p=784451, rawRoot=290714, actual exponent 1. -/
theorem row00003_62554_multiplicity : multiplicity (Elkies28.K28Z015.datum176.primeIdeal)
    (Ideal.span {scaledRaw row00003_a row00003_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z015.datum176 ⟨62593, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00003_a row00003_b
    (Or.inl (by norm_num [row00003_a]))
    (certOfDatum Elkies28.K28Z015.datum176 ⟨62593, by decide⟩)
  · change ¬ (784451 : ℤ) ∣ row00003_b
    norm_num [row00003_b]
  · change (row00003_a : ZMod 784451) + (row00003_b : ZMod 784451) * (290714 : ZMod 784451) = 0
    norm_num [row00003_a, row00003_b]
  · rw [row00003_scaledNorm]
    change 784451 ^ 1 ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num
  · rw [row00003_scaledNorm]
    change ¬ 784451 ^ (1 + 1) ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00003_62554_pow_dvd : Elkies28.K28Z015.datum176.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00003_a row00003_b} := by
  rw [← row00003_62554_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00003_62554_pow_mem : scaledRaw row00003_a row00003_b ∈
    Elkies28.K28Z015.datum176.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00003_62554_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 784451. -/
theorem row00003_62554_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨62554, by decide⟩).asIdeal.absNorm = 784451 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00003_ordinaryPrime_62554]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z015.datum176 ⟨62593, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00003_62554_mem : scaledRaw row00003_a row00003_b ∈ Elkies28.K28Z015.datum176.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00003_62554_pow_mem

/-- Original 62750, retained 62711: p=786151, rawRoot=755903, actual exponent 1. -/
theorem row00003_62711_multiplicity : multiplicity (Elkies28.K28Z015.datum333.primeIdeal)
    (Ideal.span {scaledRaw row00003_a row00003_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z015.datum333 ⟨62750, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00003_a row00003_b
    (Or.inl (by norm_num [row00003_a]))
    (certOfDatum Elkies28.K28Z015.datum333 ⟨62750, by decide⟩)
  · change ¬ (786151 : ℤ) ∣ row00003_b
    norm_num [row00003_b]
  · change (row00003_a : ZMod 786151) + (row00003_b : ZMod 786151) * (755903 : ZMod 786151) = 0
    norm_num [row00003_a, row00003_b]
  · rw [row00003_scaledNorm]
    change 786151 ^ 1 ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num
  · rw [row00003_scaledNorm]
    change ¬ 786151 ^ (1 + 1) ∣ ((-16142833002059500962070014253304161581483516161438125194183407938496222822400000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00003_62711_pow_dvd : Elkies28.K28Z015.datum333.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00003_a row00003_b} := by
  rw [← row00003_62711_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00003_62711_pow_mem : scaledRaw row00003_a row00003_b ∈
    Elkies28.K28Z015.datum333.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00003_62711_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 786151. -/
theorem row00003_62711_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨62711, by decide⟩).asIdeal.absNorm = 786151 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00003_ordinaryPrime_62711]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z015.datum333 ⟨62750, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00003_62711_mem : scaledRaw row00003_a row00003_b ∈ Elkies28.K28Z015.datum333.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00003_62711_pow_mem

end
end Elkies28.NonScalar.GeneratedPilotValuations.Rows000004
