-- Generated independently by scripts/non-scalar/generate_pilot_valuations.py; do not edit.
-- Generic RawKummer certificates for ordinary entries in actual signed rows 6 through 6.
-- Actual b and actual norm valuation are used; no TSV-derived membership assumption is made.
import NonScalar.GeneratedLookup.Pilot000020
import NonScalar.PrimeBridge
import NonScalar.RawArithmetic
import RawKummer

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.GeneratedPilotValuations.Rows006007

noncomputable section

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open Elkies28.K28CompactRoot Elkies28.K28RowSixteen
open Elkies28.NonScalar.PrimeBridge Elkies28.NonScalar.RawArithmetic

/-- Actual coefficients of RelationInput row 6; s = a*c1-b*k. -/
def row00006_a : ℤ := (-14791498826392)
def row00006_b : ℤ := 1

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -4383515852363364608114785249). -/
theorem row00006_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00006_a row00006_b) = (-9577965643189893443692040777483536198562235107891618821470378469492104855552000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00006_a, row00006_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Original 91, retained 91: p=433, rawRoot=316, actual exponent 1. -/
theorem row00006_00091_multiplicity : multiplicity (Elkies28.K28R000.datum076.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00006_a row00006_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum076 ⟨91, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00006_a row00006_b
    (Or.inl (by norm_num [row00006_a]))
    (certOfDatum Elkies28.K28R000.datum076 ⟨91, by decide⟩)
  · change ¬ (433 : ℤ) ∣ row00006_b
    norm_num [row00006_b]
  · change (row00006_a : ZMod 433) + (row00006_b : ZMod 433) * (316 : ZMod 433) = 0
    norm_num [row00006_a, row00006_b]
    decide +kernel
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
theorem row00006_00544_multiplicity : multiplicity (Elkies28.K28R002.datum129.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00006_a row00006_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R002.datum129 ⟨544, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00006_a row00006_b
    (Or.inl (by norm_num [row00006_a]))
    (certOfDatum Elkies28.K28R002.datum129 ⟨544, by decide⟩)
  · change ¬ (4021 : ℤ) ∣ row00006_b
    norm_num [row00006_b]
  · change (row00006_a : ZMod 4021) + (row00006_b : ZMod 4021) * (3058 : ZMod 4021) = 0
    norm_num [row00006_a, row00006_b]
    decide +kernel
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
theorem row00006_00545_multiplicity : multiplicity (Elkies28.K28R002.datum130.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00006_a row00006_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R002.datum130 ⟨545, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00006_a row00006_b
    (Or.inl (by norm_num [row00006_a]))
    (certOfDatum Elkies28.K28R002.datum130 ⟨545, by decide⟩)
  · change ¬ (4027 : ℤ) ∣ row00006_b
    norm_num [row00006_b]
  · change (row00006_a : ZMod 4027) + (row00006_b : ZMod 4027) * (403 : ZMod 4027) = 0
    norm_num [row00006_a, row00006_b]
    decide +kernel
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
theorem row00006_00785_multiplicity : multiplicity (Elkies28.K28R003.datum170.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00006_a row00006_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum170 ⟨785, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00006_a row00006_b
    (Or.inl (by norm_num [row00006_a]))
    (certOfDatum Elkies28.K28R003.datum170 ⟨785, by decide⟩)
  · change ¬ (6091 : ℤ) ∣ row00006_b
    norm_num [row00006_b]
  · change (row00006_a : ZMod 6091) + (row00006_b : ZMod 6091) * (866 : ZMod 6091) = 0
    norm_num [row00006_a, row00006_b]
    decide +kernel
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
theorem row00006_00900_multiplicity : multiplicity (Elkies28.K28R004.datum085.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00006_a row00006_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R004.datum085 ⟨900, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00006_a row00006_b
    (Or.inl (by norm_num [row00006_a]))
    (certOfDatum Elkies28.K28R004.datum085 ⟨900, by decide⟩)
  · change ¬ (6947 : ℤ) ∣ row00006_b
    norm_num [row00006_b]
  · change (row00006_a : ZMod 6947) + (row00006_b : ZMod 6947) * (1656 : ZMod 6947) = 0
    norm_num [row00006_a, row00006_b]
    decide +kernel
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
theorem row00006_01229_multiplicity : multiplicity (Elkies28.K28R006.datum014.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00006_a row00006_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R006.datum014 ⟨1229, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00006_a row00006_b
    (Or.inl (by norm_num [row00006_a]))
    (certOfDatum Elkies28.K28R006.datum014 ⟨1229, by decide⟩)
  · change ¬ (10103 : ℤ) ∣ row00006_b
    norm_num [row00006_b]
  · change (row00006_a : ZMod 10103) + (row00006_b : ZMod 10103) * (306 : ZMod 10103) = 0
    norm_num [row00006_a, row00006_b]
    decide +kernel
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
theorem row00006_03342_multiplicity : multiplicity (Elkies28.K28R016.datum127.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00006_a row00006_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R016.datum127 ⟨3342, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00006_a row00006_b
    (Or.inl (by norm_num [row00006_a]))
    (certOfDatum Elkies28.K28R016.datum127 ⟨3342, by decide⟩)
  · change ¬ (31481 : ℤ) ∣ row00006_b
    norm_num [row00006_b]
  · change (row00006_a : ZMod 31481) + (row00006_b : ZMod 31481) * (24997 : ZMod 31481) = 0
    norm_num [row00006_a, row00006_b]
    decide +kernel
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
theorem row00006_03383_multiplicity : multiplicity (Elkies28.K28R016.datum168.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00006_a row00006_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R016.datum168 ⟨3383, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00006_a row00006_b
    (Or.inl (by norm_num [row00006_a]))
    (certOfDatum Elkies28.K28R016.datum168 ⟨3383, by decide⟩)
  · change ¬ (31891 : ℤ) ∣ row00006_b
    norm_num [row00006_b]
  · change (row00006_a : ZMod 31891) + (row00006_b : ZMod 31891) * (14737 : ZMod 31891) = 0
    norm_num [row00006_a, row00006_b]
    decide +kernel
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
theorem row00006_23912_multiplicity : multiplicity (Elkies28.K28Q016.datum095.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00006_a row00006_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q016.datum095 ⟨23912, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00006_a row00006_b
    (Or.inl (by norm_num [row00006_a]))
    (certOfDatum Elkies28.K28Q016.datum095 ⟨23912, by decide⟩)
  · change ¬ (273067 : ℤ) ∣ row00006_b
    norm_num [row00006_b]
  · change (row00006_a : ZMod 273067) + (row00006_b : ZMod 273067) * (109052 : ZMod 273067) = 0
    norm_num [row00006_a, row00006_b]
    decide +kernel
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
theorem row00006_38142_multiplicity : multiplicity (Elkies28.K28Q051.datum325.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00006_a row00006_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q051.datum325 ⟨38142, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00006_a row00006_b
    (Or.inl (by norm_num [row00006_a]))
    (certOfDatum Elkies28.K28Q051.datum325 ⟨38142, by decide⟩)
  · change ¬ (456877 : ℤ) ∣ row00006_b
    norm_num [row00006_b]
  · change (row00006_a : ZMod 456877) + (row00006_b : ZMod 456877) * (412805 : ZMod 456877) = 0
    norm_num [row00006_a, row00006_b]
    decide +kernel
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
theorem row00006_69028_multiplicity : multiplicity (Elkies28.K28Z021.datum689.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00006_a row00006_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z021.datum689 ⟨69106, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00006_a row00006_b
    (Or.inl (by norm_num [row00006_a]))
    (certOfDatum Elkies28.K28Z021.datum689 ⟨69106, by decide⟩)
  · change ¬ (872203 : ℤ) ∣ row00006_b
    norm_num [row00006_b]
  · change (row00006_a : ZMod 872203) + (row00006_b : ZMod 872203) * (34052 : ZMod 872203) = 0
    norm_num [row00006_a, row00006_b]
    decide +kernel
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
theorem row00006_91724_multiplicity : multiplicity (Elkies28.K28Z044.datum603.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00006_a row00006_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z044.datum603 ⟨92020, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00006_a row00006_b
    (Or.inl (by norm_num [row00006_a]))
    (certOfDatum Elkies28.K28Z044.datum603 ⟨92020, by decide⟩)
  · change ¬ (1189339 : ℤ) ∣ row00006_b
    norm_num [row00006_b]
  · change (row00006_a : ZMod 1189339) + (row00006_b : ZMod 1189339) * (100871 : ZMod 1189339) = 0
    norm_num [row00006_a, row00006_b]
    decide +kernel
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

end
end Elkies28.NonScalar.GeneratedPilotValuations.Rows006007
