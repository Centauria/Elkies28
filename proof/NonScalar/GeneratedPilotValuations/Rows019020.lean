-- Generated independently by scripts/non-scalar/generate_pilot_valuations.py; do not edit.
-- Generic RawKummer certificates for ordinary entries in actual signed rows 19 through 19.
-- Actual b and actual norm valuation are used; no TSV-derived membership assumption is made.
import NonScalar.GeneratedLookup.Pilot000020
import NonScalar.PrimeBridge
import NonScalar.RawArithmetic
import RawKummer

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.GeneratedPilotValuations.Rows019020

noncomputable section

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open Elkies28.K28CompactRoot Elkies28.K28RowSixteen
open Elkies28.NonScalar.PrimeBridge Elkies28.NonScalar.RawArithmetic

/-- Actual coefficients of RelationInput row 19; s = a*c1-b*k. -/
def row00019_a : ℤ := (-14787143490456)
def row00019_b : ℤ := 5

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -18129308378120662069793254245). -/
theorem row00019_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00019_a row00019_b) = (-5826540048697014006916453441237691279327786704205305179831834475032102666240000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00019_a, row00019_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Original 15, retained 15: p=29, rawRoot=11, actual exponent 1. -/
theorem row00019_00015_multiplicity : multiplicity (Elkies28.K28R000.datum000.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00019_a row00019_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum000 ⟨15, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00019_a row00019_b
    (Or.inl (by norm_num [row00019_a]))
    (certOfDatum Elkies28.K28R000.datum000 ⟨15, by decide⟩)
  · change ¬ (29 : ℤ) ∣ row00019_b
    norm_num [row00019_b]
  · change (row00019_a : ZMod 29) + (row00019_b : ZMod 29) * (11 : ZMod 29) = 0
    norm_num [row00019_a, row00019_b]
    decide +kernel
  · rw [row00019_scaledNorm]
    change 29 ^ 1 ∣ ((-5826540048697014006916453441237691279327786704205305179831834475032102666240000000) : ℤ).natAbs
    norm_num
  · rw [row00019_scaledNorm]
    change ¬ 29 ^ (1 + 1) ∣ ((-5826540048697014006916453441237691279327786704205305179831834475032102666240000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00019_00015_pow_dvd : Elkies28.K28R000.datum000.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00019_a row00019_b} := by
  rw [← row00019_00015_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00019_00015_pow_mem : scaledRaw row00019_a row00019_b ∈
    Elkies28.K28R000.datum000.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00019_00015_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 29. -/
theorem row00019_00015_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨15, by decide⟩).asIdeal.absNorm = 29 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00019_ordinaryPrime_00015]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum000 ⟨15, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00019_00015_mem : scaledRaw row00019_a row00019_b ∈ Elkies28.K28R000.datum000.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00019_00015_pow_mem

/-- Original 32, retained 32: p=107, rawRoot=33, actual exponent 1. -/
theorem row00019_00032_multiplicity : multiplicity (Elkies28.K28R000.datum017.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00019_a row00019_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum017 ⟨32, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00019_a row00019_b
    (Or.inl (by norm_num [row00019_a]))
    (certOfDatum Elkies28.K28R000.datum017 ⟨32, by decide⟩)
  · change ¬ (107 : ℤ) ∣ row00019_b
    norm_num [row00019_b]
  · change (row00019_a : ZMod 107) + (row00019_b : ZMod 107) * (33 : ZMod 107) = 0
    norm_num [row00019_a, row00019_b]
    decide +kernel
  · rw [row00019_scaledNorm]
    change 107 ^ 1 ∣ ((-5826540048697014006916453441237691279327786704205305179831834475032102666240000000) : ℤ).natAbs
    norm_num
  · rw [row00019_scaledNorm]
    change ¬ 107 ^ (1 + 1) ∣ ((-5826540048697014006916453441237691279327786704205305179831834475032102666240000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00019_00032_pow_dvd : Elkies28.K28R000.datum017.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00019_a row00019_b} := by
  rw [← row00019_00032_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00019_00032_pow_mem : scaledRaw row00019_a row00019_b ∈
    Elkies28.K28R000.datum017.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00019_00032_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 107. -/
theorem row00019_00032_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨32, by decide⟩).asIdeal.absNorm = 107 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00019_ordinaryPrime_00032]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum017 ⟨32, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00019_00032_mem : scaledRaw row00019_a row00019_b ∈ Elkies28.K28R000.datum017.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00019_00032_pow_mem

/-- Original 151, retained 151: p=773, rawRoot=324, actual exponent 1. -/
theorem row00019_00151_multiplicity : multiplicity (Elkies28.K28R000.datum136.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00019_a row00019_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum136 ⟨151, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00019_a row00019_b
    (Or.inl (by norm_num [row00019_a]))
    (certOfDatum Elkies28.K28R000.datum136 ⟨151, by decide⟩)
  · change ¬ (773 : ℤ) ∣ row00019_b
    norm_num [row00019_b]
  · change (row00019_a : ZMod 773) + (row00019_b : ZMod 773) * (324 : ZMod 773) = 0
    norm_num [row00019_a, row00019_b]
    decide +kernel
  · rw [row00019_scaledNorm]
    change 773 ^ 1 ∣ ((-5826540048697014006916453441237691279327786704205305179831834475032102666240000000) : ℤ).natAbs
    norm_num
  · rw [row00019_scaledNorm]
    change ¬ 773 ^ (1 + 1) ∣ ((-5826540048697014006916453441237691279327786704205305179831834475032102666240000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00019_00151_pow_dvd : Elkies28.K28R000.datum136.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00019_a row00019_b} := by
  rw [← row00019_00151_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00019_00151_pow_mem : scaledRaw row00019_a row00019_b ∈
    Elkies28.K28R000.datum136.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00019_00151_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 773. -/
theorem row00019_00151_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨151, by decide⟩).asIdeal.absNorm = 773 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00019_ordinaryPrime_00151]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum136 ⟨151, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00019_00151_mem : scaledRaw row00019_a row00019_b ∈ Elkies28.K28R000.datum136.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00019_00151_pow_mem

/-- Original 539, retained 539: p=3989, rawRoot=3032, actual exponent 1. -/
theorem row00019_00539_multiplicity : multiplicity (Elkies28.K28R002.datum124.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00019_a row00019_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R002.datum124 ⟨539, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00019_a row00019_b
    (Or.inl (by norm_num [row00019_a]))
    (certOfDatum Elkies28.K28R002.datum124 ⟨539, by decide⟩)
  · change ¬ (3989 : ℤ) ∣ row00019_b
    norm_num [row00019_b]
  · change (row00019_a : ZMod 3989) + (row00019_b : ZMod 3989) * (3032 : ZMod 3989) = 0
    norm_num [row00019_a, row00019_b]
    decide +kernel
  · rw [row00019_scaledNorm]
    change 3989 ^ 1 ∣ ((-5826540048697014006916453441237691279327786704205305179831834475032102666240000000) : ℤ).natAbs
    norm_num
  · rw [row00019_scaledNorm]
    change ¬ 3989 ^ (1 + 1) ∣ ((-5826540048697014006916453441237691279327786704205305179831834475032102666240000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00019_00539_pow_dvd : Elkies28.K28R002.datum124.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00019_a row00019_b} := by
  rw [← row00019_00539_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00019_00539_pow_mem : scaledRaw row00019_a row00019_b ∈
    Elkies28.K28R002.datum124.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00019_00539_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 3989. -/
theorem row00019_00539_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨539, by decide⟩).asIdeal.absNorm = 3989 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00019_ordinaryPrime_00539]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R002.datum124 ⟨539, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00019_00539_mem : scaledRaw row00019_a row00019_b ∈ Elkies28.K28R002.datum124.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00019_00539_pow_mem

/-- Original 4697, retained 4697: p=46381, rawRoot=20158, actual exponent 1. -/
theorem row00019_04697_multiplicity : multiplicity (Elkies28.K28R023.datum082.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00019_a row00019_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R023.datum082 ⟨4697, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00019_a row00019_b
    (Or.inl (by norm_num [row00019_a]))
    (certOfDatum Elkies28.K28R023.datum082 ⟨4697, by decide⟩)
  · change ¬ (46381 : ℤ) ∣ row00019_b
    norm_num [row00019_b]
  · change (row00019_a : ZMod 46381) + (row00019_b : ZMod 46381) * (20158 : ZMod 46381) = 0
    norm_num [row00019_a, row00019_b]
    decide +kernel
  · rw [row00019_scaledNorm]
    change 46381 ^ 1 ∣ ((-5826540048697014006916453441237691279327786704205305179831834475032102666240000000) : ℤ).natAbs
    norm_num
  · rw [row00019_scaledNorm]
    change ¬ 46381 ^ (1 + 1) ∣ ((-5826540048697014006916453441237691279327786704205305179831834475032102666240000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00019_04697_pow_dvd : Elkies28.K28R023.datum082.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00019_a row00019_b} := by
  rw [← row00019_04697_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00019_04697_pow_mem : scaledRaw row00019_a row00019_b ∈
    Elkies28.K28R023.datum082.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00019_04697_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 46381. -/
theorem row00019_04697_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨4697, by decide⟩).asIdeal.absNorm = 46381 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00019_ordinaryPrime_04697]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R023.datum082 ⟨4697, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00019_04697_mem : scaledRaw row00019_a row00019_b ∈ Elkies28.K28R023.datum082.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00019_04697_pow_mem

/-- Original 6423, retained 6423: p=64627, rawRoot=4934, actual exponent 1. -/
theorem row00019_06423_multiplicity : multiplicity (Elkies28.K28R032.datum006.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00019_a row00019_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R032.datum006 ⟨6423, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00019_a row00019_b
    (Or.inl (by norm_num [row00019_a]))
    (certOfDatum Elkies28.K28R032.datum006 ⟨6423, by decide⟩)
  · change ¬ (64627 : ℤ) ∣ row00019_b
    norm_num [row00019_b]
  · change (row00019_a : ZMod 64627) + (row00019_b : ZMod 64627) * (4934 : ZMod 64627) = 0
    norm_num [row00019_a, row00019_b]
    decide +kernel
  · rw [row00019_scaledNorm]
    change 64627 ^ 1 ∣ ((-5826540048697014006916453441237691279327786704205305179831834475032102666240000000) : ℤ).natAbs
    norm_num
  · rw [row00019_scaledNorm]
    change ¬ 64627 ^ (1 + 1) ∣ ((-5826540048697014006916453441237691279327786704205305179831834475032102666240000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00019_06423_pow_dvd : Elkies28.K28R032.datum006.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00019_a row00019_b} := by
  rw [← row00019_06423_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00019_06423_pow_mem : scaledRaw row00019_a row00019_b ∈
    Elkies28.K28R032.datum006.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00019_06423_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 64627. -/
theorem row00019_06423_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨6423, by decide⟩).asIdeal.absNorm = 64627 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00019_ordinaryPrime_06423]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R032.datum006 ⟨6423, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00019_06423_mem : scaledRaw row00019_a row00019_b ∈ Elkies28.K28R032.datum006.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00019_06423_pow_mem

/-- Original 11115, retained 11115: p=117721, rawRoot=39313, actual exponent 1. -/
theorem row00019_11115_multiplicity : multiplicity (Elkies28.K28R055.datum098.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00019_a row00019_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R055.datum098 ⟨11115, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00019_a row00019_b
    (Or.inl (by norm_num [row00019_a]))
    (certOfDatum Elkies28.K28R055.datum098 ⟨11115, by decide⟩)
  · change ¬ (117721 : ℤ) ∣ row00019_b
    norm_num [row00019_b]
  · change (row00019_a : ZMod 117721) + (row00019_b : ZMod 117721) * (39313 : ZMod 117721) = 0
    norm_num [row00019_a, row00019_b]
    decide +kernel
  · rw [row00019_scaledNorm]
    change 117721 ^ 1 ∣ ((-5826540048697014006916453441237691279327786704205305179831834475032102666240000000) : ℤ).natAbs
    norm_num
  · rw [row00019_scaledNorm]
    change ¬ 117721 ^ (1 + 1) ∣ ((-5826540048697014006916453441237691279327786704205305179831834475032102666240000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00019_11115_pow_dvd : Elkies28.K28R055.datum098.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00019_a row00019_b} := by
  rw [← row00019_11115_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00019_11115_pow_mem : scaledRaw row00019_a row00019_b ∈
    Elkies28.K28R055.datum098.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00019_11115_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 117721. -/
theorem row00019_11115_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨11115, by decide⟩).asIdeal.absNorm = 117721 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00019_ordinaryPrime_11115]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R055.datum098 ⟨11115, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00019_11115_mem : scaledRaw row00019_a row00019_b ∈ Elkies28.K28R055.datum098.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00019_11115_pow_mem

/-- Original 19461, retained 19461: p=218077, rawRoot=11753, actual exponent 1. -/
theorem row00019_19461_multiplicity : multiplicity (Elkies28.K28Q005.datum044.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00019_a row00019_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q005.datum044 ⟨19461, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00019_a row00019_b
    (Or.inl (by norm_num [row00019_a]))
    (certOfDatum Elkies28.K28Q005.datum044 ⟨19461, by decide⟩)
  · change ¬ (218077 : ℤ) ∣ row00019_b
    norm_num [row00019_b]
  · change (row00019_a : ZMod 218077) + (row00019_b : ZMod 218077) * (11753 : ZMod 218077) = 0
    norm_num [row00019_a, row00019_b]
    decide +kernel
  · rw [row00019_scaledNorm]
    change 218077 ^ 1 ∣ ((-5826540048697014006916453441237691279327786704205305179831834475032102666240000000) : ℤ).natAbs
    norm_num
  · rw [row00019_scaledNorm]
    change ¬ 218077 ^ (1 + 1) ∣ ((-5826540048697014006916453441237691279327786704205305179831834475032102666240000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00019_19461_pow_dvd : Elkies28.K28Q005.datum044.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00019_a row00019_b} := by
  rw [← row00019_19461_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00019_19461_pow_mem : scaledRaw row00019_a row00019_b ∈
    Elkies28.K28Q005.datum044.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00019_19461_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 218077. -/
theorem row00019_19461_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨19461, by decide⟩).asIdeal.absNorm = 218077 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00019_ordinaryPrime_19461]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q005.datum044 ⟨19461, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00019_19461_mem : scaledRaw row00019_a row00019_b ∈ Elkies28.K28Q005.datum044.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00019_19461_pow_mem

/-- Original 26673, retained 26673: p=308569, rawRoot=93190, actual exponent 1. -/
theorem row00019_26673_multiplicity : multiplicity (Elkies28.K28Q023.datum056.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00019_a row00019_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q023.datum056 ⟨26673, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00019_a row00019_b
    (Or.inl (by norm_num [row00019_a]))
    (certOfDatum Elkies28.K28Q023.datum056 ⟨26673, by decide⟩)
  · change ¬ (308569 : ℤ) ∣ row00019_b
    norm_num [row00019_b]
  · change (row00019_a : ZMod 308569) + (row00019_b : ZMod 308569) * (93190 : ZMod 308569) = 0
    norm_num [row00019_a, row00019_b]
    decide +kernel
  · rw [row00019_scaledNorm]
    change 308569 ^ 1 ∣ ((-5826540048697014006916453441237691279327786704205305179831834475032102666240000000) : ℤ).natAbs
    norm_num
  · rw [row00019_scaledNorm]
    change ¬ 308569 ^ (1 + 1) ∣ ((-5826540048697014006916453441237691279327786704205305179831834475032102666240000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00019_26673_pow_dvd : Elkies28.K28Q023.datum056.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00019_a row00019_b} := by
  rw [← row00019_26673_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00019_26673_pow_mem : scaledRaw row00019_a row00019_b ∈
    Elkies28.K28Q023.datum056.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00019_26673_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 308569. -/
theorem row00019_26673_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨26673, by decide⟩).asIdeal.absNorm = 308569 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00019_ordinaryPrime_26673]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q023.datum056 ⟨26673, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00019_26673_mem : scaledRaw row00019_a row00019_b ∈ Elkies28.K28Q023.datum056.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00019_26673_pow_mem

/-- Original 32948, retained 32948: p=389569, rawRoot=129745, actual exponent 1. -/
theorem row00019_32948_multiplicity : multiplicity (Elkies28.K28Q038.datum331.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00019_a row00019_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q038.datum331 ⟨32948, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00019_a row00019_b
    (Or.inl (by norm_num [row00019_a]))
    (certOfDatum Elkies28.K28Q038.datum331 ⟨32948, by decide⟩)
  · change ¬ (389569 : ℤ) ∣ row00019_b
    norm_num [row00019_b]
  · change (row00019_a : ZMod 389569) + (row00019_b : ZMod 389569) * (129745 : ZMod 389569) = 0
    norm_num [row00019_a, row00019_b]
    decide +kernel
  · rw [row00019_scaledNorm]
    change 389569 ^ 1 ∣ ((-5826540048697014006916453441237691279327786704205305179831834475032102666240000000) : ℤ).natAbs
    norm_num
  · rw [row00019_scaledNorm]
    change ¬ 389569 ^ (1 + 1) ∣ ((-5826540048697014006916453441237691279327786704205305179831834475032102666240000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00019_32948_pow_dvd : Elkies28.K28Q038.datum331.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00019_a row00019_b} := by
  rw [← row00019_32948_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00019_32948_pow_mem : scaledRaw row00019_a row00019_b ∈
    Elkies28.K28Q038.datum331.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00019_32948_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 389569. -/
theorem row00019_32948_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨32948, by decide⟩).asIdeal.absNorm = 389569 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00019_ordinaryPrime_32948]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q038.datum331 ⟨32948, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00019_32948_mem : scaledRaw row00019_a row00019_b ∈ Elkies28.K28Q038.datum331.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00019_32948_pow_mem

/-- Original 55119, retained 55104: p=683489, rawRoot=638327, actual exponent 1. -/
theorem row00019_55104_multiplicity : multiplicity (Elkies28.K28Z007.datum702.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00019_a row00019_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z007.datum702 ⟨55119, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00019_a row00019_b
    (Or.inl (by norm_num [row00019_a]))
    (certOfDatum Elkies28.K28Z007.datum702 ⟨55119, by decide⟩)
  · change ¬ (683489 : ℤ) ∣ row00019_b
    norm_num [row00019_b]
  · change (row00019_a : ZMod 683489) + (row00019_b : ZMod 683489) * (638327 : ZMod 683489) = 0
    norm_num [row00019_a, row00019_b]
    decide +kernel
  · rw [row00019_scaledNorm]
    change 683489 ^ 1 ∣ ((-5826540048697014006916453441237691279327786704205305179831834475032102666240000000) : ℤ).natAbs
    norm_num
  · rw [row00019_scaledNorm]
    change ¬ 683489 ^ (1 + 1) ∣ ((-5826540048697014006916453441237691279327786704205305179831834475032102666240000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00019_55104_pow_dvd : Elkies28.K28Z007.datum702.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00019_a row00019_b} := by
  rw [← row00019_55104_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00019_55104_pow_mem : scaledRaw row00019_a row00019_b ∈
    Elkies28.K28Z007.datum702.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00019_55104_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 683489. -/
theorem row00019_55104_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨55104, by decide⟩).asIdeal.absNorm = 683489 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00019_ordinaryPrime_55104]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z007.datum702 ⟨55119, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00019_55104_mem : scaledRaw row00019_a row00019_b ∈ Elkies28.K28Z007.datum702.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00019_55104_pow_mem

/-- Original 62503, retained 62465: p=783257, rawRoot=181481, actual exponent 1. -/
theorem row00019_62465_multiplicity : multiplicity (Elkies28.K28Z015.datum086.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00019_a row00019_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z015.datum086 ⟨62503, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00019_a row00019_b
    (Or.inl (by norm_num [row00019_a]))
    (certOfDatum Elkies28.K28Z015.datum086 ⟨62503, by decide⟩)
  · change ¬ (783257 : ℤ) ∣ row00019_b
    norm_num [row00019_b]
  · change (row00019_a : ZMod 783257) + (row00019_b : ZMod 783257) * (181481 : ZMod 783257) = 0
    norm_num [row00019_a, row00019_b]
    decide +kernel
  · rw [row00019_scaledNorm]
    change 783257 ^ 1 ∣ ((-5826540048697014006916453441237691279327786704205305179831834475032102666240000000) : ℤ).natAbs
    norm_num
  · rw [row00019_scaledNorm]
    change ¬ 783257 ^ (1 + 1) ∣ ((-5826540048697014006916453441237691279327786704205305179831834475032102666240000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00019_62465_pow_dvd : Elkies28.K28Z015.datum086.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00019_a row00019_b} := by
  rw [← row00019_62465_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00019_62465_pow_mem : scaledRaw row00019_a row00019_b ∈
    Elkies28.K28Z015.datum086.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00019_62465_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 783257. -/
theorem row00019_62465_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨62465, by decide⟩).asIdeal.absNorm = 783257 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00019_ordinaryPrime_62465]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z015.datum086 ⟨62503, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00019_62465_mem : scaledRaw row00019_a row00019_b ∈ Elkies28.K28Z015.datum086.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00019_62465_pow_mem

end
end Elkies28.NonScalar.GeneratedPilotValuations.Rows019020
