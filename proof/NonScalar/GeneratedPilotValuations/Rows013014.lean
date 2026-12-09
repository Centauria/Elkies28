-- Generated independently by scripts/non-scalar/generate_pilot_valuations.py; do not edit.
-- Generic RawKummer certificates for ordinary entries in actual signed rows 13 through 13.
-- Actual b and actual norm valuation are used; no TSV-derived membership assumption is made.
import NonScalar.GeneratedLookup.Pilot000020
import NonScalar.PrimeBridge
import NonScalar.RawArithmetic
import RawKummer

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.GeneratedPilotValuations.Rows013014

noncomputable section

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open Elkies28.K28CompactRoot Elkies28.K28RowSixteen
open Elkies28.NonScalar.PrimeBridge Elkies28.NonScalar.RawArithmetic

/-- Actual coefficients of RelationInput row 13; s = a*c1-b*k. -/
def row00013_a : ℤ := (-14789325973497)
def row00013_b : ℤ := 4

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -14692930265513991178654212996). -/
theorem row00013_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00013_a row00013_b) = (-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00013_a, row00013_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Original 1128, retained 1128: p=9187, rawRoot=1504, actual exponent 1. -/
theorem row00013_01128_multiplicity : multiplicity (Elkies28.K28R005.datum113.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00013_a row00013_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R005.datum113 ⟨1128, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00013_a row00013_b
    (Or.inl (by norm_num [row00013_a]))
    (certOfDatum Elkies28.K28R005.datum113 ⟨1128, by decide⟩)
  · change ¬ (9187 : ℤ) ∣ row00013_b
    norm_num [row00013_b]
  · change (row00013_a : ZMod 9187) + (row00013_b : ZMod 9187) * (1504 : ZMod 9187) = 0
    norm_num [row00013_a, row00013_b]
    decide +kernel
  · rw [row00013_scaledNorm]
    change 9187 ^ 1 ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num
  · rw [row00013_scaledNorm]
    change ¬ 9187 ^ (1 + 1) ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00013_01128_pow_dvd : Elkies28.K28R005.datum113.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00013_a row00013_b} := by
  rw [← row00013_01128_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00013_01128_pow_mem : scaledRaw row00013_a row00013_b ∈
    Elkies28.K28R005.datum113.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00013_01128_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 9187. -/
theorem row00013_01128_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨1128, by decide⟩).asIdeal.absNorm = 9187 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00013_ordinaryPrime_01128]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R005.datum113 ⟨1128, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00013_01128_mem : scaledRaw row00013_a row00013_b ∈ Elkies28.K28R005.datum113.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00013_01128_pow_mem

/-- Original 1208, retained 1208: p=9871, rawRoot=5744, actual exponent 1. -/
theorem row00013_01208_multiplicity : multiplicity (Elkies28.K28R005.datum193.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00013_a row00013_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R005.datum193 ⟨1208, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00013_a row00013_b
    (Or.inl (by norm_num [row00013_a]))
    (certOfDatum Elkies28.K28R005.datum193 ⟨1208, by decide⟩)
  · change ¬ (9871 : ℤ) ∣ row00013_b
    norm_num [row00013_b]
  · change (row00013_a : ZMod 9871) + (row00013_b : ZMod 9871) * (5744 : ZMod 9871) = 0
    norm_num [row00013_a, row00013_b]
    decide +kernel
  · rw [row00013_scaledNorm]
    change 9871 ^ 1 ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num
  · rw [row00013_scaledNorm]
    change ¬ 9871 ^ (1 + 1) ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00013_01208_pow_dvd : Elkies28.K28R005.datum193.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00013_a row00013_b} := by
  rw [← row00013_01208_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00013_01208_pow_mem : scaledRaw row00013_a row00013_b ∈
    Elkies28.K28R005.datum193.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00013_01208_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 9871. -/
theorem row00013_01208_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨1208, by decide⟩).asIdeal.absNorm = 9871 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00013_ordinaryPrime_01208]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R005.datum193 ⟨1208, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00013_01208_mem : scaledRaw row00013_a row00013_b ∈ Elkies28.K28R005.datum193.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00013_01208_pow_mem

/-- Original 10645, retained 10645: p=112663, rawRoot=112143, actual exponent 1. -/
theorem row00013_10645_multiplicity : multiplicity (Elkies28.K28R053.datum028.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00013_a row00013_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R053.datum028 ⟨10645, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00013_a row00013_b
    (Or.inl (by norm_num [row00013_a]))
    (certOfDatum Elkies28.K28R053.datum028 ⟨10645, by decide⟩)
  · change ¬ (112663 : ℤ) ∣ row00013_b
    norm_num [row00013_b]
  · change (row00013_a : ZMod 112663) + (row00013_b : ZMod 112663) * (112143 : ZMod 112663) = 0
    norm_num [row00013_a, row00013_b]
    decide +kernel
  · rw [row00013_scaledNorm]
    change 112663 ^ 1 ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num
  · rw [row00013_scaledNorm]
    change ¬ 112663 ^ (1 + 1) ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00013_10645_pow_dvd : Elkies28.K28R053.datum028.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00013_a row00013_b} := by
  rw [← row00013_10645_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00013_10645_pow_mem : scaledRaw row00013_a row00013_b ∈
    Elkies28.K28R053.datum028.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00013_10645_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 112663. -/
theorem row00013_10645_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨10645, by decide⟩).asIdeal.absNorm = 112663 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00013_ordinaryPrime_10645]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R053.datum028 ⟨10645, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00013_10645_mem : scaledRaw row00013_a row00013_b ∈ Elkies28.K28R053.datum028.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00013_10645_pow_mem

/-- Original 11333, retained 11333: p=119983, rawRoot=66207, actual exponent 1. -/
theorem row00013_11333_multiplicity : multiplicity (Elkies28.K28R056.datum116.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00013_a row00013_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R056.datum116 ⟨11333, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00013_a row00013_b
    (Or.inl (by norm_num [row00013_a]))
    (certOfDatum Elkies28.K28R056.datum116 ⟨11333, by decide⟩)
  · change ¬ (119983 : ℤ) ∣ row00013_b
    norm_num [row00013_b]
  · change (row00013_a : ZMod 119983) + (row00013_b : ZMod 119983) * (66207 : ZMod 119983) = 0
    norm_num [row00013_a, row00013_b]
    decide +kernel
  · rw [row00013_scaledNorm]
    change 119983 ^ 1 ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num
  · rw [row00013_scaledNorm]
    change ¬ 119983 ^ (1 + 1) ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00013_11333_pow_dvd : Elkies28.K28R056.datum116.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00013_a row00013_b} := by
  rw [← row00013_11333_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00013_11333_pow_mem : scaledRaw row00013_a row00013_b ∈
    Elkies28.K28R056.datum116.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00013_11333_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 119983. -/
theorem row00013_11333_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨11333, by decide⟩).asIdeal.absNorm = 119983 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00013_ordinaryPrime_11333]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R056.datum116 ⟨11333, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00013_11333_mem : scaledRaw row00013_a row00013_b ∈ Elkies28.K28R056.datum116.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00013_11333_pow_mem

/-- Original 20082, retained 20082: p=225503, rawRoot=146960, actual exponent 1. -/
theorem row00013_20082_multiplicity : multiplicity (Elkies28.K28Q006.datum265.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00013_a row00013_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q006.datum265 ⟨20082, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00013_a row00013_b
    (Or.inl (by norm_num [row00013_a]))
    (certOfDatum Elkies28.K28Q006.datum265 ⟨20082, by decide⟩)
  · change ¬ (225503 : ℤ) ∣ row00013_b
    norm_num [row00013_b]
  · change (row00013_a : ZMod 225503) + (row00013_b : ZMod 225503) * (146960 : ZMod 225503) = 0
    norm_num [row00013_a, row00013_b]
    decide +kernel
  · rw [row00013_scaledNorm]
    change 225503 ^ 1 ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num
  · rw [row00013_scaledNorm]
    change ¬ 225503 ^ (1 + 1) ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00013_20082_pow_dvd : Elkies28.K28Q006.datum265.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00013_a row00013_b} := by
  rw [← row00013_20082_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00013_20082_pow_mem : scaledRaw row00013_a row00013_b ∈
    Elkies28.K28Q006.datum265.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00013_20082_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 225503. -/
theorem row00013_20082_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨20082, by decide⟩).asIdeal.absNorm = 225503 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00013_ordinaryPrime_20082]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q006.datum265 ⟨20082, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00013_20082_mem : scaledRaw row00013_a row00013_b ∈ Elkies28.K28Q006.datum265.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00013_20082_pow_mem

/-- Original 28801, retained 28801: p=335417, rawRoot=301824, actual exponent 1. -/
theorem row00013_28801_multiplicity : multiplicity (Elkies28.K28Q028.datum184.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00013_a row00013_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q028.datum184 ⟨28801, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00013_a row00013_b
    (Or.inl (by norm_num [row00013_a]))
    (certOfDatum Elkies28.K28Q028.datum184 ⟨28801, by decide⟩)
  · change ¬ (335417 : ℤ) ∣ row00013_b
    norm_num [row00013_b]
  · change (row00013_a : ZMod 335417) + (row00013_b : ZMod 335417) * (301824 : ZMod 335417) = 0
    norm_num [row00013_a, row00013_b]
    decide +kernel
  · rw [row00013_scaledNorm]
    change 335417 ^ 1 ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num
  · rw [row00013_scaledNorm]
    change ¬ 335417 ^ (1 + 1) ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00013_28801_pow_dvd : Elkies28.K28Q028.datum184.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00013_a row00013_b} := by
  rw [← row00013_28801_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00013_28801_pow_mem : scaledRaw row00013_a row00013_b ∈
    Elkies28.K28Q028.datum184.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00013_28801_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 335417. -/
theorem row00013_28801_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨28801, by decide⟩).asIdeal.absNorm = 335417 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00013_ordinaryPrime_28801]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q028.datum184 ⟨28801, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00013_28801_mem : scaledRaw row00013_a row00013_b ∈ Elkies28.K28Q028.datum184.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00013_28801_pow_mem

/-- Original 29481, retained 29481: p=343997, rawRoot=51825, actual exponent 1. -/
theorem row00013_29481_multiplicity : multiplicity (Elkies28.K28Q030.datum064.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00013_a row00013_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q030.datum064 ⟨29481, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00013_a row00013_b
    (Or.inl (by norm_num [row00013_a]))
    (certOfDatum Elkies28.K28Q030.datum064 ⟨29481, by decide⟩)
  · change ¬ (343997 : ℤ) ∣ row00013_b
    norm_num [row00013_b]
  · change (row00013_a : ZMod 343997) + (row00013_b : ZMod 343997) * (51825 : ZMod 343997) = 0
    norm_num [row00013_a, row00013_b]
    decide +kernel
  · rw [row00013_scaledNorm]
    change 343997 ^ 1 ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num
  · rw [row00013_scaledNorm]
    change ¬ 343997 ^ (1 + 1) ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00013_29481_pow_dvd : Elkies28.K28Q030.datum064.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00013_a row00013_b} := by
  rw [← row00013_29481_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00013_29481_pow_mem : scaledRaw row00013_a row00013_b ∈
    Elkies28.K28Q030.datum064.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00013_29481_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 343997. -/
theorem row00013_29481_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨29481, by decide⟩).asIdeal.absNorm = 343997 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00013_ordinaryPrime_29481]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q030.datum064 ⟨29481, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00013_29481_mem : scaledRaw row00013_a row00013_b ∈ Elkies28.K28Q030.datum064.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00013_29481_pow_mem

/-- Original 54676, retained 54665: p=677213, rawRoot=267307, actual exponent 1. -/
theorem row00013_54665_multiplicity : multiplicity (Elkies28.K28Z007.datum259.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00013_a row00013_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z007.datum259 ⟨54676, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00013_a row00013_b
    (Or.inl (by norm_num [row00013_a]))
    (certOfDatum Elkies28.K28Z007.datum259 ⟨54676, by decide⟩)
  · change ¬ (677213 : ℤ) ∣ row00013_b
    norm_num [row00013_b]
  · change (row00013_a : ZMod 677213) + (row00013_b : ZMod 677213) * (267307 : ZMod 677213) = 0
    norm_num [row00013_a, row00013_b]
    decide +kernel
  · rw [row00013_scaledNorm]
    change 677213 ^ 1 ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num
  · rw [row00013_scaledNorm]
    change ¬ 677213 ^ (1 + 1) ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00013_54665_pow_dvd : Elkies28.K28Z007.datum259.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00013_a row00013_b} := by
  rw [← row00013_54665_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00013_54665_pow_mem : scaledRaw row00013_a row00013_b ∈
    Elkies28.K28Z007.datum259.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00013_54665_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 677213. -/
theorem row00013_54665_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨54665, by decide⟩).asIdeal.absNorm = 677213 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00013_ordinaryPrime_54665]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z007.datum259 ⟨54676, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00013_54665_mem : scaledRaw row00013_a row00013_b ∈ Elkies28.K28Z007.datum259.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00013_54665_pow_mem

/-- Original 68273, retained 68200: p=861293, rawRoot=249027, actual exponent 1. -/
theorem row00013_68200_multiplicity : multiplicity (Elkies28.K28Z020.datum856.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00013_a row00013_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z020.datum856 ⟨68273, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00013_a row00013_b
    (Or.inl (by norm_num [row00013_a]))
    (certOfDatum Elkies28.K28Z020.datum856 ⟨68273, by decide⟩)
  · change ¬ (861293 : ℤ) ∣ row00013_b
    norm_num [row00013_b]
  · change (row00013_a : ZMod 861293) + (row00013_b : ZMod 861293) * (249027 : ZMod 861293) = 0
    norm_num [row00013_a, row00013_b]
    decide +kernel
  · rw [row00013_scaledNorm]
    change 861293 ^ 1 ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num
  · rw [row00013_scaledNorm]
    change ¬ 861293 ^ (1 + 1) ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00013_68200_pow_dvd : Elkies28.K28Z020.datum856.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00013_a row00013_b} := by
  rw [← row00013_68200_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00013_68200_pow_mem : scaledRaw row00013_a row00013_b ∈
    Elkies28.K28Z020.datum856.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00013_68200_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 861293. -/
theorem row00013_68200_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨68200, by decide⟩).asIdeal.absNorm = 861293 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00013_ordinaryPrime_68200]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z020.datum856 ⟨68273, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00013_68200_mem : scaledRaw row00013_a row00013_b ∈ Elkies28.K28Z020.datum856.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00013_68200_pow_mem

/-- Original 90184, retained 89904: p=1163137, rawRoot=158744, actual exponent 1. -/
theorem row00013_89904_multiplicity : multiplicity (Elkies28.K28Z042.datum767.primeIdeal.asIdeal)
    (Ideal.span {scaledRaw row00013_a row00013_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z042.datum767 ⟨90184, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00013_a row00013_b
    (Or.inl (by norm_num [row00013_a]))
    (certOfDatum Elkies28.K28Z042.datum767 ⟨90184, by decide⟩)
  · change ¬ (1163137 : ℤ) ∣ row00013_b
    norm_num [row00013_b]
  · change (row00013_a : ZMod 1163137) + (row00013_b : ZMod 1163137) * (158744 : ZMod 1163137) = 0
    norm_num [row00013_a, row00013_b]
    decide +kernel
  · rw [row00013_scaledNorm]
    change 1163137 ^ 1 ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num
  · rw [row00013_scaledNorm]
    change ¬ 1163137 ^ (1 + 1) ∣ ((-15965454710468953216835241950001375554769195832103048058822675009149916610560000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00013_89904_pow_dvd : Elkies28.K28Z042.datum767.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00013_a row00013_b} := by
  rw [← row00013_89904_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00013_89904_pow_mem : scaledRaw row00013_a row00013_b ∈
    Elkies28.K28Z042.datum767.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00013_89904_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 1163137. -/
theorem row00013_89904_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨89904, by decide⟩).asIdeal.absNorm = 1163137 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00013_ordinaryPrime_89904]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z042.datum767 ⟨90184, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00013_89904_mem : scaledRaw row00013_a row00013_b ∈ Elkies28.K28Z042.datum767.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00013_89904_pow_mem

end
end Elkies28.NonScalar.GeneratedPilotValuations.Rows013014
