-- Generated independently by scripts/non-scalar/generate_pilot_valuations.py; do not edit.
-- Generic RawKummer certificates for ordinary entries in actual signed rows 16 through 19.
-- Actual b and actual norm valuation are used; no TSV-derived membership assumption is made.
import NonScalar.GeneratedLookup.Pilot000020
import NonScalar.PrimeBridge
import NonScalar.RawArithmetic
import RawKummer

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.GeneratedPilotValuations.Rows016020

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

/-- Actual coefficients of RelationInput row 17; s = a*c1-b*k. -/
def row00017_a : ℤ := (-14787967296737)
def row00017_b : ℤ := 4

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -14692843278779005492438532996). -/
theorem row00017_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00017_a row00017_b) = (-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00017_a, row00017_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Actual coefficients of RelationInput row 18; s = a*c1-b*k. -/
def row00018_a : ℤ := (-14787281972213)
def row00018_b : ℤ := 1

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -4383245876172013578879713249). -/
theorem row00018_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00018_a row00018_b) = (-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00018_a, row00018_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Actual coefficients of RelationInput row 19; s = a*c1-b*k. -/
def row00019_a : ℤ := (-14787143490456)
def row00019_b : ℤ := 5

/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = -18129308378120662069793254245). -/
theorem row00019_scaledNorm : Algebra.norm ℤ
    (scaledRaw row00019_a row00019_b) = (-5826540048697014006916453441237691279327786704205305179831834475032102666240000000) := by
  rw [norm_scaledRaw]
  norm_num [rawLinearNorm, row00019_a, row00019_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

/-- Original 19, retained 19: p=41, rawRoot=21, actual exponent 1. -/
theorem row00016_00019_multiplicity : multiplicity (Elkies28.K28R000.datum004.primeIdeal)
    (Ideal.span {scaledRaw row00016_a row00016_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum004 ⟨19, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00016_a row00016_b
    (Or.inl (by norm_num [row00016_a]))
    (certOfDatum Elkies28.K28R000.datum004 ⟨19, by decide⟩)
  · change ¬ (41 : ℤ) ∣ row00016_b
    norm_num [row00016_b]
  · change (row00016_a : ZMod 41) + (row00016_b : ZMod 41) * (21 : ZMod 41) = 0
    norm_num [row00016_a, row00016_b]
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
theorem row00016_00024_multiplicity : multiplicity (Elkies28.K28R000.datum009.primeIdeal)
    (Ideal.span {scaledRaw row00016_a row00016_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum009 ⟨24, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00016_a row00016_b
    (Or.inl (by norm_num [row00016_a]))
    (certOfDatum Elkies28.K28R000.datum009 ⟨24, by decide⟩)
  · change ¬ (59 : ℤ) ∣ row00016_b
    norm_num [row00016_b]
  · change (row00016_a : ZMod 59) + (row00016_b : ZMod 59) * (58 : ZMod 59) = 0
    norm_num [row00016_a, row00016_b]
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
theorem row00016_00060_multiplicity : multiplicity (Elkies28.K28R000.datum045.primeIdeal)
    (Ideal.span {scaledRaw row00016_a row00016_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum045 ⟨60, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00016_a row00016_b
    (Or.inl (by norm_num [row00016_a]))
    (certOfDatum Elkies28.K28R000.datum045 ⟨60, by decide⟩)
  · change ¬ (269 : ℤ) ∣ row00016_b
    norm_num [row00016_b]
  · change (row00016_a : ZMod 269) + (row00016_b : ZMod 269) * (115 : ZMod 269) = 0
    norm_num [row00016_a, row00016_b]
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
theorem row00016_00131_multiplicity : multiplicity (Elkies28.K28R000.datum116.primeIdeal)
    (Ideal.span {scaledRaw row00016_a row00016_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum116 ⟨131, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00016_a row00016_b
    (Or.inl (by norm_num [row00016_a]))
    (certOfDatum Elkies28.K28R000.datum116 ⟨131, by decide⟩)
  · change ¬ (659 : ℤ) ∣ row00016_b
    norm_num [row00016_b]
  · change (row00016_a : ZMod 659) + (row00016_b : ZMod 659) * (229 : ZMod 659) = 0
    norm_num [row00016_a, row00016_b]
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
theorem row00016_00170_multiplicity : multiplicity (Elkies28.K28R000.datum155.primeIdeal)
    (Ideal.span {scaledRaw row00016_a row00016_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum155 ⟨170, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00016_a row00016_b
    (Or.inl (by norm_num [row00016_a]))
    (certOfDatum Elkies28.K28R000.datum155 ⟨170, by decide⟩)
  · change ¬ (907 : ℤ) ∣ row00016_b
    norm_num [row00016_b]
  · change (row00016_a : ZMod 907) + (row00016_b : ZMod 907) * (434 : ZMod 907) = 0
    norm_num [row00016_a, row00016_b]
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
theorem row00016_00326_multiplicity : multiplicity (Elkies28.K28R001.datum111.primeIdeal)
    (Ideal.span {scaledRaw row00016_a row00016_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum111 ⟨326, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00016_a row00016_b
    (Or.inl (by norm_num [row00016_a]))
    (certOfDatum Elkies28.K28R001.datum111 ⟨326, by decide⟩)
  · change ¬ (2113 : ℤ) ∣ row00016_b
    norm_num [row00016_b]
  · change (row00016_a : ZMod 2113) + (row00016_b : ZMod 2113) * (1997 : ZMod 2113) = 0
    norm_num [row00016_a, row00016_b]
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
theorem row00016_00337_multiplicity : multiplicity (Elkies28.K28R001.datum122.primeIdeal)
    (Ideal.span {scaledRaw row00016_a row00016_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum122 ⟨337, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00016_a row00016_b
    (Or.inl (by norm_num [row00016_a]))
    (certOfDatum Elkies28.K28R001.datum122 ⟨337, by decide⟩)
  · change ¬ (2267 : ℤ) ∣ row00016_b
    norm_num [row00016_b]
  · change (row00016_a : ZMod 2267) + (row00016_b : ZMod 2267) * (2170 : ZMod 2267) = 0
    norm_num [row00016_a, row00016_b]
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
theorem row00016_00523_multiplicity : multiplicity (Elkies28.K28R002.datum108.primeIdeal)
    (Ideal.span {scaledRaw row00016_a row00016_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R002.datum108 ⟨523, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00016_a row00016_b
    (Or.inl (by norm_num [row00016_a]))
    (certOfDatum Elkies28.K28R002.datum108 ⟨523, by decide⟩)
  · change ¬ (3823 : ℤ) ∣ row00016_b
    norm_num [row00016_b]
  · change (row00016_a : ZMod 3823) + (row00016_b : ZMod 3823) * (3358 : ZMod 3823) = 0
    norm_num [row00016_a, row00016_b]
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
theorem row00016_00704_multiplicity : multiplicity (Elkies28.K28R003.datum089.primeIdeal)
    (Ideal.span {scaledRaw row00016_a row00016_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum089 ⟨704, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00016_a row00016_b
    (Or.inl (by norm_num [row00016_a]))
    (certOfDatum Elkies28.K28R003.datum089 ⟨704, by decide⟩)
  · change ¬ (5437 : ℤ) ∣ row00016_b
    norm_num [row00016_b]
  · change (row00016_a : ZMod 5437) + (row00016_b : ZMod 5437) * (661 : ZMod 5437) = 0
    norm_num [row00016_a, row00016_b]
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
theorem row00016_00743_multiplicity : multiplicity (Elkies28.K28R003.datum128.primeIdeal)
    (Ideal.span {scaledRaw row00016_a row00016_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum128 ⟨743, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00016_a row00016_b
    (Or.inl (by norm_num [row00016_a]))
    (certOfDatum Elkies28.K28R003.datum128 ⟨743, by decide⟩)
  · change ¬ (5827 : ℤ) ∣ row00016_b
    norm_num [row00016_b]
  · change (row00016_a : ZMod 5827) + (row00016_b : ZMod 5827) * (2741 : ZMod 5827) = 0
    norm_num [row00016_a, row00016_b]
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
theorem row00016_01614_multiplicity : multiplicity (Elkies28.K28R007.datum199.primeIdeal)
    (Ideal.span {scaledRaw row00016_a row00016_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R007.datum199 ⟨1614, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00016_a row00016_b
    (Or.inl (by norm_num [row00016_a]))
    (certOfDatum Elkies28.K28R007.datum199 ⟨1614, by decide⟩)
  · change ¬ (13697 : ℤ) ∣ row00016_b
    norm_num [row00016_b]
  · change (row00016_a : ZMod 13697) + (row00016_b : ZMod 13697) * (12725 : ZMod 13697) = 0
    norm_num [row00016_a, row00016_b]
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
theorem row00016_04455_multiplicity : multiplicity (Elkies28.K28R022.datum040.primeIdeal)
    (Ideal.span {scaledRaw row00016_a row00016_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R022.datum040 ⟨4455, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00016_a row00016_b
    (Or.inl (by norm_num [row00016_a]))
    (certOfDatum Elkies28.K28R022.datum040 ⟨4455, by decide⟩)
  · change ¬ (43543 : ℤ) ∣ row00016_b
    norm_num [row00016_b]
  · change (row00016_a : ZMod 43543) + (row00016_b : ZMod 43543) * (6547 : ZMod 43543) = 0
    norm_num [row00016_a, row00016_b]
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
theorem row00016_10860_multiplicity : multiplicity (Elkies28.K28R054.datum043.primeIdeal)
    (Ideal.span {scaledRaw row00016_a row00016_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R054.datum043 ⟨10860, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00016_a row00016_b
    (Or.inl (by norm_num [row00016_a]))
    (certOfDatum Elkies28.K28R054.datum043 ⟨10860, by decide⟩)
  · change ¬ (115151 : ℤ) ∣ row00016_b
    norm_num [row00016_b]
  · change (row00016_a : ZMod 115151) + (row00016_b : ZMod 115151) * (73178 : ZMod 115151) = 0
    norm_num [row00016_a, row00016_b]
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
theorem row00016_16025_multiplicity : multiplicity (Elkies28.K28R080.datum008.primeIdeal)
    (Ideal.span {scaledRaw row00016_a row00016_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R080.datum008 ⟨16025, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00016_a row00016_b
    (Or.inl (by norm_num [row00016_a]))
    (certOfDatum Elkies28.K28R080.datum008 ⟨16025, by decide⟩)
  · change ¬ (175013 : ℤ) ∣ row00016_b
    norm_num [row00016_b]
  · change (row00016_a : ZMod 175013) + (row00016_b : ZMod 175013) * (102453 : ZMod 175013) = 0
    norm_num [row00016_a, row00016_b]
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
theorem row00016_25010_multiplicity : multiplicity (Elkies28.K28Q018.datum393.primeIdeal)
    (Ideal.span {scaledRaw row00016_a row00016_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q018.datum393 ⟨25010, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00016_a row00016_b
    (Or.inl (by norm_num [row00016_a]))
    (certOfDatum Elkies28.K28Q018.datum393 ⟨25010, by decide⟩)
  · change ¬ (287059 : ℤ) ∣ row00016_b
    norm_num [row00016_b]
  · change (row00016_a : ZMod 287059) + (row00016_b : ZMod 287059) * (231979 : ZMod 287059) = 0
    norm_num [row00016_a, row00016_b]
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

/-- Original 25, retained 25: p=67, rawRoot=51, actual exponent 1. -/
theorem row00017_00025_multiplicity : multiplicity (Elkies28.K28R000.datum010.primeIdeal)
    (Ideal.span {scaledRaw row00017_a row00017_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum010 ⟨25, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00017_a row00017_b
    (Or.inl (by norm_num [row00017_a]))
    (certOfDatum Elkies28.K28R000.datum010 ⟨25, by decide⟩)
  · change ¬ (67 : ℤ) ∣ row00017_b
    norm_num [row00017_b]
  · change (row00017_a : ZMod 67) + (row00017_b : ZMod 67) * (51 : ZMod 67) = 0
    norm_num [row00017_a, row00017_b]
  · rw [row00017_scaledNorm]
    change 67 ^ 1 ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num
  · rw [row00017_scaledNorm]
    change ¬ 67 ^ (1 + 1) ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00017_00025_pow_dvd : Elkies28.K28R000.datum010.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00017_a row00017_b} := by
  rw [← row00017_00025_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00017_00025_pow_mem : scaledRaw row00017_a row00017_b ∈
    Elkies28.K28R000.datum010.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00017_00025_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 67. -/
theorem row00017_00025_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨25, by decide⟩).asIdeal.absNorm = 67 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00017_ordinaryPrime_00025]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum010 ⟨25, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00017_00025_mem : scaledRaw row00017_a row00017_b ∈ Elkies28.K28R000.datum010.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00017_00025_pow_mem

/-- Original 126, retained 126: p=641, rawRoot=638, actual exponent 1. -/
theorem row00017_00126_multiplicity : multiplicity (Elkies28.K28R000.datum111.primeIdeal)
    (Ideal.span {scaledRaw row00017_a row00017_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum111 ⟨126, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00017_a row00017_b
    (Or.inl (by norm_num [row00017_a]))
    (certOfDatum Elkies28.K28R000.datum111 ⟨126, by decide⟩)
  · change ¬ (641 : ℤ) ∣ row00017_b
    norm_num [row00017_b]
  · change (row00017_a : ZMod 641) + (row00017_b : ZMod 641) * (638 : ZMod 641) = 0
    norm_num [row00017_a, row00017_b]
  · rw [row00017_scaledNorm]
    change 641 ^ 1 ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num
  · rw [row00017_scaledNorm]
    change ¬ 641 ^ (1 + 1) ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00017_00126_pow_dvd : Elkies28.K28R000.datum111.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00017_a row00017_b} := by
  rw [← row00017_00126_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00017_00126_pow_mem : scaledRaw row00017_a row00017_b ∈
    Elkies28.K28R000.datum111.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00017_00126_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 641. -/
theorem row00017_00126_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨126, by decide⟩).asIdeal.absNorm = 641 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00017_ordinaryPrime_00126]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum111 ⟨126, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00017_00126_mem : scaledRaw row00017_a row00017_b ∈ Elkies28.K28R000.datum111.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00017_00126_pow_mem

/-- Original 370, retained 370: p=2551, rawRoot=483, actual exponent 1. -/
theorem row00017_00370_multiplicity : multiplicity (Elkies28.K28R001.datum155.primeIdeal)
    (Ideal.span {scaledRaw row00017_a row00017_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum155 ⟨370, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00017_a row00017_b
    (Or.inl (by norm_num [row00017_a]))
    (certOfDatum Elkies28.K28R001.datum155 ⟨370, by decide⟩)
  · change ¬ (2551 : ℤ) ∣ row00017_b
    norm_num [row00017_b]
  · change (row00017_a : ZMod 2551) + (row00017_b : ZMod 2551) * (483 : ZMod 2551) = 0
    norm_num [row00017_a, row00017_b]
  · rw [row00017_scaledNorm]
    change 2551 ^ 1 ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num
  · rw [row00017_scaledNorm]
    change ¬ 2551 ^ (1 + 1) ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00017_00370_pow_dvd : Elkies28.K28R001.datum155.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00017_a row00017_b} := by
  rw [← row00017_00370_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00017_00370_pow_mem : scaledRaw row00017_a row00017_b ∈
    Elkies28.K28R001.datum155.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00017_00370_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 2551. -/
theorem row00017_00370_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨370, by decide⟩).asIdeal.absNorm = 2551 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00017_ordinaryPrime_00370]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum155 ⟨370, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00017_00370_mem : scaledRaw row00017_a row00017_b ∈ Elkies28.K28R001.datum155.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00017_00370_pow_mem

/-- Original 799, retained 799: p=6211, rawRoot=4342, actual exponent 1. -/
theorem row00017_00799_multiplicity : multiplicity (Elkies28.K28R003.datum184.primeIdeal)
    (Ideal.span {scaledRaw row00017_a row00017_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum184 ⟨799, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00017_a row00017_b
    (Or.inl (by norm_num [row00017_a]))
    (certOfDatum Elkies28.K28R003.datum184 ⟨799, by decide⟩)
  · change ¬ (6211 : ℤ) ∣ row00017_b
    norm_num [row00017_b]
  · change (row00017_a : ZMod 6211) + (row00017_b : ZMod 6211) * (4342 : ZMod 6211) = 0
    norm_num [row00017_a, row00017_b]
  · rw [row00017_scaledNorm]
    change 6211 ^ 1 ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num
  · rw [row00017_scaledNorm]
    change ¬ 6211 ^ (1 + 1) ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00017_00799_pow_dvd : Elkies28.K28R003.datum184.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00017_a row00017_b} := by
  rw [← row00017_00799_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00017_00799_pow_mem : scaledRaw row00017_a row00017_b ∈
    Elkies28.K28R003.datum184.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00017_00799_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 6211. -/
theorem row00017_00799_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨799, by decide⟩).asIdeal.absNorm = 6211 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00017_ordinaryPrime_00799]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R003.datum184 ⟨799, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00017_00799_mem : scaledRaw row00017_a row00017_b ∈ Elkies28.K28R003.datum184.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00017_00799_pow_mem

/-- Original 1125, retained 1125: p=9151, rawRoot=6453, actual exponent 1. -/
theorem row00017_01125_multiplicity : multiplicity (Elkies28.K28R005.datum110.primeIdeal)
    (Ideal.span {scaledRaw row00017_a row00017_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R005.datum110 ⟨1125, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00017_a row00017_b
    (Or.inl (by norm_num [row00017_a]))
    (certOfDatum Elkies28.K28R005.datum110 ⟨1125, by decide⟩)
  · change ¬ (9151 : ℤ) ∣ row00017_b
    norm_num [row00017_b]
  · change (row00017_a : ZMod 9151) + (row00017_b : ZMod 9151) * (6453 : ZMod 9151) = 0
    norm_num [row00017_a, row00017_b]
  · rw [row00017_scaledNorm]
    change 9151 ^ 1 ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num
  · rw [row00017_scaledNorm]
    change ¬ 9151 ^ (1 + 1) ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00017_01125_pow_dvd : Elkies28.K28R005.datum110.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00017_a row00017_b} := by
  rw [← row00017_01125_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00017_01125_pow_mem : scaledRaw row00017_a row00017_b ∈
    Elkies28.K28R005.datum110.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00017_01125_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 9151. -/
theorem row00017_01125_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨1125, by decide⟩).asIdeal.absNorm = 9151 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00017_ordinaryPrime_01125]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R005.datum110 ⟨1125, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00017_01125_mem : scaledRaw row00017_a row00017_b ∈ Elkies28.K28R005.datum110.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00017_01125_pow_mem

/-- Original 1664, retained 1664: p=14159, rawRoot=1877, actual exponent 1. -/
theorem row00017_01664_multiplicity : multiplicity (Elkies28.K28R008.datum049.primeIdeal)
    (Ideal.span {scaledRaw row00017_a row00017_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R008.datum049 ⟨1664, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00017_a row00017_b
    (Or.inl (by norm_num [row00017_a]))
    (certOfDatum Elkies28.K28R008.datum049 ⟨1664, by decide⟩)
  · change ¬ (14159 : ℤ) ∣ row00017_b
    norm_num [row00017_b]
  · change (row00017_a : ZMod 14159) + (row00017_b : ZMod 14159) * (1877 : ZMod 14159) = 0
    norm_num [row00017_a, row00017_b]
  · rw [row00017_scaledNorm]
    change 14159 ^ 1 ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num
  · rw [row00017_scaledNorm]
    change ¬ 14159 ^ (1 + 1) ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00017_01664_pow_dvd : Elkies28.K28R008.datum049.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00017_a row00017_b} := by
  rw [← row00017_01664_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00017_01664_pow_mem : scaledRaw row00017_a row00017_b ∈
    Elkies28.K28R008.datum049.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00017_01664_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 14159. -/
theorem row00017_01664_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨1664, by decide⟩).asIdeal.absNorm = 14159 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00017_ordinaryPrime_01664]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R008.datum049 ⟨1664, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00017_01664_mem : scaledRaw row00017_a row00017_b ∈ Elkies28.K28R008.datum049.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00017_01664_pow_mem

/-- Original 5327, retained 5327: p=52951, rawRoot=37910, actual exponent 1. -/
theorem row00017_05327_multiplicity : multiplicity (Elkies28.K28R026.datum110.primeIdeal)
    (Ideal.span {scaledRaw row00017_a row00017_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R026.datum110 ⟨5327, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00017_a row00017_b
    (Or.inl (by norm_num [row00017_a]))
    (certOfDatum Elkies28.K28R026.datum110 ⟨5327, by decide⟩)
  · change ¬ (52951 : ℤ) ∣ row00017_b
    norm_num [row00017_b]
  · change (row00017_a : ZMod 52951) + (row00017_b : ZMod 52951) * (37910 : ZMod 52951) = 0
    norm_num [row00017_a, row00017_b]
  · rw [row00017_scaledNorm]
    change 52951 ^ 1 ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num
  · rw [row00017_scaledNorm]
    change ¬ 52951 ^ (1 + 1) ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00017_05327_pow_dvd : Elkies28.K28R026.datum110.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00017_a row00017_b} := by
  rw [← row00017_05327_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00017_05327_pow_mem : scaledRaw row00017_a row00017_b ∈
    Elkies28.K28R026.datum110.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00017_05327_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 52951. -/
theorem row00017_05327_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨5327, by decide⟩).asIdeal.absNorm = 52951 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00017_ordinaryPrime_05327]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R026.datum110 ⟨5327, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00017_05327_mem : scaledRaw row00017_a row00017_b ∈ Elkies28.K28R026.datum110.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00017_05327_pow_mem

/-- Original 5712, retained 5712: p=56989, rawRoot=34201, actual exponent 1. -/
theorem row00017_05712_multiplicity : multiplicity (Elkies28.K28R028.datum095.primeIdeal)
    (Ideal.span {scaledRaw row00017_a row00017_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R028.datum095 ⟨5712, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00017_a row00017_b
    (Or.inl (by norm_num [row00017_a]))
    (certOfDatum Elkies28.K28R028.datum095 ⟨5712, by decide⟩)
  · change ¬ (56989 : ℤ) ∣ row00017_b
    norm_num [row00017_b]
  · change (row00017_a : ZMod 56989) + (row00017_b : ZMod 56989) * (34201 : ZMod 56989) = 0
    norm_num [row00017_a, row00017_b]
  · rw [row00017_scaledNorm]
    change 56989 ^ 1 ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num
  · rw [row00017_scaledNorm]
    change ¬ 56989 ^ (1 + 1) ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00017_05712_pow_dvd : Elkies28.K28R028.datum095.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00017_a row00017_b} := by
  rw [← row00017_05712_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00017_05712_pow_mem : scaledRaw row00017_a row00017_b ∈
    Elkies28.K28R028.datum095.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00017_05712_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 56989. -/
theorem row00017_05712_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨5712, by decide⟩).asIdeal.absNorm = 56989 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00017_ordinaryPrime_05712]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R028.datum095 ⟨5712, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00017_05712_mem : scaledRaw row00017_a row00017_b ∈ Elkies28.K28R028.datum095.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00017_05712_pow_mem

/-- Original 9030, retained 9030: p=93491, rawRoot=10991, actual exponent 1. -/
theorem row00017_09030_multiplicity : multiplicity (Elkies28.K28R045.datum013.primeIdeal)
    (Ideal.span {scaledRaw row00017_a row00017_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R045.datum013 ⟨9030, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00017_a row00017_b
    (Or.inl (by norm_num [row00017_a]))
    (certOfDatum Elkies28.K28R045.datum013 ⟨9030, by decide⟩)
  · change ¬ (93491 : ℤ) ∣ row00017_b
    norm_num [row00017_b]
  · change (row00017_a : ZMod 93491) + (row00017_b : ZMod 93491) * (10991 : ZMod 93491) = 0
    norm_num [row00017_a, row00017_b]
  · rw [row00017_scaledNorm]
    change 93491 ^ 1 ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num
  · rw [row00017_scaledNorm]
    change ¬ 93491 ^ (1 + 1) ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00017_09030_pow_dvd : Elkies28.K28R045.datum013.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00017_a row00017_b} := by
  rw [← row00017_09030_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00017_09030_pow_mem : scaledRaw row00017_a row00017_b ∈
    Elkies28.K28R045.datum013.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00017_09030_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 93491. -/
theorem row00017_09030_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨9030, by decide⟩).asIdeal.absNorm = 93491 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00017_ordinaryPrime_09030]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R045.datum013 ⟨9030, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00017_09030_mem : scaledRaw row00017_a row00017_b ∈ Elkies28.K28R045.datum013.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00017_09030_pow_mem

/-- Original 50161, retained 50153: p=615607, rawRoot=460399, actual exponent 1. -/
theorem row00017_50153_multiplicity : multiplicity (Elkies28.K28Z002.datum744.primeIdeal)
    (Ideal.span {scaledRaw row00017_a row00017_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z002.datum744 ⟨50161, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00017_a row00017_b
    (Or.inl (by norm_num [row00017_a]))
    (certOfDatum Elkies28.K28Z002.datum744 ⟨50161, by decide⟩)
  · change ¬ (615607 : ℤ) ∣ row00017_b
    norm_num [row00017_b]
  · change (row00017_a : ZMod 615607) + (row00017_b : ZMod 615607) * (460399 : ZMod 615607) = 0
    norm_num [row00017_a, row00017_b]
  · rw [row00017_scaledNorm]
    change 615607 ^ 1 ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num
  · rw [row00017_scaledNorm]
    change ¬ 615607 ^ (1 + 1) ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00017_50153_pow_dvd : Elkies28.K28Z002.datum744.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00017_a row00017_b} := by
  rw [← row00017_50153_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00017_50153_pow_mem : scaledRaw row00017_a row00017_b ∈
    Elkies28.K28Z002.datum744.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00017_50153_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 615607. -/
theorem row00017_50153_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨50153, by decide⟩).asIdeal.absNorm = 615607 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00017_ordinaryPrime_50153]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z002.datum744 ⟨50161, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00017_50153_mem : scaledRaw row00017_a row00017_b ∈ Elkies28.K28Z002.datum744.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00017_50153_pow_mem

/-- Original 59332, retained 59305: p=740171, rawRoot=701847, actual exponent 1. -/
theorem row00017_59305_multiplicity : multiplicity (Elkies28.K28Z011.datum915.primeIdeal)
    (Ideal.span {scaledRaw row00017_a row00017_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z011.datum915 ⟨59332, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00017_a row00017_b
    (Or.inl (by norm_num [row00017_a]))
    (certOfDatum Elkies28.K28Z011.datum915 ⟨59332, by decide⟩)
  · change ¬ (740171 : ℤ) ∣ row00017_b
    norm_num [row00017_b]
  · change (row00017_a : ZMod 740171) + (row00017_b : ZMod 740171) * (701847 : ZMod 740171) = 0
    norm_num [row00017_a, row00017_b]
  · rw [row00017_scaledNorm]
    change 740171 ^ 1 ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num
  · rw [row00017_scaledNorm]
    change ¬ 740171 ^ (1 + 1) ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00017_59305_pow_dvd : Elkies28.K28Z011.datum915.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00017_a row00017_b} := by
  rw [← row00017_59305_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00017_59305_pow_mem : scaledRaw row00017_a row00017_b ∈
    Elkies28.K28Z011.datum915.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00017_59305_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 740171. -/
theorem row00017_59305_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨59305, by decide⟩).asIdeal.absNorm = 740171 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00017_ordinaryPrime_59305]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z011.datum915 ⟨59332, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00017_59305_mem : scaledRaw row00017_a row00017_b ∈ Elkies28.K28Z011.datum915.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00017_59305_pow_mem

/-- Original 88806, retained 88552: p=1145059, rawRoot=805276, actual exponent 1. -/
theorem row00017_88552_multiplicity : multiplicity (Elkies28.K28Z041.datum389.primeIdeal)
    (Ideal.span {scaledRaw row00017_a row00017_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z041.datum389 ⟨88806, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00017_a row00017_b
    (Or.inl (by norm_num [row00017_a]))
    (certOfDatum Elkies28.K28Z041.datum389 ⟨88806, by decide⟩)
  · change ¬ (1145059 : ℤ) ∣ row00017_b
    norm_num [row00017_b]
  · change (row00017_a : ZMod 1145059) + (row00017_b : ZMod 1145059) * (805276 : ZMod 1145059) = 0
    norm_num [row00017_a, row00017_b]
  · rw [row00017_scaledNorm]
    change 1145059 ^ 1 ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num
  · rw [row00017_scaledNorm]
    change ¬ 1145059 ^ (1 + 1) ∣ ((-15958771831733183993054311240946073303973878130768748093760477304685400883200000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00017_88552_pow_dvd : Elkies28.K28Z041.datum389.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00017_a row00017_b} := by
  rw [← row00017_88552_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00017_88552_pow_mem : scaledRaw row00017_a row00017_b ∈
    Elkies28.K28Z041.datum389.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00017_88552_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 1145059. -/
theorem row00017_88552_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨88552, by decide⟩).asIdeal.absNorm = 1145059 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00017_ordinaryPrime_88552]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z041.datum389 ⟨88806, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00017_88552_mem : scaledRaw row00017_a row00017_b ∈ Elkies28.K28Z041.datum389.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00017_88552_pow_mem

/-- Original 17, retained 17: p=41, rawRoot=17, actual exponent 1. -/
theorem row00018_00017_multiplicity : multiplicity (Elkies28.K28R000.datum002.primeIdeal)
    (Ideal.span {scaledRaw row00018_a row00018_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum002 ⟨17, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00018_a row00018_b
    (Or.inl (by norm_num [row00018_a]))
    (certOfDatum Elkies28.K28R000.datum002 ⟨17, by decide⟩)
  · change ¬ (41 : ℤ) ∣ row00018_b
    norm_num [row00018_b]
  · change (row00018_a : ZMod 41) + (row00018_b : ZMod 41) * (17 : ZMod 41) = 0
    norm_num [row00018_a, row00018_b]
  · rw [row00018_scaledNorm]
    change 41 ^ 1 ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num
  · rw [row00018_scaledNorm]
    change ¬ 41 ^ (1 + 1) ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00018_00017_pow_dvd : Elkies28.K28R000.datum002.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00018_a row00018_b} := by
  rw [← row00018_00017_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00018_00017_pow_mem : scaledRaw row00018_a row00018_b ∈
    Elkies28.K28R000.datum002.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00018_00017_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 41. -/
theorem row00018_00017_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨17, by decide⟩).asIdeal.absNorm = 41 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00018_ordinaryPrime_00017]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum002 ⟨17, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00018_00017_mem : scaledRaw row00018_a row00018_b ∈ Elkies28.K28R000.datum002.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00018_00017_pow_mem

/-- Original 169, retained 169: p=907, rawRoot=347, actual exponent 1. -/
theorem row00018_00169_multiplicity : multiplicity (Elkies28.K28R000.datum154.primeIdeal)
    (Ideal.span {scaledRaw row00018_a row00018_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum154 ⟨169, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00018_a row00018_b
    (Or.inl (by norm_num [row00018_a]))
    (certOfDatum Elkies28.K28R000.datum154 ⟨169, by decide⟩)
  · change ¬ (907 : ℤ) ∣ row00018_b
    norm_num [row00018_b]
  · change (row00018_a : ZMod 907) + (row00018_b : ZMod 907) * (347 : ZMod 907) = 0
    norm_num [row00018_a, row00018_b]
  · rw [row00018_scaledNorm]
    change 907 ^ 1 ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num
  · rw [row00018_scaledNorm]
    change ¬ 907 ^ (1 + 1) ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00018_00169_pow_dvd : Elkies28.K28R000.datum154.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00018_a row00018_b} := by
  rw [← row00018_00169_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00018_00169_pow_mem : scaledRaw row00018_a row00018_b ∈
    Elkies28.K28R000.datum154.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00018_00169_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 907. -/
theorem row00018_00169_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨169, by decide⟩).asIdeal.absNorm = 907 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00018_ordinaryPrime_00169]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum154 ⟨169, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00018_00169_mem : scaledRaw row00018_a row00018_b ∈ Elkies28.K28R000.datum154.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00018_00169_pow_mem

/-- Original 235, retained 235: p=1283, rawRoot=723, actual exponent 1. -/
theorem row00018_00235_multiplicity : multiplicity (Elkies28.K28R001.datum020.primeIdeal)
    (Ideal.span {scaledRaw row00018_a row00018_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum020 ⟨235, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00018_a row00018_b
    (Or.inl (by norm_num [row00018_a]))
    (certOfDatum Elkies28.K28R001.datum020 ⟨235, by decide⟩)
  · change ¬ (1283 : ℤ) ∣ row00018_b
    norm_num [row00018_b]
  · change (row00018_a : ZMod 1283) + (row00018_b : ZMod 1283) * (723 : ZMod 1283) = 0
    norm_num [row00018_a, row00018_b]
  · rw [row00018_scaledNorm]
    change 1283 ^ 1 ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num
  · rw [row00018_scaledNorm]
    change ¬ 1283 ^ (1 + 1) ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00018_00235_pow_dvd : Elkies28.K28R001.datum020.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00018_a row00018_b} := by
  rw [← row00018_00235_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00018_00235_pow_mem : scaledRaw row00018_a row00018_b ∈
    Elkies28.K28R001.datum020.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00018_00235_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 1283. -/
theorem row00018_00235_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨235, by decide⟩).asIdeal.absNorm = 1283 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00018_ordinaryPrime_00235]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum020 ⟨235, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00018_00235_mem : scaledRaw row00018_a row00018_b ∈ Elkies28.K28R001.datum020.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00018_00235_pow_mem

/-- Original 240, retained 240: p=1301, rawRoot=1073, actual exponent 1. -/
theorem row00018_00240_multiplicity : multiplicity (Elkies28.K28R001.datum025.primeIdeal)
    (Ideal.span {scaledRaw row00018_a row00018_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum025 ⟨240, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00018_a row00018_b
    (Or.inl (by norm_num [row00018_a]))
    (certOfDatum Elkies28.K28R001.datum025 ⟨240, by decide⟩)
  · change ¬ (1301 : ℤ) ∣ row00018_b
    norm_num [row00018_b]
  · change (row00018_a : ZMod 1301) + (row00018_b : ZMod 1301) * (1073 : ZMod 1301) = 0
    norm_num [row00018_a, row00018_b]
  · rw [row00018_scaledNorm]
    change 1301 ^ 1 ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num
  · rw [row00018_scaledNorm]
    change ¬ 1301 ^ (1 + 1) ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00018_00240_pow_dvd : Elkies28.K28R001.datum025.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00018_a row00018_b} := by
  rw [← row00018_00240_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00018_00240_pow_mem : scaledRaw row00018_a row00018_b ∈
    Elkies28.K28R001.datum025.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00018_00240_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 1301. -/
theorem row00018_00240_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨240, by decide⟩).asIdeal.absNorm = 1301 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00018_ordinaryPrime_00240]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R001.datum025 ⟨240, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00018_00240_mem : scaledRaw row00018_a row00018_b ∈ Elkies28.K28R001.datum025.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00018_00240_pow_mem

/-- Original 1760, retained 1760: p=15061, rawRoot=13895, actual exponent 1. -/
theorem row00018_01760_multiplicity : multiplicity (Elkies28.K28R008.datum145.primeIdeal)
    (Ideal.span {scaledRaw row00018_a row00018_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R008.datum145 ⟨1760, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00018_a row00018_b
    (Or.inl (by norm_num [row00018_a]))
    (certOfDatum Elkies28.K28R008.datum145 ⟨1760, by decide⟩)
  · change ¬ (15061 : ℤ) ∣ row00018_b
    norm_num [row00018_b]
  · change (row00018_a : ZMod 15061) + (row00018_b : ZMod 15061) * (13895 : ZMod 15061) = 0
    norm_num [row00018_a, row00018_b]
  · rw [row00018_scaledNorm]
    change 15061 ^ 1 ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num
  · rw [row00018_scaledNorm]
    change ¬ 15061 ^ (1 + 1) ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00018_01760_pow_dvd : Elkies28.K28R008.datum145.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00018_a row00018_b} := by
  rw [← row00018_01760_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00018_01760_pow_mem : scaledRaw row00018_a row00018_b ∈
    Elkies28.K28R008.datum145.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00018_01760_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 15061. -/
theorem row00018_01760_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨1760, by decide⟩).asIdeal.absNorm = 15061 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00018_ordinaryPrime_01760]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R008.datum145 ⟨1760, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00018_01760_mem : scaledRaw row00018_a row00018_b ∈ Elkies28.K28R008.datum145.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00018_01760_pow_mem

/-- Original 1907, retained 1907: p=16529, rawRoot=8256, actual exponent 1. -/
theorem row00018_01907_multiplicity : multiplicity (Elkies28.K28R009.datum092.primeIdeal)
    (Ideal.span {scaledRaw row00018_a row00018_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R009.datum092 ⟨1907, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00018_a row00018_b
    (Or.inl (by norm_num [row00018_a]))
    (certOfDatum Elkies28.K28R009.datum092 ⟨1907, by decide⟩)
  · change ¬ (16529 : ℤ) ∣ row00018_b
    norm_num [row00018_b]
  · change (row00018_a : ZMod 16529) + (row00018_b : ZMod 16529) * (8256 : ZMod 16529) = 0
    norm_num [row00018_a, row00018_b]
  · rw [row00018_scaledNorm]
    change 16529 ^ 1 ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num
  · rw [row00018_scaledNorm]
    change ¬ 16529 ^ (1 + 1) ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00018_01907_pow_dvd : Elkies28.K28R009.datum092.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00018_a row00018_b} := by
  rw [← row00018_01907_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00018_01907_pow_mem : scaledRaw row00018_a row00018_b ∈
    Elkies28.K28R009.datum092.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00018_01907_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 16529. -/
theorem row00018_01907_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨1907, by decide⟩).asIdeal.absNorm = 16529 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00018_ordinaryPrime_01907]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R009.datum092 ⟨1907, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00018_01907_mem : scaledRaw row00018_a row00018_b ∈ Elkies28.K28R009.datum092.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00018_01907_pow_mem

/-- Original 5692, retained 5692: p=56783, rawRoot=9834, actual exponent 1. -/
theorem row00018_05692_multiplicity : multiplicity (Elkies28.K28R028.datum075.primeIdeal)
    (Ideal.span {scaledRaw row00018_a row00018_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R028.datum075 ⟨5692, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00018_a row00018_b
    (Or.inl (by norm_num [row00018_a]))
    (certOfDatum Elkies28.K28R028.datum075 ⟨5692, by decide⟩)
  · change ¬ (56783 : ℤ) ∣ row00018_b
    norm_num [row00018_b]
  · change (row00018_a : ZMod 56783) + (row00018_b : ZMod 56783) * (9834 : ZMod 56783) = 0
    norm_num [row00018_a, row00018_b]
  · rw [row00018_scaledNorm]
    change 56783 ^ 1 ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num
  · rw [row00018_scaledNorm]
    change ¬ 56783 ^ (1 + 1) ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00018_05692_pow_dvd : Elkies28.K28R028.datum075.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00018_a row00018_b} := by
  rw [← row00018_05692_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00018_05692_pow_mem : scaledRaw row00018_a row00018_b ∈
    Elkies28.K28R028.datum075.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00018_05692_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 56783. -/
theorem row00018_05692_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨5692, by decide⟩).asIdeal.absNorm = 56783 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00018_ordinaryPrime_05692]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R028.datum075 ⟨5692, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00018_05692_mem : scaledRaw row00018_a row00018_b ∈ Elkies28.K28R028.datum075.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00018_05692_pow_mem

/-- Original 13679, retained 13679: p=147613, rawRoot=17631, actual exponent 1. -/
theorem row00018_13679_multiplicity : multiplicity (Elkies28.K28R068.datum062.primeIdeal)
    (Ideal.span {scaledRaw row00018_a row00018_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R068.datum062 ⟨13679, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00018_a row00018_b
    (Or.inl (by norm_num [row00018_a]))
    (certOfDatum Elkies28.K28R068.datum062 ⟨13679, by decide⟩)
  · change ¬ (147613 : ℤ) ∣ row00018_b
    norm_num [row00018_b]
  · change (row00018_a : ZMod 147613) + (row00018_b : ZMod 147613) * (17631 : ZMod 147613) = 0
    norm_num [row00018_a, row00018_b]
  · rw [row00018_scaledNorm]
    change 147613 ^ 1 ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num
  · rw [row00018_scaledNorm]
    change ¬ 147613 ^ (1 + 1) ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00018_13679_pow_dvd : Elkies28.K28R068.datum062.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00018_a row00018_b} := by
  rw [← row00018_13679_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00018_13679_pow_mem : scaledRaw row00018_a row00018_b ∈
    Elkies28.K28R068.datum062.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00018_13679_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 147613. -/
theorem row00018_13679_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨13679, by decide⟩).asIdeal.absNorm = 147613 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00018_ordinaryPrime_13679]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R068.datum062 ⟨13679, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00018_13679_mem : scaledRaw row00018_a row00018_b ∈ Elkies28.K28R068.datum062.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00018_13679_pow_mem

/-- Original 24538, retained 24538: p=281381, rawRoot=216569, actual exponent 1. -/
theorem row00018_24538_multiplicity : multiplicity (Elkies28.K28Q017.datum321.primeIdeal)
    (Ideal.span {scaledRaw row00018_a row00018_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q017.datum321 ⟨24538, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00018_a row00018_b
    (Or.inl (by norm_num [row00018_a]))
    (certOfDatum Elkies28.K28Q017.datum321 ⟨24538, by decide⟩)
  · change ¬ (281381 : ℤ) ∣ row00018_b
    norm_num [row00018_b]
  · change (row00018_a : ZMod 281381) + (row00018_b : ZMod 281381) * (216569 : ZMod 281381) = 0
    norm_num [row00018_a, row00018_b]
  · rw [row00018_scaledNorm]
    change 281381 ^ 1 ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num
  · rw [row00018_scaledNorm]
    change ¬ 281381 ^ (1 + 1) ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00018_24538_pow_dvd : Elkies28.K28Q017.datum321.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00018_a row00018_b} := by
  rw [← row00018_24538_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00018_24538_pow_mem : scaledRaw row00018_a row00018_b ∈
    Elkies28.K28Q017.datum321.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00018_24538_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 281381. -/
theorem row00018_24538_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨24538, by decide⟩).asIdeal.absNorm = 281381 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00018_ordinaryPrime_24538]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q017.datum321 ⟨24538, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00018_24538_mem : scaledRaw row00018_a row00018_b ∈ Elkies28.K28Q017.datum321.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00018_24538_pow_mem

/-- Original 51309, retained 51300: p=631409, rawRoot=159531, actual exponent 1. -/
theorem row00018_51300_multiplicity : multiplicity (Elkies28.K28Z003.datum892.primeIdeal)
    (Ideal.span {scaledRaw row00018_a row00018_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z003.datum892 ⟨51309, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00018_a row00018_b
    (Or.inl (by norm_num [row00018_a]))
    (certOfDatum Elkies28.K28Z003.datum892 ⟨51309, by decide⟩)
  · change ¬ (631409 : ℤ) ∣ row00018_b
    norm_num [row00018_b]
  · change (row00018_a : ZMod 631409) + (row00018_b : ZMod 631409) * (159531 : ZMod 631409) = 0
    norm_num [row00018_a, row00018_b]
  · rw [row00018_scaledNorm]
    change 631409 ^ 1 ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num
  · rw [row00018_scaledNorm]
    change ¬ 631409 ^ (1 + 1) ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00018_51300_pow_dvd : Elkies28.K28Z003.datum892.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00018_a row00018_b} := by
  rw [← row00018_51300_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00018_51300_pow_mem : scaledRaw row00018_a row00018_b ∈
    Elkies28.K28Z003.datum892.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00018_51300_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 631409. -/
theorem row00018_51300_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨51300, by decide⟩).asIdeal.absNorm = 631409 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00018_ordinaryPrime_51300]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z003.datum892 ⟨51309, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00018_51300_mem : scaledRaw row00018_a row00018_b ∈ Elkies28.K28Z003.datum892.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00018_51300_pow_mem

/-- Original 56185, retained 56168: p=697457, rawRoot=223286, actual exponent 1. -/
theorem row00018_56168_multiplicity : multiplicity (Elkies28.K28Z008.datum768.primeIdeal)
    (Ideal.span {scaledRaw row00018_a row00018_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z008.datum768 ⟨56185, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00018_a row00018_b
    (Or.inl (by norm_num [row00018_a]))
    (certOfDatum Elkies28.K28Z008.datum768 ⟨56185, by decide⟩)
  · change ¬ (697457 : ℤ) ∣ row00018_b
    norm_num [row00018_b]
  · change (row00018_a : ZMod 697457) + (row00018_b : ZMod 697457) * (223286 : ZMod 697457) = 0
    norm_num [row00018_a, row00018_b]
  · rw [row00018_scaledNorm]
    change 697457 ^ 1 ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num
  · rw [row00018_scaledNorm]
    change ¬ 697457 ^ (1 + 1) ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00018_56168_pow_dvd : Elkies28.K28Z008.datum768.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00018_a row00018_b} := by
  rw [← row00018_56168_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00018_56168_pow_mem : scaledRaw row00018_a row00018_b ∈
    Elkies28.K28Z008.datum768.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00018_56168_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 697457. -/
theorem row00018_56168_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨56168, by decide⟩).asIdeal.absNorm = 697457 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00018_ordinaryPrime_56168]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z008.datum768 ⟨56185, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00018_56168_mem : scaledRaw row00018_a row00018_b ∈ Elkies28.K28Z008.datum768.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00018_56168_pow_mem

/-- Original 84076, retained 83880: p=1077793, rawRoot=812761, actual exponent 1. -/
theorem row00018_83880_multiplicity : multiplicity (Elkies28.K28Z036.datum659.primeIdeal)
    (Ideal.span {scaledRaw row00018_a row00018_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z036.datum659 ⟨84076, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00018_a row00018_b
    (Or.inl (by norm_num [row00018_a]))
    (certOfDatum Elkies28.K28Z036.datum659 ⟨84076, by decide⟩)
  · change ¬ (1077793 : ℤ) ∣ row00018_b
    norm_num [row00018_b]
  · change (row00018_a : ZMod 1077793) + (row00018_b : ZMod 1077793) * (812761 : ZMod 1077793) = 0
    norm_num [row00018_a, row00018_b]
  · rw [row00018_scaledNorm]
    change 1077793 ^ 1 ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num
  · rw [row00018_scaledNorm]
    change ¬ 1077793 ^ (1 + 1) ∣ ((-9572035329607698957320941721298069825064963443037360040644647277240121180160000000) : ℤ).natAbs
    norm_num

/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/
theorem row00018_83880_pow_dvd : Elkies28.K28Z036.datum659.primeIdeal.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00018_a row00018_b} := by
  rw [← row00018_83880_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/
theorem row00018_83880_pow_mem : scaledRaw row00018_a row00018_b ∈
    Elkies28.K28Z036.datum659.primeIdeal.asIdeal ^ 1 := by
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  rw [← row00018_83880_multiplicity]
  exact pow_multiplicity_dvd _ _

/-- The retained ordinary prime really has rational absolute norm 1077793. -/
theorem row00018_83880_retained_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime ⟨83880, by decide⟩).asIdeal.absNorm = 1077793 := by
  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020.row00018_ordinaryPrime_83880]
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z036.datum659 ⟨84076, by decide⟩]
  exact primeOfCert_absNorm _

/-- Unit-power membership simplified explicitly with pow_one. -/
theorem row00018_83880_mem : scaledRaw row00018_a row00018_b ∈ Elkies28.K28Z036.datum659.primeIdeal.asIdeal := by
  simpa only [pow_one] using row00018_83880_pow_mem

/-- Original 15, retained 15: p=29, rawRoot=11, actual exponent 1. -/
theorem row00019_00015_multiplicity : multiplicity (Elkies28.K28R000.datum000.primeIdeal)
    (Ideal.span {scaledRaw row00019_a row00019_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum000 ⟨15, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00019_a row00019_b
    (Or.inl (by norm_num [row00019_a]))
    (certOfDatum Elkies28.K28R000.datum000 ⟨15, by decide⟩)
  · change ¬ (29 : ℤ) ∣ row00019_b
    norm_num [row00019_b]
  · change (row00019_a : ZMod 29) + (row00019_b : ZMod 29) * (11 : ZMod 29) = 0
    norm_num [row00019_a, row00019_b]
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
theorem row00019_00032_multiplicity : multiplicity (Elkies28.K28R000.datum017.primeIdeal)
    (Ideal.span {scaledRaw row00019_a row00019_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum017 ⟨32, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00019_a row00019_b
    (Or.inl (by norm_num [row00019_a]))
    (certOfDatum Elkies28.K28R000.datum017 ⟨32, by decide⟩)
  · change ¬ (107 : ℤ) ∣ row00019_b
    norm_num [row00019_b]
  · change (row00019_a : ZMod 107) + (row00019_b : ZMod 107) * (33 : ZMod 107) = 0
    norm_num [row00019_a, row00019_b]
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
theorem row00019_00151_multiplicity : multiplicity (Elkies28.K28R000.datum136.primeIdeal)
    (Ideal.span {scaledRaw row00019_a row00019_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R000.datum136 ⟨151, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00019_a row00019_b
    (Or.inl (by norm_num [row00019_a]))
    (certOfDatum Elkies28.K28R000.datum136 ⟨151, by decide⟩)
  · change ¬ (773 : ℤ) ∣ row00019_b
    norm_num [row00019_b]
  · change (row00019_a : ZMod 773) + (row00019_b : ZMod 773) * (324 : ZMod 773) = 0
    norm_num [row00019_a, row00019_b]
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
theorem row00019_00539_multiplicity : multiplicity (Elkies28.K28R002.datum124.primeIdeal)
    (Ideal.span {scaledRaw row00019_a row00019_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R002.datum124 ⟨539, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00019_a row00019_b
    (Or.inl (by norm_num [row00019_a]))
    (certOfDatum Elkies28.K28R002.datum124 ⟨539, by decide⟩)
  · change ¬ (3989 : ℤ) ∣ row00019_b
    norm_num [row00019_b]
  · change (row00019_a : ZMod 3989) + (row00019_b : ZMod 3989) * (3032 : ZMod 3989) = 0
    norm_num [row00019_a, row00019_b]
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
theorem row00019_04697_multiplicity : multiplicity (Elkies28.K28R023.datum082.primeIdeal)
    (Ideal.span {scaledRaw row00019_a row00019_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R023.datum082 ⟨4697, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00019_a row00019_b
    (Or.inl (by norm_num [row00019_a]))
    (certOfDatum Elkies28.K28R023.datum082 ⟨4697, by decide⟩)
  · change ¬ (46381 : ℤ) ∣ row00019_b
    norm_num [row00019_b]
  · change (row00019_a : ZMod 46381) + (row00019_b : ZMod 46381) * (20158 : ZMod 46381) = 0
    norm_num [row00019_a, row00019_b]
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
theorem row00019_06423_multiplicity : multiplicity (Elkies28.K28R032.datum006.primeIdeal)
    (Ideal.span {scaledRaw row00019_a row00019_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R032.datum006 ⟨6423, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00019_a row00019_b
    (Or.inl (by norm_num [row00019_a]))
    (certOfDatum Elkies28.K28R032.datum006 ⟨6423, by decide⟩)
  · change ¬ (64627 : ℤ) ∣ row00019_b
    norm_num [row00019_b]
  · change (row00019_a : ZMod 64627) + (row00019_b : ZMod 64627) * (4934 : ZMod 64627) = 0
    norm_num [row00019_a, row00019_b]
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
theorem row00019_11115_multiplicity : multiplicity (Elkies28.K28R055.datum098.primeIdeal)
    (Ideal.span {scaledRaw row00019_a row00019_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28R055.datum098 ⟨11115, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00019_a row00019_b
    (Or.inl (by norm_num [row00019_a]))
    (certOfDatum Elkies28.K28R055.datum098 ⟨11115, by decide⟩)
  · change ¬ (117721 : ℤ) ∣ row00019_b
    norm_num [row00019_b]
  · change (row00019_a : ZMod 117721) + (row00019_b : ZMod 117721) * (39313 : ZMod 117721) = 0
    norm_num [row00019_a, row00019_b]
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
theorem row00019_19461_multiplicity : multiplicity (Elkies28.K28Q005.datum044.primeIdeal)
    (Ideal.span {scaledRaw row00019_a row00019_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q005.datum044 ⟨19461, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00019_a row00019_b
    (Or.inl (by norm_num [row00019_a]))
    (certOfDatum Elkies28.K28Q005.datum044 ⟨19461, by decide⟩)
  · change ¬ (218077 : ℤ) ∣ row00019_b
    norm_num [row00019_b]
  · change (row00019_a : ZMod 218077) + (row00019_b : ZMod 218077) * (11753 : ZMod 218077) = 0
    norm_num [row00019_a, row00019_b]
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
theorem row00019_26673_multiplicity : multiplicity (Elkies28.K28Q023.datum056.primeIdeal)
    (Ideal.span {scaledRaw row00019_a row00019_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q023.datum056 ⟨26673, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00019_a row00019_b
    (Or.inl (by norm_num [row00019_a]))
    (certOfDatum Elkies28.K28Q023.datum056 ⟨26673, by decide⟩)
  · change ¬ (308569 : ℤ) ∣ row00019_b
    norm_num [row00019_b]
  · change (row00019_a : ZMod 308569) + (row00019_b : ZMod 308569) * (93190 : ZMod 308569) = 0
    norm_num [row00019_a, row00019_b]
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
theorem row00019_32948_multiplicity : multiplicity (Elkies28.K28Q038.datum331.primeIdeal)
    (Ideal.span {scaledRaw row00019_a row00019_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Q038.datum331 ⟨32948, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00019_a row00019_b
    (Or.inl (by norm_num [row00019_a]))
    (certOfDatum Elkies28.K28Q038.datum331 ⟨32948, by decide⟩)
  · change ¬ (389569 : ℤ) ∣ row00019_b
    norm_num [row00019_b]
  · change (row00019_a : ZMod 389569) + (row00019_b : ZMod 389569) * (129745 : ZMod 389569) = 0
    norm_num [row00019_a, row00019_b]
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
theorem row00019_55104_multiplicity : multiplicity (Elkies28.K28Z007.datum702.primeIdeal)
    (Ideal.span {scaledRaw row00019_a row00019_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z007.datum702 ⟨55119, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00019_a row00019_b
    (Or.inl (by norm_num [row00019_a]))
    (certOfDatum Elkies28.K28Z007.datum702 ⟨55119, by decide⟩)
  · change ¬ (683489 : ℤ) ∣ row00019_b
    norm_num [row00019_b]
  · change (row00019_a : ZMod 683489) + (row00019_b : ZMod 683489) * (638327 : ZMod 683489) = 0
    norm_num [row00019_a, row00019_b]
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
theorem row00019_62465_multiplicity : multiplicity (Elkies28.K28Z015.datum086.primeIdeal)
    (Ideal.span {scaledRaw row00019_a row00019_b}) = 1 := by
  rw [datum_primeIdeal_eq_certOfDatum Elkies28.K28Z015.datum086 ⟨62503, by decide⟩]
  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert row00019_a row00019_b
    (Or.inl (by norm_num [row00019_a]))
    (certOfDatum Elkies28.K28Z015.datum086 ⟨62503, by decide⟩)
  · change ¬ (783257 : ℤ) ∣ row00019_b
    norm_num [row00019_b]
  · change (row00019_a : ZMod 783257) + (row00019_b : ZMod 783257) * (181481 : ZMod 783257) = 0
    norm_num [row00019_a, row00019_b]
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
end Elkies28.NonScalar.GeneratedPilotValuations.Rows016020
