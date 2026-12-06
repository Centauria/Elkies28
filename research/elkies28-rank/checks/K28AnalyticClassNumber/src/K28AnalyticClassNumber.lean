import TotalRealK28
import K28MaximalClosure
import Mathlib.NumberTheory.NumberField.DedekindZeta

/-!
# An exact analytic class-number reduction for K28

This module proves only the ordinary class-number formula and its exact
interval consequences. It does not supply a residue interval, a regulator,
ordinary generation, or integral kernel exactness.
-/

namespace Elkies28.K28AnalyticClassNumber

open NumberField

/-- K28 has torsion order two, using only its odd field degree. -/
theorem torsionOrder_K28 : NumberField.Units.torsionOrder K28Cubic.K = 2 := by
  apply NumberField.Units.torsionOrder_eq_two_of_odd_finrank
  rw [K28Cubic.finrank_K]
  norm_num

/-- The discriminant of the actual maximal order is positive. -/
theorem sqrt_Dfield_pos : 0 < Real.sqrt (K28Cubic.Dfield : ℝ) := by
  apply Real.sqrt_pos.2
  norm_num [K28Cubic.Dfield]

/-- The Dedekind residue formula, with signature and torsion constants
specialized and the accepted genuine field discriminant inserted. -/
theorem dedekindZeta_residue_K28 :
    NumberField.dedekindZeta_residue K28Cubic.K =
      (4 * NumberField.Units.regulator K28Cubic.K *
        (NumberField.classNumber K28Cubic.K : ℝ)) /
        Real.sqrt (K28Cubic.Dfield : ℝ) := by
  rw [NumberField.dedekindZeta_residue_def,
    K28TotallyReal.nrRealPlaces_eq_three,
    K28TotallyReal.nrComplexPlaces_eq_zero, torsionOrder_K28,
    ← Elkies28.K28MaximalOrder.Dfield_eq_numberField_discr]
  rw [show |(K28Cubic.Dfield : ℝ)| = (K28Cubic.Dfield : ℝ) from
    abs_of_pos (by norm_num [K28Cubic.Dfield])]
  norm_num
  ring

/-- A division-free form of the exact analytic class-number identity. -/
theorem classNumber_mul_four_regulator :
    4 * NumberField.Units.regulator K28Cubic.K *
        (NumberField.classNumber K28Cubic.K : ℝ) =
      NumberField.dedekindZeta_residue K28Cubic.K *
        Real.sqrt (K28Cubic.Dfield : ℝ) := by
  rw [dedekindZeta_residue_K28]
  field_simp [ne_of_gt sqrt_Dfield_pos]

/-- The actual K28 class number as an exact residue--discriminant--regulator
quotient. This is not a numerical approximation. -/
theorem classNumber_eq_analytic_ratio :
    (NumberField.classNumber K28Cubic.K : ℝ) =
      (NumberField.dedekindZeta_residue K28Cubic.K *
        Real.sqrt (K28Cubic.Dfield : ℝ)) /
        (4 * NumberField.Units.regulator K28Cubic.K) := by
  rw [dedekindZeta_residue_K28]
  have hR := NumberField.Units.regulator_ne_zero K28Cubic.K
  field_simp [hR, ne_of_gt sqrt_Dfield_pos]

/-- Exact equivalence between a natural class-number bound and the analytic
inequality which an unconditional residue/regulator estimate must prove. -/
theorem classNumber_lt_iff_analytic (B : ℕ) :
    NumberField.classNumber K28Cubic.K < B ↔
      NumberField.dedekindZeta_residue K28Cubic.K *
          Real.sqrt (K28Cubic.Dfield : ℝ) <
        4 * (B : ℝ) * NumberField.Units.regulator K28Cubic.K := by
  have hR : 0 < 4 * NumberField.Units.regulator K28Cubic.K :=
    mul_pos (by norm_num) (NumberField.Units.regulator_pos K28Cubic.K)
  constructor
  · intro h
    have hc : (NumberField.classNumber K28Cubic.K : ℝ) < (B : ℝ) := by
      exact_mod_cast h
    have hm := (mul_lt_mul_iff_of_pos_left hR).2 hc
    rw [classNumber_mul_four_regulator] at hm
    convert hm using 1 <;> ring
  · intro h
    have hm : 4 * NumberField.Units.regulator K28Cubic.K *
        (NumberField.classNumber K28Cubic.K : ℝ) <
          4 * NumberField.Units.regulator K28Cubic.K * (B : ℝ) := by
      rw [classNumber_mul_four_regulator]
      convert h using 1 <;> ring
    have hc := (mul_lt_mul_iff_of_pos_left hR).1 hm
    exact_mod_cast hc

/-- An analytic interval with integer endpoints determines the exact class
number. The interval concerns residue, discriminant and regulator only. -/
theorem classNumber_eq_of_analytic_mem_Ico {n : ℕ}
    (hl : 4 * (n : ℝ) * NumberField.Units.regulator K28Cubic.K ≤
      NumberField.dedekindZeta_residue K28Cubic.K *
        Real.sqrt (K28Cubic.Dfield : ℝ))
    (hu : NumberField.dedekindZeta_residue K28Cubic.K *
        Real.sqrt (K28Cubic.Dfield : ℝ) <
      4 * (((n + 1 : ℕ) : ℝ)) * NumberField.Units.regulator K28Cubic.K) :
    NumberField.classNumber K28Cubic.K = n := by
  have hR : 0 < 4 * NumberField.Units.regulator K28Cubic.K :=
    mul_pos (by norm_num) (NumberField.Units.regulator_pos K28Cubic.K)
  have hl' : 4 * NumberField.Units.regulator K28Cubic.K * (n : ℝ) ≤
      NumberField.dedekindZeta_residue K28Cubic.K *
        Real.sqrt (K28Cubic.Dfield : ℝ) := by
    convert hl using 1 <;> ring
  rw [← classNumber_mul_four_regulator] at hl'
  have hnl : (n : ℝ) ≤ (NumberField.classNumber K28Cubic.K : ℝ) :=
    (mul_le_mul_iff_of_pos_left hR).1 hl'
  have hu' : NumberField.dedekindZeta_residue K28Cubic.K *
      Real.sqrt (K28Cubic.Dfield : ℝ) <
        4 * NumberField.Units.regulator K28Cubic.K * (((n + 1 : ℕ) : ℝ)) := by
    convert hu using 1 <;> ring
  rw [← classNumber_mul_four_regulator] at hu'
  have hnu : (NumberField.classNumber K28Cubic.K : ℝ) < (((n + 1 : ℕ) : ℝ)) :=
    (mul_lt_mul_iff_of_pos_left hR).1 hu'
  have hnl' : n ≤ NumberField.classNumber K28Cubic.K := by exact_mod_cast hnl
  have hnu' : NumberField.classNumber K28Cubic.K < n + 1 := by exact_mod_cast hnu
  omega

/-- The cardinality used by the ordinary integral-kernel criterion is the
standard number-field class number. -/
theorem natCard_ordinaryClassGroup :
    Nat.card (Additive (ClassGroup (𝓞 K28Cubic.K))) =
      NumberField.classNumber K28Cubic.K := by
  simp [NumberField.classNumber, Nat.card_eq_fintype_card]

/-- The literal analytic equivalent of the old `h < 2^22` target. -/
theorem classNumber_lt_two_pow_22_iff_analytic :
    NumberField.classNumber K28Cubic.K < 2 ^ 22 ↔
      NumberField.dedekindZeta_residue K28Cubic.K *
          Real.sqrt (K28Cubic.Dfield : ℝ) <
        2 ^ 24 * NumberField.Units.regulator K28Cubic.K := by
  rw [classNumber_lt_iff_analytic]
  norm_num

/-- Cardinality version of the exact interval producer. -/
theorem natCard_ordinaryClassGroup_eq_of_analytic_mem_Ico {n : ℕ}
    (hl : 4 * (n : ℝ) * NumberField.Units.regulator K28Cubic.K ≤
      NumberField.dedekindZeta_residue K28Cubic.K *
        Real.sqrt (K28Cubic.Dfield : ℝ))
    (hu : NumberField.dedekindZeta_residue K28Cubic.K *
        Real.sqrt (K28Cubic.Dfield : ℝ) <
      4 * (((n + 1 : ℕ) : ℝ)) * NumberField.Units.regulator K28Cubic.K) :
    Nat.card (Additive (ClassGroup (𝓞 K28Cubic.K))) = n := by
  rw [natCard_ordinaryClassGroup]
  exact classNumber_eq_of_analytic_mem_Ico hl hu

#print sig Elkies28.K28AnalyticClassNumber.torsionOrder_K28
#print sig Elkies28.K28AnalyticClassNumber.sqrt_Dfield_pos
#print sig Elkies28.K28AnalyticClassNumber.dedekindZeta_residue_K28
#print sig Elkies28.K28AnalyticClassNumber.classNumber_mul_four_regulator
#print sig Elkies28.K28AnalyticClassNumber.classNumber_eq_analytic_ratio
#print sig Elkies28.K28AnalyticClassNumber.classNumber_lt_iff_analytic
#print sig Elkies28.K28AnalyticClassNumber.classNumber_eq_of_analytic_mem_Ico
#print sig Elkies28.K28AnalyticClassNumber.natCard_ordinaryClassGroup
#print sig Elkies28.K28AnalyticClassNumber.classNumber_lt_two_pow_22_iff_analytic
#print sig Elkies28.K28AnalyticClassNumber.natCard_ordinaryClassGroup_eq_of_analytic_mem_Ico

#print axioms Elkies28.K28AnalyticClassNumber.torsionOrder_K28
#print axioms Elkies28.K28AnalyticClassNumber.sqrt_Dfield_pos
#print axioms Elkies28.K28AnalyticClassNumber.dedekindZeta_residue_K28
#print axioms Elkies28.K28AnalyticClassNumber.classNumber_mul_four_regulator
#print axioms Elkies28.K28AnalyticClassNumber.classNumber_eq_analytic_ratio
#print axioms Elkies28.K28AnalyticClassNumber.classNumber_lt_iff_analytic
#print axioms Elkies28.K28AnalyticClassNumber.classNumber_eq_of_analytic_mem_Ico
#print axioms Elkies28.K28AnalyticClassNumber.natCard_ordinaryClassGroup
#print axioms Elkies28.K28AnalyticClassNumber.classNumber_lt_two_pow_22_iff_analytic
#print axioms Elkies28.K28AnalyticClassNumber.natCard_ordinaryClassGroup_eq_of_analytic_mem_Ico

end Elkies28.K28AnalyticClassNumber
