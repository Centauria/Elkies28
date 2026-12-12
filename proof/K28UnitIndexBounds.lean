import K28FundamentalRegulator
import K28Audit.AxiomCheck

/-!
# Arithmetic about the index of a unit subgroup

This component contains no actual unit-generation or class-number claim.
-/

namespace Elkies28.K28IndexArithmetic
open NumberField

/-- A regulator lower bound and strict `hR` upper bound imply a strict lower
bound for the true unit index. -/
theorem index_mul_n_gt_of_classRatio_lt {I rR r L HR n h : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hI : rR / r = I)
    (hrR : L < rR) (hR : r * h < HR) (hn : 0 < n) (hnh : n ≤ h) :
    n * L < HR * I := by
  have hrn : r * n < HR :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hnh (le_of_lt hr)) hR
  have hI0 : 0 < I := by rw [← hI]; exact div_pos (lt_trans hL hrR) hr
  have hrL : (L / r : ℝ) < I := by
    rw [← hI]
    exact (div_lt_div_iff_of_pos_right hr).2 hrR
  have hnrL : n * (L / r) < n * I := mul_lt_mul_of_pos_left hrL hn
  calc
    n * L = n * (L / r) * r := by field_simp [ne_of_gt hr]
    _ < n * I * r := by nlinarith
    _ < HR * I := by
      have hm := mul_lt_mul_of_pos_left hrn hI0
      calc
        n * I * r = I * (r * n) := by ring
        _ < I * HR := hm
        _ = HR * I := mul_comm _ _

/-- A positive class-number divisor lower bounds the index of a family of units. -/
theorem integer_index_mul_lower_of_analytic_bounds
    {K : Type*} [Field K] [NumberField K]
    (v : Fin (Units.rank K) → (𝓞 K)ˣ) (n : ℕ) (hn : 0 < n)
    (L HR : ℝ) (hL : 0 < L) (hRU : L < Units.regOfFamily v)
    (hR : (classNumber K : ℝ) * Units.regulator K < HR)
    (hd : n ∣ classNumber K) :
    (n : ℝ) * L < HR * (Subgroup.closure (Set.range v) ⊔ Units.torsion K).index := by
  apply index_mul_n_gt_of_classRatio_lt hL (Units.regulator_pos K)
    (Units.regOfFamily_div_regulator v) hRU
    (by simpa [mul_comm] using hR) (by exact_mod_cast hn)
  have hnle : n ≤ classNumber K := Nat.le_of_dvd (classNumber_pos K) hd
  exact_mod_cast hnle

#print sig Elkies28.K28IndexArithmetic.index_mul_n_gt_of_classRatio_lt
#print sig Elkies28.K28IndexArithmetic.integer_index_mul_lower_of_analytic_bounds
#print axioms Elkies28.K28IndexArithmetic.index_mul_n_gt_of_classRatio_lt
#print axioms Elkies28.K28IndexArithmetic.integer_index_mul_lower_of_analytic_bounds
assert_axioms_only Elkies28.K28IndexArithmetic.index_mul_n_gt_of_classRatio_lt
  Elkies28.K28IndexArithmetic.integer_index_mul_lower_of_analytic_bounds

end Elkies28.K28IndexArithmetic
