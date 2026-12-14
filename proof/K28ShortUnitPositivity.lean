import K28KummerTotalPositivity
import K28IntegralTriple
import K28ActualTwoTorsionShort
import K28Audit.AxiomCheck

/-!
# Exact positivity and non-positivity of the short Kummer candidates

The polynomial image of `shortUnit i` has a straightforward quadratic numerator
in each real embedding of the K28 cubic.  A midpoint and derivative bound on the
existing integer brackets gives strict signs.  The three-root classification
from `K28KummerTotalPositivity` then handles every real embedding.  These proofs
do not supply ordinary Hecke characters, finite-place support, class generation,
or a bound on the original curve's rank.
-/

open Polynomial NumberField

namespace Elkies28.K28ShortUnitPositivity

noncomputable section

open K28Cubic
open K28IntegralTriple
open K28ActualTwoTorsionShort
open K28PositivityPrototype

open scoped BigOperators


/-- The quadratic polynomial whose Taylor bound is checked at integer endpoints. -/
def quad (a b c r : ℝ) : ℝ := a + b * r + c * r ^ 2


/-- Half-width times the absolute first-derivative and curvature bounds. -/
def quadMargin (b c l u : ℝ) : ℝ :=
  ((u - l) / 2) *
    (|b + 2 * c * ((l + u) / 2)| + |c| * ((u - l) / 2))


/-- A quadratic error estimate through the midpoint of an open interval. -/
theorem quadratic_error_le_quadMargin {b c l u r : ℝ}
    (hl : l < r) (hu : r < u) :
    |(b + 2 * c * ((l + u) / 2)) * (r - (l + u) / 2) +
      c * ((r - (l + u) / 2) * (r - (l + u) / 2))| ≤ quadMargin b c l u := by
  have hw : 0 ≤ (u - l) / 2 := by linarith
  have hd : |r - (l + u) / 2| ≤ (u - l) / 2 := by
    apply (abs_lt.2 ⟨?_, ?_⟩).le <;> linarith
  have h₁ :
      |(b + 2 * c * ((l + u) / 2)) * (r - (l + u) / 2)| ≤
        |b + 2 * c * ((l + u) / 2)| * ((u - l) / 2) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
  have h₂ :
      |c * ((r - (l + u) / 2) * (r - (l + u) / 2))| ≤
        |c| * ((u - l) / 2 * ((u - l) / 2)) := by
    rw [abs_mul, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
    exact mul_le_mul hd hd (abs_nonneg _) hw
  calc
    |(b + 2 * c * ((l + u) / 2)) * (r - (l + u) / 2) +
        c * ((r - (l + u) / 2) * (r - (l + u) / 2))|
      ≤ |(b + 2 * c * ((l + u) / 2)) * (r - (l + u) / 2)| +
          |c * ((r - (l + u) / 2) * (r - (l + u) / 2))| := abs_add_le _ _
    _ ≤ |b + 2 * c * ((l + u) / 2)| * ((u - l) / 2) +
          |c| * ((u - l) / 2 * ((u - l) / 2)) := add_le_add h₁ h₂
    _ = quadMargin b c l u := by dsimp [quadMargin]; ring


theorem quad_pos_of_midpoint_margin {a b c l u r : ℝ}
    (hl : l < r) (hu : r < u)
    (hm : 0 < quad a b c ((l + u) / 2) - quadMargin b c l u) :
    0 < quad a b c r := by
  have he := quadratic_error_le_quadMargin (b := b) (c := c) hl hu
  have heq : quad a b c r = quad a b c ((l + u) / 2) +
      ((b + 2 * c * ((l + u) / 2)) * (r - (l + u) / 2) +
        c * ((r - (l + u) / 2) * (r - (l + u) / 2))) := by
    dsimp [quad]
    ring
  rw [heq]
  have hlo := (abs_le.1 he).1
  linarith


theorem quad_neg_of_midpoint_margin {a b c l u r : ℝ}
    (hl : l < r) (hu : r < u)
    (hm : quad a b c ((l + u) / 2) + quadMargin b c l u < 0) :
    quad a b c r < 0 := by
  have he := quadratic_error_le_quadMargin (b := b) (c := c) hl hu
  have heq : quad a b c r = quad a b c ((l + u) / 2) +
      ((b + 2 * c * ((l + u) / 2)) * (r - (l + u) / 2) +
        c * ((r - (l + u) / 2) * (r - (l + u) / 2))) := by
    dsimp [quad]
    ring
  rw [heq]
  have hhi := (abs_le.1 he).2
  linarith


/-- Exact image of the second integral generator at a real root. -/
theorem realEmb_xi (r : ℝ) (hr : K28Cubic.hR.eval r = 0) :
    K28TotallyReal.realEmb r hr K28EtaGenerator.xi =
      (r ^ 2 - (K28Cubic.k : ℝ) * r - 2 * (K28EtaGenerator.xiD : ℝ)) /
        (K28Cubic.c1 : ℝ) := by
  simp [K28EtaGenerator.xi, K28TotallyReal.realEmb, map_ofNat]


/-- Exact image of `shortUnit i` under the embedding attached to a real root. -/
theorem realEmb_shortUnit (i : Fin 22) (r : ℝ) (hr : K28Cubic.hR.eval r = 0) :
    K28TotallyReal.realEmb r hr (shortUnit i : K28Cubic.K) =
      (((((shortZ i).1 : ℤ) * c1 - 2 * (shortZ i).2.2 * K28EtaGenerator.xiD : ℤ) : ℝ) +
        ((((shortZ i).2.1 : ℤ) * c1 - (shortZ i).2.2 * k : ℤ) * r) +
        (shortZ i).2.2 * r ^ 2) / (c1 : ℝ) := by
  have hθ : K28TotallyReal.realEmb r hr
      ((algebraMap (𝓞 K28Cubic.K) K28Cubic.K) K28PrimeThree.theta) = r := by
    change K28TotallyReal.realEmb r hr (AdjoinRoot.root K28Cubic.hQ) = r
    exact K28TotallyReal.realEmb_root r hr
  rw [coe_shortUnit]
  simp only [K28IntegralTriple.eval, map_add, map_mul, map_intCast,
    K28EtaGenerator.eta_coe, realEmb_xi, hθ]
  push_cast
  have hc : (c1 : ℝ) ≠ 0 := by exact_mod_cast K28Cubic.c1_ne_zero
  field_simp [hc]
  ring


/-- The numerator above, with integer coefficients kept explicit. -/
def shortNumerator (i : Fin 22) (r : ℝ) : ℝ :=
  (((((shortZ i).1 : ℤ) * c1 - 2 * (shortZ i).2.2 * K28EtaGenerator.xiD : ℤ) : ℝ) +
    ((((shortZ i).2.1 : ℤ) * c1 - (shortZ i).2.2 * k : ℤ) * r) +
    (shortZ i).2.2 * r ^ 2)


/-- Existing integer brackets at the three real roots settle total positivity. -/
theorem shortUnit_isTotallyPositive_of_three_intervals (i : Fin 22)
    (h₁ : 0 < shortNumerator i (((root1Lower : ℝ) + root1Upper) / 2) -
      quadMargin (((shortZ i).2.1 * c1 - (shortZ i).2.2 * k : ℤ) : ℝ)
        (shortZ i).2.2 root1Lower root1Upper)
    (h₂ : 0 < shortNumerator i (((root2Lower : ℝ) + root2Upper) / 2) -
      quadMargin (((shortZ i).2.1 * c1 - (shortZ i).2.2 * k : ℤ) : ℝ)
        (shortZ i).2.2 root2Lower root2Upper)
    (h₃ : 0 < shortNumerator i (((root3Lower : ℝ) + root3Upper) / 2) -
      quadMargin (((shortZ i).2.1 * c1 - (shortZ i).2.2 * k : ℤ) : ℝ)
        (shortZ i).2.2 root3Lower root3Upper) :
    New.IsTotallyPositive (shortUnit i : K28Cubic.K) := by
  apply isTotallyPositive_of_forall_realEmb
  intro r hr
  rcases eq_three_of_hR_eval_eq_zero root1_lt_root2 root2_lt_root3
    root1_eval root2_eval root3_eval hr with rfl | rfl | rfl
  · rw [realEmb_shortUnit]
    apply div_pos _ (by norm_num [K28Cubic.c1])
    exact quad_pos_of_midpoint_margin root1_lower root1_upper h₁
  · rw [realEmb_shortUnit]
    apply div_pos _ (by norm_num [K28Cubic.c1])
    exact quad_pos_of_midpoint_margin root2_lower root2_upper h₂
  · rw [realEmb_shortUnit]
    apply div_pos _ (by norm_num [K28Cubic.c1])
    exact quad_pos_of_midpoint_margin root3_lower root3_upper h₃


/-- A strict negative value at the explicit first real embedding refutes total positivity. -/
theorem not_isTotallyPositive_of_first_interval (i : Fin 22)
    (hm : shortNumerator i (((root1Lower : ℝ) + root1Upper) / 2) +
      quadMargin (((shortZ i).2.1 * c1 - (shortZ i).2.2 * k : ℤ) : ℝ)
        (shortZ i).2.2 root1Lower root1Upper < 0) :
    ¬ New.IsTotallyPositive (shortUnit i : K28Cubic.K) := by
  intro hpos
  have hp := hpos (K28TotallyReal.realEmb root1 root1_eval)
  rw [realEmb_shortUnit] at hp
  have hnum : shortNumerator i root1 < 0 := by
    simpa only [shortNumerator, quad] using
      (quad_neg_of_midpoint_margin root1_lower root1_upper hm)
  have hcpos : (0 : ℝ) < c1 := by norm_num [K28Cubic.c1]
  exact (not_lt_of_gt hp) (div_neg_of_neg_of_pos hnum hcpos)


/-- The fourteen entries which are strictly positive at all three real roots. -/
def positiveShortIndices : List (Fin 22) :=
  [0, 1, 2, 3, 5, 6, 7, 8, 12, 13, 14, 15, 17, 18]


/-- The eight entries for which literal positivity of the short root fails. -/
def nonpositiveShortIndices : List (Fin 22) :=
  [4, 9, 10, 11, 16, 19, 20, 21]


theorem shortUnit_totallyPositive_of_mem_positive (i : Fin 22)
    (hi : i ∈ positiveShortIndices) : New.IsTotallyPositive (shortUnit i : K28Cubic.K) := by
  fin_cases i <;> simp [positiveShortIndices] at hi <;>
    apply shortUnit_isTotallyPositive_of_three_intervals <;>
    norm_num [shortNumerator, quadMargin, shortZ, K28Cubic.c1, K28Cubic.k, K28EtaGenerator.xiD,
      root1Lower, root1Upper, root2Lower, root2Upper, root3Lower, root3Upper]


theorem shortUnit_not_totallyPositive_of_mem_nonpositive (i : Fin 22)
    (hi : i ∈ nonpositiveShortIndices) : ¬ New.IsTotallyPositive (shortUnit i : K28Cubic.K) := by
  fin_cases i <;> simp [nonpositiveShortIndices] at hi <;>
    apply not_isTotallyPositive_of_first_interval <;>
    norm_num [shortNumerator, quadMargin, shortZ, K28Cubic.c1, K28Cubic.k, K28EtaGenerator.xiD,
      root1Lower, root1Upper, root2Lower, root2Upper, root3Lower, root3Upper]


/-- The complete classification of all twenty-two short candidates. -/
theorem shortUnit_totallyPositive_iff_mem_positive (i : Fin 22) :
    New.IsTotallyPositive (shortUnit i : K28Cubic.K) ↔ i ∈ positiveShortIndices := by
  by_cases hi : i ∈ positiveShortIndices
  · have hp := shortUnit_totallyPositive_of_mem_positive i hi
    exact iff_of_true hp hi
  · have hn : i ∈ nonpositiveShortIndices := by
      fin_cases i <;> simp_all [positiveShortIndices, nonpositiveShortIndices]
    have hp := shortUnit_not_totallyPositive_of_mem_nonpositive i hn
    exact iff_of_false hp hi

end
end Elkies28.K28ShortUnitPositivity

#print sig Elkies28.K28ShortUnitPositivity.quadratic_error_le_quadMargin
#print sig Elkies28.K28ShortUnitPositivity.realEmb_xi
#print sig Elkies28.K28ShortUnitPositivity.realEmb_shortUnit
#print sig Elkies28.K28ShortUnitPositivity.shortUnit_isTotallyPositive_of_three_intervals
#print sig Elkies28.K28ShortUnitPositivity.not_isTotallyPositive_of_first_interval
#print sig Elkies28.K28ShortUnitPositivity.shortUnit_totallyPositive_of_mem_positive
#print sig Elkies28.K28ShortUnitPositivity.shortUnit_not_totallyPositive_of_mem_nonpositive
assert_axioms_only Elkies28.K28ShortUnitPositivity.quadratic_error_le_quadMargin
assert_axioms_only Elkies28.K28ShortUnitPositivity.realEmb_xi
assert_axioms_only Elkies28.K28ShortUnitPositivity.realEmb_shortUnit
assert_axioms_only Elkies28.K28ShortUnitPositivity.shortUnit_isTotallyPositive_of_three_intervals
assert_axioms_only Elkies28.K28ShortUnitPositivity.not_isTotallyPositive_of_first_interval
assert_axioms_only Elkies28.K28ShortUnitPositivity.shortUnit_totallyPositive_of_mem_positive
assert_axioms_only Elkies28.K28ShortUnitPositivity.shortUnit_not_totallyPositive_of_mem_nonpositive
#print sig Elkies28.K28ShortUnitPositivity.shortUnit_totallyPositive_iff_mem_positive
assert_axioms_only Elkies28.K28ShortUnitPositivity.shortUnit_totallyPositive_iff_mem_positive
assert_axioms_only Elkies28.K28ShortUnitPositivity.shortUnit_totallyPositive_iff_mem_positive
