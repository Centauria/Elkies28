import Mathlib
import K28Audit.AxiomCheck

/-!
# The only three-point inequality needed by Route E

For `h_c u = u / (u + c)`, the gap at the three points `1/4`, `9/25`, `1`
is an explicit nonnegative rational function of `c`.  This avoids developing a
general concavity API merely to justify the numerical interpolation step.
-/

namespace Elkies28.RouteE

/-- The exact three-point gap for one zero contribution. -/
theorem threePoint_zero_gap (c : ℝ) (hc : 0 ≤ c) :
    0 ≤ (9 / 25 : ℝ) / (9 / 25 + c) -
      (64 / 75 : ℝ) * ((1 / 4 : ℝ) / (1 / 4 + c)) -
      (11 / 75 : ℝ) * (1 / (1 + c)) := by
  have h₁ : (1 : ℝ) + c ≠ 0 := by positivity
  have h₄ : (1 : ℝ) + 4 * c ≠ 0 := by positivity
  have h₉ : (9 : ℝ) + 25 * c ≠ 0 := by positivity
  have hidentity :
      (9 / 25 : ℝ) / (9 / 25 + c) -
          (64 / 75 : ℝ) * ((1 / 4 : ℝ) / (1 / 4 + c)) -
          (11 / 75 : ℝ) * (1 / (1 + c)) =
        176 * c / (25 * (1 + c) * (1 + 4 * c) * (9 + 25 * c)) := by
    field_simp
    ring
  rw [hidentity]
  positivity

assert_axioms_only threePoint_zero_gap

end Elkies28.RouteE
