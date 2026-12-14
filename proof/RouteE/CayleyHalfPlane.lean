import Mathlib
import K28Audit.AxiomCheck

/-!
# Cayley estimate on a shifted right half-plane

For positive real `a`, inversion on `a + {Re z ≥ 0}` has diameter at most
`1/a`.  This is the analytic-input-free estimate used for the Route E function
`Q`; it does not mention zeta functions or logarithmic derivatives.
-/

namespace Elkies28.RouteE

theorem norm_cayley_le_one {a : ℝ} (ha : 0 < a) {x : ℂ} (hx : 0 ≤ x.re) :
    ‖((a : ℂ) - x) / ((a : ℂ) + x)‖ ≤ 1 := by
  have hden : (a : ℂ) + x ≠ 0 := by
    intro hzero
    have hre := congrArg Complex.re hzero
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have hsq : ‖(a : ℂ) - x‖ ^ 2 ≤ ‖(a : ℂ) + x‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, zero_sub, mul_neg, neg_mul]
    nlinarith [mul_nonneg ha.le hx]
  rw [norm_div, div_le_one (norm_pos_iff.mpr hden)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The Möbius factor `B(s)=(s-1)/s` is bounded by one on the closed
half-plane `1/2 ≤ Re s`. -/
theorem norm_sub_one_div_self_le_one {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖(s - 1) / s‖ ≤ 1 := by
  have hs0 : s ≠ 0 := by
    intro hzero
    rw [hzero] at hs
    norm_num at hs
  rw [norm_div, div_le_one (norm_pos_iff.mpr hs0)]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
  nlinarith

/-- Clearing the two pole factors gives the numerator identity used in `Q`.
This identity is not used directly at the removable point `s=1`. -/
theorem sub_one_div_self_mul_poleTerm (s : ℂ) (hs0 : s ≠ 0) (hs1 : s - 1 ≠ 0) :
    ((s - 1) / s) * (1 / s + 1 / (s - 1)) = 1 - ((s - 1) / s) ^ 2 := by
  field_simp [hs0, hs1]
  ring

/-- Diameter of the image of the shifted right half-plane under inversion. -/
theorem norm_inv_add_sub_inv_add_le {a : ℝ} (ha : 0 < a)
    {x y : ℂ} (hx : 0 ≤ x.re) (hy : 0 ≤ y.re) :
    ‖((a : ℂ) + x)⁻¹ - ((a : ℂ) + y)⁻¹‖ ≤ 1 / a := by
  have hx0 : (a : ℂ) + x ≠ 0 := by
    intro hzero
    have hre := congrArg Complex.re hzero
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have hy0 : (a : ℂ) + y ≠ 0 := by
    intro hzero
    have hre := congrArg Complex.re hzero
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have hidentity :
      ((a : ℂ) + x)⁻¹ - ((a : ℂ) + y)⁻¹ =
        ((2 * a : ℝ) : ℂ)⁻¹ *
          (((a : ℂ) - x) / ((a : ℂ) + x) -
            ((a : ℂ) - y) / ((a : ℂ) + y)) := by
    field_simp [hx0, hy0, ha.ne']
    push_cast
    ring
  rw [hidentity]
  calc
    ‖((2 * a : ℝ) : ℂ)⁻¹ *
          (((a : ℂ) - x) / ((a : ℂ) + x) - ((a : ℂ) - y) / ((a : ℂ) + y))‖ =
        (2 * a)⁻¹ * ‖((a : ℂ) - x) / ((a : ℂ) + x) -
          ((a : ℂ) - y) / ((a : ℂ) + y)‖ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    _ ≤ (2 * a)⁻¹ * 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        ‖((a : ℂ) - x) / ((a : ℂ) + x) - ((a : ℂ) - y) / ((a : ℂ) + y)‖ ≤
            ‖((a : ℂ) - x) / ((a : ℂ) + x)‖ +
              ‖((a : ℂ) - y) / ((a : ℂ) + y)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (norm_cayley_le_one ha hx) (norm_cayley_le_one ha hy)
        _ = 2 := by norm_num
    _ = 1 / a := by field_simp [ha.ne']

assert_axioms_only norm_cayley_le_one
assert_axioms_only norm_sub_one_div_self_le_one
assert_axioms_only sub_one_div_self_mul_poleTerm
assert_axioms_only norm_inv_add_sub_inv_add_le

theorem norm_inv_add_le {a : ℝ} (ha : 0 < a) {x : ℂ} (hx : 0 ≤ x.re) :
    ‖((a : ℂ) + x)⁻¹‖ ≤ 1 / a := by
  have hnorm : a ≤ ‖(a : ℂ) + x‖ := by
    calc
      a ≤ ((a : ℂ) + x).re := by simp only [Complex.add_re, Complex.ofReal_re]; linarith
      _ ≤ ‖(a : ℂ) + x‖ := Complex.re_le_norm _
  rw [norm_inv]
  simpa [one_div] using one_div_le_one_div_of_le ha hnorm

/-- The exact numerator appearing in Route E's bounded auxiliary function. -/
noncomputable def qCayley (a : ℝ) (B x y : ℂ) : ℂ :=
  (1 - B ^ 2 - B * (x - y)) / (((a : ℂ) + x) * ((a : ℂ) + y))

/-- Split the Route E numerator into a product term and a Cayley-diameter
term. -/
theorem qCayley_eq_expanded {a : ℝ} (ha : 0 < a)
    {B x y : ℂ} (hx : 0 ≤ x.re) (hy : 0 ≤ y.re) :
    qCayley a B x y =
      (1 - B ^ 2) * (((a : ℂ) + x)⁻¹ * ((a : ℂ) + y)⁻¹) +
        B * (((a : ℂ) + x)⁻¹ - ((a : ℂ) + y)⁻¹) := by
  have hx0 : (a : ℂ) + x ≠ 0 := by
    intro hzero
    have hre := congrArg Complex.re hzero
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have hy0 : (a : ℂ) + y ≠ 0 := by
    intro hzero
    have hre := congrArg Complex.re hzero
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  rw [qCayley]
  field_simp [hx0, hy0]
  ring

/-- Uniform half-plane bound for the exact Route E auxiliary numerator. -/
theorem norm_qCayley_le {a : ℝ} (ha : 0 < a) {B x y : ℂ}
    (hB : ‖B‖ ≤ 1) (hx : 0 ≤ x.re) (hy : 0 ≤ y.re) :
    ‖qCayley a B x y‖ ≤ 1 / a + 2 / a ^ 2 := by
  have hBsquare : ‖B ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    nlinarith [norm_nonneg B]
  have hnum : ‖1 - B ^ 2‖ ≤ 2 := by
    calc
      ‖1 - B ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖B ^ 2‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  have hprod : ‖((a : ℂ) + x)⁻¹ * ((a : ℂ) + y)⁻¹‖ ≤ (1 / a) * (1 / a) := by
    rw [norm_mul]
    exact mul_le_mul (norm_inv_add_le ha hx) (norm_inv_add_le ha hy)
      (norm_nonneg _) (by positivity)
  rw [qCayley_eq_expanded ha hx hy]
  calc
    ‖(1 - B ^ 2) * (((a : ℂ) + x)⁻¹ * ((a : ℂ) + y)⁻¹) +
        B * (((a : ℂ) + x)⁻¹ - ((a : ℂ) + y)⁻¹)‖ ≤
      ‖(1 - B ^ 2) * (((a : ℂ) + x)⁻¹ * ((a : ℂ) + y)⁻¹)‖ +
        ‖B * (((a : ℂ) + x)⁻¹ - ((a : ℂ) + y)⁻¹)‖ := norm_add_le _ _
    _ ≤ 2 / a ^ 2 + 1 / a := by
      apply add_le_add
      · calc
          ‖(1 - B ^ 2) * (((a : ℂ) + x)⁻¹ * ((a : ℂ) + y)⁻¹)‖ =
              ‖1 - B ^ 2‖ * ‖((a : ℂ) + x)⁻¹ * ((a : ℂ) + y)⁻¹‖ := norm_mul _ _
          _ ≤ 2 * ((1 / a) * (1 / a)) :=
            mul_le_mul hnum hprod (norm_nonneg _) (by norm_num)
          _ = 2 / a ^ 2 := by field_simp [ha.ne']
      · calc
          ‖B * (((a : ℂ) + x)⁻¹ - ((a : ℂ) + y)⁻¹)‖ =
              ‖B‖ * ‖((a : ℂ) + x)⁻¹ - ((a : ℂ) + y)⁻¹‖ := norm_mul _ _
          _ ≤ 1 * (1 / a) :=
            mul_le_mul hB (norm_inv_add_sub_inv_add_le ha hx hy)
              (norm_nonneg _) zero_le_one
          _ = 1 / a := one_mul _
    _ = 1 / a + 2 / a ^ 2 := by ring

assert_axioms_only norm_inv_add_le
assert_axioms_only qCayley_eq_expanded
assert_axioms_only norm_qCayley_le

end Elkies28.RouteE
