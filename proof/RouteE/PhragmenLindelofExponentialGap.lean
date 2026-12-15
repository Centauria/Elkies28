import Mathlib.Analysis.Complex.PhragmenLindelof
import K28Audit.AxiomCheck

/-!
# An exponential-gap form of the right-half-plane Phragmen–Lindelöf principle

This module is deliberately independent of number fields, class groups and ERH.
It packages the growth and boundary estimates needed when a bounded holomorphic
function is multiplied by an exponential weight.  The real-axis boundedness
hypothesis is kept explicit; later Dirichlet-tail arguments discharge it.
-/

open Set Filter Asymptotics Bornology
open scoped Topology

namespace Elkies28.RouteE

/-- Multiply a function bounded on a closed translated right half-plane by
`exp (ell z)`.  The Phragmen–Lindelöf principle propagates the imaginary-axis
bound to every point of the closed right half-plane.

The growth exponent is exactly one, hence strictly below the exponent two in
Mathlib's right-half-plane theorem. -/
theorem exp_mul_norm_le_of_right_half_plane
    (Q : ℂ → ℂ) (b ell M : ℝ)
    (hQdiff : DiffContOnCl ℂ Q {s : ℂ | b < s.re})
    (hQbound : ∀ s : ℂ, b ≤ s.re → ‖Q s‖ ≤ M)
    (hreal : IsBoundedUnder (· ≤ ·) atTop fun x : ℝ =>
      ‖Complex.exp ((x : ℂ) * (ell : ℂ)) * Q ((b : ℂ) + (x : ℂ))‖)
    {z : ℂ} (hz : 0 ≤ z.re) :
    Real.exp (z.re * ell) * ‖Q ((b : ℂ) + z)‖ ≤ M := by
  let F : ℂ → ℂ := fun w => Complex.exp (w * (ell : ℂ)) * Q ((b : ℂ) + w)
  have haffine : DiffContOnCl ℂ (fun w : ℂ => (b : ℂ) + w) {w : ℂ | 0 < w.re} := by
    constructor <;> fun_prop
  have hcomp : DiffContOnCl ℂ (fun w : ℂ => Q ((b : ℂ) + w)) {w : ℂ | 0 < w.re} := by
    have hmaps : MapsTo (fun w : ℂ => (b : ℂ) + w)
        {w : ℂ | 0 < w.re} {s : ℂ | b < s.re} := by
      intro w hw
      simpa only [mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, lt_add_iff_pos_right] using hw
    simpa only [Function.comp_def] using hQdiff.comp haffine hmaps
  have hexp : DiffContOnCl ℂ (fun w : ℂ => Complex.exp (w * (ell : ℂ)))
      {w : ℂ | 0 < w.re} :=
    (differentiable_id.mul_const (ell : ℂ)).cexp.diffContOnCl
  have hd : DiffContOnCl ℂ F {w : ℂ | 0 < w.re} := by
    simpa only [F, smul_eq_mul] using hexp.smul hcomp
  have hnorm (w : ℂ) :
      ‖F w‖ = Real.exp (w.re * ell) * ‖Q ((b : ℂ) + w)‖ := by
    simp only [F, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have hgrowth : ∃ c < (2 : ℝ), ∃ B,
      F =O[cobounded ℂ ⊓ 𝓟 {w : ℂ | 0 < w.re}]
        fun w => Real.exp (B * ‖w‖ ^ c) := by
    refine ⟨1, by norm_num, |ell|, IsBigO.of_bound (max M 0) ?_⟩
    refine eventually_inf_principal.2 <| Eventually.of_forall fun w hw => ?_
    have hwre : b ≤ ((b : ℂ) + w).re := by
      simp only [Complex.add_re, Complex.ofReal_re, le_add_iff_nonneg_right]
      exact hw.le
    have hexp_le : Real.exp (w.re * ell) ≤ Real.exp (|ell| * ‖w‖ ^ (1 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      calc
        w.re * ell ≤ |w.re * ell| := le_abs_self _
        _ = |w.re| * |ell| := abs_mul _ _
        _ ≤ ‖w‖ * |ell| := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm w) (abs_nonneg ell)
        _ = |ell| * ‖w‖ ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
    rw [hnorm]
    calc
      Real.exp (w.re * ell) * ‖Q ((b : ℂ) + w)‖
          ≤ Real.exp (w.re * ell) * max M 0 :=
        mul_le_mul_of_nonneg_left ((hQbound _ hwre).trans (le_max_left _ _))
          (Real.exp_pos _).le
      _ ≤ Real.exp (|ell| * ‖w‖ ^ (1 : ℝ)) * max M 0 :=
        mul_le_mul_of_nonneg_right hexp_le (le_max_right _ _)
      _ = max M 0 * ‖Real.exp (|ell| * ‖w‖ ^ (1 : ℝ))‖ := by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        ring
  have him : ∀ x : ℝ, ‖F (x * Complex.I)‖ ≤ M := by
    intro x
    rw [hnorm]
    have hb : b ≤ ((b : ℂ) + x * Complex.I).re := by simp
    simpa using hQbound ((b : ℂ) + x * Complex.I) hb
  have hPL := PhragmenLindelof.right_half_plane_of_bounded_on_real
    (C := M) hd hgrowth hreal him hz
  rw [hnorm] at hPL
  exact hPL

#print sig Elkies28.RouteE.exp_mul_norm_le_of_right_half_plane
assert_axioms_only Elkies28.RouteE.exp_mul_norm_le_of_right_half_plane

end Elkies28.RouteE
