import K28Audit.AxiomCheck
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville

/-!
# Analytic estimates for the finite zero truncations

This file contains the function-theoretic part of the center-at-`1` argument.
It is deliberately independent of the completed xi function.
-/

open scoped Topology
open Set Metric Filter

namespace Elkies28.RouteE

/-- Maximum-modulus transport from the outer `2R` circle to the inner `R` disc. -/
theorem norm_le_inner_of_norm_le_outer {H : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hH : Differentiable ℂ H)
    (houter : ∀ w : ℂ, dist w 1 = 2 * R → ‖H w‖ ≤ M) {z : ℂ}
    (hz : z ∈ ball (1 : ℂ) R) : ‖H z‖ ≤ M := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    hH.diffContOnCl (z := z)
  · intro w hw
    rw [frontier_ball _ (by positivity : (2 * R) ≠ 0)] at hw
    exact houter w (mem_sphere.mp hw)
  · exact subset_closure (mem_ball.mpr ((mem_ball.mp hz).trans (by linarith)))

/-- A normalized holomorphic logarithm on a disc on which `H` has no zeros.
The primitive construction avoids having to prove that a merely continuous branch
of the logarithm is holomorphic. -/
theorem exists_normalized_log {H : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hH : Differentiable ℂ H) (hH1 : H 1 = 1)
    (hHne : ∀ z ∈ ball (1 : ℂ) R, H z ≠ 0) :
    ∃ L : ℂ → ℂ, L 1 = 0 ∧ DifferentiableOn ℂ L (ball 1 R) ∧
      EqOn (Complex.exp ∘ L) H (ball 1 R) ∧
      EqOn (deriv L) (logDeriv H) (ball 1 R) := by
  have hlog : DifferentiableOn ℂ (logDeriv H) (ball (1 : ℂ) R) := by
    exact (hH.differentiableOn.deriv isOpen_ball).div hH.differentiableOn hHne
  obtain ⟨L, hL1, hL⟩ := hlog.isExactOn_ball.with_val_at 1 0
  have hLd : DifferentiableOn ℂ L (ball (1 : ℂ) R) :=
    fun z hz ↦ (hL z hz).differentiableAt.differentiableWithinAt
  refine ⟨L, hL1, hLd, ?_, fun z hz ↦ (hL z hz).deriv⟩
  have hcenter : (1 : ℂ) ∈ ball (1 : ℂ) R := mem_ball_self hR
  have heq : EqOn (logDeriv (Complex.exp ∘ L)) (logDeriv H) (ball (1 : ℂ) R) := by
    intro z hz
    rw [logDeriv_comp Complex.differentiableAt_exp
      (hL z hz).differentiableAt, (hL z hz).deriv]
    simp
  obtain ⟨c, hc, heq'⟩ := (logDeriv_eqOn_iff
    (Complex.differentiable_exp.comp_differentiableOn hLd) hH.differentiableOn
    isOpen_ball (convex_ball 1 R).isPreconnected hHne
    (fun z _ ↦ Complex.exp_ne_zero _)).mp heq
  have hc1 : c = 1 := by
    have h := heq' hcenter
    simp only [Function.comp_apply, hL1, Complex.exp_zero, Pi.smul_apply,
      smul_eq_mul, hH1, mul_one] at h
    exact h.symm
  intro z hz
  simpa [hc1] using heq' hz

/-- Borel--Carathéodory on the concentric `3R/4` disc, with the normalization
at the center already removed. -/
theorem norm_log_le_six_mul {L : ℂ → ℂ} {R A : ℝ} (hR : 0 < R) (hA : 0 < A)
    (hL : DifferentiableOn ℂ L (ball 1 R)) (hL1 : L 1 = 0)
    (hre : ∀ z ∈ ball (1 : ℂ) R, (L z).re ≤ A) {w : ℂ}
    (hw : w ∈ ball (1 : ℂ) (3 * R / 4)) : ‖L w‖ ≤ 6 * A := by
  let f : ℂ → ℂ := fun z ↦ L (1 + z)
  have hf : DifferentiableOn ℂ f (ball 0 R) := by
    intro z hz
    have hmem : (1 : ℂ) + z ∈ ball 1 R := by simpa [dist_eq_norm] using hz
    have hLa : DifferentiableAt ℂ L (1 + z) :=
      hL.differentiableAt (isOpen_ball.mem_nhds hmem)
    exact (hLa.comp z (by fun_prop)).differentiableWithinAt
  have hf1 : f 0 = 0 := by simp [f, hL1]
  have hre' : MapsTo f (ball 0 R) {z | z.re ≤ A} := by
    intro z hz
    exact hre (1 + z) (by simpa [dist_eq_norm] using hz)
  have hwR : w - 1 ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]
    calc ‖w - 1‖ = dist w 1 := by rw [dist_eq_norm]
      _ < 3 * R / 4 := mem_ball.mp hw
      _ < R := by linarith
  have hbc := Complex.borelCaratheodory_zero hA hf hre' hR hwR hf1
  have hw34 : ‖w - 1‖ < 3 * R / 4 := by
    simpa [mem_ball_zero_iff, dist_eq_norm] using hw
  have hwpos : 0 < R - ‖w - 1‖ := by linarith
  change ‖f (w - 1)‖ ≤ 2 * A * ‖w - 1‖ / (R - ‖w - 1‖) at hbc
  calc
    ‖L w‖ = ‖f (w - 1)‖ := by simp [f]
    _ ≤ 2 * A * ‖w - 1‖ / (R - ‖w - 1‖) := hbc
    _ ≤ 6 * A := by
      rw [div_le_iff₀ hwpos]
      nlinarith [mul_pos hA (sub_pos.mpr hw34)]

/-- Cauchy's estimate on the concentric `R/2` disc. -/
theorem norm_deriv_log_le {L : ℂ → ℂ} {R A : ℝ} (hR : 0 < R) (hA : 0 < A)
    (hL : DifferentiableOn ℂ L (ball 1 R)) (hL1 : L 1 = 0)
    (hre : ∀ z ∈ ball (1 : ℂ) R, (L z).re ≤ A) {s : ℂ}
    (hs : s ∈ ball (1 : ℂ) (R / 2)) : ‖deriv L s‖ ≤ 24 * A / R := by
  have hsub : closedBall s (R / 4) ⊆ ball (1 : ℂ) R := by
    intro w hw
    have hsw : dist w s ≤ R / 4 := mem_closedBall.mp hw
    have hs1 : dist s 1 < R / 2 := mem_ball.mp hs
    rw [mem_ball]
    calc dist w 1 ≤ dist w s + dist s 1 := dist_triangle _ _ _
      _ < 3 * R / 4 := by linarith
      _ < R := by linarith
  have hsphere : ∀ w ∈ sphere s (R / 4), ‖L w‖ ≤ 6 * A := by
    intro w hw
    apply norm_log_le_six_mul hR hA hL hL1 hre
    rw [mem_ball]
    have hsw : dist w s = R / 4 := mem_sphere.mp hw
    have hs1 : dist s 1 < R / 2 := mem_ball.mp hs
    calc dist w 1 ≤ dist w s + dist s 1 := dist_triangle _ _ _
      _ < 3 * R / 4 := by linarith
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (show 0 < R / 4 by linarith) (hL.diffContOnCl_ball hsub) hsphere
  calc ‖deriv L s‖ ≤ 6 * A / (R / 4) := hC
    _ = 24 * A / R := by field_simp; ring

/-- The extra zero at `1/2`, inserted into Schwarz's lemma, gives the quadratic
loss in the radius. -/
theorem norm_deriv_log_le_schwarz {L : ℂ → ℂ} {R A : ℝ} (hR : 2 < R)
    (hA : 0 < A) (hL : DifferentiableOn ℂ L (ball 1 R)) (hL1 : L 1 = 0)
    (hre : ∀ z ∈ ball (1 : ℂ) R, (L z).re ≤ A)
    (hzero : deriv L (1 / 2) = 0) {s : ℂ}
    (hs : s ∈ ball (1 / 2 : ℂ) (R / 4)) :
    ‖deriv L s‖ ≤ 96 * A * dist s (1 / 2) / R ^ 2 := by
  have hR0 : 0 < R := by linarith
  have hdist : dist (1 / 2 : ℂ) 1 = 1 / 2 := by
    norm_num [dist_eq_norm, Complex.norm_def, Complex.normSq_apply]
  have hsub : ball (1 / 2 : ℂ) (R / 4) ⊆ ball (1 : ℂ) (R / 2) := by
    intro w hw
    rw [mem_ball] at hw ⊢
    calc dist w 1 ≤ dist w (1 / 2) + dist (1 / 2 : ℂ) 1 := dist_triangle _ _ _
      _ < R / 4 + 1 / 2 := by rw [hdist]; gcongr
      _ < R / 2 := by linarith
  have hd : DifferentiableOn ℂ (deriv L) (ball (1 / 2 : ℂ) (R / 4)) :=
    (hL.deriv isOpen_ball).mono (hsub.trans (fun w hw ↦ by
      have := mem_ball.mp hw
      exact mem_ball.mpr (this.trans (by linarith))))
  have hmaps : MapsTo (deriv L) (ball (1 / 2 : ℂ) (R / 4))
      (closedBall (deriv L (1 / 2)) (24 * A / R)) := by
    intro w hw
    rw [mem_closedBall, hzero, dist_zero_right]
    exact norm_deriv_log_le hR0 hA hL hL1 hre (hsub hw)
  have hS := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmaps hs
  rw [hzero, dist_zero_right] at hS
  calc ‖deriv L s‖ ≤ (24 * A / R) / (R / 4) * dist s (1 / 2) := hS
    _ = 96 * A * dist s (1 / 2) / R ^ 2 := by field_simp; ring

/-- Packaged center-at-`1` estimate for a nonvanishing entire function. -/
theorem norm_logDeriv_le_of_norm_le_exp {H : ℂ → ℂ} {R A : ℝ} (hR : 2 < R)
    (hA : 0 < A) (hH : Differentiable ℂ H) (hH1 : H 1 = 1)
    (hHne : ∀ z ∈ ball (1 : ℂ) R, H z ≠ 0)
    (hbound : ∀ z ∈ ball (1 : ℂ) R, ‖H z‖ ≤ Real.exp A)
    (hzero : logDeriv H (1 / 2) = 0) {s : ℂ}
    (hs : s ∈ ball (1 / 2 : ℂ) (R / 4)) :
    ‖logDeriv H s‖ ≤ 96 * A * dist s (1 / 2) / R ^ 2 := by
  have hR0 : 0 < R := by linarith
  obtain ⟨L, hL1, hL, hexp, hderiv⟩ := exists_normalized_log hR0 hH hH1 hHne
  have hre : ∀ z ∈ ball (1 : ℂ) R, (L z).re ≤ A := by
    intro z hz
    rw [← Real.exp_le_exp]
    rw [← Complex.norm_exp]
    rw [show Complex.exp (L z) = H z from hexp hz]
    exact hbound z hz
  have hzL : deriv L (1 / 2) = 0 := by
    have hmem : (1 / 2 : ℂ) ∈ ball (1 : ℂ) R := by
      rw [mem_ball]
      norm_num [dist_eq_norm]
      linarith
    rw [hderiv hmem]
    exact hzero
  rw [← hderiv (show s ∈ ball (1 : ℂ) R by
    have hdist : dist (1 / 2 : ℂ) 1 = 1 / 2 := by
      norm_num [dist_eq_norm, Complex.norm_def, Complex.normSq_apply]
    have hs' := mem_ball.mp hs
    rw [mem_ball]
    calc dist s 1 ≤ dist s (1 / 2) + dist (1 / 2 : ℂ) 1 := dist_triangle _ _ _
      _ < R / 4 + 1 / 2 := by rw [hdist]; gcongr
      _ < R := by linarith)]
  exact norm_deriv_log_le_schwarz hR hA hL hL1 hre hzL hs

/-- Limit form of the center-at-`1` estimate. -/
theorem tendsto_logDeriv_of_tendsto {H : ℝ → ℂ → ℂ} {A : ℝ → ℝ} {s : ℂ}
    (hH : ∀ R, Differentiable ℂ (H R)) (hH1 : ∀ R, H R 1 = 1)
    (hHne : ∀ {R : ℝ}, 0 < R → ∀ z ∈ ball (1 : ℂ) R, H R z ≠ 0)
    (hbound : ∀ {R : ℝ}, 0 < R → ∀ z ∈ ball (1 : ℂ) R,
      ‖H R z‖ ≤ Real.exp (A R))
    (hzero : ∀ R, logDeriv (H R) (1 / 2) = 0)
    (hApos : ∀ᶠ R : ℝ in atTop, 0 < A R)
    (hA : Tendsto (fun R : ℝ ↦ A R / R ^ 2) atTop (𝓝 0)) :
    Tendsto (fun R : ℝ ↦ logDeriv (H R) s) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  apply squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) _
    (by simpa only [mul_zero] using hA.const_mul (96 * dist s (1 / 2)))
  have hs_event : ∀ᶠ R : ℝ in atTop, s ∈ ball (1 / 2 : ℂ) (R / 4) := by
    refine eventually_atTop.mpr ⟨4 * (dist s (1 / 2) + 1), fun R hR ↦ ?_⟩
    rw [mem_ball]
    have hd := norm_nonneg (s - (1 / 2 : ℂ))
    rw [← dist_eq_norm] at hd
    linarith
  filter_upwards [eventually_gt_atTop (2 : ℝ), hApos, hs_event] with R hR hA0 hs
  calc ‖logDeriv (H R) s‖ ≤ 96 * A R * dist s (1 / 2) / R ^ 2 :=
      norm_logDeriv_le_of_norm_le_exp hR hA0 (hH R) (hH1 R)
        (hHne (by linarith)) (hbound (by linarith)) (hzero R) hs
    _ = 96 * dist s (1 / 2) * (A R / R ^ 2) := by ring

assert_axioms_only norm_le_inner_of_norm_le_outer
assert_axioms_only exists_normalized_log
assert_axioms_only norm_log_le_six_mul
assert_axioms_only norm_deriv_log_le
assert_axioms_only norm_deriv_log_le_schwarz
assert_axioms_only norm_logDeriv_le_of_norm_le_exp
assert_axioms_only tendsto_logDeriv_of_tendsto

end RouteE
