import RouteE.ZeroSumDivisor
import RouteE.ZeroSumEstimates
import RouteE.ThreePointConcavity

/-!
# Finite-zero truncation limit for the completed xi logarithmic derivative
-/

noncomputable section

open Complex Filter Function Set Metric
open scoped Topology ComplexConjugate

namespace Elkies28.RouteE

open RouteE.CompletedXi

variable (F : Type) [Field F] [NumberField F]

/-- Zero sum with multiplicities, centred at `1` and ordered by distance. -/
def xiZeroPartialSum (R : ℝ) (s : ℂ) : ℂ :=
  ∑ ρ ∈ xiZeroSet F R, (xiMultiplicity F ρ : ℂ) / (s - ρ)

lemma xiZero_re_eq_half {ρ : ℂ} (hERH : CompletedXiERH F)
    (hρ : completedXi F ρ = 0) : ρ.re = 1 / 2 := by
  have hz : centeredXi F (ρ - 1 / 2) = 0 := by
    rw [centeredXi]
    convert hρ using 1 <;> ring
  have h := centeredXi_zero_re_eq_zero F hERH hz
  norm_num [Complex.div_re, Complex.normSq_apply] at h
  linarith

lemma re_inv_sub_nonneg_of_xiZero {ρ s : ℂ} (hERH : CompletedXiERH F)
    (hρ : completedXi F ρ = 0) (hs : 1 / 2 < s.re) :
    0 ≤ (1 / (s - ρ)).re := by
  rw [one_div, Complex.inv_re, Complex.sub_re, xiZero_re_eq_half F hERH hρ]
  exact div_nonneg (by simpa using hs.le) (Complex.normSq_nonneg _)

lemma re_xiZeroPartialSum_nonneg {R : ℝ} {s : ℂ} (hERH : CompletedXiERH F)
    (hs : 1 / 2 < s.re) : 0 ≤ (xiZeroPartialSum F R s).re := by
  rw [xiZeroPartialSum, Complex.re_sum]
  apply Finset.sum_nonneg
  intro ρ hρ
  rw [xiZeroSet_spec] at hρ
  have h := re_inv_sub_nonneg_of_xiZero F hERH hρ.1 hs
  rw [show (xiMultiplicity F ρ : ℂ) / (s - ρ) =
    (xiMultiplicity F ρ : ℂ) * (1 / (s - ρ)) by ring, Complex.mul_re]
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  exact mul_nonneg (by positivity) h

lemma re_div_xiZero_ofReal {ρ : ℂ} (hERH : CompletedXiERH F)
    (hρ : completedXi F ρ = 0) (x : ℝ) :
    (((xiMultiplicity F ρ : ℂ) / ((x : ℂ) - ρ)).re) =
      (xiMultiplicity F ρ : ℝ) *
        ((x - 1 / 2) / ((x - 1 / 2) ^ 2 + ρ.im ^ 2)) := by
  rw [Complex.div_re]
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero,
    Complex.sub_re, Complex.ofReal_re, xiZero_re_eq_half F hERH hρ,
    Complex.normSq_apply, Complex.sub_im, Complex.ofReal_im]
  ring

/-- Real part of the finite zero sum on the real axis. -/
def xiZeroPartialSumReal (R x : ℝ) : ℝ := (xiZeroPartialSum F R (x : ℂ)).re

lemma xiZeroPartialSumReal_eq {R x : ℝ} (hERH : CompletedXiERH F) :
    xiZeroPartialSumReal F R x = ∑ ρ ∈ xiZeroSet F R,
      (xiMultiplicity F ρ : ℝ) *
        ((x - 1 / 2) / ((x - 1 / 2) ^ 2 + ρ.im ^ 2)) := by
  rw [xiZeroPartialSumReal, xiZeroPartialSum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro ρ hρ
  rw [xiZeroSet_spec] at hρ
  exact re_div_xiZero_ofReal F hERH hρ.1 x

/-- The finite zero sums satisfy the exact three-point inequality before any
limit is taken. -/
theorem threePoint_xiZeroPartialSumReal (R : ℝ) (hERH : CompletedXiERH F) :
    xiZeroPartialSumReal F R 1 ≤ (45 / 32) * xiZeroPartialSumReal F R (11 / 10) -
      (11 / 32) * xiZeroPartialSumReal F R (3 / 2) := by
  let a : ℂ → ℝ → ℝ := fun ρ x ↦ (xiMultiplicity F ρ : ℝ) *
    (x ^ 2 / (x ^ 2 + ρ.im ^ 2))
  have hscaled (x : ℝ) :
      x * xiZeroPartialSumReal F R (1 / 2 + x) = ∑ ρ ∈ xiZeroSet F R, a ρ x := by
    rw [xiZeroPartialSumReal_eq F hERH, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ρ hρ
    dsimp [a]
    ring
  have hgap : 0 ≤ (∑ ρ ∈ xiZeroSet F R, a ρ (3 / 5)) -
      (64 / 75) * (∑ ρ ∈ xiZeroSet F R, a ρ (1 / 2)) -
      (11 / 75) * (∑ ρ ∈ xiZeroSet F R, a ρ 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_nonneg
    intro ρ hρ
    have hg := mul_nonneg (Nat.cast_nonneg (xiMultiplicity F ρ) :
      (0 : ℝ) ≤ (xiMultiplicity F ρ : ℝ))
      (threePoint_zero_gap (ρ.im ^ 2) (sq_nonneg ρ.im))
    calc
      0 ≤ (xiMultiplicity F ρ : ℝ) *
        ((9 / 25 : ℝ) / (9 / 25 + ρ.im ^ 2) -
          (64 / 75 : ℝ) * ((1 / 4 : ℝ) / (1 / 4 + ρ.im ^ 2)) -
          (11 / 75 : ℝ) * (1 / (1 + ρ.im ^ 2))) := hg
      _ = a ρ (3 / 5) - (64 / 75) * a ρ (1 / 2) -
          (11 / 75) * a ρ 1 := by dsimp [a]; ring
  have h0 := hscaled (1 / 2)
  have h1 := hscaled (3 / 5)
  have h2 := hscaled 1
  norm_num at h0 h1 h2 ⊢
  linarith

lemma norm_zeroDivisorFactor_le_one {R : ℝ} (hR : 0 < R) {ρ s : ℂ}
    (hρ : ρ ∈ xiZeroSet F R) (hs : dist s 1 = 2 * R) :
    ‖zeroDivisorFactor F ρ s‖ ≤ 1 := by
  have hρR : dist ρ 1 ≤ R := ((xiZeroSet_spec F).mp hρ).2
  have hlow : R ≤ ‖s - ρ‖ := by
    rw [← dist_eq_norm]
    have ht := dist_triangle s ρ 1
    rw [hs] at ht
    linarith
  have hnum : ‖1 - ρ‖ ≤ ‖s - ρ‖ := by
    calc ‖1 - ρ‖ = ‖ρ - 1‖ := norm_sub_rev _ _
      _ = dist ρ 1 := (dist_eq_norm _ _).symm
      _ ≤ R := hρR
      _ ≤ ‖s - ρ‖ := hlow
  have hden : 0 < ‖s - ρ‖ := hR.trans_le hlow
  rw [zeroDivisorFactor, norm_pow, norm_div]
  exact pow_le_one₀ (by positivity) ((div_le_one₀ hden).mpr hnum)

/-- On the outer circle every zero-divisor factor is at most one, in the useful
(upward) direction for the quotient. -/
lemma norm_truncatedXi_outer_le {R : ℝ} (hR : 0 < R) {s : ℂ}
    (hs : dist s 1 = 2 * R) :
    ‖truncatedXi F R s‖ ≤ ‖completedXi F s‖ / ‖completedXi F 1‖ := by
  have hsZ : s ∉ xiZeroSet F R := by
    intro hmem
    have := ((xiZeroSet_spec F).mp hmem).2
    linarith
  rw [truncatedXi_norm_apply_of_notMem F hsZ]
  have hprod : ∏ ρ ∈ xiZeroSet F R, ‖zeroDivisorFactor F ρ s‖ ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro ρ hρ
      exact norm_nonneg _
    · intro ρ hρ
      exact norm_zeroDivisorFactor_le_one F hR hρ hs
  have ha : 0 ≤ ‖completedXi F s‖ / ‖completedXi F 1‖ := by positivity
  have h := mul_nonneg ha (sub_nonneg.mpr hprod)
  nlinarith

/-- A fixed order-`3/2` growth constant for completed xi. -/
def xiGrowthConst : ℝ := Classical.choose (xi_orderOneBound F (1 / 2) (by norm_num))

lemma xiGrowthConst_bound (s : ℂ) : ‖completedXi F s‖ ≤
    xiGrowthConst F * Real.exp (Real.rpow ‖s‖ (1 + (1 / 2 : ℝ))) := by
  exact Classical.choose_spec (xi_orderOneBound F (1 / 2) (by norm_num)) s

lemma xiGrowthConst_nonneg : 0 ≤ xiGrowthConst F := by
  have h := xiGrowthConst_bound F 0
  have hnonneg : 0 ≤ xiGrowthConst F *
      Real.exp (Real.rpow ‖(0 : ℂ)‖ (1 + (1 / 2 : ℝ))) := (norm_nonneg _).trans h
  exact (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).mp hnonneg

/-- The positive constant absorbing both the growth constant and the
normalization at `1`. -/
def xiTruncationConst : ℝ := max 1 (xiGrowthConst F / ‖completedXi F 1‖)

lemma xiTruncationConst_pos : 0 < xiTruncationConst F := by
  exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)

lemma xiTruncationConst_ge : xiGrowthConst F / ‖completedXi F 1‖ ≤
    xiTruncationConst F := le_max_right _ _

/-- Explicit logarithmic majorant for the truncated functions. -/
def xiTruncationLogBound (R : ℝ) : ℝ :=
  Real.log (xiTruncationConst F) + Real.rpow (1 + 2 * R) (3 / 2) + 1

lemma xiTruncationLogBound_pos {R : ℝ} (hR : 0 < R) :
    0 < xiTruncationLogBound F R := by
  rw [xiTruncationLogBound]
  have hlog : 0 ≤ Real.log (xiTruncationConst F) :=
    Real.log_nonneg (le_max_left _ _)
  have hrpow : 0 ≤ Real.rpow (1 + 2 * R) (3 / 2) :=
    Real.rpow_nonneg (by linarith) _
  linarith

lemma norm_truncatedXi_outer_le_exp {R : ℝ} (hR : 0 < R) {s : ℂ}
    (hs : dist s 1 = 2 * R) :
    ‖truncatedXi F R s‖ ≤ Real.exp (xiTruncationLogBound F R) := by
  have hnorm : ‖s‖ ≤ 1 + 2 * R := by
    calc ‖s‖ = ‖(s - 1) + 1‖ := by ring_nf
      _ ≤ ‖s - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = 1 + 2 * R := by rw [← dist_eq_norm, hs]; norm_num; ring
  have hrpow : Real.rpow ‖s‖ (1 + (1 / 2 : ℝ)) ≤
      Real.rpow (1 + 2 * R) (3 / 2) := by
    convert Real.rpow_le_rpow (norm_nonneg _) hnorm (show 0 ≤ (3 / 2 : ℝ) by norm_num)
      using 1 <;> norm_num
  calc
    ‖truncatedXi F R s‖ ≤ ‖completedXi F s‖ / ‖completedXi F 1‖ :=
      norm_truncatedXi_outer_le F hR hs
    _ ≤ (xiGrowthConst F * Real.exp (Real.rpow ‖s‖ (1 + (1 / 2 : ℝ)))) /
        ‖completedXi F 1‖ := by gcongr; exact xiGrowthConst_bound F s
    _ = (xiGrowthConst F / ‖completedXi F 1‖) *
        Real.exp (Real.rpow ‖s‖ (1 + (1 / 2 : ℝ))) := by ring
    _ ≤ xiTruncationConst F * Real.exp (Real.rpow ‖s‖ (1 + (1 / 2 : ℝ))) := by
      gcongr; exact xiTruncationConst_ge F
    _ ≤ xiTruncationConst F * Real.exp (Real.rpow (1 + 2 * R) (3 / 2)) := by
      gcongr; exact (xiTruncationConst_pos F).le
    _ = Real.exp (Real.log (xiTruncationConst F) +
        Real.rpow (1 + 2 * R) (3 / 2)) := by
      rw [Real.exp_add, Real.exp_log (xiTruncationConst_pos F)]
    _ ≤ Real.exp (xiTruncationLogBound F R) := by
      apply Real.exp_le_exp.mpr
      dsimp [xiTruncationLogBound]
      linarith

lemma norm_truncatedXi_inner_le_exp {R : ℝ} (hR : 0 < R) {s : ℂ}
    (hs : s ∈ ball (1 : ℂ) R) :
    ‖truncatedXi F R s‖ ≤ Real.exp (xiTruncationLogBound F R) := by
  exact norm_le_inner_of_norm_le_outer hR (truncatedXi_differentiable F R)
    (fun w hw ↦ norm_truncatedXi_outer_le_exp F hR hw) hs

lemma tendsto_one_div_sq : Tendsto (fun R : ℝ ↦ 1 / R ^ 2) atTop (𝓝 0) := by
  have h := tendsto_rpow_neg_atTop (show 0 < (2 : ℝ) by norm_num)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [Real.rpow_neg hR.le]
  simp [one_div]

lemma tendsto_growth_rpow_div_sq :
    Tendsto (fun R : ℝ ↦ (1 + 2 * R) ^ (3 / 2 : ℝ) / R ^ 2) atTop (𝓝 0) := by
  have hlim : Tendsto (fun R : ℝ ↦ (3 : ℝ) ^ (3 / 2 : ℝ) * R ^ (-(1 / 2) : ℝ))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (show 0 < (1 / 2 : ℝ) by norm_num)).const_mul
        ((3 : ℝ) ^ (3 / 2 : ℝ))
  apply squeeze_zero' (g := fun R : ℝ ↦ (3 : ℝ) ^ (3 / 2 : ℝ) * R ^ (-(1 / 2) : ℝ))
    _ _ hlim
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact div_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hR0 : 0 < R := by linarith
    calc
      (1 + 2 * R) ^ (3 / 2 : ℝ) / R ^ 2 ≤ (3 * R) ^ (3 / 2 : ℝ) / R ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ = (3 : ℝ) ^ (3 / 2 : ℝ) * R ^ (-(1 / 2) : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hR0.le, mul_div_assoc,
          ← Real.rpow_natCast R 2, ← Real.rpow_sub hR0]
        norm_num

lemma tendsto_xiTruncationLogBound_div_sq :
    Tendsto (fun R : ℝ ↦ xiTruncationLogBound F R / R ^ 2) atTop (𝓝 0) := by
  change Tendsto (fun R : ℝ ↦ (Real.log (xiTruncationConst F) +
    (1 + 2 * R) ^ (3 / 2 : ℝ) + 1) / R ^ 2) atTop (𝓝 0)
  have hsum : Tendsto (fun R : ℝ ↦ Real.log (xiTruncationConst F) * (1 / R ^ 2) +
      (1 + 2 * R) ^ (3 / 2 : ℝ) / R ^ 2 + 1 / R ^ 2) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_one_div_sq.const_mul (Real.log (xiTruncationConst F))).add
        tendsto_growth_rpow_div_sq).add tendsto_one_div_sq
  apply hsum.congr'
  filter_upwards [] with R
  ring

/-- The center-at-`1` estimates make the truncated logarithmic derivatives tend
pointwise to zero. -/
theorem tendsto_logDeriv_truncatedXi (hERH : CompletedXiERH F) (s : ℂ) :
    Tendsto (fun R : ℝ ↦ logDeriv (truncatedXi F R) s) atTop (𝓝 0) := by
  apply tendsto_logDeriv_of_tendsto (A := xiTruncationLogBound F)
    (truncatedXi_differentiable F) (truncatedXi_one F)
  · intro R hR z hz
    exact truncatedXi_ne_zero F R (mem_ball.mp hz)
  · intro R hR z hz
    exact norm_truncatedXi_inner_le_exp F hR hz
  · exact logDeriv_truncatedXi_half F hERH
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact xiTruncationLogBound_pos F hR
  · exact tendsto_xiTruncationLogBound_div_sq F

/-- The radius-ordered finite zero sums converge to the actual logarithmic
derivative at every nonzero of completed xi. -/
theorem tendsto_xiZeroPartialSum_of_ne_zero (hERH : CompletedXiERH F) {s : ℂ}
    (hs : completedXi F s ≠ 0) :
    Tendsto (fun R : ℝ ↦ xiZeroPartialSum F R s) atTop (𝓝 (xiLogDeriv F s)) := by
  have hzero := tendsto_logDeriv_truncatedXi F hERH s
  have hlim := (tendsto_const_nhds (x := xiLogDeriv F s) (f := atTop (α := ℝ))).sub hzero
  rw [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [] with R
  change logDeriv (completedXi F) s - logDeriv (truncatedXi F R) s =
    xiZeroPartialSum F R s
  rw [logDeriv_truncatedXi F R hs]
  simp [xiZeroPartialSum, div_eq_mul_inv]

/-- Acceptance form of the finite-zero limit on the ERH zero-free half-plane. -/
theorem tendsto_xiZeroPartialSum (hERH : CompletedXiERH F) {s : ℂ}
    (hs : 1 / 2 < s.re) :
    Tendsto (fun R : ℝ ↦ xiZeroPartialSum F R s) atTop (𝓝 (xiLogDeriv F s)) :=
  tendsto_xiZeroPartialSum_of_ne_zero F hERH (hERH hs)

lemma tendsto_re_xiZeroPartialSum (hERH : CompletedXiERH F) {s : ℂ}
    (hs : completedXi F s ≠ 0) :
    Tendsto (fun R : ℝ ↦ (xiZeroPartialSum F R s).re) atTop
      (𝓝 (xiLogDeriv F s).re) := by
  simpa only [Complex.reCLM_apply, Function.comp_def] using
    (Complex.reCLM.continuous.tendsto (xiLogDeriv F s)).comp
      (tendsto_xiZeroPartialSum_of_ne_zero F hERH hs)

/-- Under ERH the logarithmic derivative has nonnegative real part throughout
the open right half-plane. -/
theorem xiLogDeriv_re_nonneg_of_ERH (hERH : CompletedXiERH F) {s : ℂ}
    (hs : 1 / 2 < s.re) : 0 ≤ (xiLogDeriv F s).re := by
  have hnonneg : ∀ᶠ R : ℝ in atTop, 0 ≤ (xiZeroPartialSum F R s).re :=
    Eventually.of_forall fun R ↦ re_xiZeroPartialSum_nonneg F hERH hs
  exact ge_of_tendsto (tendsto_re_xiZeroPartialSum F hERH (hERH hs)) hnonneg

/-- Positivity on any closed half-plane strictly to the right of `1/2`. -/
theorem xiLogDeriv_re_nonneg_of_ERH_on (hERH : CompletedXiERH F) {b : ℝ}
    (hb : 1 / 2 < b) {s : ℂ} (hs : b ≤ s.re) : 0 ≤ (xiLogDeriv F s).re :=
  xiLogDeriv_re_nonneg_of_ERH F hERH (lt_of_lt_of_le hb hs)

/-- Real-axis positivity without a paired-zero representation hypothesis. -/
theorem xiLogDerivReal_nonneg_of_ERH (hERH : CompletedXiERH F) {σ : ℝ}
    (hσ : 1 / 2 < σ) : 0 ≤ xiLogDerivReal F σ :=
  xiLogDeriv_re_nonneg_of_ERH F hERH (by simpa using hσ)

lemma xiMultiplicity_eq_zero_of_ne_zero {ρ : ℂ} (hρ : completedXi F ρ ≠ 0) :
    xiMultiplicity F ρ = 0 := by
  by_contra hn
  exact hρ (apply_eq_zero_of_analyticOrderNatAt_ne_zero hn)

lemma re_natCast_div (m : ℕ) (z : ℂ) :
    (((m : ℂ) / z).re) = (m : ℝ) * (1 / z).re := by
  rw [show (m : ℂ) / z = (m : ℂ) * (1 / z) by ring, Complex.mul_re]
  simp

/-- Extend a finite zero sum to the union of the two truncation sets. -/
lemma xiZeroPartialSum_eq_sum_union {K H : Type} [Field K] [NumberField K]
    [Field H] [NumberField H] (R : ℝ) (s : ℂ) :
    xiZeroPartialSum H R s = ∑ ρ ∈ (xiZeroSet H R ∪ xiZeroSet K R),
      (xiMultiplicity H ρ : ℂ) / (s - ρ) := by
  apply Finset.sum_subset Finset.subset_union_left
  intro ρ hρ hnot
  have hρK : ρ ∈ xiZeroSet K R := (Finset.mem_union.mp hρ).resolve_left hnot
  have hne : completedXi H ρ ≠ 0 := by
    intro hz
    exact hnot ((xiZeroSet_spec H).mpr ⟨hz, ((xiZeroSet_spec K).mp hρK).2⟩)
  rw [xiMultiplicity_eq_zero_of_ne_zero H hne]
  simp

/-- Natural-number multiplicities are monotone without requiring the entire
quotient to be nonvanishing identically. -/
lemma analyticOrderNatAt_completedXi_le_of_differentiable
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (B : ℂ → ℂ) (hB : Differentiable ℂ B)
    (hfac : ∀ s : ℂ, 1 < s.re → completedXi H s = completedXi K s * B s)
    (z : ℂ) : analyticOrderNatAt (completedXi K) z ≤
      analyticOrderNatAt (completedXi H) z := by
  exact ENat.toNat_le_toNat (analyticOrderAt_completedXi_le B hB hfac z)
    (completedXi_analyticOrderAt_ne_top H z)

lemma re_xiZeroPartialSum_sub_nonneg'
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (B : ℂ → ℂ) (hB : Differentiable ℂ B)
    (hfac : ∀ s : ℂ, 1 < s.re → completedXi H s = completedXi K s * B s)
    (hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H) {R : ℝ} {s : ℂ}
    (hs : 1 / 2 < s.re) :
    0 ≤ (xiZeroPartialSum H R s - xiZeroPartialSum K R s).re := by
  rw [xiZeroPartialSum_eq_sum_union (K := K) R s,
    xiZeroPartialSum_eq_sum_union (K := H) R s]
  rw [show xiZeroSet K R ∪ xiZeroSet H R = xiZeroSet H R ∪ xiZeroSet K R from
    Finset.union_comm _ _]
  simp only [Complex.sub_re, Complex.re_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_nonneg
  intro ρ hρ
  have hm : xiMultiplicity K ρ ≤ xiMultiplicity H ρ :=
    analyticOrderNatAt_completedXi_le_of_differentiable B hB hfac ρ
  have hzero : completedXi H ρ = 0 ∨ completedXi K ρ = 0 := by
    rcases Finset.mem_union.mp hρ with h | h
    · exact Or.inl ((xiZeroSet_spec H).mp h).1
    · exact Or.inr ((xiZeroSet_spec K).mp h).1
  have hinv : 0 ≤ (1 / (s - ρ)).re := by
    rcases hzero with h | h
    · exact re_inv_sub_nonneg_of_xiZero H hERHH h hs
    · exact re_inv_sub_nonneg_of_xiZero K hERHK h hs
  rw [re_natCast_div, re_natCast_div, ← sub_mul]
  exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hm)) hinv

lemma re_xiZeroPartialSum_sub_nonneg
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (B : ℂ → ℂ) (hB : Differentiable ℂ B) (_hB0 : B ≠ 0)
    (hfac : ∀ s : ℂ, 1 < s.re → completedXi H s = completedXi K s * B s)
    (hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H) {R : ℝ} {s : ℂ}
    (hs : 1 / 2 < s.re) :
    0 ≤ (xiZeroPartialSum H R s - xiZeroPartialSum K R s).re :=
  re_xiZeroPartialSum_sub_nonneg' B hB hfac hERHK hERHH hs

/-- Difference of the two finite zero sums converges to the difference of the
logarithmic derivatives. -/
theorem tendsto_xiZeroPartialSum_sub
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H) {s : ℂ}
    (hsK : completedXi K s ≠ 0) (hsH : completedXi H s ≠ 0) :
    Tendsto (fun R : ℝ ↦ xiZeroPartialSum H R s - xiZeroPartialSum K R s) atTop
      (𝓝 (xiLogDeriv H s - xiLogDeriv K s)) :=
  (tendsto_xiZeroPartialSum_of_ne_zero H hERHH hsH).sub
    (tendsto_xiZeroPartialSum_of_ne_zero K hERHK hsK)

lemma tendsto_re_xiZeroPartialSum_sub
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H) {s : ℂ}
    (hsK : completedXi K s ≠ 0) (hsH : completedXi H s ≠ 0) :
    Tendsto (fun R : ℝ ↦ (xiZeroPartialSum H R s - xiZeroPartialSum K R s).re)
      atTop (𝓝 (xiLogDeriv H s - xiLogDeriv K s).re) := by
  simpa only [Complex.sub_re] using
    (tendsto_re_xiZeroPartialSum H hERHH hsH).sub
      (tendsto_re_xiZeroPartialSum K hERHK hsK)

/-- The quotient logarithmic derivative is positive under both ERH hypotheses.
The entire quotient factor supplies the finite multiplicity comparison. -/
theorem xiLogDeriv_sub_re_nonneg_of_ERH
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (B : ℂ → ℂ) (hB : Differentiable ℂ B) (hB0 : B ≠ 0)
    (hfac : ∀ s : ℂ, 1 < s.re → completedXi H s = completedXi K s * B s)
    (hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H) {s : ℂ}
    (hs : 1 / 2 < s.re) : 0 ≤ (xiLogDeriv H s - xiLogDeriv K s).re := by
  have hnonneg : ∀ᶠ R : ℝ in atTop,
      0 ≤ (xiZeroPartialSum H R s - xiZeroPartialSum K R s).re :=
    Eventually.of_forall fun R ↦
      re_xiZeroPartialSum_sub_nonneg B hB hB0 hfac hERHK hERHH hs
  exact ge_of_tendsto
    (tendsto_re_xiZeroPartialSum_sub hERHK hERHH (hERHK hs) (hERHH hs)) hnonneg

/-- Closed-half-plane form of quotient positivity. -/
theorem xiLogDeriv_sub_re_nonneg_of_ERH_on
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (B : ℂ → ℂ) (hB : Differentiable ℂ B) (hB0 : B ≠ 0)
    (hfac : ∀ s : ℂ, 1 < s.re → completedXi H s = completedXi K s * B s)
    (hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H) {b : ℝ}
    (hb : 1 / 2 < b) {s : ℂ} (hs : b ≤ s.re) :
    0 ≤ (xiLogDeriv H s - xiLogDeriv K s).re :=
  xiLogDeriv_sub_re_nonneg_of_ERH B hB hB0 hfac hERHK hERHH
    (lt_of_lt_of_le hb hs)

/-- Real-axis quotient positivity without paired-zero expansions. -/
theorem xiLogDerivReal_sub_nonneg_of_ERH
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (B : ℂ → ℂ) (hB : Differentiable ℂ B) (hB0 : B ≠ 0)
    (hfac : ∀ s : ℂ, 1 < s.re → completedXi H s = completedXi K s * B s)
    (hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H) {σ : ℝ}
    (hσ : 1 / 2 < σ) : 0 ≤ xiLogDerivReal H σ - xiLogDerivReal K σ := by
  have h := xiLogDeriv_sub_re_nonneg_of_ERH B hB hB0 hfac hERHK hERHH
    (by simpa using hσ : 1 / 2 < ((σ : ℝ) : ℂ).re)
  simpa only [xiLogDerivReal, Complex.sub_re] using h

/-- hB0-free quotient positivity: finiteness of analytic order suffices for
the natural-number multiplicity comparison. -/
theorem xiLogDeriv_sub_re_nonneg_of_ERH'
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (B : ℂ → ℂ) (hB : Differentiable ℂ B)
    (hfac : ∀ s : ℂ, 1 < s.re → completedXi H s = completedXi K s * B s)
    (hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H) {s : ℂ}
    (hs : 1 / 2 < s.re) : 0 ≤ (xiLogDeriv H s - xiLogDeriv K s).re := by
  have hnonneg : ∀ᶠ R : ℝ in atTop,
      0 ≤ (xiZeroPartialSum H R s - xiZeroPartialSum K R s).re :=
    Eventually.of_forall fun R ↦
      re_xiZeroPartialSum_sub_nonneg' B hB hfac hERHK hERHH hs
  exact ge_of_tendsto
    (tendsto_re_xiZeroPartialSum_sub hERHK hERHH (hERHK hs) (hERHH hs)) hnonneg

theorem xiLogDeriv_sub_re_nonneg_of_ERH_on'
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (B : ℂ → ℂ) (hB : Differentiable ℂ B)
    (hfac : ∀ s : ℂ, 1 < s.re → completedXi H s = completedXi K s * B s)
    (hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H) {b : ℝ}
    (hb : 1 / 2 < b) {s : ℂ} (hs : b ≤ s.re) :
    0 ≤ (xiLogDeriv H s - xiLogDeriv K s).re :=
  xiLogDeriv_sub_re_nonneg_of_ERH' B hB hfac hERHK hERHH (lt_of_lt_of_le hb hs)

theorem xiLogDerivReal_sub_nonneg_of_ERH'
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (B : ℂ → ℂ) (hB : Differentiable ℂ B)
    (hfac : ∀ s : ℂ, 1 < s.re → completedXi H s = completedXi K s * B s)
    (hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H) {σ : ℝ}
    (hσ : 1 / 2 < σ) : 0 ≤ xiLogDerivReal H σ - xiLogDerivReal K σ := by
  have h := xiLogDeriv_sub_re_nonneg_of_ERH' B hB hfac hERHK hERHH
    (by simpa using hσ : 1 / 2 < ((σ : ℝ) : ℂ).re)
  simpa only [xiLogDerivReal, Complex.sub_re] using h

/-- hB0-free positivity directly from the uncompleted `P_H = P_K * L` and
the completed-gamma correction identity. -/
theorem xiLogDeriv_sub_re_nonneg_of_P_of_ERH'
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (L B : ℂ → ℂ) (hB : Differentiable ℂ B)
    (hP : ∀ s : ℂ, 1 < s.re →
      ElkiesAnalyticInterface.P H s = ElkiesAnalyticInterface.P K s * L s)
    (hgamma : ∀ s : ℂ, 1 < s.re →
      DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor H s * L s =
        DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s * B s)
    (hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H) {s : ℂ}
    (hs : 1 / 2 < s.re) : 0 ≤ (xiLogDeriv H s - xiLogDeriv K s).re := by
  apply xiLogDeriv_sub_re_nonneg_of_ERH' B hB
    (fun z hz ↦ completedXi_mul_factor_of_P L B hP hgamma hz) hERHK hERHH hs

theorem xiLogDeriv_sub_re_nonneg_of_P_of_ERH_on'
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (L B : ℂ → ℂ) (hB : Differentiable ℂ B)
    (hP : ∀ s : ℂ, 1 < s.re →
      ElkiesAnalyticInterface.P H s = ElkiesAnalyticInterface.P K s * L s)
    (hgamma : ∀ s : ℂ, 1 < s.re →
      DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor H s * L s =
        DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s * B s)
    (hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H) {b : ℝ}
    (hb : 1 / 2 < b) {s : ℂ} (hs : b ≤ s.re) :
    0 ≤ (xiLogDeriv H s - xiLogDeriv K s).re :=
  xiLogDeriv_sub_re_nonneg_of_P_of_ERH' L B hB hP hgamma hERHK hERHH
    (lt_of_lt_of_le hb hs)

theorem xiLogDerivReal_sub_nonneg_of_P_of_ERH'
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (L B : ℂ → ℂ) (hB : Differentiable ℂ B)
    (hP : ∀ s : ℂ, 1 < s.re →
      ElkiesAnalyticInterface.P H s = ElkiesAnalyticInterface.P K s * L s)
    (hgamma : ∀ s : ℂ, 1 < s.re →
      DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor H s * L s =
        DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s * B s)
    (hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H) {σ : ℝ}
    (hσ : 1 / 2 < σ) : 0 ≤ xiLogDerivReal H σ - xiLogDerivReal K σ := by
  have h := xiLogDeriv_sub_re_nonneg_of_P_of_ERH' L B hB hP hgamma hERHK hERHH
    (by simpa using hσ : 1 / 2 < ((σ : ℝ) : ℂ).re)
  simpa only [xiLogDerivReal, Complex.sub_re] using h

/-- Quotient positivity directly from the uncompleted `P_H = P_K * L` and
the completed-gamma correction identity. -/
theorem xiLogDeriv_sub_re_nonneg_of_P_of_ERH
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (L B : ℂ → ℂ) (hB : Differentiable ℂ B) (hB0 : B ≠ 0)
    (hP : ∀ s : ℂ, 1 < s.re →
      ElkiesAnalyticInterface.P H s = ElkiesAnalyticInterface.P K s * L s)
    (hgamma : ∀ s : ℂ, 1 < s.re →
      DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor H s * L s =
        DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s * B s)
    (hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H) {s : ℂ}
    (hs : 1 / 2 < s.re) : 0 ≤ (xiLogDeriv H s - xiLogDeriv K s).re := by
  apply xiLogDeriv_sub_re_nonneg_of_ERH B hB hB0
    (fun z hz ↦ completedXi_mul_factor_of_P L B hP hgamma hz) hERHK hERHH hs

/-- Closed-half-plane form of the `P_H = P_K * L` positivity interface. -/
theorem xiLogDeriv_sub_re_nonneg_of_P_of_ERH_on
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (L B : ℂ → ℂ) (hB : Differentiable ℂ B) (hB0 : B ≠ 0)
    (hP : ∀ s : ℂ, 1 < s.re →
      ElkiesAnalyticInterface.P H s = ElkiesAnalyticInterface.P K s * L s)
    (hgamma : ∀ s : ℂ, 1 < s.re →
      DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor H s * L s =
        DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s * B s)
    (hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H) {b : ℝ}
    (hb : 1 / 2 < b) {s : ℂ} (hs : b ≤ s.re) :
    0 ≤ (xiLogDeriv H s - xiLogDeriv K s).re :=
  xiLogDeriv_sub_re_nonneg_of_P_of_ERH L B hB hB0 hP hgamma hERHK hERHH
    (lt_of_lt_of_le hb hs)

/-- Real-axis form of the `P_H = P_K * L` positivity interface. -/
theorem xiLogDerivReal_sub_nonneg_of_P_of_ERH
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (L B : ℂ → ℂ) (hB : Differentiable ℂ B) (hB0 : B ≠ 0)
    (hP : ∀ s : ℂ, 1 < s.re →
      ElkiesAnalyticInterface.P H s = ElkiesAnalyticInterface.P K s * L s)
    (hgamma : ∀ s : ℂ, 1 < s.re →
      DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor H s * L s =
        DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s * B s)
    (hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H) {σ : ℝ}
    (hσ : 1 / 2 < σ) : 0 ≤ xiLogDerivReal H σ - xiLogDerivReal K σ := by
  have h := xiLogDeriv_sub_re_nonneg_of_P_of_ERH L B hB hB0 hP hgamma hERHK hERHH
    (by simpa using hσ : 1 / 2 < ((σ : ℝ) : ℂ).re)
  simpa only [xiLogDerivReal, Complex.sub_re] using h

/-- Real-axis form of the finite-zero-sum limit. -/
theorem tendsto_xiZeroPartialSumReal (hERH : CompletedXiERH F) {x : ℝ}
    (hx : completedXi F (x : ℂ) ≠ 0) :
    Tendsto (fun R : ℝ ↦ xiZeroPartialSumReal F R x) atTop
      (𝓝 (xiLogDeriv F (x : ℂ)).re) :=
  tendsto_re_xiZeroPartialSum F hERH hx

/-- The exact three-point inequality survives the finite-zero limit. -/
theorem threePoint_xiLogDeriv_re_of_ERH (hERH : CompletedXiERH F) :
    (xiLogDeriv F (1 : ℂ)).re ≤
      (45 / 32) * (xiLogDeriv F ((11 / 10 : ℝ) : ℂ)).re -
        (11 / 32) * (xiLogDeriv F ((3 / 2 : ℝ) : ℂ)).re := by
  have h1 := tendsto_xiZeroPartialSumReal F hERH (x := (1 : ℝ))
    (hERH (by norm_num : 1 / 2 < ((1 : ℝ) : ℂ).re))
  have h11 := tendsto_xiZeroPartialSumReal F hERH (x := (11 / 10 : ℝ))
    (hERH (by norm_num : 1 / 2 < ((11 / 10 : ℝ) : ℂ).re))
  have h15 := tendsto_xiZeroPartialSumReal F hERH (x := (3 / 2 : ℝ))
    (hERH (by norm_num : 1 / 2 < ((3 / 2 : ℝ) : ℂ).re))
  have hright := (h11.const_mul (45 / 32 : ℝ)).sub (h15.const_mul (11 / 32 : ℝ))
  apply le_of_tendsto_of_tendsto h1 hright
  filter_upwards [] with R
  exact threePoint_xiZeroPartialSumReal F R hERH

/-- Requested real-axis three-point interface, now directly from ERH. -/
theorem threePoint_xiLogDerivReal_of_ERH (hERH : CompletedXiERH F) :
    xiLogDerivReal F 1 ≤ (45 / 32) * xiLogDerivReal F (11 / 10) -
      (11 / 32) * xiLogDerivReal F (3 / 2) := by
  have h := threePoint_xiLogDeriv_re_of_ERH F hERH
  norm_num [xiLogDerivReal] at h ⊢
  exact h

assert_axioms_only xiZeroPartialSum
assert_axioms_only xiZero_re_eq_half
assert_axioms_only re_inv_sub_nonneg_of_xiZero
assert_axioms_only re_xiZeroPartialSum_nonneg
assert_axioms_only re_div_xiZero_ofReal
assert_axioms_only xiZeroPartialSumReal
assert_axioms_only xiZeroPartialSumReal_eq
assert_axioms_only threePoint_xiZeroPartialSumReal
assert_axioms_only norm_zeroDivisorFactor_le_one
assert_axioms_only norm_truncatedXi_outer_le
assert_axioms_only xiGrowthConst
assert_axioms_only xiGrowthConst_bound
assert_axioms_only xiGrowthConst_nonneg
assert_axioms_only xiTruncationConst
assert_axioms_only xiTruncationConst_pos
assert_axioms_only xiTruncationConst_ge
assert_axioms_only xiTruncationLogBound
assert_axioms_only xiTruncationLogBound_pos
assert_axioms_only norm_truncatedXi_outer_le_exp
assert_axioms_only norm_truncatedXi_inner_le_exp
assert_axioms_only tendsto_one_div_sq
assert_axioms_only tendsto_growth_rpow_div_sq
assert_axioms_only tendsto_xiTruncationLogBound_div_sq
assert_axioms_only tendsto_logDeriv_truncatedXi
assert_axioms_only tendsto_xiZeroPartialSum_of_ne_zero
assert_axioms_only tendsto_xiZeroPartialSum
assert_axioms_only tendsto_re_xiZeroPartialSum
assert_axioms_only xiLogDeriv_re_nonneg_of_ERH
assert_axioms_only xiLogDeriv_re_nonneg_of_ERH_on
assert_axioms_only xiLogDerivReal_nonneg_of_ERH
assert_axioms_only xiMultiplicity_eq_zero_of_ne_zero
assert_axioms_only re_natCast_div
assert_axioms_only xiZeroPartialSum_eq_sum_union
assert_axioms_only re_xiZeroPartialSum_sub_nonneg
assert_axioms_only tendsto_xiZeroPartialSum_sub
assert_axioms_only tendsto_re_xiZeroPartialSum_sub
assert_axioms_only xiLogDeriv_sub_re_nonneg_of_ERH
assert_axioms_only xiLogDeriv_sub_re_nonneg_of_ERH_on
assert_axioms_only xiLogDerivReal_sub_nonneg_of_ERH
assert_axioms_only xiLogDeriv_sub_re_nonneg_of_P_of_ERH
assert_axioms_only xiLogDeriv_sub_re_nonneg_of_P_of_ERH_on
assert_axioms_only xiLogDerivReal_sub_nonneg_of_P_of_ERH
assert_axioms_only tendsto_xiZeroPartialSumReal
assert_axioms_only threePoint_xiLogDeriv_re_of_ERH
assert_axioms_only threePoint_xiLogDerivReal_of_ERH
assert_axioms_only analyticOrderNatAt_completedXi_le_of_differentiable
assert_axioms_only re_xiZeroPartialSum_sub_nonneg'
assert_axioms_only xiLogDeriv_sub_re_nonneg_of_ERH'
assert_axioms_only xiLogDeriv_sub_re_nonneg_of_ERH_on'
assert_axioms_only xiLogDerivReal_sub_nonneg_of_ERH'
assert_axioms_only xiLogDeriv_sub_re_nonneg_of_P_of_ERH'
assert_axioms_only xiLogDeriv_sub_re_nonneg_of_P_of_ERH_on'
assert_axioms_only xiLogDerivReal_sub_nonneg_of_P_of_ERH'

end Elkies28.RouteE
