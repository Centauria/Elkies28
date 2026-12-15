import RouteE.QuadraticObstruction
import RouteE.ZeroPositivity

/-!
# Entire completed-gamma quotient

The quotient is first written as `Γ_H * L / Γ_K` on the open right
half-plane.  Reflection across `1/2` extends it to an entire function without
requiring the raw formula at the gamma poles.
-/

noncomputable section

open Complex Filter Function Set
open scoped Topology

namespace Elkies28.RouteE

open RouteE.CompletedXi
open DedekindZetaZeroFree.AbelianQuotient

local instance entireQuotientAlgebraKΩ : Algebra K28Cubic.K New.Ω :=
  (New.Ω.fieldEmb K28Cubic.K).toAlgebra

lemma differentiableAt_complexGamma_of_pos {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gamma s := by
  apply Complex.differentiableAt_Gamma
  intro m hm
  have hre := congrArg Complex.re hm
  simp at hre
  linarith

lemma differentiableAt_GammaR_of_pos {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gammaℝ s := by
  have hs2 : 0 < (s / 2).re := by
    rw [Complex.div_ofNat_re]
    positivity
  exact ((((hasDerivAt_id s).neg.div_const (2 : ℂ)).const_cpow
    (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).differentiableAt).mul
      ((differentiableAt_complexGamma_of_pos hs2).comp s
        (differentiableAt_id.div_const (2 : ℂ)))

lemma differentiableAt_GammaC_of_pos {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gammaℂ s := by
  unfold Complex.Gammaℂ
  exact (((hasDerivAt_id s).neg.const_cpow
    (Or.inl (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))).differentiableAt.const_mul 2).mul
        (differentiableAt_complexGamma_of_pos hs)

lemma GammaC_ne_zero_of_pos {s : ℂ} (hs : 0 < s.re) : Complex.Gammaℂ s ≠ 0 := by
  apply mul_ne_zero
  · apply mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  · exact Complex.Gamma_ne_zero_of_re_pos hs

lemma zetaGammaFactor_ne_zero_of_pos (F : Type) [Field F] [NumberField F]
    {s : ℂ} (hs : 0 < s.re) : zetaGammaFactor F s ≠ 0 := by
  have hD : (((|(NumberField.discr F : ℤ)| : ℤ) : ℂ)) ≠ 0 := by
    exact_mod_cast (abs_ne_zero.mpr (NumberField.discr_ne_zero F))
  exact mul_ne_zero
    (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hD))
      (pow_ne_zero _ (Complex.Gammaℝ_ne_zero_of_re_pos hs)))
    (pow_ne_zero _ (GammaC_ne_zero_of_pos hs))

lemma differentiableAt_zetaGammaFactor_of_pos (F : Type) [Field F] [NumberField F]
    {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (zetaGammaFactor F) s := by
  have hD : (((|(NumberField.discr F : ℤ)| : ℤ) : ℂ)) ≠ 0 := by
    exact_mod_cast (abs_ne_zero.mpr (NumberField.discr_ne_zero F))
  have hpow : DifferentiableAt ℂ
      (fun z : ℂ ↦ (((|(NumberField.discr F : ℤ)| : ℤ) : ℂ)) ^ (z / 2)) s :=
    (((hasDerivAt_id s).div_const (2 : ℂ)).const_cpow (Or.inl hD)).differentiableAt
  exact (hpow.mul ((differentiableAt_GammaR_of_pos hs).pow _)).mul
    ((differentiableAt_GammaC_of_pos hs).pow _)

/-- The raw quotient on the open right half-plane. -/
noncomputable def rawEntireQuotient (K H : Type) [Field K] [NumberField K]
    [Field H] [NumberField H] (L : ℂ → ℂ) (s : ℂ) : ℂ :=
  (zetaGammaFactor H s * L s) / zetaGammaFactor K s

lemma differentiableAt_rawEntireQuotient
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (L : ℂ → ℂ) (hL : Differentiable ℂ L) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (rawEntireQuotient K H L) s := by
  exact ((differentiableAt_zetaGammaFactor_of_pos H hs).mul (hL s)).div
    (differentiableAt_zetaGammaFactor_of_pos K hs) (zetaGammaFactor_ne_zero_of_pos K hs)

lemma rawEntireQuotient_hgamma
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (L : ℂ → ℂ) {s : ℂ} (hs : 0 < s.re) :
    zetaGammaFactor H s * L s = zetaGammaFactor K s * rawEntireQuotient K H L s := by
  unfold rawEntireQuotient
  field_simp [zetaGammaFactor_ne_zero_of_pos K hs]

/-- The completed-xi factorization extends from `Re s > 1` to the whole open
right half-plane by the identity theorem. -/
theorem completedXi_eq_mul_rawEntireQuotient_of_pos
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (hP : ∀ s : ℂ, 1 < s.re →
      ElkiesAnalyticInterface.P H s = ElkiesAnalyticInterface.P K s * L s)
    {s : ℂ} (hs : 0 < s.re) :
    completedXi H s = completedXi K s * rawEntireQuotient K H L s := by
  let U : Set ℂ := {w | 0 < w.re}
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hrawOn : DifferentiableOn ℂ (rawEntireQuotient K H L) U :=
    fun w hw ↦ (differentiableAt_rawEntireQuotient L hL hw).differentiableWithinAt
  have hana : AnalyticOnNhd ℂ
      (fun w ↦ completedXi H w - completedXi K w * rawEntireQuotient K H L w) U :=
    ((xi_differentiable H).differentiableOn.sub
      ((xi_differentiable K).differentiableOn.mul hrawOn)).analyticOnNhd hopen
  have hev : (fun w ↦ completedXi H w -
      completedXi K w * rawEntireQuotient K H L w) =ᶠ[𝓝 (2 : ℂ)] 0 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {w : ℂ | 1 < w.re})] with w hw
    have hK : completedXi K w = w * zetaGammaFactor K w * ElkiesAnalyticInterface.P K w := by
      rw [xi_eq_completed K hw, ElkiesAnalyticInterface.P_series hw]
      ring
    have hH : completedXi H w = w * zetaGammaFactor H w * ElkiesAnalyticInterface.P H w := by
      rw [xi_eq_completed H hw, ElkiesAnalyticInterface.P_series hw]
      ring
    change completedXi H w - completedXi K w * rawEntireQuotient K H L w = 0
    rw [hH, hK, hP w hw]
    unfold rawEntireQuotient
    field_simp [zetaGammaFactor_ne_zero_of_pos K (by linarith : 0 < w.re)]
    <;> ring
  have hz := hana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_halfSpace_re_gt 0).isPreconnected
    (show (2 : ℂ) ∈ U by norm_num [U]) hev
  exact sub_eq_zero.mp (hz hs)

/-- The raw quotient respects reflection throughout the critical strip. -/
lemma rawEntireQuotient_reflection
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (hP : ∀ s : ℂ, 1 < s.re →
      ElkiesAnalyticInterface.P H s = ElkiesAnalyticInterface.P K s * L s)
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    rawEntireQuotient K H L s = rawEntireQuotient K H L (1 - s) := by
  have hmul (z : ℂ) (hz0 : 0 < z.re) (hz1 : z.re < 1) :
      completedXi K z * (rawEntireQuotient K H L z -
        rawEntireQuotient K H L (1 - z)) = 0 := by
    have hz' : 0 < (1 - z).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have hprod : completedXi K z * rawEntireQuotient K H L z =
        completedXi K z * rawEntireQuotient K H L (1 - z) := by
      calc
        completedXi K z * rawEntireQuotient K H L z = completedXi H z :=
          (completedXi_eq_mul_rawEntireQuotient_of_pos L hL hP hz0).symm
        _ = completedXi H (1 - z) := xi_reflection H z
        _ = completedXi K (1 - z) * rawEntireQuotient K H L (1 - z) :=
          completedXi_eq_mul_rawEntireQuotient_of_pos L hL hP hz'
        _ = completedXi K z * rawEntireQuotient K H L (1 - z) := by
          rw [← xi_reflection K z]
    rw [mul_sub, hprod, sub_self]
  have hne : ∀ᶠ z in 𝓝[≠] s, completedXi K z ≠ 0 :=
    ((xi_differentiable K).analyticAt s).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun hz ↦ completedXi_analyticOrderAt_ne_top K s (analyticOrderAt_eq_top.mpr hz))
  have hstrip : ∀ᶠ z in 𝓝 s, 0 < z.re ∧ z.re < 1 :=
    ((isOpen_lt (f := fun _ : ℂ ↦ (0 : ℝ)) continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re (g := fun _ : ℂ ↦ (1 : ℝ))
        continuous_const)).mem_nhds ⟨hs0, hs1⟩
  have hlim0 : Tendsto (fun z ↦ rawEntireQuotient K H L z -
      rawEntireQuotient K H L (1 - z)) (𝓝[≠] s) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hne, hstrip.filter_mono nhdsWithin_le_nhds] with z hz hzs
    exact ((mul_eq_zero.mp (hmul z hzs.1 hzs.2)).resolve_left hz).symm
  have hright : DifferentiableAt ℂ (fun z ↦ rawEntireQuotient K H L (1 - z)) s := by
    apply (differentiableAt_rawEntireQuotient L hL (s := 1 - s) ?_).comp s
    · exact (differentiableAt_const (1 : ℂ)).sub differentiableAt_id
    · simp only [Complex.sub_re, Complex.one_re]
      linarith
  have hcont : ContinuousAt (fun z ↦ rawEntireQuotient K H L z -
      rawEntireQuotient K H L (1 - z)) s :=
    (differentiableAt_rawEntireQuotient L hL hs0).continuousAt.sub hright.continuousAt
  exact sub_eq_zero.mp (tendsto_nhds_unique (hcont.mono_left nhdsWithin_le_nhds) hlim0)

/-- The entire extension of the quotient, defined by reflection in the left
half-plane. The two formulas agree throughout the critical strip. -/
noncomputable def entireQuotient
    (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    (L : ℂ → ℂ) (s : ℂ) : ℂ :=
  if 0 < s.re then rawEntireQuotient K H L s else rawEntireQuotient K H L (1 - s)

lemma entireQuotient_of_pos
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (L : ℂ → ℂ) {s : ℂ} (hs : 0 < s.re) :
    entireQuotient K H L s = rawEntireQuotient K H L s := by
  simp [entireQuotient, hs]

lemma entireQuotient_of_nonpos
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (L : ℂ → ℂ) {s : ℂ} (hs : s.re ≤ 0) :
    entireQuotient K H L s = rawEntireQuotient K H L (1 - s) := by
  simp [entireQuotient, not_lt_of_ge hs]

/-- Entireness of the reflected quotient. -/
theorem differentiable_entireQuotient
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (hP : ∀ s : ℂ, 1 < s.re →
      ElkiesAnalyticInterface.P H s = ElkiesAnalyticInterface.P K s * L s) :
    Differentiable ℂ (entireQuotient K H L) := by
  intro s
  by_cases hs : 0 < s.re
  · apply (differentiableAt_rawEntireQuotient (K := K) (H := H) L hL hs).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt (f := fun _ : ℂ ↦ (0 : ℝ)) continuous_const
      Complex.continuous_re).mem_nhds hs] with z hz
    simp only [entireQuotient, if_pos hz]
  · have hs0 : s.re ≤ 0 := le_of_not_gt hs
    have hcomp : DifferentiableAt ℂ (fun z ↦ rawEntireQuotient K H L (1 - z)) s := by
      apply (differentiableAt_rawEntireQuotient L hL (s := 1 - s) ?_).comp s
      · exact (differentiableAt_const (1 : ℂ)).sub differentiableAt_id
      · simp only [Complex.sub_re, Complex.one_re]
        linarith
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt Complex.continuous_re
      (g := fun _ : ℂ ↦ (1 : ℝ)) continuous_const).mem_nhds
        (lt_of_le_of_lt hs0 zero_lt_one)] with z hz
    by_cases hz0 : 0 < z.re
    · simp only [entireQuotient, if_pos hz0]
      exact rawEntireQuotient_reflection L hL hP hz0 hz
    · simp only [entireQuotient, if_neg hz0]

lemma completedXi_eq_mul_entireQuotient_of_pos
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (hP : ∀ s : ℂ, 1 < s.re →
      ElkiesAnalyticInterface.P H s = ElkiesAnalyticInterface.P K s * L s)
    {s : ℂ} (hs : 0 < s.re) :
    completedXi H s = completedXi K s * entireQuotient K H L s := by
  rw [entireQuotient_of_pos L hs]
  exact completedXi_eq_mul_rawEntireQuotient_of_pos L hL hP hs

lemma zetaGammaFactor_mul_entireQuotient_of_pos
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (L : ℂ → ℂ) {s : ℂ} (hs : 0 < s.re) :
    zetaGammaFactor H s * L s = zetaGammaFactor K s * entireQuotient K H L s := by
  rw [entireQuotient_of_pos L hs]
  exact rawEntireQuotient_hgamma L hs

/-- Under ERH the entire quotient has no zero in the open right half-plane of
the critical strip. The factorization makes this a direct consequence of
nonvanishing of `completedXi H`. -/
theorem entireQuotient_ne_zero_of_ERH
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (hP : ∀ s : ℂ, 1 < s.re →
      ElkiesAnalyticInterface.P H s = ElkiesAnalyticInterface.P K s * L s)
    (_hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    entireQuotient K H L s ≠ 0 := by
  intro hzero
  have hfac := completedXi_eq_mul_entireQuotient_of_pos L hL hP
    (show 0 < s.re by linarith)
  apply hERHH hs
  rw [hfac, hzero, mul_zero]

lemma absDiscr_cast_eq_natAbs (F : Type) [Field F] [NumberField F] :
    (((|(NumberField.discr F : ℤ)| : ℤ) : ℂ)) = (NumberField.discr F).natAbs := by
  have h : (((NumberField.discr F).natAbs : ℕ) : ℤ) = |NumberField.discr F| := by
    rw [← Int.natAbs_abs]
    simpa only [abs_abs] using Int.natAbs_of_nonneg
      (abs_nonneg (NumberField.discr F))
  have h' := congrArg (fun z : ℤ => (z : ℂ)) h
  simpa only [Int.cast_natCast] using h'.symm

/-- The explicit raw quotient attached to a quadratic obstruction. -/
noncomputable def rawQuadraticEntireQuotient {T : ℕ} (O : QuadraticObstruction T)
    (s : ℂ) : ℂ :=
  (((|(NumberField.discr K28Cubic.K : ℤ)| : ℤ) : ℂ) ^ (s / 2)) *
    Complex.Gammaℝ s ^ 3 * New.entireRayHeckeL K28Cubic.K O.χ s

/-- On the right half-plane the explicit discriminant/Gamma formula is the
completed-gamma quotient used to construct the entire extension. -/
theorem rawEntireQuotient_eq_rawQuadraticEntireQuotient {T : ℕ}
    (O : QuadraticObstruction T) {s : ℂ} (hs : 0 < s.re) :
    rawEntireQuotient K28Cubic.K (K28Backward.classQuadraticH O.κ)
      (New.entireRayHeckeL K28Cubic.K O.χ) s = rawQuadraticEntireQuotient O s := by
  letI := O.isTotallyReal
  have hrK : NumberField.InfinitePlace.nrRealPlaces K28Cubic.K = 3 := by
    rw [← NumberField.IsTotallyReal.finrank K28Cubic.K, K28Cubic.finrank_K]
  have hdeg : Module.finrank ℚ (K28Backward.classQuadraticH O.κ) = 6 := by
    have h := Module.finrank_mul_finrank ℚ K28Cubic.K (K28Backward.classQuadraticH O.κ)
    rw [K28Cubic.finrank_K, O.finrank_eq_two] at h
    norm_num at h ⊢
    exact h.symm
  have hrH : NumberField.InfinitePlace.nrRealPlaces (K28Backward.classQuadraticH O.κ) = 6 := by
    rw [← NumberField.IsTotallyReal.finrank (K28Backward.classQuadraticH O.κ), hdeg]
  have hD : ((NumberField.discr (K28Backward.classQuadraticH O.κ)).natAbs : ℂ) =
      ((NumberField.discr K28Cubic.K).natAbs : ℂ) ^ 2 := by
    exact_mod_cast O.discr_eq_sq
  have hD0 : ((NumberField.discr K28Cubic.K).natAbs : ℂ) ≠ 0 := by
    exact_mod_cast (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K28Cubic.K))
  have hDp : ((NumberField.discr K28Cubic.K).natAbs : ℂ) ^ (s / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hD0)
  have hG : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs
  unfold rawEntireQuotient rawQuadraticEntireQuotient zetaGammaFactor
  simp only [absDiscr_cast_eq_natAbs, hrK, hrH,
    NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero, mul_one]
  rw [hD, pow_two, Complex.natCast_mul_natCast_cpow]
  field_simp [hDp, hG]

/-- The entire extension agrees with the explicit raw quadratic formula on the
open right half-plane. -/
theorem entireQuotient_eq_rawQuadraticEntireQuotient {T : ℕ}
    (O : QuadraticObstruction T) {s : ℂ} (hs : 0 < s.re) :
    entireQuotient K28Cubic.K (K28Backward.classQuadraticH O.κ)
      (New.entireRayHeckeL K28Cubic.K O.χ) s = rawQuadraticEntireQuotient O s := by
  rw [entireQuotient_of_pos _ hs]
  exact rawEntireQuotient_eq_rawQuadraticEntireQuotient O hs

assert_axioms_only differentiableAt_complexGamma_of_pos
assert_axioms_only differentiableAt_GammaR_of_pos
assert_axioms_only differentiableAt_GammaC_of_pos
assert_axioms_only GammaC_ne_zero_of_pos
assert_axioms_only zetaGammaFactor_ne_zero_of_pos
assert_axioms_only differentiableAt_zetaGammaFactor_of_pos
assert_axioms_only rawEntireQuotient
assert_axioms_only differentiableAt_rawEntireQuotient
assert_axioms_only rawEntireQuotient_hgamma
assert_axioms_only completedXi_eq_mul_rawEntireQuotient_of_pos
assert_axioms_only rawEntireQuotient_reflection
assert_axioms_only entireQuotient
assert_axioms_only entireQuotient_of_pos
assert_axioms_only entireQuotient_of_nonpos
assert_axioms_only differentiable_entireQuotient
assert_axioms_only completedXi_eq_mul_entireQuotient_of_pos
assert_axioms_only zetaGammaFactor_mul_entireQuotient_of_pos
assert_axioms_only entireQuotient_ne_zero_of_ERH
assert_axioms_only absDiscr_cast_eq_natAbs
assert_axioms_only rawQuadraticEntireQuotient
assert_axioms_only rawEntireQuotient_eq_rawQuadraticEntireQuotient
assert_axioms_only entireQuotient_eq_rawQuadraticEntireQuotient

end Elkies28.RouteE
