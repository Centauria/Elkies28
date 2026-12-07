import Lib.Analytic.AbelianDedekindZeta
import Lib.Analytic.HeckeHalfPlane

/-!
# Closing the analytic interface of the totally-real ERH -> Dedekind-GRH step

Pinned inputs (all in the built `Lib`/`New` olean closure, Lean 4.36):

* `New.exists_completedDedekindZeta_fe` : the completed Dedekind functional
  equation for *every* number field, with the exact
  `|disc|^(s/2) * GammaR^r1 * GammaC^r2` normalization of report eq. (1.2).
* `New.entireRayHeckeL` : the entire pole-removed Hecke continuation used by the
  report's public half-plane theorems.

Given any completed zeta `Lambda` satisfying the pinned functional-equation
interface, this file constructs the meromorphic continuation `Z` explicitly,
proves `Z = dedekindZeta` on `Re > 1` and the continuation identity
`P = (s - 1) * Z` away from `s = 1`, and derives

  `Z rho = 0 -> rho.re = 1/2`  for  `0 < rho.re < 1`

from half-plane nonvanishing of `P`.  This is the reflection step that the
Axiom report's Appendix A.4 excludes from its seven kernel theorems.
No `sorry`, no added axiom.
-/

open Complex Filter Topology
open scoped NumberField

namespace ElkiesAnalyticInterface

noncomputable section

variable (F : Type) [Field F] [NumberField F]

/-- Completed gamma/discriminant factor of report eq. (1.2). -/
abbrev gam (s : ℂ) : ℂ := DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor F s

/-- Pole-removed entire Hecke continuation of the trivial modulus-one character. -/
abbrev P (s : ℂ) : ℂ :=
  New.entireRayHeckeL F (New.normRayClassChar F (1 : DirichletCharacter ℂ 1)) s

/-- The meromorphic continuation, written with the *entire* reciprocal gamma factor. -/
def Zc (F : Type) [Field F] [NumberField F] (Λ : ℂ → ℂ) (s : ℂ) : ℂ :=
  Λ s * DedekindZetaZeroFree.AbelianQuotient.zetaGammaReciprocal F s

variable {F}

/-- General form of `zetaGammaReciprocal_mul_factor` on the right half-plane. -/
lemma recip_mul_gam {s : ℂ} (hs : 0 < s.re) :
    DedekindZetaZeroFree.AbelianQuotient.zetaGammaReciprocal F s * gam F s = 1 := by
  have hc : ((|NumberField.discr F| : ℤ) : ℂ) ≠ 0 := by
    simp [NumberField.discr_ne_zero F]
  have hGℝ : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have hGℂ : Complex.Gammaℂ s ≠ 0 := by
    rw [Complex.Gammaℂ_def]
    exact mul_ne_zero
      (mul_ne_zero two_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (by norm_num))))
      (Complex.Gamma_ne_zero_of_re_pos hs)
  have hc1 : ((|NumberField.discr F| : ℤ) : ℂ) ^ (-s / 2) *
      ((|NumberField.discr F| : ℤ) : ℂ) ^ (s / 2) = 1 := by
    rw [← cpow_add _ _ hc, show -s / 2 + s / 2 = 0 by ring, cpow_zero]
  have hℝ : (Complex.Gammaℝ s)⁻¹ ^ NumberField.InfinitePlace.nrRealPlaces F *
      Complex.Gammaℝ s ^ NumberField.InfinitePlace.nrRealPlaces F = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hGℝ, one_pow]
  have hℂ : (Complex.Gammaℂ s)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces F *
      Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces F = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hGℂ, one_pow]
  have hgen : ∀ a b c a' b' c' : ℂ,
      (a * b * c) * (a' * b' * c') = (a * a') * (b * b') * (c * c') := by
    intro a b c a' b' c'
    ring
  show DedekindZetaZeroFree.AbelianQuotient.zetaGammaReciprocal F s *
      DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor F s = 1
  unfold DedekindZetaZeroFree.AbelianQuotient.zetaGammaReciprocal
    DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor
  rw [hgen, hc1, hℝ, hℂ, mul_one, one_mul]

lemma gam_mul_Zc (Λ : ℂ → ℂ) {s : ℂ} (hs : 0 < s.re) :
    gam F s * Zc F Λ s = Λ s := by
  show DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor F s *
    (Λ s * DedekindZetaZeroFree.AbelianQuotient.zetaGammaReciprocal F s) = Λ s
  rw [mul_comm (Λ s) (DedekindZetaZeroFree.AbelianQuotient.zetaGammaReciprocal F s),
    ← mul_assoc, mul_comm (DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor F s)
      (DedekindZetaZeroFree.AbelianQuotient.zetaGammaReciprocal F s),
    recip_mul_gam (F := F) hs, one_mul]

lemma Zc_eq_zeta (Λ : ℂ → ℂ)
    (hΛζ : ∀ s : ℂ, 1 < s.re → Λ s = gam F s * NumberField.dedekindZeta F s)
    {s : ℂ} (hs : 1 < s.re) : Zc F Λ s = NumberField.dedekindZeta F s := by
  have h : Λ s = gam F s * NumberField.dedekindZeta F s := hΛζ s hs
  show Λ s * DedekindZetaZeroFree.AbelianQuotient.zetaGammaReciprocal F s
    = NumberField.dedekindZeta F s
  rw [h, mul_assoc,
    mul_comm (NumberField.dedekindZeta F s)
      (DedekindZetaZeroFree.AbelianQuotient.zetaGammaReciprocal F s),
    ← mul_assoc,
    mul_comm (DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor F s)
      (DedekindZetaZeroFree.AbelianQuotient.zetaGammaReciprocal F s),
    recip_mul_gam (F := F) (lt_trans zero_lt_one hs), one_mul]

lemma Zc_diffOn (Λ : ℂ → ℂ) (hΛdiff : DifferentiableOn ℂ Λ {s : ℂ | s ≠ 0 ∧ s ≠ 1}) :
    DifferentiableOn ℂ (Zc F Λ) {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  show DifferentiableOn ℂ
    (fun s => Λ s * DedekindZetaZeroFree.AbelianQuotient.zetaGammaReciprocal F s)
    {s : ℂ | 0 < s.re ∧ s ≠ 1}
  refine DifferentiableOn.mul ?_ ?_
  · exact hΛdiff.mono (by
      intro s hs
      exact ⟨by intro h; rw [h] at hs; simp at hs, hs.2⟩)
  · exact (DedekindZetaZeroFree.AbelianQuotient.zetaGammaReciprocal_differentiable F).differentiableOn

lemma open_right_halfplane_punctured :
    IsOpen {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  have h : {s : ℂ | 0 < s.re ∧ s ≠ 1} = {s : ℂ | 0 < s.re} ∩ {1}ᶜ := by
    ext s
    simp [Set.mem_inter_iff, Set.mem_compl_iff]
  rw [h]
  exact (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton

lemma Zc_analytic (Λ : ℂ → ℂ) (hΛdiff : DifferentiableOn ℂ Λ {s : ℂ | s ≠ 0 ∧ s ≠ 1}) :
    AnalyticOnNhd ℂ (Zc F Λ) {s : ℂ | 0 < s.re ∧ s ≠ 1} :=
  (Zc_diffOn Λ hΛdiff).analyticOnNhd open_right_halfplane_punctured

lemma P_analytic : AnalyticOnNhd ℂ (P F) Set.univ :=
  (New.differentiable_entireRayHeckeL F
    (New.normRayClassChar F (1 : DirichletCharacter ℂ 1))).differentiableOn.analyticOnNhd isOpen_univ

/-- The right-half-plane series identity for the trivial modulus-one character. -/
lemma P_series {s : ℂ} (hs : 1 < s.re) :
    P F s = (s - 1) * NumberField.dedekindZeta F s := by
  have hm : Ideal.span {((1 : ℕ) : 𝓞 F)} ≠ ⊥ := by
    simp
  obtain ⟨L, hLent, -⟩ :=
    New.exists_entire_rayHeckeL_ne_zero_of_re_gt F hm
      (New.normRayClassChar F (1 : DirichletCharacter ℂ 1))
  have hPL : (P F) = L := New.entireRayHeckeL_eq_of_isEntireRayHeckeL hLent
  have hprin : (New.normRayClassChar F (1 : DirichletCharacter ℂ 1)).IsPrincipal := by
    rw [New.normRayClassChar_isPrincipal_iff]
    intro I hI hcop
    simp
  have hsum : (∑' I : Ideal (𝓞 F),
        New.normRayClassChar F (1 : DirichletCharacter ℂ 1) I *
          (Ideal.absNorm I : ℂ) ^ (-s)) =
      ∑' I : Ideal (𝓞 F), DedekindZetaZeroFree.Odlyzko.idealInverseNormPower F s I := by
    refine tsum_congr (fun I => ?_)
    by_cases hI : I = ⊥
    · simp [New.normRayClassChar, hI, DedekindZetaZeroFree.Odlyzko.idealInverseNormPower]
    · have h1 : New.normRayClassChar F (1 : DirichletCharacter ℂ 1) I = 1 := by
        rw [New.normRayClassChar_apply, if_neg hI]
        simp
      rw [h1, one_mul, DedekindZetaZeroFree.Odlyzko.idealInverseNormPower_of_ne_zero F s hI]
  have hstep : New.entireRayHeckeL F
      (New.normRayClassChar F (1 : DirichletCharacter ℂ 1)) s
      = (s - 1) * NumberField.dedekindZeta F s := by
    have hPL' : New.entireRayHeckeL F
        (New.normRayClassChar F (1 : DirichletCharacter ℂ 1)) = L := hPL
    rw [hPL', hLent.2 s hs, if_pos hprin, hsum,
      (DedekindZetaZeroFree.Odlyzko.hasSum_idealInverseNormPower F hs).tsum_eq]
  exact hstep

/-- Convexity of the open upper-right quadrant. -/
lemma convex_quadrant : Convex ℝ {w : ℂ | 0 < w.re ∧ 0 < w.im} := by
  intro x hx y hy a b ha hb hab
  constructor
  · have h : (a • x + b • y).re = a * x.re + b * y.re := by simp
    rw [h]
    rcases eq_or_lt_of_le ha with ha0 | hapos
    · have hb1 : b = 1 := by linarith
      rw [show a = 0 from ha0.symm, hb1]; simpa using hy.1
    · have h1 : 0 < a * x.re := mul_pos hapos hx.1
      have h2 : 0 ≤ b * y.re := mul_nonneg hb hy.1.le
      linarith
  · have h : (a • x + b • y).im = a * x.im + b * y.im := by simp
    rw [h]
    rcases eq_or_lt_of_le ha with ha0 | hapos
    · have hb1 : b = 1 := by linarith
      rw [show a = 0 from ha0.symm, hb1]; simpa using hy.2
    · have h1 : 0 < a * x.im := mul_pos hapos hx.2
      have h2 : 0 ≤ b * y.im := mul_nonneg hb hy.2.le
      linarith

/-- Convexity of the open lower-right quadrant. -/
lemma convex_quadrant_lower : Convex ℝ {w : ℂ | 0 < w.re ∧ w.im < 0} := by
  intro x hx y hy a b ha hb hab
  constructor
  · have h : (a • x + b • y).re = a * x.re + b * y.re := by simp
    rw [h]
    rcases eq_or_lt_of_le ha with ha0 | hapos
    · have hb1 : b = 1 := by linarith
      rw [show a = 0 from ha0.symm, hb1]; simpa using hy.1
    · have h1 : 0 < a * x.re := mul_pos hapos hx.1
      have h2 : 0 ≤ b * y.re := mul_nonneg hb hy.1.le
      linarith
  · have h : (a • x + b • y).im = a * x.im + b * y.im := by simp
    rw [h]
    rcases eq_or_lt_of_le ha with ha0 | hapos
    · have hb1 : b = 1 := by linarith
      rw [show a = 0 from ha0.symm, hb1]; simpa using hy.2
    · have h1 : a * x.im < 0 := mul_neg_of_pos_of_neg hapos hx.2
      have h2 : b * y.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hy.2.le
      linarith

variable (Λ : ℂ → ℂ)

lemma analytic_h (hΛdiff : DifferentiableOn ℂ Λ {s : ℂ | s ≠ 0 ∧ s ≠ 1}) :
    AnalyticOnNhd ℂ (fun w : ℂ => P F w - (w - 1) * Zc F Λ w)
      {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  refine AnalyticOnNhd.sub ?_ (AnalyticOnNhd.mul ?_ ?_)
  · exact P_analytic.mono (Set.subset_univ _)
  · exact (analyticOnNhd_id.sub analyticOnNhd_const)
  · exact Zc_analytic Λ hΛdiff

lemma vanish_upper (hΛdiff : DifferentiableOn ℂ Λ {s : ℂ | s ≠ 0 ∧ s ≠ 1})
    (hΛζ : ∀ s : ℂ, 1 < s.re → Λ s = gam F s * NumberField.dedekindZeta F s)
    {z : ℂ} (hzr : 0 < z.re) (hzi : 0 < z.im) :
    P F z - (z - 1) * Zc F Λ z = 0 := by
  have hconv := convex_quadrant
  have hana : AnalyticOnNhd ℂ (fun w : ℂ => P F w - (w - 1) * Zc F Λ w)
      {w : ℂ | 0 < w.re ∧ 0 < w.im} :=
    (analytic_h Λ hΛdiff).mono (fun w hw => ⟨hw.1, by intro h; rw [h] at hw; simp at hw⟩)
  have hmem : (2 + Complex.I) ∈ {w : ℂ | 0 < w.re ∧ 0 < w.im} := by
    constructor <;> simp
  have hev : (fun w : ℂ => P F w - (w - 1) * Zc F Λ w) =ᶠ[𝓝 (2 + Complex.I)] 0 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp : (2 + Complex.I) ∈ {b : ℂ | 1 < b.re})] with w hw
    rw [P_series hw, Zc_eq_zeta Λ hΛζ hw, sub_self]
    rfl
  exact hana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    hconv.isPreconnected hmem hev ⟨hzr, hzi⟩

lemma vanish_lower (hΛdiff : DifferentiableOn ℂ Λ {s : ℂ | s ≠ 0 ∧ s ≠ 1})
    (hΛζ : ∀ s : ℂ, 1 < s.re → Λ s = gam F s * NumberField.dedekindZeta F s)
    {z : ℂ} (hzr : 0 < z.re) (hzi : z.im < 0) :
    P F z - (z - 1) * Zc F Λ z = 0 := by
  have hconv := convex_quadrant_lower
  have hana : AnalyticOnNhd ℂ (fun w : ℂ => P F w - (w - 1) * Zc F Λ w)
      {w : ℂ | 0 < w.re ∧ w.im < 0} :=
    (analytic_h Λ hΛdiff).mono (fun w hw => ⟨hw.1, by intro h; rw [h] at hw; simp at hw⟩)
  have hmem : (2 - Complex.I) ∈ {w : ℂ | 0 < w.re ∧ w.im < 0} := by
    constructor <;> simp
  have hev : (fun w : ℂ => P F w - (w - 1) * Zc F Λ w) =ᶠ[𝓝 (2 - Complex.I)] 0 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp : (2 - Complex.I) ∈ {b : ℂ | 1 < b.re})] with w hw
    rw [P_series hw, Zc_eq_zeta Λ hΛζ hw, sub_self]
    rfl
  exact hana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    hconv.isPreconnected hmem hev ⟨hzr, hzi⟩

/-- **The continuation identity**: the entire Hecke continuation equals `(s-1)` times the
meromorphic continuation `Z`, away from `s = 1`. -/
theorem P_eq_mul_Z (hΛdiff : DifferentiableOn ℂ Λ {s : ℂ | s ≠ 0 ∧ s ≠ 1})
    (hΛζ : ∀ s : ℂ, 1 < s.re → Λ s = gam F s * NumberField.dedekindZeta F s)
    {s : ℂ} (h0 : 0 < s.re) (h1 : s ≠ 1) :
    P F s = (s - 1) * Zc F Λ s := by
  by_contra hne
  set r : ℝ := min (s.re / 2) (dist s 1 / 2) with hr
  have hrpos : 0 < r := by
    refine lt_min (by linarith) ?_
    have : 0 < dist s 1 := dist_pos.mpr h1
    linarith
  have hball_sub : Metric.ball s r ⊆ {w : ℂ | 0 < w.re ∧ w ≠ 1} := by
    intro w hw
    have hd : dist w s < r := by simpa [dist_comm] using hw
    constructor
    · have hle : dist w s < s.re / 2 := lt_of_lt_of_le hd (min_le_left _ _)
      have h2 := Complex.abs_re_le_norm (w - s)
      rw [← Complex.dist_eq] at h2
      have hre : w.re = s.re + (w - s).re := by simp
      have h3 : -((w - s).re) ≤ |(w - s).re| := neg_le_abs _
      linarith
    · intro hw1
      have hle : dist w s < dist s 1 / 2 := lt_of_lt_of_le hd (min_le_right _ _)
      rw [hw1, dist_comm] at hle
      linarith [dist_pos.mpr h1]
  have hana : AnalyticOnNhd ℂ (fun w : ℂ => P F w - (w - 1) * Zc F Λ w)
      (Metric.ball s r) :=
    (analytic_h Λ hΛdiff).mono hball_sub
  have hballconv : Convex ℝ (Metric.ball s r) := convex_ball s r
  by_cases him : 0 ≤ s.im
  · have hz0 : s + (r / 3 : ℝ) * Complex.I ∈ Metric.ball s r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : s + (r / 3 : ℝ) * Complex.I - s = (r / 3 : ℝ) * Complex.I := by ring
      rw [hdiff, norm_mul]
      have hI : ‖Complex.I‖ = 1 := by simp
      rw [hI, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith : (0:ℝ) < r/3)]
      linarith
    have hz0im : 0 < (s + (r / 3 : ℝ) * Complex.I).im := by
      have h : (s + (r / 3 : ℝ) * Complex.I).im = s.im + r / 3 := by simp
      rw [h]; linarith
    have hev : (fun w : ℂ => P F w - (w - 1) * Zc F Λ w) =ᶠ[𝓝 (s + (r / 3 : ℝ) * Complex.I)] 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz0,
        (isOpen_lt continuous_const Complex.continuous_im).mem_nhds
          (show s + (r / 3 : ℝ) * Complex.I ∈ {b : ℂ | 0 < b.im} from hz0im)] with w hw1 hw2
      exact vanish_upper Λ hΛdiff hΛζ (hball_sub hw1).1 hw2
    have heq := hana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      hballconv.isPreconnected hz0 hev
    exact hne (sub_eq_zero.mp (heq (Metric.mem_ball_self hrpos)))
  · have hz0 : s - (r / 3 : ℝ) * Complex.I ∈ Metric.ball s r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : s - (r / 3 : ℝ) * Complex.I - s = -((r / 3 : ℝ) * Complex.I) := by ring
      rw [hdiff, norm_neg, norm_mul]
      have hI : ‖Complex.I‖ = 1 := by simp
      rw [hI, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith : (0:ℝ) < r/3)]
      linarith
    have hz0im : (s - (r / 3 : ℝ) * Complex.I).im < 0 := by
      have h : (s - (r / 3 : ℝ) * Complex.I).im = s.im - r / 3 := by simp
      rw [h]; linarith
    have hev : (fun w : ℂ => P F w - (w - 1) * Zc F Λ w) =ᶠ[𝓝 (s - (r / 3 : ℝ) * Complex.I)] 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz0,
        (isOpen_lt Complex.continuous_im continuous_const).mem_nhds
          (show s - (r / 3 : ℝ) * Complex.I ∈ {b : ℂ | b.im < 0} from hz0im)] with w hw1 hw2
      exact vanish_lower Λ hΛdiff hΛζ (hball_sub hw1).1 hw2
    have heq := hana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      hballconv.isPreconnected hz0 hev
    exact hne (sub_eq_zero.mp (heq (Metric.mem_ball_self hrpos)))

/-- **Dedekind GRH from half-plane nonvanishing.**  For any number field `F`, if the
pole-removed entire Hecke continuation of the trivial modulus-one character is
nonvanishing on `Re s > 1/2`, then the meromorphic continuation `Z` of `zeta_F`
has every zero in the open critical strip on `Re s = 1/2`. -/
theorem dedekind_criticalStrip_of_halfplane
    (hΛdiff : DifferentiableOn ℂ Λ {s : ℂ | s ≠ 0 ∧ s ≠ 1})
    (hΛfe : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → Λ s = Λ (1 - s))
    (hΛζ : ∀ s : ℂ, 1 < s.re → Λ s = gam F s * NumberField.dedekindZeta F s)
    (hP : ∀ {s : ℂ}, 1 / 2 < s.re → P F s ≠ 0)
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1)
    (hZ : Zc F Λ ρ = 0) : ρ.re = 1 / 2 := by
  have key : ∀ {s : ℂ}, 1 / 2 < s.re → s ≠ 1 → Zc F Λ s ≠ 0 := by
    intro s hs hs1 hZs
    refine hP hs ?_
    rw [P_eq_mul_Z Λ hΛdiff hΛζ (by linarith) hs1, hZs, mul_zero]
  rcases lt_trichotomy ρ.re (1 / 2) with hlt | heq | hgt
  · have hre : (1 - ρ).re = 1 - ρ.re := by simp
    have hne1 : (1 - ρ) ≠ 1 := by
      intro hh
      have hzero : ρ = 0 := by
        have := congrArg Complex.re hh
        simp at this
        linarith [hρ0]
      rw [hzero] at hρ0
      simp at hρ0
    have hΛ0 : Λ ρ = 0 := by
      have h : gam F ρ * Zc F Λ ρ = Λ ρ := gam_mul_Zc Λ hρ0
      rw [hZ, mul_zero] at h
      exact h.symm
    have hΛ1 : Λ (1 - ρ) = 0 := by
      rw [← hΛfe ρ (by intro h; rw [h] at hρ0; simp at hρ0) (by intro h; rw [h] at hρ1; simp at hρ1)]
      exact hΛ0
    have hZ' : Zc F Λ (1 - ρ) = 0 := by
      show Λ (1 - ρ) *
        DedekindZetaZeroFree.AbelianQuotient.zetaGammaReciprocal F (1 - ρ) = 0
      rw [hΛ1, zero_mul]
    exact absurd hZ' (key (s := 1 - ρ) (by rw [hre]; linarith) hne1)
  · exact heq
  · have hne1 : ρ ≠ 1 := by intro hh; rw [hh] at hρ1; simp at hρ1
    exact absurd hZ (key hgt hne1)

/-- Instantiation with the pinned completed zeta. -/
theorem dedekind_criticalStrip_of_pinned
    (hP : ∀ {s : ℂ}, 1 / 2 < s.re → P F s ≠ 0)
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1)
    (hZ : Zc F (New.exists_completedDedekindZeta_fe F).choose ρ = 0) : ρ.re = 1 / 2 :=
  @dedekind_criticalStrip_of_halfplane F _ _
    (New.exists_completedDedekindZeta_fe F).choose
    (New.exists_completedDedekindZeta_fe F).choose_spec.1
    (New.exists_completedDedekindZeta_fe F).choose_spec.2.1
    (New.exists_completedDedekindZeta_fe F).choose_spec.2.2
    hP ρ hρ0 hρ1 hZ

end

end ElkiesAnalyticInterface

/- Axiom audit of the interface closure (appended after the namespace is closed). -/
#print axioms ElkiesAnalyticInterface.P_eq_mul_Z
#print axioms ElkiesAnalyticInterface.dedekind_criticalStrip_of_halfplane
#print axioms ElkiesAnalyticInterface.dedekind_criticalStrip_of_pinned
#print axioms ElkiesAnalyticInterface.P_series
#print axioms ElkiesAnalyticInterface.Zc_eq_zeta
