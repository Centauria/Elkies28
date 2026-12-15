import RouteE.GenerationTheorem
import RouteE.EntireQuotient
import RouteE.ZeroPositivity
import RouteE.ZeroSumLimit
import K28Audit.AxiomCheck

/-!
# Dirichlet-series bridges for Route E

The logarithmic derivative of the pole-removed Dedekind zeta has an absolutely
convergent von Mangoldt expansion on `Re s > 1`.  This module connects that
existing Hecke-Euler-product theorem to the real Dirichlet sums used by
`GenerationAnalyticInput`.  The archimedean identity is proved separately for
the totally-real completed xi normalization.
-/

noncomputable section

set_option maxHeartbeats 800000

open Set Filter NumberField
open scoped NumberField BigOperators Topology

namespace Elkies28.RouteE

local instance dirichletBridgeAlgebraKΩ : Algebra K28Cubic.K New.Ω :=
  (New.Ω.fieldEmb K28Cubic.K).toAlgebra

open RouteE.CompletedXi
open DedekindZetaZeroFree
open DedekindZetaZeroFree.AbelianQuotient

/-- The entire pole-removed Dedekind zeta continuation. -/
def dedekindP (F : Type) [Field F] [NumberField F] : ℂ → ℂ :=
  New.entireRayHeckeL F
    (New.normRayClassChar F (1 : DirichletCharacter ℂ 1))

/-- The modulus-one norm ray character is principal. -/
theorem normRayClassChar_one_isPrincipal (F : Type) [Field F] [NumberField F] :
    (New.normRayClassChar F (1 : DirichletCharacter ℂ 1)).IsPrincipal := by
  rw [New.normRayClassChar_isPrincipal_iff]
  intro I hI hcop
  simp

/-- Exact identification with `(s-1) ζ_F` on the Dirichlet region. -/
theorem dedekindP_eq {F : Type} [Field F] [NumberField F]
    {s : ℂ} (hs : 1 < s.re) :
    dedekindP F s = (s - 1) * NumberField.dedekindZeta F s := by
  exact ElkiesAnalyticInterface.P_series hs

/-- The complex real Dirichlet term, matching `dirichletTerm`. -/
def complexDirichletTerm (a : ℕ → ℝ) (σ : ℝ) (n : ℕ) : ℂ :=
  (a n : ℂ) * (n : ℂ) ^ (-(σ : ℂ))

/-- Coercion commutes with the real `rpow` term on the real Dirichlet region. -/
theorem complexDirichletTerm_eq_cast (a : ℕ → ℝ) (σ : ℝ) (n : ℕ) :
    complexDirichletTerm a σ n = (dirichletTerm a σ n : ℂ) := by
  by_cases hn : n = 0
  · subst n
    by_cases hσ : σ = 0
    · simp [complexDirichletTerm, dirichletTerm, hσ]
    · simp [complexDirichletTerm, dirichletTerm, hσ]
  · have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [complexDirichletTerm, dirichletTerm, Complex.ofReal_mul]
    congr 1
    rw [show (n : ℂ) = (((n : ℝ) : ℂ)) by norm_cast]
    rw [show (-(σ : ℂ)) = ((-σ : ℝ) : ℂ) by simp,
      ← Complex.ofReal_cpow (x := (n : ℝ)) (y := -σ) hnpos.le]

/-- The Hecke Euler-product logarithmic derivative has the expected real
coefficient expansion. -/
theorem hasSum_dirichletTerm_dedekind (F : Type) [Field F] [NumberField F]
    {σ : ℝ} (hσ : 1 < σ) :
    HasSum (fun n => (dirichletTerm (New.vonMangoldtK F) σ n : ℂ))
      (1 / ((σ : ℂ) - 1) - logDeriv (dedekindP F) (σ : ℂ)) := by
  have h := New.LSeriesHasSum_mul_vonMangoldtK F
    (1 : DirichletCharacter ℂ 1) (s := (σ : ℂ)) (by simpa using hσ)
  rw [ite_eq_left (normRayClassChar_one_isPrincipal F)] at h
  have heq : ∀ n : ℕ, LSeries.term
      (fun n : ℕ => (1 : DirichletCharacter ℂ 1) n * New.vonMangoldtK F n)
      (σ : ℂ) n = (dirichletTerm (New.vonMangoldtK F) σ n : ℂ) := by
    intro n
    by_cases hn : n = 0
    · subst n
      simp [dirichletTerm]
    · rw [LSeries.term_of_ne_zero hn]
      simp only [Subsingleton.elim (n : ZMod 1) 1, map_one, one_mul]
      rw [← complexDirichletTerm_eq_cast, complexDirichletTerm]
      simp [div_eq_mul_inv, Complex.cpow_neg]
  rw [LSeriesHasSum] at h
  exact h.congr_fun (fun n => (heq n).symm)

/-- Absolute convergence of the positive ideal von Mangoldt series for every
real `σ > 1`. -/
theorem summable_dirichletTerm_fieldQ (F : Type) [Field F] [NumberField F]
    {σ : ℝ} (hσ : 1 < σ) :
    Summable (dirichletTerm (New.vonMangoldtK F) σ) := by
  apply Complex.summable_ofReal.mp
  exact (hasSum_dirichletTerm_dedekind F hσ).summable

/-- The real `fieldQ` value is exactly `1/(σ-1) - (P'/P)(σ)`. -/
theorem fieldQ_eq_dedekind_logDeriv (F : Type) [Field F] [NumberField F]
    {σ : ℝ} (hσ : 1 < σ) :
    (fieldQ F σ : ℂ) = 1 / ((σ : ℂ) - 1) - logDeriv (dedekindP F) (σ : ℂ) := by
  rw [fieldQ, dirichletQ, Complex.ofReal_tsum]
  exact (hasSum_dirichletTerm_dedekind F hσ).tsum_eq

/-- Specialization to the rational field. -/
theorem summable_dirichletTerm_rationalQ {σ : ℝ} (hσ : 1 < σ) :
    Summable (dirichletTerm
      (fun n => (ArithmeticFunction.vonMangoldt n : ℝ)) σ) := by
  apply (summable_dirichletTerm_fieldQ ℚ hσ).congr
  intro n
  unfold dirichletTerm
  rw [New.vonMangoldtK_rat]

/-- The entire continuation is differentiable. -/
theorem differentiable_dedekindP (F : Type) [Field F] [NumberField F] :
    Differentiable ℂ (dedekindP F) := by
  exact New.differentiable_entireRayHeckeL F
    (New.normRayClassChar F (1 : DirichletCharacter ℂ 1))

/-- The pole-removed Dedekind zeta is nonzero on `Re s > 1`. -/
theorem dedekindP_ne_zero (F : Type) [Field F] [NumberField F]
    {s : ℂ} (hs : 1 < s.re) :
    dedekindP F s ≠ 0 := by
  exact New.entireRayHeckeL_ne_zero_of_re_gt F (by simp)
    (New.normRayClassChar F (1 : DirichletCharacter ℂ 1)) (by linarith)

/-- Logarithmic derivative of the factor `s-1` at a point away from one. -/
theorem logDeriv_dedekindP {F : Type} [Field F] [NumberField F]
    {s : ℂ} (hs : 1 < s.re) :
    logDeriv (dedekindP F) s =
      1 / (s - 1) + logDeriv (NumberField.dedekindZeta F) s := by
  have hP : DifferentiableAt ℂ (dedekindP F) s := differentiable_dedekindP F s
  have hone : s - 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re, sub_eq_zero] at hre
    linarith
  have hopen : {z : ℂ | 1 < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have hmul : DifferentiableAt ℂ
      (fun z => (z - 1) * NumberField.dedekindZeta F z) s := by
    apply hP.congr_of_eventuallyEq
    filter_upwards [hopen] with z hz
    exact (dedekindP_eq (F := F) hz).symm
  have hZ : DifferentiableAt ℂ (NumberField.dedekindZeta F) s := by
    have hdiv := hmul.div (differentiableAt_id.sub_const 1) hone
    apply hdiv.congr_of_eventuallyEq
    filter_upwards [hopen] with z hz
    have hz1 : z - 1 ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.one_re, Complex.zero_re, sub_eq_zero] at hre
      linarith
    simpa using (mul_div_cancel_left₀ (NumberField.dedekindZeta F z) hz1).symm
  have hZ0 : NumberField.dedekindZeta F s ≠ 0 := by
    have hP0 := dedekindP_ne_zero F hs
    rw [dedekindP_eq hs] at hP0
    exact (mul_ne_zero_iff.mp hP0).2
  have heq : logDeriv (dedekindP F) s =
      logDeriv (fun z => (z - 1) * NumberField.dedekindZeta F z) s := by
    have hev : dedekindP F =ᶠ[𝓝 s]
        (fun z => (z - 1) * NumberField.dedekindZeta F z) := by
      filter_upwards [hopen] with z hz
      exact dedekindP_eq hz
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  rw [heq]
  calc
    logDeriv (fun z : ℂ => (z - 1) * NumberField.dedekindZeta F z) s =
        logDeriv (fun z : ℂ => z - 1) s +
          logDeriv (NumberField.dedekindZeta F) s :=
      logDeriv_mul s hone hZ0 (by fun_prop) hZ
    _ = _ := by simp [logDeriv_apply]

/-- Positive real discriminant logarithm used in the completed-xi formula. -/
def fieldLogDiscriminant (F : Type) [Field F] [NumberField F] : ℝ :=
  Real.log (|(NumberField.discr F : ℤ)| : ℝ)

private theorem differentiableAt_complexGamma_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gamma s := by
  apply Complex.differentiableAt_Gamma
  intro m h
  have hre := congrArg Complex.re h
  simp only [id_eq, Complex.neg_re, Complex.natCast_re] at hre
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

/-- The real part of complex digamma at a positive real is the real logarithmic
derivative of Gamma, hence `realDigamma`. -/
theorem complex_digamma_ofReal_re {x : ℝ} (hx : 0 < x) :
    (Complex.digamma (x : ℂ)).re = realDigamma x := by
  have hγdiff : DifferentiableAt ℝ Real.Gamma x := by
    apply Real.differentiableAt_Gamma
    intro m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hlog : deriv (Real.log ∘ Real.Gamma) x = deriv Real.Gamma x / Real.Gamma x :=
    (hγdiff.hasDerivAt.log (Real.Gamma_pos_of_pos hx).ne').deriv
  have hc : HasDerivAt Complex.Gamma (deriv Complex.Gamma (x : ℂ)) (x : ℂ) :=
    (differentiableAt_complexGamma_of_re_pos (by simpa using hx)).hasDerivAt
  have hr := hc.real_of_complex
  have hfun : (fun y : ℝ => (Complex.Gamma (y : ℂ)).re) = Real.Gamma := by
    funext y
    rw [Complex.Gamma_ofReal, Complex.ofReal_re]
  have hderiv : deriv Real.Gamma x = (deriv Complex.Gamma (x : ℂ)).re := by
    rw [← hfun]
    exact hr.deriv
  rw [realDigamma, hlog, hderiv, Complex.digamma_def, logDeriv_apply,
    Complex.Gamma_ofReal]
  simp only [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    add_zero, Complex.normSq_apply, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, add_zero]
  field_simp [Real.Gamma_pos_of_pos hx |>.ne']
  <;> ring

/-- Complex digamma at a positive real is the cast of `realDigamma`, including
the vanishing imaginary part. -/
theorem complex_digamma_ofReal {x : ℝ} (hx : 0 < x) :
    Complex.digamma (x : ℂ) = (realDigamma x : ℂ) := by
  have hγdiff : DifferentiableAt ℝ Real.Gamma x := by
    apply Real.differentiableAt_Gamma
    intro m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hlog : deriv (Real.log ∘ Real.Gamma) x = deriv Real.Gamma x / Real.Gamma x :=
    (hγdiff.hasDerivAt.log (Real.Gamma_pos_of_pos hx).ne').deriv
  have hc : HasDerivAt Complex.Gamma (deriv Complex.Gamma (x : ℂ)) (x : ℂ) :=
    (differentiableAt_complexGamma_of_re_pos (by simpa using hx)).hasDerivAt
  have hr := hc.real_of_complex
  have hfun : (fun y : ℝ => (Complex.Gamma (y : ℂ)).re) = Real.Gamma := by
    funext y
    rw [Complex.Gamma_ofReal, Complex.ofReal_re]
  have hderiv : deriv Real.Gamma x = (deriv Complex.Gamma (x : ℂ)).re := by
    rw [← hfun]
    exact hr.deriv
  have hi := (HasDerivAt.const_mul (-Complex.I) hc).real_of_complex
  have hifun : (fun y : ℝ => ((-Complex.I) * Complex.Gamma (y : ℂ)).re) =
      (fun _ : ℝ => (0 : ℝ)) := by
    funext y
    rw [Complex.Gamma_ofReal]
    simp [Complex.mul_re]
  have him : (deriv Complex.Gamma (x : ℂ)).im = 0 := by
    have hd := hi.deriv
    rw [hifun] at hd
    simpa [Complex.mul_re] using hd.symm
  have hGd : deriv Complex.Gamma (x : ℂ) = ((deriv Real.Gamma x : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hderiv, him]
  rw [Complex.digamma_def, logDeriv_apply, Complex.Gamma_ofReal, hGd,
    realDigamma, hlog, ← Complex.ofReal_div]

/-- Logarithmic derivative of `Gamma (s/2)`. -/
theorem logDeriv_gamma_div_two {s : ℂ} (hs : 0 < s.re) :
    logDeriv (fun z : ℂ => Complex.Gamma (z / 2)) s =
      (1 / 2 : ℂ) * Complex.digamma (s / 2) := by
  have hs2 : 0 < (s / 2).re := by
    rw [Complex.div_ofNat_re]
    positivity
  apply ((hasDerivAt_id s).div_const (2 : ℂ)).logDeriv_Gamma
  intro m h
  have hre := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.natCast_re] at hre
  change (s / 2).re = -(m : ℝ) at hre
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

/-- Logarithmic derivative of the real archimedean Gamma factor away from its
poles, specialized here to the right half-plane. -/
theorem logDeriv_GammaR {s : ℂ} (hs : 0 < s.re) :
    logDeriv Complex.Gammaℝ s =
      -(Complex.log (Real.pi : ℂ)) / 2 +
        (1 / 2 : ℂ) * Complex.digamma (s / 2) := by
  have hs2 : 0 < (s / 2).re := by
    rw [Complex.div_ofNat_re]
    positivity
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpowdiff : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s :=
    (((hasDerivAt_id s).neg.div_const (2 : ℂ)).const_cpow
      (Or.inl hπ)).differentiableAt
  have hgammadiff : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) s :=
    (differentiableAt_complexGamma_of_re_pos hs2).comp s
      ((differentiableAt_id).div_const (2 : ℂ))
  have hpow : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hπ)
  have hGamma : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs2
  have hmul : logDeriv Complex.Gammaℝ s =
      logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s +
        logDeriv (fun z : ℂ => Complex.Gamma (z / 2)) s := by
    exact logDeriv_mul s hpow hGamma hpowdiff hgammadiff
  rw [hmul, logDeriv_gamma_div_two hs]
  congr 1
  unfold logDeriv
  have hinner : HasDerivAt (fun z : ℂ => -z / 2) (-(1 : ℂ) / 2) s := by
    convert (hasDerivAt_id s).neg.div_const (2 : ℂ) using 1 <;> simp
  have hderiv := (hinner.const_cpow (Or.inl hπ)).deriv
  change deriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s /
    (Real.pi : ℂ) ^ (-s / 2) = _
  rw [hderiv]
  field_simp [hpow]

/-- Real-abscissa archimedean contribution is exactly `g`. -/
theorem logDeriv_GammaR_ofReal_re {σ : ℝ} (hσ : 0 < σ) :
    (logDeriv Complex.Gammaℝ (σ : ℂ)).re = g σ := by
  rw [logDeriv_GammaR (by simpa using hσ)]
  have hσ2 : 0 < σ / 2 := by positivity
  have hdig := complex_digamma_ofReal_re hσ2
  rw [show (σ : ℂ) / 2 = ((σ / 2 : ℝ) : ℂ) by norm_cast]
  rw [← Complex.ofReal_log Real.pi_pos.le]
  norm_num [Complex.div_re, Complex.normSq_apply, Complex.mul_re,
    Complex.add_re, Complex.neg_re]
  rw [show (σ : ℂ) / 2 = ((σ / 2 : ℝ) : ℂ) by norm_cast, hdig]
  unfold g
  ring

/-- On the positive real axis the archimedean logarithmic derivative is the
complex cast of `g`. -/
theorem logDeriv_GammaR_ofReal {σ : ℝ} (hσ : 0 < σ) :
    logDeriv Complex.Gammaℝ (σ : ℂ) = (g σ : ℂ) := by
  rw [logDeriv_GammaR (by simpa using hσ)]
  have hσ2 : 0 < σ / 2 := by positivity
  rw [show (σ : ℂ) / 2 = ((σ / 2 : ℝ) : ℂ) by norm_cast,
    complex_digamma_ofReal hσ2, ← Complex.ofReal_log Real.pi_pos.le]
  unfold g
  push_cast
  ring

/-- Logarithmic derivative of a pointwise natural power of a nonvanishing
differentiable function. -/
theorem logDeriv_pow_apply (f : ℂ → ℂ) (n : ℕ) {s : ℂ}
    (hf : f s ≠ 0) (hd : DifferentiableAt ℂ f s) :
    logDeriv (fun z => f z ^ n) s = (n : ℂ) * logDeriv f s := by
  induction n with
  | zero => simp [logDeriv_apply]
  | succ n ih =>
      simp only [pow_succ]
      change logDeriv ((fun z => f z ^ n) * f) s = _
      rw [logDeriv_mul (f := fun z => f z ^ n) (g := f) s
        (pow_ne_zero n hf) hf (hd.pow n) hd, ih]
      push_cast
      ring

/-- Logarithmic derivative of `D^(s/2)` for a nonzero complex constant `D`. -/
theorem logDeriv_const_cpow_div_two {D : ℂ} (hD : D ≠ 0) (s : ℂ) :
    logDeriv (fun z : ℂ => D ^ (z / 2)) s = Complex.log D / 2 := by
  have hinner : HasDerivAt (fun z : ℂ => z / 2) ((1 : ℂ) / 2) s := by
    convert (hasDerivAt_id s).div_const (2 : ℂ) using 1 <;> simp
  have hderiv := (hinner.const_cpow (Or.inl hD)).deriv
  have hpow : D ^ (s / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hD)
  unfold logDeriv
  change deriv (fun z : ℂ => D ^ (z / 2)) s / D ^ (s / 2) = _
  rw [hderiv]
  field_simp [hpow]

/-- On `Re s > 1`, the completed-xi logarithmic derivative is the sum of its
pole, discriminant, archimedean and pole-cleared Dedekind factors. -/
theorem xiLogDeriv_eq_completed (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F]
    {s : ℂ} (hs : 1 < s.re) :
    xiLogDeriv F s =
      1 / s + Complex.log (((|(NumberField.discr F : ℤ)| : ℤ) : ℂ)) / 2 +
        (Module.finrank ℚ F : ℂ) * logDeriv Complex.Gammaℝ s +
          logDeriv (dedekindP F) s := by
  let D : ℂ := (((|(NumberField.discr F : ℤ)| : ℤ) : ℂ))
  let G : ℂ → ℂ := fun z => D ^ (z / 2)
  let n : ℕ := Module.finrank ℚ F
  let R : ℂ → ℂ := fun z => z * G z * Complex.Gammaℝ z ^ n * dedekindP F z
  have hD : D ≠ 0 := by
    dsimp [D]
    exact_mod_cast (abs_ne_zero.mpr (NumberField.discr_ne_zero F))
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    norm_num at hs
  have hsRe : 0 < s.re := by linarith
  have hG : G s ≠ 0 := by
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl hD)
  have hGd : DifferentiableAt ℂ G s := by
    exact ((hasDerivAt_id s).div_const (2 : ℂ)).const_cpow
      (Or.inl hD) |>.differentiableAt
  have hΓ : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hsRe
  have hΓd : DifferentiableAt ℂ Complex.Gammaℝ s := by
    have hs2 : 0 < (s / 2).re := by
      rw [Complex.div_ofNat_re]
      positivity
    exact ((((hasDerivAt_id s).neg.div_const (2 : ℂ)).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).differentiableAt).mul
        ((differentiableAt_complexGamma_of_re_pos hs2).comp s
          ((differentiableAt_id).div_const (2 : ℂ)))
  have hPd : DifferentiableAt ℂ (dedekindP F) s := differentiable_dedekindP F s
  have hP : dedekindP F s ≠ 0 := dedekindP_ne_zero F hs
  have hopen : {z : ℂ | 1 < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have hev : RouteE.CompletedXi.completedXi F =ᶠ[𝓝 s] R := by
    filter_upwards [hopen] with z hz
    dsimp [R, G, D, n]
    rw [RouteE.CompletedXi.xi_eq_totallyReal F hz, dedekindP_eq hz]
    ring
  have hxi : xiLogDeriv F s = logDeriv R s := by
    change deriv (RouteE.CompletedXi.completedXi F) s /
      RouteE.CompletedXi.completedXi F s = deriv R s / R s
    rw [hev.deriv_eq, hev.eq_of_nhds]
  rw [hxi]
  dsimp [R]
  change logDeriv ((fun z => z * G z * Complex.Gammaℝ z ^ n) * dedekindP F) s = _
  rw [logDeriv_mul (f := fun z => z * G z * Complex.Gammaℝ z ^ n)
    (g := dedekindP F) s
    (mul_ne_zero (mul_ne_zero hs0 hG) (pow_ne_zero n hΓ)) hP
    ((differentiableAt_id.mul hGd).mul (hΓd.pow n)) hPd]
  rw [show (fun z => z * G z * Complex.Gammaℝ z ^ n) =
    (fun z => z * G z) * (fun z => Complex.Gammaℝ z ^ n) from rfl]
  rw [logDeriv_mul (f := fun z => z * G z) (g := fun z => Complex.Gammaℝ z ^ n) s
    (mul_ne_zero hs0 hG) (pow_ne_zero n hΓ)
    (differentiableAt_id.mul hGd) (hΓd.pow n)]
  rw [show (fun z => z * G z) = (fun z => z) * G from rfl]
  rw [logDeriv_mul (f := fun z => z) (g := G) s hs0 hG
    differentiableAt_id hGd]
  rw [logDeriv_const_cpow_div_two hD, logDeriv_pow_apply _ n hΓ hΓd]
  simp only [logDeriv_apply, deriv_id'', one_div]
  dsimp [D, n]

/-- Exact real Dirichlet-region formula for a totally real field.  The
discriminant coefficient is `log|D|/2`, and the Gamma coefficient is the field
degree. -/
theorem xiLogDerivReal_eq_dirichlet (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F]
    {σ : ℝ} (hσ : 1 < σ) :
    xiLogDerivReal F σ =
      fieldLogDiscriminant F / 2 + (Module.finrank ℚ F : ℝ) * g σ +
        P0 σ - fieldQ F σ := by
  have hσc : 1 < (σ : ℂ).re := by simpa using hσ
  have hlog := xiLogDeriv_eq_completed F hσc
  have hq := fieldQ_eq_dedekind_logDeriv F hσ
  have hP : logDeriv (dedekindP F) (σ : ℂ) =
      1 / ((σ : ℂ) - 1) - (fieldQ F σ : ℂ) := by
    rw [hq]
    ring
  have hDlog : (Complex.log (((|(NumberField.discr F : ℤ)| : ℤ) : ℂ))).re =
      fieldLogDiscriminant F := by
    rw [show (((|(NumberField.discr F : ℤ)| : ℤ) : ℂ)) =
      (((|(NumberField.discr F : ℤ)| : ℝ) : ℂ)) by norm_cast,
      Complex.log_ofReal_re]
    rfl
  have hsinv : ((1 : ℂ) / (σ : ℂ)).re = 1 / σ := by
    norm_num [Complex.div_re, Complex.normSq_apply]
  have hpole : ((1 : ℂ) / ((σ : ℂ) - 1)).re = 1 / (σ - 1) := by
    rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by norm_cast]
    norm_num [Complex.div_re, Complex.normSq_apply]
  rw [xiLogDerivReal, hlog, hP]
  simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero, Complex.div_ofNat_re,
    Complex.sub_re, Complex.ofReal_re]
  rw [logDeriv_GammaR_ofReal_re (by linarith), hDlog, hsinv, hpole]
  unfold P0
  ring

/-- Complex-valued form of the exact real-abscissa formula. -/
theorem xiLogDeriv_ofReal_eq_dirichlet (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {σ : ℝ} (hσ : 1 < σ) :
    xiLogDeriv F (σ : ℂ) =
      (fieldLogDiscriminant F / 2 : ℝ) +
        (Module.finrank ℚ F : ℂ) * (g σ : ℂ) + (P0 σ : ℂ) - (fieldQ F σ : ℂ) := by
  have hσc : 1 < (σ : ℂ).re := by simpa using hσ
  have hq := fieldQ_eq_dedekind_logDeriv F hσ
  have hP : logDeriv (dedekindP F) (σ : ℂ) =
      1 / ((σ : ℂ) - 1) - (fieldQ F σ : ℂ) := by
    rw [hq]
    ring
  have hDlog : Complex.log (((|(NumberField.discr F : ℤ)| : ℤ) : ℂ)) =
      (fieldLogDiscriminant F : ℂ) := by
    rw [show (((|(NumberField.discr F : ℤ)| : ℤ) : ℂ)) =
      (((|(NumberField.discr F : ℤ)| : ℝ) : ℂ)) by norm_cast,
      ← Complex.ofReal_log (by positivity)]
    rfl
  rw [xiLogDeriv_eq_completed F hσc, hP, hDlog,
    logDeriv_GammaR_ofReal (by linarith)]
  unfold P0
  push_cast
  ring

/-- The degree-six/discriminant-square specialization is exactly `S`. -/
theorem xiLogDerivReal_eq_S (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (logD : ℝ)
    (hdegree : Module.finrank ℚ F = 6)
    (hdiscr : fieldLogDiscriminant F = 2 * logD) {σ : ℝ} (hσ : 1 < σ) :
    xiLogDerivReal F σ = S logD (fieldQ F) σ := by
  rw [xiLogDerivReal_eq_dirichlet F hσ]
  simp only [S, hdegree, hdiscr, Nat.cast_ofNat]
  ring

/-- The canonical entire Hecke continuation satisfies its defining Dirichlet
series property whenever the modulus is nonzero. -/
theorem isEntire_entireRayHeckeL (K : Type) [Field K] [NumberField K]
    {m : Ideal (𝓞 K)} (χ : DedekindZetaZeroFree.RayClassCharacter K m)
    (hm : m ≠ ⊥) :
    New.IsEntireRayHeckeL K χ (New.entireRayHeckeL K χ) := by
  obtain ⟨L, hL, -⟩ := New.exists_entire_rayHeckeL_ne_zero_of_re_gt K hm χ
  rw [New.entireRayHeckeL_eq_of_isEntireRayHeckeL hL]
  exact hL

/-- Real part of the ray-character von Mangoldt coefficients. -/
def rayRealCoeff (K : Type) [Field K] [NumberField K]
    {m : Ideal (𝓞 K)} (χ : DedekindZetaZeroFree.RayClassCharacter K m) (n : ℕ) : ℝ :=
  (New.vonMangoldtRay K χ n).re

/-- A ray character real on finite places has real von Mangoldt coefficients. -/
theorem vonMangoldtRay_eq_cast_re (K : Type) [Field K] [NumberField K]
    {m : Ideal (𝓞 K)} (χ : DedekindZetaZeroFree.RayClassCharacter K m)
    (hreal : ∀ v : New.FinPlace K, (χ v.asIdeal).im = 0) (n : ℕ) :
    New.vonMangoldtRay K χ n = (rayRealCoeff K χ n : ℂ) := by
  apply Complex.ext
  · rfl
  · simpa using New.vonMangoldtRay_im_eq_zero K hreal n

/-- Nonprincipal ray-character Dirichlet expansion on the real abscissa. -/
theorem hasSum_dirichletTerm_ray (K : Type) [Field K] [NumberField K]
    {m : Ideal (𝓞 K)} (χ : DedekindZetaZeroFree.RayClassCharacter K m)
    (hm : m ≠ ⊥) (hnon : ¬χ.IsPrincipal)
    (hreal : ∀ v : New.FinPlace K, (χ v.asIdeal).im = 0)
    (hnorm : ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) :
    HasSum (fun n => (dirichletTerm (rayRealCoeff K χ) σ n : ℂ))
      (-logDeriv (New.entireRayHeckeL K χ) (σ : ℂ)) := by
  have h := (isEntire_entireRayHeckeL K χ hm).LSeriesHasSum_vonMangoldtRay
    hnorm (s := (σ : ℂ)) (by simpa using hσ)
  simp only [if_neg hnon, zero_div, zero_sub] at h
  have heq : ∀ n : ℕ, LSeries.term (New.vonMangoldtRay K χ) (σ : ℂ) n =
      (dirichletTerm (rayRealCoeff K χ) σ n : ℂ) := by
    intro n
    by_cases hn : n = 0
    · subst n
      simp [dirichletTerm, rayRealCoeff, New.vonMangoldtRay]
    · rw [LSeries.term_of_ne_zero hn, vonMangoldtRay_eq_cast_re K χ hreal n,
        ← complexDirichletTerm_eq_cast, complexDirichletTerm]
      simp [div_eq_mul_inv, Complex.cpow_neg]
  rw [LSeriesHasSum] at h
  exact h.congr_fun (fun n => (heq n).symm)

/-- Summability of the real ray-character Dirichlet series. -/
theorem summable_dirichletTerm_ray (K : Type) [Field K] [NumberField K]
    {m : Ideal (𝓞 K)} (χ : DedekindZetaZeroFree.RayClassCharacter K m)
    (hm : m ≠ ⊥) (hnon : ¬χ.IsPrincipal)
    (hreal : ∀ v : New.FinPlace K, (χ v.asIdeal).im = 0)
    (hnorm : ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) :
    Summable (dirichletTerm (rayRealCoeff K χ) σ) := by
  apply Complex.summable_ofReal.mp
  exact (hasSum_dirichletTerm_ray K χ hm hnon hreal hnorm hσ).summable

/-- The real ray sum is the negative Hecke logarithmic derivative. -/
theorem rayRealQ_eq_logDeriv (K : Type) [Field K] [NumberField K]
    {m : Ideal (𝓞 K)} (χ : DedekindZetaZeroFree.RayClassCharacter K m)
    (hm : m ≠ ⊥) (hnon : ¬χ.IsPrincipal)
    (hreal : ∀ v : New.FinPlace K, (χ v.asIdeal).im = 0)
    (hnorm : ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) :
    (dirichletQ (rayRealCoeff K χ) σ : ℂ) =
      -logDeriv (New.entireRayHeckeL K χ) (σ : ℂ) := by
  rw [dirichletQ, Complex.ofReal_tsum]
  exact (hasSum_dirichletTerm_ray K χ hm hnon hreal hnorm hσ).tsum_eq

/-- The quadratic factorization `P_H=P_K Lχ` gives `q_H=q_K+q_χ`. -/
theorem fieldQ_eq_add_rayRealQ_of_factorization
    (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    {m : Ideal (𝓞 K)} (χ : DedekindZetaZeroFree.RayClassCharacter K m)
    (hm : m ≠ ⊥) (hnon : ¬χ.IsPrincipal)
    (hreal : ∀ v : New.FinPlace K, (χ v.asIdeal).im = 0)
    (hnorm : ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1)
    (hfactor : ∀ s : ℂ, dedekindP H s = dedekindP K s * New.entireRayHeckeL K χ s)
    {σ : ℝ} (hσ : 1 < σ) :
    fieldQ H σ = fieldQ K σ + dirichletQ (rayRealCoeff K χ) σ := by
  have hσc : 1 < (σ : ℂ).re := by simpa using hσ
  have hPK : dedekindP K (σ : ℂ) ≠ 0 := dedekindP_ne_zero K hσc
  have hPL : New.entireRayHeckeL K χ (σ : ℂ) ≠ 0 :=
    New.entireRayHeckeL_ne_zero_of_re_gt K hm χ (by linarith)
  have hfun : dedekindP H = dedekindP K * New.entireRayHeckeL K χ := funext hfactor
  have hlog : logDeriv (dedekindP H) (σ : ℂ) =
      logDeriv (dedekindP K) (σ : ℂ) + logDeriv (New.entireRayHeckeL K χ) (σ : ℂ) := by
    rw [hfun]
    exact logDeriv_mul _ hPK hPL (differentiable_dedekindP K _)
      (New.differentiable_entireRayHeckeL K χ _)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, fieldQ_eq_dedekind_logDeriv H hσ,
    fieldQ_eq_dedekind_logDeriv K hσ, rayRealQ_eq_logDeriv K χ hm hnon hreal hnorm hσ,
    hlog]
  ring

/-- The ray-difference coefficients sum to `q_K-q_χ`. -/
theorem dirichletQ_rayDifference_eq (K : Type) [Field K] [NumberField K]
    {m : Ideal (𝓞 K)} (χ : DedekindZetaZeroFree.RayClassCharacter K m)
    (hm : m ≠ ⊥) (hnon : ¬χ.IsPrincipal)
    (hreal : ∀ v : New.FinPlace K, (χ v.asIdeal).im = 0)
    (hnorm : ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) :
    dirichletQ (rayDifferenceCoeff K χ) σ =
      fieldQ K σ - dirichletQ (rayRealCoeff K χ) σ := by
  have hK := summable_dirichletTerm_fieldQ K hσ
  have hR := summable_dirichletTerm_ray K χ hm hnon hreal hnorm hσ
  simp only [fieldQ, dirichletQ]
  rw [← hK.tsum_sub hR]
  apply tsum_congr
  intro n
  unfold dirichletTerm rayDifferenceCoeff rayRealCoeff
  ring

/-- Exact Dirichlet-region identity for the cleared Cayley numerator.  The
quadratic discriminant and degree relations cancel every non-pole archimedean
term, leaving `B*(q_K-q_χ)`. -/
theorem qCayley_xi_eq_rayDifference
    (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    [NumberField.IsTotallyReal K] [NumberField.IsTotallyReal H]
    {m : Ideal (𝓞 K)} (χ : DedekindZetaZeroFree.RayClassCharacter K m)
    (hm : m ≠ ⊥) (hnon : ¬χ.IsPrincipal)
    (hreal : ∀ v : New.FinPlace K, (χ v.asIdeal).im = 0)
    (hnorm : ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1)
    (hfactor : ∀ s : ℂ, dedekindP H s = dedekindP K s * New.entireRayHeckeL K χ s)
    (hdegree : Module.finrank ℚ H = 2 * Module.finrank ℚ K)
    (hdiscr : fieldLogDiscriminant H = 2 * fieldLogDiscriminant K)
    (a : ℝ) {σ : ℝ} (hσ : 1 < σ) :
    qCayley a (((σ : ℂ) - 1) / (σ : ℂ)) (xiLogDeriv K (σ : ℂ))
        (xiLogDeriv H (σ : ℂ) - xiLogDeriv K (σ : ℂ)) =
      (((σ : ℂ) - 1) / (σ : ℂ)) *
          (dirichletQ (rayDifferenceCoeff K χ) σ : ℂ) /
        (((a : ℂ) + xiLogDeriv K (σ : ℂ)) *
          ((a : ℂ) + (xiLogDeriv H (σ : ℂ) - xiLogDeriv K (σ : ℂ)))) := by
  have hqH := fieldQ_eq_add_rayRealQ_of_factorization K H χ hm hnon hreal hnorm
    hfactor hσ
  have hqD := dirichletQ_rayDifference_eq K χ hm hnon hreal hnorm hσ
  have hqR : 2 * fieldQ K σ - fieldQ H σ =
      dirichletQ (rayDifferenceCoeff K χ) σ := by
    linarith
  have hqC : 2 * (fieldQ K σ : ℂ) - (fieldQ H σ : ℂ) =
      (dirichletQ (rayDifferenceCoeff K χ) σ : ℂ) := by
    exact_mod_cast hqR
  have hKxi := xiLogDeriv_ofReal_eq_dirichlet K hσ
  have hHxi := xiLogDeriv_ofReal_eq_dirichlet H hσ
  have hdifference : xiLogDeriv K (σ : ℂ) -
      (xiLogDeriv H (σ : ℂ) - xiLogDeriv K (σ : ℂ)) =
        (P0 σ : ℂ) + (fieldQ H σ : ℂ) - 2 * (fieldQ K σ : ℂ) := by
    rw [hKxi, hHxi, hdegree, hdiscr]
    push_cast
    ring
  have hs0 : (σ : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_trans zero_lt_one hσ))
  have hs1 : (σ : ℂ) - 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (ne_of_gt hσ))
  have hpole := sub_one_div_self_mul_poleTerm (σ : ℂ) hs0 hs1
  have hP0 : (P0 σ : ℂ) = 1 / (σ : ℂ) + 1 / ((σ : ℂ) - 1) := by
    unfold P0
    push_cast
    ring
  have hnumerator :
      1 - (((σ : ℂ) - 1) / (σ : ℂ)) ^ 2 -
          (((σ : ℂ) - 1) / (σ : ℂ)) *
            (xiLogDeriv K (σ : ℂ) -
              (xiLogDeriv H (σ : ℂ) - xiLogDeriv K (σ : ℂ))) =
        (((σ : ℂ) - 1) / (σ : ℂ)) *
          (dirichletQ (rayDifferenceCoeff K χ) σ : ℂ) := by
    rw [hdifference]
    calc
      1 - (((σ : ℂ) - 1) / (σ : ℂ)) ^ 2 -
            (((σ : ℂ) - 1) / (σ : ℂ)) *
              ((P0 σ : ℂ) + (fieldQ H σ : ℂ) - 2 * (fieldQ K σ : ℂ)) =
          (((σ : ℂ) - 1) / (σ : ℂ)) *
              (1 / (σ : ℂ) + 1 / ((σ : ℂ) - 1)) -
            (((σ : ℂ) - 1) / (σ : ℂ)) *
              ((P0 σ : ℂ) + (fieldQ H σ : ℂ) - 2 * (fieldQ K σ : ℂ)) := by
                rw [hpole]
      _ = (((σ : ℂ) - 1) / (σ : ℂ)) *
          (2 * (fieldQ K σ : ℂ) - (fieldQ H σ : ℂ)) := by
            rw [hP0]
            ring
      _ = _ := by rw [hqC]
  unfold qCayley
  rw [hnumerator]

/-- The base-field discriminant logarithm is the certified K28 constant. -/
theorem k28_fieldLogDiscriminant :
    fieldLogDiscriminant K28Cubic.K = k28LogDiscriminant := by
  unfold fieldLogDiscriminant k28LogDiscriminant
  rw [← Elkies28.K28MaximalOrder.Dfield_eq_numberField_discr]
  norm_num [K28Cubic.Dfield]

/-- The selected quadratic obstruction has squared logarithmic discriminant. -/
theorem classQuadraticH_fieldLogDiscriminant {T : ℕ} (O : QuadraticObstruction T) :
    fieldLogDiscriminant (K28Backward.classQuadraticH O.κ) =
      2 * k28LogDiscriminant := by
  have hD : (|(NumberField.discr (K28Backward.classQuadraticH O.κ) : ℤ)| : ℝ) =
      (|(NumberField.discr K28Cubic.K : ℤ)| : ℝ) ^ 2 := by
    have hH : (((NumberField.discr (K28Backward.classQuadraticH O.κ)).natAbs : ℕ) : ℝ) =
        (|(NumberField.discr (K28Backward.classQuadraticH O.κ) : ℤ)| : ℝ) := by
      have hHi : (((NumberField.discr (K28Backward.classQuadraticH O.κ)).natAbs : ℕ) : ℤ) =
          |NumberField.discr (K28Backward.classQuadraticH O.κ)| := by
        rw [← Int.natAbs_abs]
        simpa only [abs_abs] using Int.natAbs_of_nonneg
          (abs_nonneg (NumberField.discr (K28Backward.classQuadraticH O.κ)))
      simpa using congrArg (fun z : ℤ => (z : ℝ)) hHi
    have hK : (((NumberField.discr K28Cubic.K).natAbs : ℕ) : ℝ) =
        (|(NumberField.discr K28Cubic.K : ℤ)| : ℝ) := by
      have hKi : (((NumberField.discr K28Cubic.K).natAbs : ℕ) : ℤ) =
          |NumberField.discr K28Cubic.K| := by
        rw [← Int.natAbs_abs]
        simpa only [abs_abs] using Int.natAbs_of_nonneg
          (abs_nonneg (NumberField.discr K28Cubic.K))
      simpa using congrArg (fun z : ℤ => (z : ℝ)) hKi
    rw [← hH, ← hK]
    exact_mod_cast O.discr_eq_sq
  calc
    fieldLogDiscriminant (K28Backward.classQuadraticH O.κ) =
        Real.log ((|(NumberField.discr K28Cubic.K : ℤ)| : ℝ) ^ 2) :=
      congrArg Real.log hD
    _ = 2 * fieldLogDiscriminant K28Cubic.K := by
      rw [Real.log_pow]
      norm_num [fieldLogDiscriminant]
    _ = 2 * k28LogDiscriminant := by rw [k28_fieldLogDiscriminant]

/-- The selected class field has absolute degree six. -/
theorem classQuadraticH_finrank {T : ℕ} (O : QuadraticObstruction T) :
    Module.finrank ℚ (K28Backward.classQuadraticH O.κ) = 6 := by
  have h := Module.finrank_mul_finrank ℚ K28Cubic.K
    (K28Backward.classQuadraticH O.κ)
  rw [K28Cubic.finrank_K, O.finrank_eq_two] at h
  norm_num at h ⊢
  exact h.symm

/-- On a real abscissa, `xiLogDeriv` is the cast of `xiLogDerivReal`. -/
theorem xiLogDeriv_ofReal_eq_cast (F : Type) [Field F] [NumberField F] (x : ℝ) :
    xiLogDeriv F (x : ℂ) = (xiLogDerivReal F x : ℂ) := by
  apply Complex.ext
  · rfl
  · exact xiLogDeriv_ofReal_im F x

/-- The rational specialization is `P0+g-q_ℚ`. -/
theorem rational_xiLogDerivReal_eq {σ : ℝ} (hσ : 1 < σ) :
    xiLogDerivReal ℚ σ = P0 σ + g σ - rationalQ σ := by
  have hq : fieldQ ℚ = rationalQ := by
    funext τ
    unfold fieldQ rationalQ dirichletQ
    apply tsum_congr
    intro n
    unfold dirichletTerm
    rw [New.vonMangoldtK_rat]
  rw [xiLogDerivReal_eq_dirichlet ℚ hσ, hq]
  simp [fieldLogDiscriminant]
  ring

/-- Under ERH the completed-xi logarithmic derivative is analytic throughout
the open right half-plane. -/
theorem differentiableAt_xiLogDeriv_of_ERH (F : Type) [Field F] [NumberField F]
    (hERH : CompletedXiERH F) {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (xiLogDeriv F) s := by
  have hXi : AnalyticAt ℂ (RouteE.CompletedXi.completedXi F) s :=
    (RouteE.CompletedXi.xi_differentiable F).analyticAt s
  have hlog : AnalyticAt ℂ (logDeriv (RouteE.CompletedXi.completedXi F)) s := by
    change AnalyticAt ℂ (fun z => deriv (RouteE.CompletedXi.completedXi F) z /
      RouteE.CompletedXi.completedXi F z) s
    exact hXi.deriv.div hXi (hERH hs)
  exact hlog.differentiableAt

/-- Analyticity of the cleared Cayley numerator on the positive half-plane. -/
theorem differentiableAt_qCayley_xi_of_ERH
    (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    (a : ℝ) (ha : 0 < a) (hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H)
    {s : ℂ} (hs : 1 / 2 < s.re)
    (hY : 0 ≤ (xiLogDeriv H s - xiLogDeriv K s).re) :
    DifferentiableAt ℂ (fun z => qCayley a ((z - 1) / z) (xiLogDeriv K z)
      (xiLogDeriv H z - xiLogDeriv K z)) s := by
  have hKd := differentiableAt_xiLogDeriv_of_ERH K hERHK hs
  have hHd := differentiableAt_xiLogDeriv_of_ERH H hERHH hs
  have hYd := hHd.sub hKd
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    norm_num at hs
  have hBd : DifferentiableAt ℂ (fun z : ℂ => (z - 1) / z) s :=
    (differentiableAt_id.sub_const 1).div differentiableAt_id hs0
  have hXnon : 0 ≤ (xiLogDeriv K s).re := xiLogDeriv_re_nonneg_of_ERH K hERHK hs
  have hx0 : (a : ℂ) + xiLogDeriv K s ≠ 0 := by
    intro hz
    have hr := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hr
    linarith
  have hy0 : (a : ℂ) + (xiLogDeriv H s - xiLogDeriv K s) ≠ 0 := by
    intro hz
    have hr := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hr
    linarith
  unfold qCayley
  exact (((differentiableAt_const (1 : ℂ)).sub (hBd.pow 2)).sub
    (hBd.mul (hKd.sub hYd))).div
      (((differentiableAt_const (a : ℂ)).add hKd).mul
        ((differentiableAt_const (a : ℂ)).add hYd)) (mul_ne_zero hx0 hy0)

/-- The PL differentiability/closure-continuity condition follows from ERH and
quotient positivity; it is no longer an independent hypothesis. -/
theorem diffContOnCl_qCayley_xi_of_ERH
    (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    (a : ℝ) (ha : 0 < a) (hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H)
    (hY : ∀ s : ℂ, 1 / 2 < s.re → 0 ≤ (xiLogDeriv H s - xiLogDeriv K s).re)
    {b : ℝ} (hb : 1 / 2 < b) :
    DiffContOnCl ℂ (fun s => qCayley a ((s - 1) / s) (xiLogDeriv K s)
      (xiLogDeriv H s - xiLogDeriv K s)) {s : ℂ | b < s.re} := by
  constructor
  · intro s hs
    change b < s.re at hs
    exact (differentiableAt_qCayley_xi_of_ERH K H a ha hERHK hERHH
      (by linarith [hs]) (hY s (by linarith [hs]))).differentiableWithinAt
  · intro s hs
    have hsub : closure {z : ℂ | b < z.re} ⊆ {z : ℂ | b ≤ z.re} :=
      closure_minimal (fun z hz => by
        change b < z.re at hz
        exact le_of_lt hz)
        (isClosed_le continuous_const Complex.continuous_re)
    have hsle : b ≤ s.re := hsub hs
    exact (differentiableAt_qCayley_xi_of_ERH K H a ha hERHK hERHH
      (by linarith [hsle]) (hY s (by linarith [hsle]))).continuousAt.continuousWithinAt

/-- The exact real-axis PL bound for an obstruction, obtained from the
Dirichlet tail and the quadratic numerator identity. -/
theorem k28_isBoundedUnder_exp_mul_qCayley_ray {T : ℕ}
    (O : QuadraticObstruction T) (hT : 0 < T)
    (B : ℂ → ℂ) (hB : Differentiable ℂ B)
    (hgamma : ∀ s : ℂ, 1 < s.re →
      DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor
          (K28Backward.classQuadraticH O.κ) s * New.entireRayHeckeL K28Cubic.K O.χ s =
        DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K28Cubic.K s * B s)
    (hERHK : CompletedXiERH K28Cubic.K)
    (hERHH : CompletedXiERH (K28Backward.classQuadraticH O.κ))
    (hreal : ∀ v : New.FinPlace K28Cubic.K, (O.χ v.asIdeal).im = 0)
    {b : ℝ} (hb : 1 / 2 < b) (_hb1 : b < 1) :
    IsBoundedUnder (· ≤ ·) atTop (fun x : ℝ =>
      ‖Complex.exp ((x : ℂ) * (Real.log (T : ℝ) : ℂ)) *
        qCayley 175 ((((b : ℂ) + (x : ℂ)) - 1) / ((b : ℂ) + (x : ℂ)))
          (xiLogDeriv K28Cubic.K ((b : ℂ) + (x : ℂ)))
          (xiLogDeriv (K28Backward.classQuadraticH O.κ) ((b : ℂ) + (x : ℂ)) -
            xiLogDeriv K28Cubic.K ((b : ℂ) + (x : ℂ)))‖) := by
  letI := O.isTotallyReal
  have hnorm : ∀ I : Ideal (𝓞 K28Cubic.K), ‖O.χ I‖ ≤ 1 :=
    fun I => DedekindZetaZeroFree.LargeSieve.RayOperations.norm_le_one O.χ I
  have hfactor : ∀ s : ℂ, dedekindP (K28Backward.classQuadraticH O.κ) s =
      dedekindP K28Cubic.K s * New.entireRayHeckeL K28Cubic.K O.χ s := by
    intro s
    exact O.P_eq_mul_L s
  have hP : ∀ s : ℂ, 1 < s.re →
      ElkiesAnalyticInterface.P (K28Backward.classQuadraticH O.κ) s =
        ElkiesAnalyticInterface.P K28Cubic.K s * New.entireRayHeckeL K28Cubic.K O.χ s :=
    fun s _ => O.P_eq_mul_L s
  have hdegree : Module.finrank ℚ (K28Backward.classQuadraticH O.κ) =
      2 * Module.finrank ℚ K28Cubic.K := by
    rw [classQuadraticH_finrank O, K28Cubic.finrank_K]
  have hdiscr : fieldLogDiscriminant (K28Backward.classQuadraticH O.κ) =
      2 * fieldLogDiscriminant K28Cubic.K := by
    rw [classQuadraticH_fieldLogDiscriminant O, k28_fieldLogDiscriminant]
  apply isBoundedUnder_exp_mul_of_tail_two (T := T) (b := b)
    (Q := fun s : ℂ => qCayley 175 ((s - 1) / s) (xiLogDeriv K28Cubic.K s)
      (xiLogDeriv (K28Backward.classQuadraticH O.κ) s - xiLogDeriv K28Cubic.K s))
    (C := 6 * rationalQ 2 / (175 : ℝ) ^ 2) hT
  intro σ hσ
  have hσ1 : 1 < σ := by linarith
  have hσhalf : 1 / 2 < (σ : ℂ).re := by simpa using (show 1 / 2 < σ by linarith)
  have hBnorm : ‖((σ : ℂ) - 1) / (σ : ℂ)‖ ≤ 1 :=
    norm_sub_one_div_self_le_one hσhalf.le
  have hx : 0 ≤ (xiLogDeriv K28Cubic.K (σ : ℂ)).re :=
    xiLogDeriv_re_nonneg_of_ERH K28Cubic.K hERHK hσhalf
  have hy : 0 ≤ (xiLogDeriv (K28Backward.classQuadraticH O.κ) (σ : ℂ) -
      xiLogDeriv K28Cubic.K (σ : ℂ)).re :=
    xiLogDeriv_sub_re_nonneg_of_P_of_ERH' (New.entireRayHeckeL K28Cubic.K O.χ) B
      hB hP hgamma
      hERHK hERHH hσhalf
  have hrep := qCayley_xi_eq_rayDifference K28Cubic.K
    (K28Backward.classQuadraticH O.κ) O.χ O.m_ne_bot O.nonprincipal hreal hnorm
    hfactor hdegree hdiscr 175 hσ1
  have htail := k28_norm_qCayley_ray_tail_le (a := 175) (by norm_num) O.χ
    (T := T) (σ := σ) hT hσ hBnorm hx hy hrep (fun v => hnorm v.asIdeal)
    O.vonMangoldt_eq (summable_dirichletTerm_fieldQ K28Cubic.K (by norm_num))
    (summable_dirichletTerm_rationalQ (by norm_num))
  convert htail using 1 <;> ring

/-- Parametric construction of the complete scalar analytic input.  All
remaining analytic requirements are explicit: ERH, the entire completed-gamma
quotient, and real-valuedness of the ray character.  Differentiability and
closure continuity of the cleared Cayley numerator are proved from ERH and
quotient positivity. -/
def k28GenerationAnalyticInput_of_ERH {T : ℕ}
    (O : QuadraticObstruction T) (hT : 0 < T)
    (B : ℂ → ℂ) (hB : Differentiable ℂ B)
    (hgamma : ∀ s : ℂ, 1 < s.re →
      DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor
          (K28Backward.classQuadraticH O.κ) s * New.entireRayHeckeL K28Cubic.K O.χ s =
        DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K28Cubic.K s * B s)
    (hERHK : CompletedXiERH K28Cubic.K)
    (hERHH : CompletedXiERH (K28Backward.classQuadraticH O.κ))
    (hERHQ : CompletedXiERH ℚ)
    (hreal : ∀ v : New.FinPlace K28Cubic.K, (O.χ v.asIdeal).im = 0)
    :
    K28GenerationAnalyticInput O := by
  letI := O.isTotallyReal
  have hS : ∀ {σ : ℝ}, 1 < σ →
      xiLogDerivReal (K28Backward.classQuadraticH O.κ) σ =
        S k28LogDiscriminant (fieldQ (K28Backward.classQuadraticH O.κ)) σ :=
    fun hσ => xiLogDerivReal_eq_S (K28Backward.classQuadraticH O.κ)
      k28LogDiscriminant (classQuadraticH_finrank O)
      (classQuadraticH_fieldLogDiscriminant O) hσ
  have hP : ∀ s : ℂ, 1 < s.re →
      ElkiesAnalyticInterface.P (K28Backward.classQuadraticH O.κ) s =
        ElkiesAnalyticInterface.P K28Cubic.K s * New.entireRayHeckeL K28Cubic.K O.χ s :=
    fun s _ => O.P_eq_mul_L s
  have hXnon : 0 ≤ xiLogDerivReal K28Cubic.K 1 :=
    xiLogDeriv_re_nonneg_of_ERH K28Cubic.K hERHK (by norm_num)
  have hYnon : 0 ≤ xiLogDerivReal (K28Backward.classQuadraticH O.κ) 1 -
      xiLogDerivReal K28Cubic.K 1 := by
    exact xiLogDeriv_sub_re_nonneg_of_P_of_ERH' (New.entireRayHeckeL K28Cubic.K O.χ) B
      hB hP hgamma
      hERHK hERHH (by norm_num)
  have hX1 : xiLogDeriv K28Cubic.K (1 : ℂ) =
      (xiLogDerivReal K28Cubic.K 1 : ℂ) := xiLogDeriv_ofReal_eq_cast K28Cubic.K 1
  have hY1 : xiLogDeriv (K28Backward.classQuadraticH O.κ) (1 : ℂ) -
      xiLogDeriv K28Cubic.K (1 : ℂ) =
        ((xiLogDerivReal (K28Backward.classQuadraticH O.κ) 1 -
          xiLogDerivReal K28Cubic.K 1 : ℝ) : ℂ) := by
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
      xiLogDeriv_ofReal_eq_cast (K28Backward.classQuadraticH O.κ),
      xiLogDeriv_ofReal_eq_cast K28Cubic.K]
    push_cast
    rfl
  refine
    { X := xiLogDerivReal K28Cubic.K 1
      Y := xiLogDerivReal (K28Backward.classQuadraticH O.κ) 1 -
        xiLogDerivReal K28Cubic.K 1
      S_one := xiLogDerivReal (K28Backward.classQuadraticH O.κ) 1
      X_nonneg := hXnon
      Y_nonneg := hYnon
      qH_nonneg := fieldQ_nonneg _ _
      qH_le_six := ?_
      rational_nonneg := ?_
      threePoint := ?_
      sum_eq := xiLogDerivReal_add_sub _ _ _
      pl_at_one := ?_ }
  · exact fieldQ_le_six_rationalQ _ (classQuadraticH_finrank O)
      (summable_dirichletTerm_fieldQ _ (by norm_num))
      (summable_dirichletTerm_rationalQ (by norm_num))
  · have h := xiLogDeriv_re_nonneg_of_ERH ℚ hERHQ
      (show 1 / 2 < ((3 / 2 : ℝ) : ℂ).re by norm_num)
    change 0 ≤ xiLogDerivReal ℚ (3 / 2) at h
    rwa [rational_xiLogDerivReal_eq (by norm_num)] at h
  · have h := threePoint_xiLogDerivReal_of_ERH
      (K28Backward.classQuadraticH O.κ) hERHH
    rw [hS (σ := 11 / 10) (by norm_num), hS (σ := 3 / 2) (by norm_num)] at h
    exact h
  · apply pl_at_one_of_halfPlane
      (fun s : ℂ => (s - 1) / s) (xiLogDeriv K28Cubic.K)
      (fun s => xiLogDeriv (K28Backward.classQuadraticH O.κ) s - xiLogDeriv K28Cubic.K s)
      (T := T) (X := xiLogDerivReal K28Cubic.K 1)
      (Y := xiLogDerivReal (K28Backward.classQuadraticH O.κ) 1 -
        xiLogDerivReal K28Cubic.K 1) hT hXnon hYnon (by norm_num) hX1 hY1
    · intro b hb _hb1
      exact diffContOnCl_qCayley_xi_of_ERH K28Cubic.K
        (K28Backward.classQuadraticH O.κ) 175 (by norm_num) hERHK hERHH
        (fun s hs => xiLogDeriv_sub_re_nonneg_of_P_of_ERH'
          (New.entireRayHeckeL K28Cubic.K O.χ) B hB hP hgamma hERHK hERHH hs) hb
    · intro b hb _hb1 s hs
      exact norm_sub_one_div_self_le_one (by linarith [hb])
    · intro b hb _hb1 s hs
      exact xiLogDeriv_re_nonneg_of_ERH K28Cubic.K hERHK (by linarith [hb, hs])
    · intro b hb _hb1 s hs
      exact xiLogDeriv_sub_re_nonneg_of_P_of_ERH' (New.entireRayHeckeL K28Cubic.K O.χ) B
        hB hP hgamma
        hERHK hERHH (by linarith [hb, hs])
    · intro b hb hb1
      exact k28_isBoundedUnder_exp_mul_qCayley_ray O hT B hB hgamma
        hERHK hERHH hreal hb hb1

/-- Canonical-quotient version: the entire function and its gamma identity are
supplied by `EntireQuotient`, leaving only ERH and character real-valuedness. -/
def k28GenerationAnalyticInput_of_entireQuotient {T : ℕ}
    (O : QuadraticObstruction T) (hT : 0 < T)
    (hERHK : CompletedXiERH K28Cubic.K)
    (hERHH : CompletedXiERH (K28Backward.classQuadraticH O.κ))
    (hERHQ : CompletedXiERH ℚ)
    (hreal : ∀ v : New.FinPlace K28Cubic.K, (O.χ v.asIdeal).im = 0) :
    K28GenerationAnalyticInput O := by
  have hL : Differentiable ℂ (New.entireRayHeckeL K28Cubic.K O.χ) :=
    New.differentiable_entireRayHeckeL K28Cubic.K O.χ
  have hP : ∀ s : ℂ, 1 < s.re →
      ElkiesAnalyticInterface.P (K28Backward.classQuadraticH O.κ) s =
        ElkiesAnalyticInterface.P K28Cubic.K s * New.entireRayHeckeL K28Cubic.K O.χ s :=
    fun s _ => O.P_eq_mul_L s
  refine k28GenerationAnalyticInput_of_ERH O hT
    (entireQuotient K28Cubic.K (K28Backward.classQuadraticH O.κ)
      (New.entireRayHeckeL K28Cubic.K O.χ))
    (differentiable_entireQuotient _ hL hP) ?_ hERHK hERHH hERHQ hreal
  intro s hs
  exact zetaGammaFactor_mul_entireQuotient_of_pos _ (by linarith)

#print sig Elkies28.RouteE.dedekindP
#print sig Elkies28.RouteE.normRayClassChar_one_isPrincipal
#print sig Elkies28.RouteE.dedekindP_eq
#print sig Elkies28.RouteE.complexDirichletTerm
#print sig Elkies28.RouteE.complexDirichletTerm_eq_cast
#print sig Elkies28.RouteE.hasSum_dirichletTerm_dedekind
#print sig Elkies28.RouteE.summable_dirichletTerm_fieldQ
#print sig Elkies28.RouteE.fieldQ_eq_dedekind_logDeriv
#print sig Elkies28.RouteE.summable_dirichletTerm_rationalQ
#print sig Elkies28.RouteE.differentiable_dedekindP
#print sig Elkies28.RouteE.dedekindP_ne_zero
#print sig Elkies28.RouteE.logDeriv_dedekindP
#print sig Elkies28.RouteE.fieldLogDiscriminant
#print sig Elkies28.RouteE.complex_digamma_ofReal_re
#print sig Elkies28.RouteE.complex_digamma_ofReal
#print sig Elkies28.RouteE.logDeriv_gamma_div_two
#print sig Elkies28.RouteE.logDeriv_GammaR
#print sig Elkies28.RouteE.logDeriv_GammaR_ofReal_re
#print sig Elkies28.RouteE.logDeriv_GammaR_ofReal
#print sig Elkies28.RouteE.logDeriv_pow_apply
#print sig Elkies28.RouteE.logDeriv_const_cpow_div_two
#print sig Elkies28.RouteE.xiLogDeriv_eq_completed
#print sig Elkies28.RouteE.xiLogDerivReal_eq_dirichlet
#print sig Elkies28.RouteE.xiLogDeriv_ofReal_eq_dirichlet
#print sig Elkies28.RouteE.xiLogDerivReal_eq_S
#print sig Elkies28.RouteE.isEntire_entireRayHeckeL
#print sig Elkies28.RouteE.rayRealCoeff
#print sig Elkies28.RouteE.vonMangoldtRay_eq_cast_re
#print sig Elkies28.RouteE.hasSum_dirichletTerm_ray
#print sig Elkies28.RouteE.summable_dirichletTerm_ray
#print sig Elkies28.RouteE.rayRealQ_eq_logDeriv
#print sig Elkies28.RouteE.fieldQ_eq_add_rayRealQ_of_factorization
#print sig Elkies28.RouteE.dirichletQ_rayDifference_eq
#print sig Elkies28.RouteE.qCayley_xi_eq_rayDifference
#print sig Elkies28.RouteE.k28_fieldLogDiscriminant
#print sig Elkies28.RouteE.classQuadraticH_fieldLogDiscriminant
#print sig Elkies28.RouteE.classQuadraticH_finrank
#print sig Elkies28.RouteE.xiLogDeriv_ofReal_eq_cast
#print sig Elkies28.RouteE.rational_xiLogDerivReal_eq
#print sig Elkies28.RouteE.differentiableAt_xiLogDeriv_of_ERH
#print sig Elkies28.RouteE.differentiableAt_qCayley_xi_of_ERH
#print sig Elkies28.RouteE.diffContOnCl_qCayley_xi_of_ERH
#print sig Elkies28.RouteE.k28_isBoundedUnder_exp_mul_qCayley_ray
#print sig Elkies28.RouteE.k28GenerationAnalyticInput_of_ERH
#print sig Elkies28.RouteE.k28GenerationAnalyticInput_of_entireQuotient

assert_axioms_only Elkies28.RouteE.dedekindP
  Elkies28.RouteE.normRayClassChar_one_isPrincipal
  Elkies28.RouteE.dedekindP_eq Elkies28.RouteE.complexDirichletTerm
  Elkies28.RouteE.complexDirichletTerm_eq_cast
  Elkies28.RouteE.hasSum_dirichletTerm_dedekind
  Elkies28.RouteE.summable_dirichletTerm_fieldQ
  Elkies28.RouteE.fieldQ_eq_dedekind_logDeriv
  Elkies28.RouteE.summable_dirichletTerm_rationalQ
  Elkies28.RouteE.differentiable_dedekindP
  Elkies28.RouteE.dedekindP_ne_zero
  Elkies28.RouteE.logDeriv_dedekindP
assert_axioms_only Elkies28.RouteE.fieldLogDiscriminant
  Elkies28.RouteE.complex_digamma_ofReal_re
  Elkies28.RouteE.complex_digamma_ofReal
  Elkies28.RouteE.logDeriv_gamma_div_two
  Elkies28.RouteE.logDeriv_GammaR
  Elkies28.RouteE.logDeriv_GammaR_ofReal_re
  Elkies28.RouteE.logDeriv_GammaR_ofReal
  Elkies28.RouteE.logDeriv_pow_apply
  Elkies28.RouteE.logDeriv_const_cpow_div_two
  Elkies28.RouteE.xiLogDeriv_eq_completed
  Elkies28.RouteE.xiLogDerivReal_eq_dirichlet
  Elkies28.RouteE.xiLogDeriv_ofReal_eq_dirichlet
  Elkies28.RouteE.xiLogDerivReal_eq_S
assert_axioms_only Elkies28.RouteE.isEntire_entireRayHeckeL
  Elkies28.RouteE.rayRealCoeff
  Elkies28.RouteE.vonMangoldtRay_eq_cast_re
  Elkies28.RouteE.hasSum_dirichletTerm_ray
  Elkies28.RouteE.summable_dirichletTerm_ray
  Elkies28.RouteE.rayRealQ_eq_logDeriv
  Elkies28.RouteE.fieldQ_eq_add_rayRealQ_of_factorization
  Elkies28.RouteE.dirichletQ_rayDifference_eq
  Elkies28.RouteE.qCayley_xi_eq_rayDifference
assert_axioms_only Elkies28.RouteE.k28_fieldLogDiscriminant
  Elkies28.RouteE.classQuadraticH_fieldLogDiscriminant
  Elkies28.RouteE.classQuadraticH_finrank
  Elkies28.RouteE.xiLogDeriv_ofReal_eq_cast
  Elkies28.RouteE.rational_xiLogDerivReal_eq
  Elkies28.RouteE.differentiableAt_xiLogDeriv_of_ERH
  Elkies28.RouteE.differentiableAt_qCayley_xi_of_ERH
  Elkies28.RouteE.diffContOnCl_qCayley_xi_of_ERH
  Elkies28.RouteE.k28_isBoundedUnder_exp_mul_qCayley_ray
  Elkies28.RouteE.k28GenerationAnalyticInput_of_ERH
  Elkies28.RouteE.k28GenerationAnalyticInput_of_entireQuotient

end Elkies28.RouteE
