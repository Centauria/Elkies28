import AnalyticInterface
import DedekindZetaZeroFree.LFunctions.Hecke.Growth.PoleClearedOrderOne
import DedekindZetaZeroFree.Theta.Profiles.MixedPairExponentialTails
import K28Audit.AxiomCheck

/-!
# The entire completed Dedekind xi function

This file starts the E2.1 layer with the canonical continuation obtained by
clearing the two polar terms of the self-dual mixed theta pair.  In particular,
`xi` is not defined by multiplying a continuation of `P` by a gamma reciprocal:
that expression has the misleading value zero at both ends of the critical strip.

The right-half-plane identities below identify this continuation with the usual
normalization.  For a totally real field, the complex-place gamma powers
simplify to zero and the exponent of `Gammaℝ` is the field degree.
-/

noncomputable section

open Complex
open scoped BigOperators ComplexConjugate

namespace RouteE.CompletedXi

open NumberField
open DedekindZetaZeroFree
open DedekindZetaZeroFree.AbelianQuotient.Theta
open DedekindZetaZeroFree.AbelianQuotient
open DedekindZetaZeroFree.Hecke
open DedekindZetaZeroFree.Odlyzko

variable (F : Type) [Field F] [NumberField F]

/-- The canonical entire, pole-removed completed Dedekind zeta function. -/
def completedXi (s : ℂ) : ℂ := poleCleared (mixedThetaPair F) s

/-- The logarithmic derivative away from the zero set of `xi`. -/
def xiLogDeriv (s : ℂ) : ℂ := deriv (completedXi F) s / completedXi F s

@[simp] theorem xi_zero :
    completedXi F 0 = (alpha F : ℂ) * (Fintype.card (ClassGroup (𝓞 F)) : ℂ) := by
  simp [completedXi, poleCleared, mixedThetaPair]

@[simp] theorem xi_one :
    completedXi F 1 = (alpha F : ℂ) * (Fintype.card (ClassGroup (𝓞 F)) : ℂ) := by
  simp [completedXi, poleCleared, mixedThetaPair]

theorem alpha_pos : 0 < alpha F := by
  unfold alpha
  exact div_pos
    (mul_pos (pow_pos (by norm_num) _) (NumberField.Units.regulator_pos F))
    (Nat.cast_pos.mpr (NumberField.Units.torsionOrder_pos F))

theorem alpha_ne_zero : alpha F ≠ 0 := (alpha_pos F).ne'

theorem xi_zero_ne_zero : completedXi F 0 ≠ 0 := by
  rw [xi_zero]
  have hcard : Fintype.card (ClassGroup (𝓞 F)) ≠ 0 := by
    exact Fintype.card_ne_zero
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (alpha_ne_zero F))
    (Nat.cast_ne_zero.mpr hcard)

theorem xi_one_ne_zero : completedXi F 1 ≠ 0 := by
  rw [xi_one]
  have hcard : Fintype.card (ClassGroup (𝓞 F)) ≠ 0 := by
    exact Fintype.card_ne_zero
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (alpha_ne_zero F))
    (Nat.cast_ne_zero.mpr hcard)

/-- The completed xi function is genuinely entire, including at zero and one. -/
theorem xi_differentiable : Differentiable ℂ (completedXi F) := by
  intro s
  exact poleCleared_differentiable (mixedThetaPair F) rfl s

theorem xi_analyticOnNhd (U : Set ℂ) : AnalyticOnNhd ℂ (completedXi F) U := by
  intro s _
  exact (xi_differentiable F).analyticAt s

/-- Differentiability of the logarithmic derivative on the complement of zeros. -/
theorem xiLogDeriv_differentiableOn {U : Set ℂ}
    (hU : ∀ s ∈ U, completedXi F s ≠ 0) : DifferentiableOn ℂ (xiLogDeriv F) U := by
  intro s hs
  exact (((xi_differentiable F).deriv s).div
    (xi_differentiable F s) (hU s hs)).differentiableWithinAt

/-- On `Re s > 1`, xi has the standard completed-zeta normalization. -/
theorem xi_eq_completed {s : ℂ} (hs : 1 < s.re) :
    completedXi F s = s * (s - 1) * zetaGammaFactor F s * dedekindZeta F s := by
  have hM := (mixedThetaPair F).hasMellin hs
  have hZ := hasMellin_mixedThetaPair F hs
  have hΛ : (mixedThetaPair F).Λ s = zetaGammaFactor F s * dedekindZeta F s :=
    hM.2.symm.trans hZ.2
  rw [completedXi, poleCleared_eq (mixedThetaPair F) rfl s
    (by intro h; subst s; norm_num at hs)
    (by intro h; subst s; norm_num at hs), hΛ]
  ring

/-- Totally-real specialization with the expected `Gammaℝ^[F:ℚ]` factor. -/
theorem xi_eq_totallyReal [NumberField.IsTotallyReal F] {s : ℂ} (hs : 1 < s.re) :
    completedXi F s = s * (s - 1) *
      ((|(discr F : ℤ)| : ℤ) : ℂ) ^ (s / 2) *
        Complex.Gammaℝ s ^ (Module.finrank ℚ F) * dedekindZeta F s := by
  rw [xi_eq_completed F hs, zetaGammaFactor,
    NumberField.IsTotallyReal.nrComplexPlaces_eq_zero F, pow_zero, mul_one,
    NumberField.IsTotallyReal.finrank F]
  ring

private theorem poleCleared_reflection (P : WeakFEPair ℂ) (hk : P.k = 1)
    (hg : P.g = P.f) (hg₀ : P.g₀ = P.f₀) (hε : P.ε = 1) (s : ℂ) :
    poleCleared P s = poleCleared P (1 - s) := by
  have hsymm : P.symm.Λ₀ = P.Λ₀ := by
    unfold WeakFEPair.Λ₀ WeakFEPair.f_modif
    simp only [WeakFEPair.symm_f, WeakFEPair.symm_k,
      WeakFEPair.symm_ε, WeakFEPair.symm_f₀, WeakFEPair.symm_g₀,
      hg, hg₀, hε, inv_one]
  have hfe := P.functional_equation₀ s
  rw [hk, hsymm, hε, one_smul] at hfe
  have hfe' : P.Λ₀ (1 - s) = P.Λ₀ s := by simpa using hfe
  simp only [poleCleared]
  rw [hfe', hg₀, hε]
  ring

/-- The functional equation holds for the entire xi, without excluding 0 or 1. -/
theorem xi_reflection (s : ℂ) : completedXi F s = completedXi F (1 - s) := by
  exact poleCleared_reflection (mixedThetaPair F) rfl
    (mixedThetaPair_global_selfDual F) (mixedThetaPair_global_g₀_eq_f₀ F)
    (mixedThetaPair_global_ε_eq_one F) s

/-- The even entire function obtained by centering xi at `1/2`. -/
def centeredXi (z : ℂ) : ℂ := completedXi F (1 / 2 + z)

theorem centeredXi_differentiable : Differentiable ℂ (centeredXi F) := by
  intro z
  exact (xi_differentiable F _).comp z
    ((differentiable_const (1 / 2 : ℂ)).add differentiable_id).differentiableAt

@[simp] theorem centeredXi_neg (z : ℂ) : centeredXi F (-z) = centeredXi F z := by
  rw [centeredXi, centeredXi]
  have harg : (1 / 2 : ℂ) + -z = 1 - (1 / 2 + z) := by ring
  rw [harg]
  exact (xi_reflection F (1 / 2 + z)).symm

theorem centeredXi_one_half_ne_zero : centeredXi F (1 / 2) ≠ 0 := by
  rw [centeredXi]
  convert xi_one_ne_zero F using 1 <;> norm_num

theorem centeredXi_neg_one_half_ne_zero : centeredXi F (-1 / 2) ≠ 0 := by
  rw [centeredXi]
  convert xi_zero_ne_zero F using 1 <;> norm_num

/-- The pole-removed xi has order at most one, in the usual `1 + ε` form. -/
theorem xi_orderOneBound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ s : ℂ,
      ‖completedXi F s‖ ≤ C * Real.exp (Real.rpow ‖s‖ (1 + ε)) := by
  obtain ⟨hp, A, B, hA, hB, htail⟩ := mixedThetaPair_exponential_tail F
  refine WeakFEPair.orderOneBound_poleClear (mixedThetaPair F) rfl
    ⟨A, B, 2 / (Module.finrank ℚ F : ℝ), hA.le, hB, hp, ?_⟩
    (completedXi F) (fun s => rfl) ε hε
  intro t ht
  exact htail t ht

/-- The real Dedekind series is real-valued in its absolute-convergence half-plane. -/
theorem dedekindZeta_ofReal_im {x : ℝ} (hx : 1 < x) :
    (dedekindZeta F (x : ℂ)).im = 0 := by
  have hsum := Complex.hasSum_im (hasSum_idealInverseNormPower F (s := (x : ℂ)) (by simpa))
  have hzero : (fun I : Ideal (𝓞 F) =>
      (idealInverseNormPower F (x : ℂ) I).im) = (fun _ => 0) := by
    funext I
    by_cases hI : I = 0
    · simp [idealInverseNormPower, hI]
    · rw [idealInverseNormPower_of_ne_zero F (x : ℂ) hI]
      rw [show -(x : ℂ) = ((-x : ℝ) : ℂ) by simp]
      rw [show (Ideal.absNorm I : ℂ) = ((Ideal.absNorm I : ℝ) : ℂ) by norm_cast]
      rw [← Complex.ofReal_cpow (Nat.cast_nonneg _) (-x)]
      simp
  rw [hzero] at hsum
  exact hsum.unique hasSum_zero

private theorem zetaGammaFactor_conj_ofReal (x : ℝ) :
    conj (zetaGammaFactor F (x : ℂ)) = zetaGammaFactor F (x : ℂ) := by
  have hD : conj (((|(discr F : ℤ)| : ℤ) : ℂ) ^ ((x : ℂ) / 2)) =
      (((|(discr F : ℤ)| : ℤ) : ℂ) ^ ((x : ℂ) / 2)) := by
    rw [show ((|(discr F : ℤ)| : ℤ) : ℂ) =
      ((((|(discr F : ℤ)| : ℤ) : ℝ)) : ℂ) by norm_cast]
    rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by simp]
    rw [← Complex.ofReal_cpow (by positivity) (x / 2)]
    simp
  have hR : conj (Complex.Gammaℝ (x : ℂ)) = Complex.Gammaℝ (x : ℂ) := by
    rw [← Complex.Gammaℝ_conj]
    simp
  have hC : conj (Complex.Gammaℂ (x : ℂ)) = Complex.Gammaℂ (x : ℂ) := by
    rw [← Complex.Gammaℂ_conj]
    simp
  simp only [zetaGammaFactor, map_mul, map_pow, hD, hR, hC]

private theorem completedXi_conj_ofReal {x : ℝ} (hx : 1 < x) :
    conj (completedXi F (x : ℂ)) = completedXi F (x : ℂ) := by
  rw [xi_eq_completed F (by simpa)]
  have hG := zetaGammaFactor_conj_ofReal F x
  have hZ : conj (dedekindZeta F (x : ℂ)) = dedekindZeta F (x : ℂ) :=
    Complex.conj_eq_iff_im.mpr (dedekindZeta_ofReal_im F hx)
  simp only [map_mul, map_sub, map_one, Complex.conj_ofReal, hG, hZ]

/-- Complex conjugation commutes with the entire continuation. -/
theorem completedXi_conj (s : ℂ) :
    conj (completedXi F (conj s)) = completedXi F s := by
  have hdiff : Differentiable ℂ (fun s => conj (completedXi F (conj s))) := by
    intro s
    simpa [Function.comp_def] using (xi_differentiable F (conj s)).conj_conj
  have hEq : (fun s => conj (completedXi F (conj s))) = completedXi F := by
    apply AnalyticOnNhd.eq_of_frequently_eq
      (hdiff.differentiableOn.analyticOnNhd isOpen_univ)
      ((xi_differentiable F).differentiableOn.analyticOnNhd isOpen_univ)
      (z₀ := (2 : ℂ))
    change ∃ᶠ z in nhdsWithin (2 : ℂ) ({2}ᶜ),
      z ∈ {z | conj (completedXi F (conj z)) = completedXi F z}
    rw [← mem_closure_ne_iff_frequently_within]
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    let y : ℂ := ((2 + ε / 2 : ℝ) : ℂ)
    have hy : 1 < 2 + ε / 2 := by linarith
    have hyne : y ≠ (2 : ℂ) := by
      dsimp [y]
      exact_mod_cast (show (2 + ε / 2 : ℝ) ≠ 2 by linarith)
    refine ⟨y, ⟨?_, by simpa using hyne⟩, ?_⟩
    · change conj (completedXi F (conj y)) = completedXi F y
      rw [show y = ((2 + ε / 2 : ℝ) : ℂ) from rfl, Complex.conj_ofReal]
      exact completedXi_conj_ofReal F hy
    · dsimp [y]
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.isometry_ofReal.dist_eq, Real.dist_eq]
      rw [show 2 - (2 + ε / 2) = -(ε / 2) by ring, abs_neg,
        abs_of_pos (by linarith)]
      linarith
  exact congrFun hEq s

/-- The entire continuation is real-valued at every real point. -/
theorem completedXi_ofReal_im (x : ℝ) : (completedXi F (x : ℂ)).im = 0 := by
  have h := completedXi_conj F (x : ℂ)
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h

theorem completedXi_ofReal (x : ℝ) :
    ∃ y : ℝ, completedXi F (x : ℂ) = (y : ℂ) := by
  refine ⟨(completedXi F (x : ℂ)).re, ?_⟩
  apply Complex.ext
  · simp
  · simp [completedXi_ofReal_im F x]

#print sig completedXi
#print sig xiLogDeriv
#print sig xi_zero
#print sig xi_one
#print sig xi_zero_ne_zero
#print sig xi_one_ne_zero
#print sig xi_differentiable
#print sig xi_analyticOnNhd
#print sig xiLogDeriv_differentiableOn
#print sig xi_eq_completed
#print sig xi_eq_totallyReal
#print sig xi_reflection
#print sig centeredXi
#print sig centeredXi_differentiable
#print sig centeredXi_neg
#print sig centeredXi_one_half_ne_zero
#print sig centeredXi_neg_one_half_ne_zero
#print sig xi_orderOneBound
#print sig dedekindZeta_ofReal_im
#print sig completedXi_conj
#print sig completedXi_ofReal_im
#print sig completedXi_ofReal

#print axioms completedXi
#print axioms xiLogDeriv
#print axioms xi_zero
#print axioms xi_one
#print axioms xi_zero_ne_zero
#print axioms xi_one_ne_zero
#print axioms xi_differentiable
#print axioms xi_analyticOnNhd
#print axioms xiLogDeriv_differentiableOn
#print axioms xi_eq_completed
#print axioms xi_eq_totallyReal
#print axioms xi_reflection
#print axioms centeredXi
#print axioms centeredXi_differentiable
#print axioms centeredXi_neg
#print axioms centeredXi_one_half_ne_zero
#print axioms centeredXi_neg_one_half_ne_zero
#print axioms xi_orderOneBound
#print axioms dedekindZeta_ofReal_im
#print axioms completedXi_conj
#print axioms completedXi_ofReal_im
#print axioms completedXi_ofReal

assert_axioms_only completedXi xiLogDeriv xi_zero xi_one alpha_pos alpha_ne_zero
  xi_zero_ne_zero xi_one_ne_zero xi_differentiable xi_analyticOnNhd
  xiLogDeriv_differentiableOn xi_eq_completed xi_eq_totallyReal xi_reflection
  centeredXi centeredXi_differentiable centeredXi_neg centeredXi_one_half_ne_zero
  centeredXi_neg_one_half_ne_zero xi_orderOneBound dedekindZeta_ofReal_im
  completedXi_conj completedXi_ofReal_im completedXi_ofReal

end RouteE.CompletedXi
