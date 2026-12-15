import RouteE.GenerationTheorem
import RouteE.ZeroPositivity
import TotalRealK28
import K28Audit.AxiomCheck

/-!
# From nonvanishing of the pole-removed Dedekind function to completed xi

The completed gamma/discriminant factor is nonzero and analytic on the open
right half-plane.  Thus the standard completed-zeta identity on `Re s > 1`
extends by the identity theorem, and nonvanishing of `P_F` on `Re s > 1/2`
implies the corresponding zero-free statement for the entire completed xi.
-/

noncomputable section

open Complex Filter Set
open scoped NumberField Topology

namespace Elkies28.RouteE

open RouteE.CompletedXi
open NumberField

local instance erhCompletedBridgeAlgebraKΩ : Algebra K28Cubic.K New.Ω :=
  (New.Ω.fieldEmb K28Cubic.K).toAlgebra

variable (F : Type) [Field F] [NumberField F]

private theorem differentiableAt_complexGamma_of_pos {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gamma s := by
  apply Complex.differentiableAt_Gamma
  intro m hm
  have hre := congrArg Complex.re hm
  simp at hre
  linarith

private theorem differentiableAt_GammaR_of_pos {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gammaℝ s := by
  have hs2 : 0 < (s / 2).re := by
    rw [Complex.div_ofNat_re]
    positivity
  exact ((((hasDerivAt_id s).neg.div_const (2 : ℂ)).const_cpow
    (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).differentiableAt).mul
      ((differentiableAt_complexGamma_of_pos hs2).comp s
        (differentiableAt_id.div_const (2 : ℂ)))

/-- On the open right half-plane, completed xi is the product of its elementary
discriminant and real gamma factors, and the entire function `P`. -/
private theorem completedXi_eq_factor_of_pos [NumberField.IsTotallyReal F]
    {s : ℂ} (hs : 0 < s.re) :
    completedXi F s = s * ((|(discr F : ℤ)| : ℤ) : ℂ) ^ (s / 2) *
      Complex.Gammaℝ s ^ (Module.finrank ℚ F) * ElkiesAnalyticInterface.P F s := by
  let U : Set ℂ := {w | 0 < w.re}
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hD : (((|(NumberField.discr F : ℤ)| : ℤ) : ℂ)) ≠ 0 := by
    exact_mod_cast (abs_ne_zero.mpr (NumberField.discr_ne_zero F))
  have hfac : DifferentiableOn ℂ
      (fun w : ℂ ↦ w * ((|(discr F : ℤ)| : ℤ) : ℂ) ^ (w / 2) *
        Complex.Gammaℝ w ^ (Module.finrank ℚ F) * ElkiesAnalyticInterface.P F w) U := by
    intro w hw
    have hw' : 0 < w.re := hw
    have hpow : DifferentiableAt ℂ
        (fun z : ℂ ↦ (((|(NumberField.discr F : ℤ)| : ℤ) : ℂ)) ^ (z / 2)) w :=
      (((hasDerivAt_id w).div_const (2 : ℂ)).const_cpow (Or.inl hD)).differentiableAt
    exact (((differentiableAt_id.mul hpow).mul
      ((differentiableAt_GammaR_of_pos hw').pow _)).mul
        (ElkiesAnalyticInterface.P_analytic (F := F) w
          (Set.mem_univ w)).differentiableAt).differentiableWithinAt
  have hana : AnalyticOnNhd ℂ
      (fun w ↦ completedXi F w -
        w * ((|(discr F : ℤ)| : ℤ) : ℂ) ^ (w / 2) *
          Complex.Gammaℝ w ^ (Module.finrank ℚ F) * ElkiesAnalyticInterface.P F w) U :=
    ((xi_differentiable F).differentiableOn.sub hfac).analyticOnNhd hopen
  have hev : (fun w ↦ completedXi F w -
      w * ((|(discr F : ℤ)| : ℤ) : ℂ) ^ (w / 2) *
        Complex.Gammaℝ w ^ (Module.finrank ℚ F) * ElkiesAnalyticInterface.P F w) =ᶠ[𝓝 (2 : ℂ)] 0 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {w : ℂ | 1 < w.re})] with w hw
    rw [xi_eq_totallyReal F hw, ElkiesAnalyticInterface.P_series hw]
    ring_nf
    rfl
  have hz := hana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_halfSpace_re_gt 0).isPreconnected
    (show (2 : ℂ) ∈ U by norm_num [U]) hev
  exact sub_eq_zero.mp (hz hs)

/-- Nonvanishing of the pole-removed Dedekind continuation implies nonvanishing
of the actual entire completed xi function in the same right half-plane. -/
theorem completedXi_ne_zero_of_P_ne_zero [NumberField.IsTotallyReal F]
    {s : ℂ} (hs : 1 / 2 < s.re) (hP : ElkiesAnalyticInterface.P F s ≠ 0) :
    completedXi F s ≠ 0 := by
  have hs0 : 0 < s.re := by linarith
  rw [completedXi_eq_factor_of_pos F hs0]
  have hD : (((|(NumberField.discr F : ℤ)| : ℤ) : ℂ)) ≠ 0 := by
    exact_mod_cast (abs_ne_zero.mpr (NumberField.discr_ne_zero F))
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_
    (Complex.cpow_ne_zero_iff.mpr (Or.inl hD)))
      (pow_ne_zero _ (Complex.Gammaℝ_ne_zero_of_re_pos hs0))) hP
  intro hszero
  rw [hszero] at hs
  norm_num at hs

/-- A right-half-plane zero-free hypothesis for `P_F` gives the ERH interface
consumed by the finite-divisor and zero-sum constructions. -/
theorem CompletedXiERH_of_P_ne_zero [NumberField.IsTotallyReal F]
    (hP : ∀ {s : ℂ}, 1 / 2 < s.re → ElkiesAnalyticInterface.P F s ≠ 0) :
    CompletedXiERH F := by
  intro s hs
  exact completedXi_ne_zero_of_P_ne_zero F hs (hP hs)

/-- Transport an entire critical-line witness to the completed-xi ERH interface. -/
theorem CompletedXiERH_of_entireWitness [NumberField.IsTotallyReal F]
    (h : EntireERHWitness F) : CompletedXiERH F := by
  apply CompletedXiERH_of_P_ne_zero F
  intro s hs
  exact P_ne_zero_of_entire_erh_witness F h.g h.differentiable h.series h.critical hs

/-- Witness-form specialization for the Elkies cubic field. -/
theorem CompletedXiERH_K28_of_witness (h : EntireERHWitness K28Cubic.K) :
    CompletedXiERH K28Cubic.K :=
  CompletedXiERH_of_entireWitness K28Cubic.K h

/-- Witness-form specialization for the rational field. -/
theorem CompletedXiERH_rat_of_witness (h : EntireERHWitness ℚ) :
    CompletedXiERH ℚ :=
  CompletedXiERH_of_entireWitness ℚ h

/-- Witness-form specialization for the totally real quadratic field selected
by a quadratic obstruction. -/
theorem CompletedXiERH_classQuadraticH_of_witness {T : ℕ} (O : QuadraticObstruction T)
    (h : EntireERHWitness (K28Backward.classQuadraticH O.κ)) :
    CompletedXiERH (K28Backward.classQuadraticH O.κ) := by
  let _ : NumberField.IsTotallyReal (K28Backward.classQuadraticH O.κ) := O.isTotallyReal
  apply CompletedXiERH_of_entireWitness (F := K28Backward.classQuadraticH O.κ)
  exact h

#print sig completedXi_ne_zero_of_P_ne_zero
#print sig CompletedXiERH_of_P_ne_zero
#print sig CompletedXiERH_of_entireWitness
#print sig CompletedXiERH_K28_of_witness
#print sig CompletedXiERH_rat_of_witness
#print sig CompletedXiERH_classQuadraticH_of_witness

assert_axioms_only completedXi_ne_zero_of_P_ne_zero CompletedXiERH_of_P_ne_zero
  CompletedXiERH_of_entireWitness CompletedXiERH_K28_of_witness
  CompletedXiERH_rat_of_witness CompletedXiERH_classQuadraticH_of_witness

end Elkies28.RouteE
