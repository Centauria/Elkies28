import AnalyticInterface
import K28Audit.AxiomCheck

/-!
# Bridge from an entire ERH witness to the project's Dedekind continuation

The migration of the OpenAI ERH development is a separate task.  This file only
proves the general identity-theorem and zero-free transport step from an actual
entire function `g` with the stated series and critical-line properties.  In
particular, no declaration here asserts that such a `g` has already been ported.
-/

open Complex Filter Topology
open scoped NumberField

namespace Elkies28.RouteE

noncomputable section

variable (F : Type) [Field F] [NumberField F]

/-- An entire ERH witness agreeing with `(s-1) ζ_F` on `Re s > 1` is
necessarily the project's existing entire pole-removed continuation. -/
theorem P_eq_of_entire_erh_witness
    (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (hgseries : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta F s) :
    g = ElkiesAnalyticInterface.P F := by
  have hana : AnalyticOnNhd ℂ (fun w => g w - ElkiesAnalyticInterface.P F w) Set.univ :=
    (hg.differentiableOn.analyticOnNhd isOpen_univ).sub
      ElkiesAnalyticInterface.P_analytic
  have hev : (fun w => g w - ElkiesAnalyticInterface.P F w) =ᶠ[𝓝 (2 : ℂ)] 0 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {w : ℂ | 1 < w.re})] with w hw
    rw [hgseries w hw, ElkiesAnalyticInterface.P_series hw, sub_self]
    rfl
  have hz := hana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    convex_univ.isPreconnected (Set.mem_univ (2 : ℂ)) hev
  funext s
  exact sub_eq_zero.mp (hz (Set.mem_univ s))

/-- Transport an entire critical-line witness to nonvanishing of `P_F` on the
open right half of the critical strip and beyond.  The existing
`31/32`-nonvanishing theorem handles the right edge, including `s = 1`; the
new critical-line property is used only inside the strip. -/
theorem P_ne_zero_of_entire_erh_witness
    (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (hgseries : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta F s)
    (hgcritical : ∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    ElkiesAnalyticInterface.P F s ≠ 0 := by
  have hgP : g = ElkiesAnalyticInterface.P F := P_eq_of_entire_erh_witness F g hg hgseries
  intro hzero
  by_cases hright : 31 / 32 < s.re
  · exact New.entireRayHeckeL_ne_zero_of_re_gt F (by simp)
      (New.normRayClassChar F (1 : DirichletCharacter ℂ 1)) hright hzero
  · have hs0 : 0 < s.re := by norm_num at hs ⊢; linarith
    have hs1 : s.re < 1 := by norm_num at hright ⊢; linarith
    have hgzero : g s = 0 := by rw [hgP]; exact hzero
    have hline := hgcritical s hs0 hs1 hgzero
    rw [hline] at hs
    exact (lt_irrefl (1 / 2 : ℝ)) hs

#print sig Elkies28.RouteE.P_eq_of_entire_erh_witness
#print sig Elkies28.RouteE.P_ne_zero_of_entire_erh_witness
assert_axioms_only Elkies28.RouteE.P_eq_of_entire_erh_witness
assert_axioms_only Elkies28.RouteE.P_ne_zero_of_entire_erh_witness

end
end Elkies28.RouteE
