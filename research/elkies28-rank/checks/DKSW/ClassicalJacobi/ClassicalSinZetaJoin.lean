import DirichletAbel
import ClassicalDirichletZero

/-!
# Closed classical boundary dictionary

This short compatibility layer instantiates the independently proved downstream
normalization with the actual `sinZeta` boundary theorem.  The substantive new
analysis is in `DirichletAbel.lean`.
-/

noncomputable section

namespace New.OddPart

open Complex Real Set Finset HurwitzZeta QZ ZMod
open scoped Real

lemma sinZeta_one_input : ∀ x : ℝ, x ∈ Set.Ioo 0 1 →
    HurwitzZeta.sinZeta x 1 = (π : ℂ) * (1 / 2 - (x : ℂ)) := by
  intro x hx
  rw [sinZeta_one_eq_sawtooth hx]
  push_cast
  rfl

variable {N c : ℕ} [NeZero N]

/-- Unconditional Bernoulli formula for an odd Dirichlet character. -/
theorem dirichlet_LFunction_apply_zero_of_odd (χ : DirichletCharacter ℂ N)
    (hχ : χ.Odd) :
    χ.LFunction 0 = -(∑ a : ZMod N, χ a * (a.val : ℂ)) / N :=
  dirichlet_LFunction_apply_zero_of_odd_of_sinZeta χ hχ sinZeta_one_input

/-- The unconditional Jacobi-to-Dirichlet boundary dictionary. -/
theorem sum_mul_floorDiff_eq_neg_two_mul_mul_LFunction_zero_unconditional
    (χ : DirichletCharacter ℂ N) (hχ : χ.Odd) (hc : c.Coprime N) :
    (∑ a : ZMod N, χ a * (floorDiff c (ofZMod N a) : ℂ)) =
      -2 * ((c : ℂ) - (χ c)⁻¹) * χ.LFunction 0 :=
  sum_mul_floorDiff_eq_neg_two_mul_mul_LFunction_zero χ hχ hc sinZeta_one_input

#print axioms New.OddPart.sinZeta_one_input
#print axioms New.OddPart.dirichlet_LFunction_apply_zero_of_odd
#print axioms New.OddPart.sum_mul_floorDiff_eq_neg_two_mul_mul_LFunction_zero_unconditional

end New.OddPart
