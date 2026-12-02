import ClassicalCyclotomicArtinZero
import ClassicalSinZetaJoin

/-!
# Odd Bernoulli and Jacobi forms of the cyclotomic Artin comparison

These are direct consequences of the new zero comparison and the independently
accepted unconditional odd Dirichlet boundary dictionary.  The level `M` and
its complete depletion are left explicit.
-/

noncomputable section

namespace New.OddPart

open Complex Filter Finset NumberField Real Set Topology
open New New.QZChar QZ ZMod
open scoped Classical Pointwise Real

variable {M c : ℕ} [NeZero M]

/-- Oddness of the associated Dirichlet character read on the original `Q/Z`-valued character. -/
lemma cyclotomicDirichletCharacter_odd_iff (ψ : (ZMod M)ˣ →* Multiplicative QZ) :
    (cyclotomicDirichletCharacter ψ).Odd ↔ (qzToComplex (ψ (-1)) : ℂ) = -1 := by
  have hneg : (-1 : ZMod M) = ((-1 : (ZMod M)ˣ) : ZMod M) := by simp
  rw [DirichletCharacter.Odd, hneg, cyclotomicDirichletCharacter_apply_unit]

/-- The complete modulus-depleted Artin value at zero as the odd first Bernoulli sum. -/
theorem depletedCyclotomicArtinL_zero_eq_bernoulli_sum
    (ψ : (ZMod M)ˣ →* Multiplicative QZ) (hψ : ψ ≠ 1)
    (hodd : (cyclotomicDirichletCharacter ψ).Odd) :
    depletedCyclotomicArtinL ψ 0 =
      -(∑ a : ZMod M, cyclotomicDirichletCharacter ψ a * (a.val : ℂ)) / M := by
  rw [depletedCyclotomicArtinL_zero_eq_dirichlet ψ hψ,
    dirichlet_LFunction_apply_zero_of_odd _ hodd]

/-- The finite Jacobi coefficient sum expressed through the actual depleted
primitive Artin value, with the sign and `c - χ(c)⁻¹` normalization unchanged. -/
theorem sum_mul_floorDiff_eq_neg_two_mul_mul_depletedCyclotomicArtinL
    (ψ : (ZMod M)ˣ →* Multiplicative QZ) (hψ : ψ ≠ 1)
    (hodd : (cyclotomicDirichletCharacter ψ).Odd) (hc : c.Coprime M) :
    (∑ a : ZMod M, cyclotomicDirichletCharacter ψ a *
        (floorDiff c (ofZMod M a) : ℂ)) =
      -2 * ((c : ℂ) - (cyclotomicDirichletCharacter ψ c)⁻¹) *
        depletedCyclotomicArtinL ψ 0 := by
  rw [depletedCyclotomicArtinL_zero_eq_dirichlet ψ hψ,
    sum_mul_floorDiff_eq_neg_two_mul_mul_LFunction_zero_unconditional _ hodd hc]

end New.OddPart

#print axioms New.OddPart.cyclotomicDirichletCharacter_odd_iff
#print axioms New.OddPart.depletedCyclotomicArtinL_zero_eq_bernoulli_sum
#print axioms New.OddPart.sum_mul_floorDiff_eq_neg_two_mul_mul_depletedCyclotomicArtinL
