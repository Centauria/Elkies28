import ClassicalSmoothing
import ClassicalCyclotomicArtinBernoulli

/-!
# Analytic factor attached to the Jacobi orbit smoothing

Multiplication by `q` on the residue index contributes `(χ q)⁻¹`, not `χ q`.
Thus the smoothed orders have exactly the expected extra Euler factor.
-/

noncomputable section

namespace New.OddPart

open Complex Filter Finset NumberField Real Set Topology
open New New.QZChar QZ ZMod
open scoped Classical Pointwise Real BigOperators

variable {M c q : ℕ} [NeZero M]

/-- Shift by `q • ofZMod M a` in a Dirichlet-weighted floor sum. -/
lemma sum_mul_floorDiff_nsmul_ofZMod_eq_inv_mul
    (χ : DirichletCharacter ℂ M) (hqc : q.Coprime M) :
    (∑ a : ZMod M, χ a * (floorDiff c (q • ofZMod M a) : ℂ)) =
      (χ (q : ZMod M))⁻¹ *
        ∑ a : ZMod M, χ a * (floorDiff c (ofZMod M a) : ℂ) := by
  have hunit : IsUnit (q : ZMod M) := (ZMod.isUnit_iff_coprime q M).mpr hqc
  have hχq : χ (q : ZMod M) ≠ 0 := MulChar.apply_ne_zero_iff.mpr hunit
  let u : (ZMod M)ˣ := ZMod.unitOfCoprime q hqc
  have hS : (χ (q : ZMod M)) *
      (∑ a : ZMod M, χ a * (floorDiff c (q • ofZMod M a) : ℂ)) =
      ∑ a : ZMod M, χ a * (floorDiff c (ofZMod M a) : ℂ) := by
    rw [mul_sum]
    calc
      _ = ∑ a : ZMod M, χ ((u : ZMod M) * a) *
          (floorDiff c (ofZMod M ((u : ZMod M) * a)) : ℂ) := by
        apply sum_congr rfl
        intro a _
        simp only [u, ZMod.coe_unitOfCoprime, map_mul, ← map_nsmul, nsmul_eq_mul]
        ring
      _ = _ := Equiv.sum_comp u.mulLeft
          (fun a ↦ χ a * (floorDiff c (ofZMod M a) : ℂ))
  calc
    _ = (χ (q : ZMod M))⁻¹ * ((χ (q : ZMod M)) *
        ∑ a : ZMod M, χ a * (floorDiff c (q • ofZMod M a) : ℂ)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hχq, one_mul]
    _ = _ := by rw [hS]

/-- The finite sum for the order `q*d(a)-d(q*a)`, with the smoothing factor
in its inverse-character orientation. -/
lemma sum_mul_smoothed_floorDiff_ofZMod
    (χ : DirichletCharacter ℂ M) (hqc : q.Coprime M) :
    (∑ a : ZMod M, χ a *
      ((q * floorDiff c (ofZMod M a) - floorDiff c (q • ofZMod M a) : ℤ) : ℂ)) =
      ((q : ℂ) - (χ (q : ZMod M))⁻¹) *
        ∑ a : ZMod M, χ a * (floorDiff c (ofZMod M a) : ℂ) := by
  calc
    _ = ∑ a : ZMod M, ((q : ℂ) *
        (χ a * (floorDiff c (ofZMod M a) : ℂ)) -
        χ a * (floorDiff c (q • ofZMod M a) : ℂ)) := by
      apply sum_congr rfl
      intro a _
      push_cast
      ring
    _ = (q : ℂ) * (∑ a : ZMod M, χ a * (floorDiff c (ofZMod M a) : ℂ)) -
        ∑ a : ZMod M, χ a * (floorDiff c (q • ofZMod M a) : ℂ) := by
      rw [Finset.sum_sub_distrib, ← mul_sum]
    _ = _ := by rw [sum_mul_floorDiff_nsmul_ofZMod_eq_inv_mul χ hqc]; ring

/-- The R46 Artin/Bernoulli/Jacobi dictionary with the additional orbit-smoothing
Euler factor, retaining the possibly imprimitive modulus and complete depletion. -/
theorem sum_mul_smoothed_floorDiff_eq_euler_mul_depletedCyclotomicArtinL
    (ψ : (ZMod M)ˣ →* Multiplicative QZ) (hψ : ψ ≠ 1)
    (hodd : (cyclotomicDirichletCharacter ψ).Odd) (hqc : q.Coprime M)
    (hc : c.Coprime M) :
    (∑ a : ZMod M, cyclotomicDirichletCharacter ψ a *
      ((q * floorDiff c (ofZMod M a) - floorDiff c (q • ofZMod M a) : ℤ) : ℂ)) =
      -2 * ((q : ℂ) - (cyclotomicDirichletCharacter ψ (q : ZMod M))⁻¹) *
        ((c : ℂ) - (cyclotomicDirichletCharacter ψ (c : ZMod M))⁻¹) *
          depletedCyclotomicArtinL ψ 0 := by
  rw [sum_mul_smoothed_floorDiff_ofZMod _ hqc,
    sum_mul_floorDiff_eq_neg_two_mul_mul_depletedCyclotomicArtinL ψ hψ hodd hc]
  ring

end New.OddPart

#print axioms New.OddPart.sum_mul_floorDiff_nsmul_ofZMod_eq_inv_mul
#print axioms New.OddPart.sum_mul_smoothed_floorDiff_ofZMod
#print axioms New.OddPart.sum_mul_smoothed_floorDiff_eq_euler_mul_depletedCyclotomicArtinL
