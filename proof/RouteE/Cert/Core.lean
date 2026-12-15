import RouteE.FiniteFieldCoverage
import RouteE.PrimeIdealRootBridge
import K28Cubic

/-!
# Shared certificate core for Route E3

* `PrimeCover p` is the per-prime coverage statement consumed by the assembler
  (`RouteE.Coverage.AllSmallPrimes`): every height-one prime of `K28Cubic.K`
  with absolute norm `p` has its class equal to one of the 92,638 retained
  ordinary classes.
* `disc_at_root` and `euler_disc_of_root` convert the Euler witness for the
  residual quadratic discriminant `-3 r^2 - 4 A` of a root `r` into the Euler
  witness for the global cubic discriminant `-4 A^3 - 27 C^2` required by
  `Elkies28.RouteE.root_unique_of_euler`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.RouteE

open Elkies28.K28OrdinaryPresentation

/-- Every height-one prime ideal of prime absolute norm `p` is represented by a
retained ordinary class. -/
def PrimeCover (p : ℕ) : Prop :=
  p.Prime → ∀ v : HeightOneSpectrum (𝓞 K28Cubic.K), v.asIdeal.absNorm = p →
    ∃ j : Fin 92638, ordinaryClass j = ordinaryClassOfPrime v

/-- The raw translated-root evaluation is the cubic evaluation with the global
coefficients. -/
theorem hEval_Raw_eq_hEval (p : ℕ) (t : ZMod p) :
    hEval_Raw p t = hEval p K28Cubic.cubA K28Cubic.cubC t := rfl

/-- At a root of the cubic, the global discriminant factors as the residual
quadratic discriminant times a square. -/
theorem disc_at_root {p : ℕ} (A C : ℤ) (r : ZMod p)
    (hr : hEval p A C r = 0) :
    ((disc A C : ℤ) : ZMod p) =
      (-3 * r ^ 2 - 4 * (A : ZMod p)) * (3 * r ^ 2 + (A : ZMod p)) ^ 2 := by
  have hdisc_id : ((disc A C : ℤ) : ZMod p) =
      (-3 * r ^ 2 - 4 * (A : ZMod p)) * (3 * r ^ 2 + (A : ZMod p)) ^ 2
        + 27 * (r ^ 3 + (A : ZMod p) * r - (C : ZMod p))
            * (r ^ 3 + (A : ZMod p) * r + (C : ZMod p)) := by
    simp only [disc]
    push_cast
    ring
  rw [hdisc_id]
  have hr' : r ^ 3 + (A : ZMod p) * r + (C : ZMod p) = 0 := by
    simpa only [hEval] using hr
  rw [hr']
  ring

/-- An Euler non-residue witness for the residual quadratic discriminant at a
root implies an Euler non-residue witness for the global discriminant. -/
theorem euler_disc_of_root {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (_hp3 : p ≠ 3)
    {A C : ℤ} {r : ZMod p} (hr : hEval p A C r = 0)
    (he : (-3 * r ^ 2 - 4 * (A : ZMod p)) ^ (p / 2) = -1) :
    ((disc A C : ℤ) : ZMod p) ^ (p / 2) = -1 := by
  rw [disc_at_root A C r hr, mul_pow]
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  obtain ⟨k, hk⟩ := hodd
  have h2k : 2 * (p / 2) = p - 1 := by omega
  have hs : 3 * r ^ 2 + (A : ZMod p) ≠ 0 := by
    intro hs0
    have hA : (A : ZMod p) = -(3 * r ^ 2) := by linear_combination hs0
    have hd0 : (-3 * r ^ 2 - 4 * (A : ZMod p)) = (3 * r) ^ 2 := by
      rw [hA]; ring
    apply not_isSquare_of_pow_half_eq_neg_one hp2 he
    rw [hd0]
    exact ⟨3 * r, by ring⟩
  have hsq : ((3 * r ^ 2 + (A : ZMod p)) ^ 2) ^ (p / 2) = 1 := by
    rw [← pow_mul, h2k]
    exact ZMod.pow_card_sub_one_eq_one hs
  rw [hsq, mul_one]
  exact he

#check (PrimeCover : ℕ → Prop)
#print sig disc_at_root
#print sig euler_disc_of_root

end Elkies28.RouteE
