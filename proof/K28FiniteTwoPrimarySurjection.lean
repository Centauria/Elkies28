import K28Audit.AxiomCheck
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Torsion

/-!
# Surjectivity on two-primary components

A surjection from a finite additive commutative group induces a surjection on
two-primary components.  The proof splits `Nat.card P` into its two-power and
odd parts and uses integer Bézout coefficients.  It assumes neither a global
exponent for the primary components nor any arithmetic information about the
target.
-/

namespace Elkies28.K28FiniteTwoPrimarySurjection

/-- Restrict an additive homomorphism to the two-primary components. -/
def twoPrimaryMap {P C : Type*} [AddCommGroup P] [AddCommGroup C] (f : P →+ C) :
    AddCommGroup.primaryComponent P 2 →+ AddCommGroup.primaryComponent C 2 where
  toFun x := ⟨f (x : P), by
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp x.property
    apply AddCommGroup.mem_primaryComponent.mpr
    exact ⟨k, by rw [← map_nsmul, hk, map_zero]⟩⟩
  map_zero' := Subtype.ext (map_zero f)
  map_add' x y := Subtype.ext (map_add f (x : P) (y : P))

/-- A surjection from a finite additive commutative group remains surjective
after restriction to the two-primary components. -/
theorem twoPrimaryMap_surjective {P C : Type*} [AddCommGroup P] [AddCommGroup C]
    [Finite P] (f : P →+ C) (hf : Function.Surjective f) :
    Function.Surjective (twoPrimaryMap f) := by
  rintro ⟨c, hc⟩
  obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp hc
  obtain ⟨p, hp⟩ := hf c
  have hN : Nat.card P ≠ 0 := Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
  have hcop : Nat.Coprime (2 ^ k) (ordCompl[2] (Nat.card P)) :=
    (Nat.coprime_ordCompl Nat.prime_two hN).pow_left k
  have hq : ordCompl[2] (Nat.card P) • p ∈ AddCommGroup.primaryComponent P 2 := by
    apply AddCommGroup.mem_primaryComponent.mpr
    refine ⟨(Nat.card P).factorization 2, ?_⟩
    rw [smul_smul, Nat.ordProj_mul_ordCompl_eq_self, card_nsmul_eq_zero']
  have hbezout :
      ((2 ^ k : ℕ) : ℤ) * Nat.gcdA (2 ^ k) (ordCompl[2] (Nat.card P)) +
          ((ordCompl[2] (Nat.card P) : ℕ) : ℤ) *
            Nat.gcdB (2 ^ k) (ordCompl[2] (Nat.card P)) = 1 := by
    simpa [hcop] using
      (Nat.gcd_eq_gcd_ab (2 ^ k) (ordCompl[2] (Nat.card P))).symm
  refine ⟨⟨Nat.gcdB (2 ^ k) (ordCompl[2] (Nat.card P)) •
    (ordCompl[2] (Nat.card P) • p),
    (AddCommGroup.primaryComponent P 2).zsmul_mem hq _⟩, ?_⟩
  apply Subtype.ext
  change f (Nat.gcdB (2 ^ k) (ordCompl[2] (Nat.card P)) •
    (ordCompl[2] (Nat.card P) • p)) = c
  rw [map_zsmul, map_nsmul, hp]
  calc
    Nat.gcdB (2 ^ k) (ordCompl[2] (Nat.card P)) •
        (ordCompl[2] (Nat.card P) • c) =
        (Nat.gcdB (2 ^ k) (ordCompl[2] (Nat.card P)) *
          ((ordCompl[2] (Nat.card P) : ℕ) : ℤ)) • c := by
      rw [mul_zsmul, natCast_zsmul]
    _ = (((ordCompl[2] (Nat.card P) : ℕ) : ℤ) *
          Nat.gcdB (2 ^ k) (ordCompl[2] (Nat.card P))) • c := by
      rw [mul_comm]
    _ = (((2 ^ k : ℕ) : ℤ) * Nat.gcdA (2 ^ k) (ordCompl[2] (Nat.card P)) +
          ((ordCompl[2] (Nat.card P) : ℕ) : ℤ) *
            Nat.gcdB (2 ^ k) (ordCompl[2] (Nat.card P))) • c := by
      rw [add_zsmul, mul_zsmul', mul_zsmul']
      simp only [natCast_zsmul, hk, zsmul_zero, zero_add]
    _ = c := by rw [hbezout, one_zsmul]

#print sig twoPrimaryMap
#print sig twoPrimaryMap_surjective
#print axioms twoPrimaryMap
#print axioms twoPrimaryMap_surjective
assert_axioms_only twoPrimaryMap twoPrimaryMap_surjective

end Elkies28.K28FiniteTwoPrimarySurjection
