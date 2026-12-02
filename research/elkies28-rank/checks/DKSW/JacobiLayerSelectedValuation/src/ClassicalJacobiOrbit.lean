import Lib.Cyclotomic.Stickelberger

/-!
# Classical Jacobi units: descent and the complete prime orbit

This file extends `New.OddPart.IsJacobiFamily`, whose order formula is stated only at
one chosen closure place `B`, to every closure place above the same rational prime.
It also records the fixed-field consequence of the Galois formula.  These are two
steps needed when using the classical Stickelberger/Jacobi construction for the
`F = Q` case of Brumer--Stark.  No class-group or unit-theorem hypothesis is added.
-/

namespace New.OddPart

open Int Finset NumberField IntermediateField AddChar MulChar AddMonoidHom QZ ZMod
  QuotientAddGroup HasEnoughRootsOfUnity Embeddings ComplexEmbedding ValuationSubring
  Cohomology NeZero Fact Ideal

variable {p c M : ℕ} [hp : Fact p.Prime] [NeZero M] {B : ClosurePlace}
  {J : QZ → DiscreteUnits Ω}

/-- The Jacobi value is fixed by every automorphism acting trivially on the `M`-th
roots of unity.  Thus it descends to any intermediate field cut out by that subgroup. -/
lemma galUnitsRep_jacobi_eq_of_cyclotomicCharMod_eq_one
    (hJ : IsJacobiFamily p B c M J) {x : QZ} (hx : M • x = 0)
    (σ : Gal(Ω/ℚ)) (hσ : cyclotomicCharMod Ω M σ = 1) :
    galUnitsRep σ (J x) = J x := by
  have ha : (cyclotomicCharMod Ω M σ : ZMod M) = (1 : ℕ) := by
    rw [hσ]
    simp
  simpa using hJ.galUnitsRep_apply hx σ 1 ha

/-- The order formula at the chosen place `B` transports to every closure place `A`
above `p`.  The rational integer `a` is the cyclotomic character of an automorphism
carrying `A` to `B`, so the right side is the Stickelberger coefficient on the Galois
orbit, rather than a formula at only one arbitrarily selected place. -/
lemma exists_cyclotomicChar_ordRat_jacobi_eq
    (hJ : IsJacobiFamily p B c M J) (hB : B.valuation p < 1)
    {x : QZ} (hx : M • x = 0) (A : ClosurePlace) (hA : A.valuation p < 1) :
    ∃ (σ : Gal(Ω/ℚ)) (a : ℕ),
      (cyclotomicCharMod Ω M σ : ZMod M) = a ∧
      ordRat ℚ A (J x) = floorDiff c (a • x) := by
  obtain ⟨v, -, -, over_p⟩ := exists_rat_place_of_prime hp.out
  obtain ⟨σ, hσ⟩ := (over_p A hA).exists_smul Gal(Ω/ℚ) (over_p B hB)
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (cyclotomicCharMod Ω M σ : ZMod M) = a :=
    ⟨_, (natCast_zmod_val _).symm⟩
  have hax : M • (a • x) = 0 := by rw [smul_comm, hx, smul_zero]
  refine ⟨σ, a, ha, ?_⟩
  rw [← (over_p A hA).ordRat_smul σ, hσ,
    hJ.galUnitsRep_apply hx σ a ha, hJ.ordRat_eq hax]

end New.OddPart

#print axioms New.OddPart.galUnitsRep_jacobi_eq_of_cyclotomicCharMod_eq_one
#print axioms New.OddPart.exists_cyclotomicChar_ordRat_jacobi_eq
