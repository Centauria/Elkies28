import New.Congruences.FirstOrder.RibetLayerMinus

/-!
# Non-vacuity of the complete-splitting premises on actual layers

Chebotarev supplies a finite place avoiding the smoothing prime and all primes
above two, with a Frobenius in the cyclotomic kernel.  These are precisely the
original Frobenius-complete-splitting data later transported to a trivial layer
stabilizer.  No Brumer--Stark unit or annihilation theorem is used.
-/

noncomputable section
open scoped Classical
open New New.BrumerStark NumberField New.OddPart New.OddPart.SelmerLayer

namespace DKSW.SemanticAudit

private local instance : ThePrime 2 := @ThePrime.mk 2 ⟨Nat.prime_two⟩

variable (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
  (b : ℕ)

local notation "F" => maximalRealSubfield E

/-- On every actual cyclotomic layer and for every prospective smoothing prime
`q`, there is a genuinely different away-from-two prime carrying the original
Frobenius complete-splitting witness. -/
theorem exists_split_frob_place_avoiding_smoothing (q : FinPlace F) :
    ∃ p : FinPlace F, p ≠ q ∧ (2 : 𝓞 F) ∉ p.asIdeal ∧
      ∃ A : ClosurePlace, IsPlaceOver A p ∧
        ∃ σ ∈ layerKer 2 E b, IsFrob A p.q σ := by
  let W : Set Gal(Ω/F) :=
    (New.Selmer.toGalPlus E) '' (layerKer 2 E b : Set Gal(Ω/E))
  have hWopen : IsOpen W :=
    (New.Selmer.isOpenEmbedding_toGalPlus (E := E)).isOpenMap _
      (isOpen_layerKer (ℓ := 2) (E := E) b).out
  have hWne : W.Nonempty := by
    refine ⟨1, 1, Subgroup.one_mem _, ?_⟩
    exact (map_one (New.Selmer.toGalPlus E)).symm
  let S : Set (FinPlace F) := {q} ∪ {v | (2 : 𝓞 F) ∈ v.asIdeal}
  have hS : S.Finite := (Set.finite_singleton q).union (finite_natCast_mem 2)
  obtain ⟨p, hpS, hpprime, A, hA, τ, hτW, hτfrob, -⟩ :=
    New.chebotarev hWopen hWne hS
  have hpq_and_hp2 : p ≠ q ∧ (2 : 𝓞 F) ∉ p.asIdeal := by
    simpa only [S, Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq,
      not_or] using hpS
  obtain ⟨σ, hσker, hστ⟩ := hτW
  subst τ
  refine ⟨p, hpq_and_hp2.1, hpq_and_hp2.2, A, hA, σ, hσker, ?_⟩
  exact New.Selmer.isFrob_toGalPlus_iff.mp hτfrob

#print axioms exists_split_frob_place_avoiding_smoothing

end DKSW.SemanticAudit
