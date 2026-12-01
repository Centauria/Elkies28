import IdeleIdealTransport

/-!
# The correction when an `S`-localized ray class vanishes

For the ideal-theoretic ray groups, forgetting the primes in `S` is surjective.
A full divisor whose localized class vanishes is, up to a principal divisor of
an actual `T`-smooth field element, supported on `S`.  No disjointness or
finiteness assumption is needed for this explicit correction.

Applied with `S = placesDividing H 2`, this says exactly why annihilation of
`Cl_{S_2}^T(H)` alone does not give DKSW (10): an `S_2`-supported correction
remains to be proved zero by the separate full/one-infinite-place argument.
-/

noncomputable section

open NumberField New

namespace DKSW.IdeleIdealTransport

section IdealCorrection

variable {K : Type*} [Field K] [NumberField K]
variable (S T : Set (FinPlace K))

/-- Inclusion of places outside `S ∪ T` into places outside `T`. -/
def offUnionInclusion : ↥(S ∪ T)ᶜ → ↥(∅ ∪ T)ᶜ := fun w =>
  ⟨w.1, by
    have hw : w.1 ∉ S ∪ T := w.2
    simp only [Set.mem_union, not_or] at hw
    simpa only [Set.empty_union, Set.mem_compl_iff] using hw.2⟩

theorem offUnionInclusion_injective : Function.Injective (offUnionInclusion S T) := by
  intro v w h
  apply Subtype.ext
  exact congrArg (fun x : ↥(∅ ∪ T)ᶜ => x.1) h

/-- Restrict a full `T`-ray divisor to the places retained after localization. -/
def restrictDivisors : New.DivisorsOff K (∅ ∪ T) →+ New.DivisorsOff K (S ∪ T) :=
  Finsupp.comapDomain.addMonoidHom (offUnionInclusion_injective S T)

/-- Restriction commutes with the actual smooth-principal-divisor map. -/
theorem restrict_principalDivisorOff (z : Additive (New.smoothUnits K T)) :
    restrictDivisors S T (New.principalDivisorOff K ∅ T z) =
      New.principalDivisorOff K S T z := by
  ext w
  change New.principalDivisorOff K ∅ T (Additive.ofMul z.toMul) (offUnionInclusion S T w) =
    New.principalDivisorOff K S T (Additive.ofMul z.toMul) w
  rw [New.principalDivisorOff_apply, New.principalDivisorOff_apply]
  rfl

/-- The canonical full-to-`S`-localized ray-class map. -/
def localizedClassMap : New.IdealRayClassGroup K ∅ T →+ New.IdealRayClassGroup K S T :=
  QuotientAddGroup.map _ _ (restrictDivisors S T) (by
    rintro d ⟨z, rfl⟩
    exact ⟨z, (restrict_principalDivisorOff S T z).symm⟩)

@[simp] theorem localizedClassMap_mk (d : New.DivisorsOff K (∅ ∪ T)) :
    localizedClassMap S T (QuotientAddGroup.mk d) =
      QuotientAddGroup.mk (restrictDivisors S T d) := rfl

/-- Restriction is onto on ray classes. -/
theorem localizedClassMap_surjective : Function.Surjective (localizedClassMap S T) := by
  intro y
  obtain ⟨d, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  obtain ⟨D, hD⟩ := Finsupp.comapDomain_surjective (offUnionInclusion_injective S T) d
  exact ⟨QuotientAddGroup.mk D, congrArg QuotientAddGroup.mk hD⟩

/-- **Localized-zero correction, with the original field element.**
If a full `T`-ray divisor has zero `S`-localized class, it equals the principal
divisor of a `T`-smooth unit plus a divisor supported on `S`.  The congruence is
the literal `New.smoothUnits` condition, not a separate or renamed hypothesis. -/
theorem exists_smooth_principal_add_supported_of_localized_eq_zero
    {d : New.DivisorsOff K (∅ ∪ T)}
    (hd : localizedClassMap S T (QuotientAddGroup.mk d) = 0) :
    ∃ z : Additive (New.smoothUnits K T),
      ∃ s : New.DivisorsOff K (∅ ∪ T),
        d = New.principalDivisorOff K ∅ T z + s ∧
        (∀ w : ↥(∅ ∪ T)ᶜ, w.1 ∉ S → s w = 0) ∧
        (∀ w ∈ T, w.valuation K (((z.toMul : Kˣ) : K) - 1) < 1) := by
  have hmem : restrictDivisors S T d ∈ (New.principalDivisorOff K S T).range := by
    exact (QuotientAddGroup.eq_zero_iff _).1 hd
  obtain ⟨z, hz⟩ := hmem
  let s : New.DivisorsOff K (∅ ∪ T) := d - New.principalDivisorOff K ∅ T z
  refine ⟨z, s, ?_, ?_, z.toMul.2⟩
  · dsimp [s]
    abel
  · intro w hwS
    have hw : w.1 ∉ S ∪ T := by
      have hwT : w.1 ∉ T := by
        simpa only [Set.empty_union, Set.mem_compl_iff] using w.2
      exact fun h => h.elim hwS hwT
    have hs : restrictDivisors S T s = 0 := by
      dsimp [s]
      rw [map_sub, restrict_principalDivisorOff, hz, sub_self]
    have heval := congrArg (fun f : New.DivisorsOff K (S ∪ T) => f ⟨w.1, hw⟩) hs
    simpa [restrictDivisors, offUnionInclusion, Finsupp.comapDomain.addMonoidHom_apply,
      Finsupp.comapDomain_apply, Subtype.ext_iff] using heval

#print axioms DKSW.IdeleIdealTransport.restrict_principalDivisorOff
#print axioms DKSW.IdeleIdealTransport.localizedClassMap_surjective
#print axioms DKSW.IdeleIdealTransport.exists_smooth_principal_add_supported_of_localized_eq_zero

end IdealCorrection
end DKSW.IdeleIdealTransport
