import K28LargeRamifiedKernel

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.LargeRamifiedFactorCover

noncomputable section

open Elkies28.FactorRingTransport

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- The three actual large ramified classes in the small-localized class group
modulo squares.  The order is exactly the order of `vr`: the big prime
`20650099`, then `LargeRamifiedDecompositions.P1`, then `P2`. -/
def largeRamifiedClass (i : Fin 3) :
    (Additive (ClassGroup (smallPlaces.integer FactorField))) ⧸
      (TwoRankQuotient.twoMap (Additive (ClassGroup (smallPlaces.integer FactorField)))).range :=
  ClassRankMatrix.modTwoQuot (Additive (ClassGroup (smallPlaces.integer FactorField)))
    (Additive.ofMul (ClassGroup.extendedHom FactorIntegers (smallPlaces.integer FactorField)
      (vr i).classGroupMk))

/-- `W`, built only from the three actual normalized-factor prime classes. -/
def largeRamifiedW : Submodule (ZMod 2)
    ((Additive (ClassGroup (smallPlaces.integer FactorField))) ⧸
      (TwoRankQuotient.twoMap (Additive (ClassGroup (smallPlaces.integer FactorField)))).range) :=
  Submodule.span (ZMod 2) (Set.range largeRamifiedClass)

/-- Restatement of the proved exact localized kernel using the named real `W`.
This theorem does not assert a dimension bound or construct class characters. -/
theorem ker_small_to_full_modTwo_eq_largeRamifiedW :
    LinearMap.ker ((Elkies28.CoreExact.inducedMap
      (Elkies28.CoreExact.integerClassExtension FactorField smallPlaces_subset_full).toAdditive).toZModLinearMap 2) =
      largeRamifiedW := by
  unfold largeRamifiedW largeRamifiedClass
  exact ker_small_to_full_modTwo

#print sig Elkies28.LargeRamifiedFactorCover.largeRamifiedClass
#print sig Elkies28.LargeRamifiedFactorCover.largeRamifiedW
#print sig Elkies28.LargeRamifiedFactorCover.ker_small_to_full_modTwo_eq_largeRamifiedW
#print axioms Elkies28.LargeRamifiedFactorCover.largeRamifiedClass
#print axioms Elkies28.LargeRamifiedFactorCover.largeRamifiedW
#print axioms Elkies28.LargeRamifiedFactorCover.ker_small_to_full_modTwo_eq_largeRamifiedW

end
end Elkies28.LargeRamifiedFactorCover
