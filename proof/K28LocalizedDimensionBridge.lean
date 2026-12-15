import K28FinalDimTwo

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.K28LocalizedDimensionBridge

open Elkies28.FactorRingTransport
open Elkies28.LargeRamifiedFactorCover

noncomputable section

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : Finite (ClassGroup FactorIntegers) :=
  Finite.of_equiv _ factorClassGroupEquiv_K28.toEquiv.symm

/-- Square classes of the actual small-localized class group (the source `V₀`). -/
abbrev V0 :=
  (Additive (ClassGroup (smallPlaces.integer FactorField))) ⧸
    (TwoRankQuotient.twoMap
      (Additive (ClassGroup (smallPlaces.integer FactorField)))).range

/-- Square classes of the actual full-localized class group (the target `V`). -/
abbrev V :=
  (Additive (ClassGroup (fullPlaces.integer FactorField))) ⧸
    (TwoRankQuotient.twoMap
      (Additive (ClassGroup (fullPlaces.integer FactorField)))).range

/-- The genuine map `V₀ → V`, induced by extension of ideal classes. -/
noncomputable def smallToFullModTwo : V0 →ₗ[ZMod 2] V :=
  (Elkies28.CoreExact.inducedMap
    (Elkies28.CoreExact.integerClassExtension FactorField
      smallPlaces_subset_full).toAdditive).toZModLinearMap 2

/-- Extension of ideal classes is onto before and after reduction modulo squares. -/
theorem smallToFullModTwo_surjective : Function.Surjective smallToFullModTwo := by
  intro y
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective
    (TwoRankQuotient.twoMap
      (Additive (ClassGroup (fullPlaces.integer FactorField)))).range y
  obtain ⟨x, rfl⟩ := Elkies28.CoreExact.integer_extendedHom_surjective
    FactorField smallPlaces_subset_full y
  exact ⟨ClassRankMatrix.modTwoQuot
    (Additive (ClassGroup (smallPlaces.integer FactorField))) x, rfl⟩

/-- The kernel is the real three-generator large-ramified span. -/
theorem ker_smallToFullModTwo : LinearMap.ker smallToFullModTwo = largeRamifiedW :=
  ker_small_to_full_modTwo_eq_largeRamifiedW

/-- Rank-nullity on the actual surjection, with its kernel rewritten to the real
span before assigning its known dimension. -/
theorem finrank_V_add_two_eq_finrank_V0 :
    Module.finrank (ZMod 2) V + 2 = Module.finrank (ZMod 2) V0 := by
  have h := smallToFullModTwo.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr smallToFullModTwo_surjective,
    finrank_top, ker_smallToFullModTwo,
    Elkies28.K28Final.dimW_eq_two] at h
  exact h

/-- Localization by the three large ramified fibres drops the square-class
dimension by exactly two. -/
theorem finrank_V_eq_finrank_V0_sub_two :
    Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) V0 - 2 := by
  have h := finrank_V_add_two_eq_finrank_V0
  omega

/-- The source `smallPlaces` is `S₀`; the target `fullPlaces` is `S`.
Hence this is `g_S ≤ g_S₀ - 2`, with the target on the left. -/
theorem classTorsionRank2_full_le_small_sub_two :
    SelmerUnitClass.classTorsionRank2 (fullPlaces.integer FactorField) ≤
      SelmerUnitClass.classTorsionRank2 (smallPlaces.integer FactorField) - 2 := by
  have h := finrank_V_eq_finrank_V0_sub_two
  letI : Fintype (Additive (ClassGroup (smallPlaces.integer FactorField))) :=
    Fintype.ofFinite _
  letI : Fintype (Additive (ClassGroup (fullPlaces.integer FactorField))) :=
    Fintype.ofFinite _
  rw [TwoRankQuotient.finrank_quotient_range_eq_twoRank,
    TwoRankQuotient.finrank_quotient_range_eq_twoRank] at h
  change ClassCount.twoRank (Additive (ClassGroup (fullPlaces.integer FactorField))) ≤
    ClassCount.twoRank (Additive (ClassGroup (smallPlaces.integer FactorField))) - 2
  exact h.le

theorem classTorsionRank2_full_le_thirteen_of_small_le_fifteen
    (h : SelmerUnitClass.classTorsionRank2 (smallPlaces.integer FactorField) ≤ 15) :
    SelmerUnitClass.classTorsionRank2 (fullPlaces.integer FactorField) ≤ 13 := by
  have hdrop := classTorsionRank2_full_le_small_sub_two
  omega

#print sig Elkies28.K28LocalizedDimensionBridge.smallToFullModTwo
#print sig Elkies28.K28LocalizedDimensionBridge.smallToFullModTwo_surjective
#print sig Elkies28.K28LocalizedDimensionBridge.ker_smallToFullModTwo
#print sig Elkies28.K28LocalizedDimensionBridge.finrank_V_add_two_eq_finrank_V0
#print sig Elkies28.K28LocalizedDimensionBridge.finrank_V_eq_finrank_V0_sub_two
#print sig Elkies28.K28LocalizedDimensionBridge.classTorsionRank2_full_le_small_sub_two
#print sig Elkies28.K28LocalizedDimensionBridge.classTorsionRank2_full_le_thirteen_of_small_le_fifteen
#print axioms Elkies28.K28LocalizedDimensionBridge.smallToFullModTwo_surjective
#print axioms Elkies28.K28LocalizedDimensionBridge.ker_smallToFullModTwo
#print axioms Elkies28.K28LocalizedDimensionBridge.finrank_V_add_two_eq_finrank_V0
#print axioms Elkies28.K28LocalizedDimensionBridge.finrank_V_eq_finrank_V0_sub_two
#print axioms Elkies28.K28LocalizedDimensionBridge.classTorsionRank2_full_le_small_sub_two
#print axioms Elkies28.K28LocalizedDimensionBridge.classTorsionRank2_full_le_thirteen_of_small_le_fifteen

end
end Elkies28.K28LocalizedDimensionBridge
