import K28LocalizedRankEndpoint
import K28LocalizedDimensionBridge
import K28Audit.AxiomCheck

namespace Elkies28.K28LocalizedSmallEndpoint
noncomputable section
open Elkies28.LargeRamifiedFactorCover
open Elkies28.FactorRingTransport
open scoped NumberField

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩
local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor
local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- The exact arithmetic input is now on the same small-localized square-class
space as the genuine retained-prime evaluation map. -/
theorem rank_elkies28_of_small_class15
    (hg : SelmerUnitClass.classTorsionRank2 (smallPlaces.integer FactorField) ≤ 15) :
    Module.finrank ℤ
      (EllipticCurveRank.WeierstrassCurve.elkies28 : WeierstrassCurve.Affine ℚ).Point = 28 :=
  Elkies28.K28LocalizedRankEndpoint.rank_of_localized
    (Elkies28.K28LocalizedDimensionBridge.classTorsionRank2_full_le_thirteen_of_small_le_fifteen hg)

#print sig Elkies28.K28LocalizedSmallEndpoint.rank_elkies28_of_small_class15
#print axioms Elkies28.K28LocalizedSmallEndpoint.rank_elkies28_of_small_class15

assert_axioms_only Elkies28.K28LocalizedSmallEndpoint.rank_elkies28_of_small_class15
assert_axioms_only Elkies28.K28LocalizedRankEndpoint.rank_of_localized
assert_axioms_only Elkies28.K28LocalizedRankEndpoint.rank_elkies28_of_localized_class13

end
end Elkies28.K28LocalizedSmallEndpoint
