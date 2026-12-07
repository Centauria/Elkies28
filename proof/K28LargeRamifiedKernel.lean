import K28LargeRamifiedFactorCover
import CoreExactWClass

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

/-- Exact square-class kernel for removing the three large ramified rational fibres
from the literal Elkies28 bad-prime localization. -/
theorem ker_small_to_full_modTwo :
    LinearMap.ker ((Elkies28.CoreExact.inducedMap
      (Elkies28.CoreExact.integerClassExtension FactorField smallPlaces_subset_full).toAdditive).toZModLinearMap 2) =
      Submodule.span (ZMod 2) (Set.range fun i =>
        ClassRankMatrix.modTwoQuot (Additive (ClassGroup (smallPlaces.integer FactorField)))
          (Additive.ofMul (ClassGroup.extendedHom FactorIntegers (smallPlaces.integer FactorField)
            (vr i).classGroupMk))) := by
  exact Elkies28.CoreExact.ker_integer_extension_modTwo_ramified FactorField
    smallPlaces_subset_full vr vu largeRamified_hcover largeRamified_hrel

#print sig Elkies28.LargeRamifiedFactorCover.ker_small_to_full_modTwo
#print axioms Elkies28.LargeRamifiedFactorCover.ker_small_to_full_modTwo

end
end Elkies28.LargeRamifiedFactorCover
