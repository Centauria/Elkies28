/-
Close the `him ≥ 13` obligation using the independently proved base-set count.

The remaining `hU = 29` and localized class-rank premises remain visible.
No `OMA.solution` declaration is written here.
-/
import BadPrimePlaces
import ScalarNormConsumer

open Polynomial WeierstrassCurve IsDedekindDomain
open SelmerUnitClass

namespace Elkies28.BadPrimePlaces

open Elkies28.NormalFactor Elkies28.E28Norm NumberField
open Elkies28.ScalarNormImage

noncomputable section

local instance : Fact (Irreducible (e28Factor : Polynomial ℚ)) :=
  ⟨e28Factor.irreducible⟩

local instance : IsDedekindDomain
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor) :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ) e28Factor

local instance : IsFractionRing
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)
    (AdjoinRoot (e28Factor : Polynomial ℚ)) :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ) e28Factor

/-- The actual localized norm-range lower bound: no cardinality or GRH premise remains. -/
theorem thirteen_le_dimUnitNormRange_actual :
    13 ≤ Elkies28.NormUnitClass.dimUnitNormRange
      (factorNormMap ElkiesDescent.e28Normal e28Factor) ExtensionPrimes :=
  Elkies28.ScalarNormImage.thirteen_le_dimUnitNormRange ncard_badPrimes

/-- After the base-prime count, only `hU` is needed for the localized
norm-unit inequality (in addition to the algebraic instances above). -/
theorem dimNormSel_le_sixteen_add_localized_class_of_actual_norm_data
    (hU : dimE28UnitSquare = 29) :
    dimNormSel ≤ 16 + classTorsionRank2
      ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).integer
          (AdjoinRoot (e28Factor : Polynomial ℚ))) :=
  dimNormSel_le_sixteen_add_localized_class_of_scalar_data hU ncard_badPrimes

/-- The unchanged conditional closing statement: the two remaining numerical
inputs are `hU = 29` and the genuinely localized class-rank bound. -/
theorem rank_elkies28_eq_28_of_actual_norm_and_localized_class_data
    (hU : dimE28UnitSquare = 29)
    (hg : classTorsionRank2
      ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).integer
          (AdjoinRoot (e28Factor : Polynomial ℚ))) ≤ 12) :
    Module.finrank ℤ (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point = 28 :=
  rank_elkies28_eq_28_of_scalar_and_localized_class_data hU ncard_badPrimes hg

#print axioms Elkies28.BadPrimePlaces.thirteen_le_dimUnitNormRange_actual
#print axioms Elkies28.BadPrimePlaces.dimNormSel_le_sixteen_add_localized_class_of_actual_norm_data
#print axioms Elkies28.BadPrimePlaces.rank_elkies28_eq_28_of_actual_norm_and_localized_class_data

end
end Elkies28.BadPrimePlaces
