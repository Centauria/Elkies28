import Lib.General.NumberTheory.LatticeCovolumes

/-!
# Exclusion of the rational-base case under `HasUnitSubStar`

DKSW's general theorem has a separate `n = 1` case.  The literal dyadic endpoint in
this project assumes `HasUnitSubStar E`, which forces `E / E+` to be unramified at
all finite places.  Minkowski's theorem then rules out `E+ = Q`.  This file records the
result at exactly the rank used in `DKSWDyadicUnits`.
-/

open New NumberField

namespace ERHLiteratureInputs

/-- A CM field with `HasUnitSubStar` has base degree at least two over `Q`. -/
theorem one_lt_finrank_maximalRealSubfield_of_hasUnitSubStar
    (E : Type) [Field E] [NumberField E] [IsCMField E] [HasUnitSubStar E] :
    1 < Module.finrank ℚ (maximalRealSubfield E) := by
  letI : CMType E := {}
  have h_inf : 2 ≤ Core.numInfPlaces E := HasUnitSubStar.two_le_numInfPlaces
  have h_CM : Module.finrank ℚ E = 2 * Module.finrank ℚ (maximalRealSubfield E) := by
    rw [← Module.finrank_mul_finrank ℚ (maximalRealSubfield E) E,
      Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield E) E, mul_comm]
  have h_places : Module.finrank ℚ E = 2 * Core.numInfPlaces E :=
    finrank_eq_two_mul_card_infinitePlace E
  omega

/-- In particular, the `n = 1` premise is inconsistent with `HasUnitSubStar`. -/
theorem not_finrank_maximalRealSubfield_eq_one_of_hasUnitSubStar
    (E : Type) [Field E] [NumberField E] [IsCMField E] [HasUnitSubStar E]
    (h : Module.finrank ℚ (maximalRealSubfield E) = 1) : False := by
  have htwo := one_lt_finrank_maximalRealSubfield_of_hasUnitSubStar E
  omega

end ERHLiteratureInputs

#print axioms ERHLiteratureInputs.one_lt_finrank_maximalRealSubfield_of_hasUnitSubStar
#print axioms ERHLiteratureInputs.not_finrank_maximalRealSubfield_eq_one_of_hasUnitSubStar
#print axioms HasUnitSubStar.two_le_numInfPlaces
