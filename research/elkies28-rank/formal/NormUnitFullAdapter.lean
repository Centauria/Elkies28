/-
The actual norm/factor closing arrow has only two arithmetic obligations left:
the literal 26-place count and its localized class rank at most 12.
-/
import HimClosed
import UnitSpaceBridge

open Polynomial WeierstrassCurve IsDedekindDomain
open SelmerUnitClass

namespace Elkies28.E28Norm

open Elkies28.NormalFactor NumberField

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

/-- Only the literal upstairs 26-place count is left for the actual norm/unit
side of the estimate.  Its class term remains localized. -/
theorem dimNormSel_le_sixteen_add_localized_class_of_26_places
    (hcard : (FactorPrimesAbove ElkiesDescent.e28Normal
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).ncard = 26) :
    dimNormSel ≤ 16 + classTorsionRank2
      ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).integer
          (AdjoinRoot (e28Factor : Polynomial ℚ))) :=
  Elkies28.BadPrimePlaces.dimNormSel_le_sixteen_add_localized_class_of_actual_norm_data
    (dimE28UnitSquare_eq_29_of_actual_ncard hcard)

/-- Only these two arithmetic inputs remain: literal 26 primes above, and
its localized class-rank at most 12. -/
theorem rank_elkies28_eq_28_of_26_places_and_localized_class
    (hcard : (FactorPrimesAbove ElkiesDescent.e28Normal
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).ncard = 26)
    (hg : classTorsionRank2
      ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).integer
          (AdjoinRoot (e28Factor : Polynomial ℚ))) ≤ 12) :
    Module.finrank ℤ (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point = 28 :=
  Elkies28.BadPrimePlaces.rank_elkies28_eq_28_of_actual_norm_and_localized_class_data
    (dimE28UnitSquare_eq_29_of_actual_ncard hcard) hg

#print axioms Elkies28.E28Norm.dimNormSel_le_sixteen_add_localized_class_of_26_places
#print axioms Elkies28.E28Norm.rank_elkies28_eq_28_of_26_places_and_localized_class

end

end Elkies28.E28Norm
