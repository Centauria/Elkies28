/- Direct consumer check for ScalarNormImage against NormUnitLocalized.
All remaining numerical obligations are explicit arguments. -/
import ScalarNormImage
import NormUnitLocalized

open Polynomial WeierstrassCurve IsDedekindDomain
open SelmerUnitClass

namespace Elkies28.ScalarNormImage

open Elkies28.NormalFactor Elkies28.E28Norm NumberField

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

/-- The previous hU bound now needs only the actual base-set cardinality in
addition to hU.  The class group remains the localized S-integer class group. -/
theorem dimNormSel_le_sixteen_add_localized_class_of_scalar_data
    (hU : dimE28UnitSquare = 29)
    (hcard : (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)).ncard = 12) :
    dimNormSel ≤ 16 + classTorsionRank2
      ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).integer
          (AdjoinRoot (e28Factor : Polynomial ℚ))) :=
  dimNormSel_le_sixteen_add_localized_class_of_unit_data hU
    (thirteen_le_dimUnitNormRange hcard)

/-- If the still-unproved localized class rank is at most 12, the two displayed
unit-data hypotheses complete the previous reduction to rank 28.  This is a
conditional consumer theorem, not an unconditional replacement for OMA.solution. -/
theorem rank_elkies28_eq_28_of_scalar_and_localized_class_data
    (hU : dimE28UnitSquare = 29)
    (hcard : (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)).ncard = 12)
    (hg : classTorsionRank2
      ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).integer
          (AdjoinRoot (e28Factor : Polynomial ℚ))) ≤ 12) :
    Module.finrank ℤ (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point = 28 := by
  apply rank_elkies28_eq_28_of_dim_le_28
  have hd := dimNormSel_le_sixteen_add_localized_class_of_scalar_data hU hcard
  omega

#print axioms Elkies28.ScalarNormImage.dimNormSel_le_sixteen_add_localized_class_of_scalar_data
#print axioms Elkies28.ScalarNormImage.rank_elkies28_eq_28_of_scalar_and_localized_class_data

end

end Elkies28.ScalarNormImage
