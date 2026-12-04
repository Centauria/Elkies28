/-
Exact closing adapter for the localized norm/unit/class estimate.

The three numerical inputs remain premises.  The ring in the class-group term is
`T.integer`, for the literal set `T = FactorPrimesAbove ... badPrimes ...`; no
ordinary integral-closure class group is substituted here.
-/
import NormUnitLocalized

open Polynomial WeierstrassCurve IsDedekindDomain
open SelmerUnitClass EllipticCurveRank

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

/-- The 2-rank occurring in the actual localized norm/unit bound. -/
noncomputable def e28LocalizedClassRank : ℕ :=
  classTorsionRank2
    ((FactorPrimesAbove ElkiesDescent.e28Normal
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).integer
        (AdjoinRoot (e28Factor : Polynomial ℚ)))

/-- The repaired localized estimate, with its class-rank expression named only
for readability. -/
theorem dimNormSel_le_sixteen_add_e28LocalizedClassRank
    (hU : dimE28UnitSquare = 29)
    (him : 13 ≤ Elkies28.NormUnitClass.dimUnitNormRange
      (factorNormMap ElkiesDescent.e28Normal e28Factor)
      (FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor)) :
    dimNormSel ≤ 16 + e28LocalizedClassRank := by
  exact dimNormSel_le_sixteen_add_localized_class_of_unit_data hU him

/-- Compatibility with the proved 28-dimensional lower bound forces a lower
bound on the localized class rank as soon as the two unit-data inputs hold. -/
theorem twelve_le_e28LocalizedClassRank_of_unit_data
    (hU : dimE28UnitSquare = 29)
    (him : 13 ≤ Elkies28.NormUnitClass.dimUnitNormRange
      (factorNormMap ElkiesDescent.e28Normal e28Factor)
      (FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor)) :
    12 ≤ e28LocalizedClassRank := by
  have hupper := dimNormSel_le_sixteen_add_e28LocalizedClassRank hU him
  have hlower := dimNormSel_ge_28
  omega

/-- The three residual numerical inputs give exactly the required Selmer
upper bound. -/
theorem dimNormSel_le_28_of_localized_data
    (hU : dimE28UnitSquare = 29)
    (him : 13 ≤ Elkies28.NormUnitClass.dimUnitNormRange
      (factorNormMap ElkiesDescent.e28Normal e28Factor)
      (FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor))
    (hg : e28LocalizedClassRank ≤ 12) :
    dimNormSel ≤ 28 := by
  have hupper := dimNormSel_le_sixteen_add_e28LocalizedClassRank hU him
  omega

/-- More precisely, the same inputs determine the norm-restricted dimension,
not just an upper estimate. -/
theorem dimNormSel_eq_28_of_localized_data
    (hU : dimE28UnitSquare = 29)
    (him : 13 ≤ Elkies28.NormUnitClass.dimUnitNormRange
      (factorNormMap ElkiesDescent.e28Normal e28Factor)
      (FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor))
    (hg : e28LocalizedClassRank ≤ 12) :
    dimNormSel = 28 :=
  le_antisymm (dimNormSel_le_28_of_localized_data hU him hg) dimNormSel_ge_28

/-- The class-rank input is sharp: together with the unit data and the proved
lower bound, its upper bound 12 forces equality to 12. -/
theorem e28LocalizedClassRank_eq_12_of_localized_data
    (hU : dimE28UnitSquare = 29)
    (him : 13 ≤ Elkies28.NormUnitClass.dimUnitNormRange
      (factorNormMap ElkiesDescent.e28Normal e28Factor)
      (FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor))
    (hg : e28LocalizedClassRank ≤ 12) :
    e28LocalizedClassRank = 12 :=
  Nat.le_antisymm hg (twelve_le_e28LocalizedClassRank_of_unit_data hU him)

/-- Conditional closing theorem for the original pinned Elkies curve.  This is
not an unconditional replacement for the main goal: `hU`, `him`, and `hg` are
still precisely the undischarged arithmetic inputs. -/
theorem rank_elkies28_eq_28_of_localized_data
    (hU : dimE28UnitSquare = 29)
    (him : 13 ≤ Elkies28.NormUnitClass.dimUnitNormRange
      (factorNormMap ElkiesDescent.e28Normal e28Factor)
      (FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor))
    (hg : e28LocalizedClassRank ≤ 12) :
    Module.finrank ℤ (WeierstrassCurve.elkies28 : Affine ℚ).Point = 28 :=
  rank_elkies28_eq_28_of_dim_le_28 (dimNormSel_le_28_of_localized_data hU him hg)

/-- Fully explicit consumer: the abbreviation in the previous statement unfolds
to precisely the localized `T.integer` class-group rank. -/
theorem rank_elkies28_eq_28_of_explicit_localized_data
    (hU : dimE28UnitSquare = 29)
    (him : 13 ≤ Elkies28.NormUnitClass.dimUnitNormRange
      (factorNormMap ElkiesDescent.e28Normal e28Factor)
      (FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor))
    (hg : classTorsionRank2
      ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).integer
          (AdjoinRoot (e28Factor : Polynomial ℚ))) ≤ 12) :
    Module.finrank ℤ (WeierstrassCurve.elkies28 : Affine ℚ).Point = 28 :=
  rank_elkies28_eq_28_of_localized_data hU him hg

#print axioms Elkies28.E28Norm.dimNormSel_le_sixteen_add_e28LocalizedClassRank
#print axioms Elkies28.E28Norm.twelve_le_e28LocalizedClassRank_of_unit_data
#print axioms Elkies28.E28Norm.dimNormSel_le_28_of_localized_data
#print axioms Elkies28.E28Norm.dimNormSel_eq_28_of_localized_data
#print axioms Elkies28.E28Norm.e28LocalizedClassRank_eq_12_of_localized_data
#print axioms Elkies28.E28Norm.rank_elkies28_eq_28_of_localized_data
#print axioms Elkies28.E28Norm.rank_elkies28_eq_28_of_explicit_localized_data

end

end Elkies28.E28Norm
