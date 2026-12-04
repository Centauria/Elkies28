/-
Independent consumer audit for the actual Elkies norm/factor bridge.

The two numerical inputs are on the literal objects.  The main new consumers
also accept ideal primesOver or under-fibre sums directly, so finite splitting
certificates need no additional unrecorded cardinality transport.
-/
import NormUnitFullAdapter

open Polynomial WeierstrassCurve IsDedekindDomain
open SelmerUnitClass

namespace Elkies28.E28Norm

open Elkies28.NormalFactor NumberField
open Elkies28.FactorRingTransport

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

/-- The abbreviated localized class rank really is on the S-integers for the
literal factor primesAbove set, not on the ordinary factor integers. -/
theorem e28LocalizedClassRank_def :
    e28LocalizedClassRank = classTorsionRank2
      ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).integer
          (AdjoinRoot (e28Factor : Polynomial ℚ))) := rfl

/-- Direct original-goal consumer for ideal-level splitting certificates.
The only numerical inputs are the literal primesOver sum and the rank of the
localized class group on the corresponding literal S-integers. -/
theorem rank_elkies28_eq_28_of_primesOver_sum_and_localized_class
    (hsum : letI : Fintype (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) :=
      (ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ)).fintype
      ∑ v : ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ),
        Nat.card (v.1.asIdeal.primesOver
          (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)) = 26)
    (hg : classTorsionRank2
      ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).integer
          (AdjoinRoot (e28Factor : Polynomial ℚ))) ≤ 12) :
    Module.finrank ℤ (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point = 28 := by
  apply rank_elkies28_eq_28_of_26_places_and_localized_class _ hg
  letI : Module.IsTorsionFree (𝓞 ℚ)
      (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor) :=
    ElkiesDescent.e28Normal.instIsTorsionFreeRingOfIntegersFactor (𝓞 ℚ) e28Factor
  rw [Elkies28.UnitSquares.ncard_primesAbove_eq_sum_primesOver
    (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))
    (ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ))]
  exact hsum

/-- Direct original-goal consumer for the equivalent literal under-fibre
certificates. -/
theorem rank_elkies28_eq_28_of_under_fibre_sum_and_localized_class
    (hsum : letI : Fintype (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) :=
      (ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ)).fintype
      ∑ v : ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ),
        Nat.card {w : HeightOneSpectrum
          (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor) //
          w.under (𝓞 ℚ) = v} = 26)
    (hg : classTorsionRank2
      ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).integer
          (AdjoinRoot (e28Factor : Polynomial ℚ))) ≤ 12) :
    Module.finrank ℤ (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point = 28 := by
  apply rank_elkies28_eq_28_of_26_places_and_localized_class _ hg
  letI : Module.IsTorsionFree (𝓞 ℚ)
      (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor) :=
    ElkiesDescent.e28Normal.instIsTorsionFreeRingOfIntegersFactor (𝓞 ℚ) e28Factor
  rw [Elkies28.UnitSquares.ncard_primesAbove_eq_sum_fibres
    (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))
    (ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ))]
  exact hsum

#print Elkies28.E28Norm.rank_elkies28_eq_28_of_primesOver_sum_and_localized_class
#print Elkies28.E28Norm.rank_elkies28_eq_28_of_under_fibre_sum_and_localized_class
#print axioms Elkies28.E28Norm.actual_factor_unit_rank_eq_two
#print axioms Elkies28.BadPrimePlaces.thirteen_le_dimUnitNormRange_actual
#print axioms Elkies28.E28Norm.actual_ncard_eq_26_iff_dimE28UnitSquare_eq_29
#print axioms Elkies28.FactorRingTransport.factorIntegersRingEquiv_K28
#print axioms Elkies28.ClassLocalization.classTorsionRank2_integer_le
#print axioms Elkies28.E28Norm.e28LocalizedClassRank_def
#print axioms Elkies28.E28Norm.rank_elkies28_eq_28_of_26_places_and_localized_class
#print axioms Elkies28.E28Norm.rank_elkies28_eq_28_of_primesOver_sum_and_localized_class
#print axioms Elkies28.E28Norm.rank_elkies28_eq_28_of_under_fibre_sum_and_localized_class

end
end Elkies28.E28Norm
