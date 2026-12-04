import BadPrimeFibreSum
import NormUnitFullAdapter
import K28PrimeFive
import K28PrimeSeven
import K28PrimeElevenThirteen
import IntermediateFibres
import K28RepeatedRoots
import K28PrimeTwo

open Polynomial NumberField IsDedekindDomain WeierstrassCurve

namespace Elkies28.BadPrimeFibreProgress

noncomputable section

open Elkies28.NormalFactor SelmerUnitClass Elkies28.FactorRingTransport

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : Module.IsTorsionFree (𝓞 ℚ) FactorIntegers :=
  ElkiesDescent.e28Normal.instIsTorsionFreeRingOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsFractionRing FactorIntegers
    (AdjoinRoot (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- The eleven actual non-dyadic certificates have been supplied. The only
remaining numerical input in the total prime-above count is the dyadic fibre. -/
theorem ncard_primesAbove_eq_26_of_dyadic
    (h2 : Nat.card ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2) :
    (FactorPrimesAbove ElkiesDescent.e28Normal
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))
      Elkies28.E28Norm.e28Factor).ncard = 26 := by
  exact Elkies28.BadPrimeFibreSum.ncard_primesAbove_eq_26_of_K28_remaining_eleven
    h2
    Elkies28.K28PrimeFive.card_primesOver_five
    Elkies28.K28PrimeSeven.card_primesOver_seven
    Elkies28.K28PrimeElevenThirteen.Eleven.card_primesOver
    Elkies28.K28PrimeElevenThirteen.Thirteen.card_primesOver
    Elkies28.IntermediatePrimes.card_primesOver_seventeen
    Elkies28.IntermediatePrimes.card_primesOver_nineteen
    Elkies28.K28RepeatedRoots.Big48463.card_primesOver
    Elkies28.K28RepeatedRoots.Big20650099.card_primesOver
    Elkies28.K28RepeatedRoots.BigP1.card_primesOver
    Elkies28.K28RepeatedRoots.BigP2.card_primesOver

/-- Only dyadic splitting and the genuinely localized S-integer class rank
remain before reaching the original exact Elkies rank target. -/
theorem rank_elkies28_eq_28_of_dyadic_and_localized_class
    (h2 : Nat.card ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2)
    (hg : classTorsionRank2
      ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))
        Elkies28.E28Norm.e28Factor).integer
          (AdjoinRoot (Elkies28.E28Norm.e28Factor : Polynomial ℚ))) ≤ 12) :
    Module.finrank ℤ (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point = 28 :=
  Elkies28.E28Norm.rank_elkies28_eq_28_of_26_places_and_localized_class
    (ncard_primesAbove_eq_26_of_dyadic h2) hg

/-- The full actual normalized-factor bad-prime fibre count, with no remaining
prime-specific numerical hypothesis. -/
theorem ncard_primesAbove_eq_26 :
    (FactorPrimesAbove ElkiesDescent.e28Normal
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))
      Elkies28.E28Norm.e28Factor).ncard = 26 :=
  ncard_primesAbove_eq_26_of_dyadic Elkies28.K28PrimeTwo.card_primesOver_two

/-- The checked unit-space bound for the actual NormSel, with all twelve
ordinary prime-fibre certificates now instantiated. -/
theorem dimNormSel_le_sixteen_add_localized_class :
    Elkies28.E28Norm.dimNormSel ≤ 16 + classTorsionRank2
      ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))
        Elkies28.E28Norm.e28Factor).integer
          (AdjoinRoot (Elkies28.E28Norm.e28Factor : Polynomial ℚ))) :=
  Elkies28.E28Norm.dimNormSel_le_sixteen_add_localized_class_of_26_places
    ncard_primesAbove_eq_26

/-- The only remaining numerical input in this route is the genuine localized
S-integer class-group bound. -/
theorem rank_elkies28_eq_28_of_localized_class
    (hg : classTorsionRank2
      ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))
        Elkies28.E28Norm.e28Factor).integer
          (AdjoinRoot (Elkies28.E28Norm.e28Factor : Polynomial ℚ))) ≤ 12) :
    Module.finrank ℤ (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point = 28 :=
  rank_elkies28_eq_28_of_dyadic_and_localized_class
    Elkies28.K28PrimeTwo.card_primesOver_two hg

/-- The actual ordinary factor-unit square-class dimension, now evaluated
from the completed prime-above count. -/
theorem dimE28UnitSquare_eq_29 : Elkies28.E28Norm.dimE28UnitSquare = 29 :=
  Elkies28.E28Norm.dimE28UnitSquare_eq_29_of_actual_ncard ncard_primesAbove_eq_26

/-- The earlier Kummer lower bound and the new unit/class bound force the
actual localized class rank to be at least twelve, not merely bounded above
conditionally. -/
theorem twelve_le_localized_class :
    12 ≤ classTorsionRank2
      ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))
        Elkies28.E28Norm.e28Factor).integer
          (AdjoinRoot (Elkies28.E28Norm.e28Factor : Polynomial ℚ))) := by
  have hlo := Elkies28.E28Norm.dimNormSel_ge_28
  have hup := dimNormSel_le_sixteen_add_localized_class
  omega

#print axioms Elkies28.BadPrimeFibreProgress.ncard_primesAbove_eq_26_of_dyadic
#print axioms Elkies28.BadPrimeFibreProgress.rank_elkies28_eq_28_of_dyadic_and_localized_class
#print axioms Elkies28.BadPrimeFibreProgress.ncard_primesAbove_eq_26
#print axioms Elkies28.BadPrimeFibreProgress.dimNormSel_le_sixteen_add_localized_class
#print axioms Elkies28.BadPrimeFibreProgress.rank_elkies28_eq_28_of_localized_class
#print axioms Elkies28.BadPrimeFibreProgress.dimE28UnitSquare_eq_29
#print axioms Elkies28.BadPrimeFibreProgress.twelve_le_localized_class

end
end Elkies28.BadPrimeFibreProgress
