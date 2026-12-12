import K28LocalizedPrimeTransport
import K28SmallFivePlaces
import K28Audit.AxiomCheck

/-!
# Independent restrictions from five actual small primes

The coordinates are literal retained indices `0,5,11,14,4899`, not positions
in the historical exception table.  The component below proves ordinary-prime
identification, real `smallPlaces` membership, localized vanishing, and the
corresponding restriction of Nmod. Its rank is a separate checked component.
It makes no assertion
about ordinary integral row relations, completeness of the factor base, or
surjectivity of the ordinary class presentation.
-/
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000
set_option Elab.async false
set_option profiler true

open Polynomial NumberField IsDedekindDomain
open Elkies28 Elkies28.K28Special Elkies28.K28Column
open Elkies28.K28OrdinaryPresentation Elkies28.K28RawLookup

namespace Elkies28.K28SmallFiveCertificate

open Elkies28.FactorRingTransport Elkies28.K28SmallLocalization
open Elkies28.K28LocalizedMod2Characters Elkies28.K28TwoLocal

noncomputable section
open scoped Classical

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩
local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor
local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor
local instance : Module.IsTorsionFree (𝓞 ℚ) FactorIntegers :=
  ElkiesDescent.e28Normal.instIsTorsionFreeRingOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-! The verified keep/raw lookup is supplied by `K28SmallFiveRaw`; the
five-dimensional Nmod minor is supplied by `K28SmallFiveMinor`. -/

/-! The independently checked small-place theorem comes from `K28SmallFivePlaces`. -/
/-- The genuine small-localized square-class coordinates vanish. -/
theorem allFive_localizedModTwo_zero (i : Fin 5) : localizedModTwo (coord i) = 0 :=
  Elkies28.K28LocalizedPrimeTransport.ordinarySmallEvaluation_eq_zero_iff_localized
    (coord i) (allFive_mem_smallPlaces i)

/-- Every actual F2 character vanishes on these five localized prime classes. -/
theorem allFive_characterEvaluation_zero (χ : Character) (i : Fin 5) :
    characterEvaluation χ (coord i) = 0 := by
  rw [characterEvaluation_apply, allFive_localizedModTwo_zero]
  exact map_zero χ

end
end Elkies28.K28SmallFiveCertificate

#print sig Elkies28.K28SmallFiveCertificate.keep_coord
#print sig Elkies28.K28SmallFiveCertificate.ordinaryPrime_coord
#print sig Elkies28.K28SmallFiveCertificate.allFive_mem_smallPlaces
#print sig Elkies28.K28SmallFiveCertificate.allFive_characterEvaluation_zero
assert_axioms_only Elkies28.K28SmallFiveCertificate.keep_coord
assert_axioms_only Elkies28.K28SmallFiveCertificate.ordinaryPrime_coord
assert_axioms_only Elkies28.K28SmallFiveCertificate.allFive_mem_smallPlaces
assert_axioms_only Elkies28.K28SmallFiveCertificate.allFive_localizedModTwo_zero
assert_axioms_only Elkies28.K28SmallFiveCertificate.allFive_characterEvaluation_zero
