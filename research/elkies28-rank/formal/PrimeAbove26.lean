/-
A standalone checkpoint for the actual normalized-factor prime-above count.
This is deliberately not a proof of the elliptic-curve rank equality.
-/
import BadPrimeFibreSum
import K28PrimeTwo
import K28PrimeFive
import K28PrimeSeven
import K28PrimeElevenThirteen
import IntermediateFibres
import K28RepeatedRoots

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.PrimeAbove26

noncomputable section

open Elkies28.NormalFactor Elkies28.FactorRingTransport

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : Module.IsTorsionFree (𝓞 ℚ) FactorIntegers :=
  ElkiesDescent.e28Normal.instIsTorsionFreeRingOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- There are exactly 26 primes above the twelve bad rational places in the
actual normalized factor. No assertion about the rank of the curve is made. -/
theorem ncard_primesAbove_eq_26 :
    (FactorPrimesAbove ElkiesDescent.e28Normal
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))
      Elkies28.E28Norm.e28Factor).ncard = 26 := by
  exact Elkies28.BadPrimeFibreSum.ncard_primesAbove_eq_26_of_K28_remaining_eleven
    Elkies28.K28PrimeTwo.card_primesOver_two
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

#print axioms Elkies28.PrimeAbove26.ncard_primesAbove_eq_26

end
end Elkies28.PrimeAbove26
