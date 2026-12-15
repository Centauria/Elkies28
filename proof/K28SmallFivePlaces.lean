import K28SmallFiveRaw
import K28SmallBadLocalization
import K28SmallS0Bridge
import K28Audit.AxiomCheck

/-!
# Genuine transport of the five small rational places

This is a deliberately small cache boundary. The ordinary-prime identification
comes from the independently checked raw lookup, not from positional labels.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 20000
set_option Elab.async false

open Polynomial NumberField IsDedekindDomain
open Elkies28 Elkies28.K28Special Elkies28.K28Column Elkies28.K28OrdinaryPresentation
open Elkies28.FactorRingTransport Elkies28.K28SmallLocalization
open Elkies28.K28SmallFiveCertificate

namespace Elkies28.K28SmallFiveCertificate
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

private lemma rationalPlace_of_five (p : ℕ) (hp : p.Prime)
    (h : p = 2 ∨ p = 5 ∨ p = 17 ∨ p = 19 ∨ p = 48463) :
    rationalPlace p hp ∈ smallRationalPrimes := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    simp [smallRationalPrimes, natGenerator_rationalPlace]

private lemma transported_of_five (c : Column) (hp : c.rationalPrime.Prime)
    (h : c.rationalPrime = 2 ∨ c.rationalPrime = 5 ∨ c.rationalPrime = 17 ∨
      c.rationalPrime = 19 ∨ c.rationalPrime = 48463) :
    factorHeightOneSpectrumEquiv_K28.symm c.prime ∈
      Elkies28.LargeRamifiedFactorCover.smallPlaces := by
  rw [← smallBadPlaces_eq_smallPlaces]
  exact transported_mem_smallBadPlaces c.rationalPrime hp c.prime c.mem_primesOver.2
    (rationalPlace_of_five _ hp h)

/-- The five retained ordinary primes lie in the actual small localization,
after transport to the normalized factor integers. -/
theorem allFive_mem_smallPlaces (i : Fin 5) :
    factorHeightOneSpectrumEquiv_K28.symm (ordinaryPrime (coord i)) ∈
      Elkies28.LargeRamifiedFactorCover.smallPlaces := by
  rw [ordinaryPrime_coord]
  fin_cases i
  · exact transported_of_five Elkies28.K28Special.column000
      (by norm_num [Elkies28.K28Special.column000, Elkies28.K28Column.ofPrime])
      (Or.inl rfl)
  · exact transported_of_five Elkies28.K28Special.column005
      (by norm_num [Elkies28.K28Special.column005, Elkies28.K28Special.qColumn,
        Elkies28.K28Column.ofPrime])
      (Or.inr (Or.inl rfl))
  · exact transported_of_five Elkies28.K28Special.column011
      (by norm_num [Elkies28.K28Special.column011, Elkies28.K28Special.qColumn,
        Elkies28.K28Column.ofPrime])
      (Or.inr (Or.inr (Or.inl rfl)))
  · exact transported_of_five Elkies28.K28Special.column014
      (by norm_num [Elkies28.K28Special.column014, Elkies28.K28Special.qColumn,
        Elkies28.K28Column.ofPrime])
      (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact transported_of_five Elkies28.K28Special.column4899
      (by norm_num [Elkies28.K28Special.column4899, Elkies28.K28Special.thetaColumn,
        Elkies28.K28Column.ofPrime])
      (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

end
end Elkies28.K28SmallFiveCertificate

#print sig Elkies28.K28SmallFiveCertificate.allFive_mem_smallPlaces
assert_axioms_only Elkies28.K28SmallFiveCertificate.allFive_mem_smallPlaces
