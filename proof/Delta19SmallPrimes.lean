import IntermediateFibres
import K28PrimeFromLinearFactor
import K28SmallRationalEnumeration
import FactorSmallInstances

namespace Elkies28.K28Evenness.Delta19SmallPrimes

open Elkies28 Elkies28.IntermediatePrimes Polynomial NumberField
open UniqueFactorizationMonoid IsDedekindDomain
open Elkies28.K28ActualKummerCharacter Elkies28.LargeRamifiedFactorCover
open Elkies28.K28SmallRamifiedScout Elkies28.FactorRingTransport
open Elkies28.K28RepeatedLiteral

noncomputable section

local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩
local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor
local instance : IsDomain FactorIntegers := IsDedekindDomain.toIsDomain
local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- The Kummer--Dedekind factor at delta-root 15 modulo nineteen. -/
def q15 : ℤ[X] := X + C 4

/-- The Kummer--Dedekind factor at delta-root 1 modulo nineteen. -/
def q1 : ℤ[X] := X + C 18

private theorem q15_mem_raw : (X + C (4 : ZMod 19)) ∈
    NumberField.RingOfIntegers.monicFactorsMod delta 19 := by
  change (X + C (4 : ZMod 19)) ∈
    (normalizedFactors ((minpoly ℤ delta).map (Int.castRingHom (ZMod 19)))).toFinset
  rw [minpoly_delta, normalizedFactors_deltaPoly_nineteen]
  simp [nineteenFactors]

private theorem q1_mem_raw : (X + C (18 : ZMod 19)) ∈
    NumberField.RingOfIntegers.monicFactorsMod delta 19 := by
  change (X + C (18 : ZMod 19)) ∈
    (normalizedFactors ((minpoly ℤ delta).map (Int.castRingHom (ZMod 19)))).toFinset
  rw [minpoly_delta, normalizedFactors_deltaPoly_nineteen]
  simp [nineteenFactors]

theorem q15_mem : q15.map (Int.castRingHom (ZMod 19)) ∈
    NumberField.RingOfIntegers.monicFactorsMod delta 19 := by
  rw [q15, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
  convert q15_mem_raw using 1 <;> norm_num

theorem q1_mem : q1.map (Int.castRingHom (ZMod 19)) ∈
    NumberField.RingOfIntegers.monicFactorsMod delta 19 := by
  rw [q1, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
  convert q1_mem_raw using 1 <;> norm_num

noncomputable def v19DeltaRoot15 : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  ParityCertificate.primeOverGenerator delta 19 not_nineteen_dvd_exponent_delta
    (q15.map (Int.castRingHom (ZMod 19))) q15_mem

noncomputable def v19DeltaRoot1 : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  ParityCertificate.primeOverGenerator delta 19 not_nineteen_dvd_exponent_delta
    (q1.map (Int.castRingHom (ZMod 19))) q1_mem

theorem v19DeltaRoot15_asIdeal : v19DeltaRoot15.asIdeal =
    Ideal.span {(19 : 𝓞 K28Cubic.K), aeval delta q15} := by
  exact ParityCertificate.primeOverGenerator_asIdeal_eq_span delta 19
    not_nineteen_dvd_exponent_delta q15 q15_mem

theorem v19DeltaRoot1_asIdeal : v19DeltaRoot1.asIdeal =
    Ideal.span {(19 : 𝓞 K28Cubic.K), aeval delta q1} := by
  exact ParityCertificate.primeOverGenerator_asIdeal_eq_span delta 19
    not_nineteen_dvd_exponent_delta q1 q1_mem

local instance : v19DeltaRoot15.asIdeal.LiesOver (Ideal.span {(19 : ℤ)}) := by
  let P := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_nineteen_dvd_exponent_delta).symm
      ⟨q15.map (Int.castRingHom (ZMod 19)), q15_mem⟩
  change P.val.LiesOver (Ideal.span {(19 : ℤ)})
  exact P.prop.2

local instance : v19DeltaRoot1.asIdeal.LiesOver (Ideal.span {(19 : ℤ)}) := by
  let P := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_nineteen_dvd_exponent_delta).symm
      ⟨q1.map (Int.castRingHom (ZMod 19)), q1_mem⟩
  change P.val.LiesOver (Ideal.span {(19 : ℤ)})
  exact P.prop.2

local instance : v19DeltaRoot15.asIdeal.LiesOver (Ideal.span {((19 : ℕ) : ℤ)}) := by
  simpa using (inferInstance : v19DeltaRoot15.asIdeal.LiesOver (Ideal.span {(19 : ℤ)}))

local instance : v19DeltaRoot1.asIdeal.LiesOver (Ideal.span {((19 : ℕ) : ℤ)}) := by
  simpa using (inferInstance : v19DeltaRoot1.asIdeal.LiesOver (Ideal.span {(19 : ℤ)}))

theorem v19DeltaRoot15_under_place :
    (ofK28 v19DeltaRoot15).under (𝓞 ℚ) = place 19 (by norm_num) := by
  apply ofK28_under_place 19 (by norm_num)
  exact ⟨v19DeltaRoot15.isPrime, inferInstance⟩

theorem v19DeltaRoot1_under_place :
    (ofK28 v19DeltaRoot1).under (𝓞 ℚ) = place 19 (by norm_num) := by
  apply ofK28_under_place 19 (by norm_num)
  exact ⟨v19DeltaRoot1.isPrime, inferInstance⟩

theorem v19DeltaRoot15_mem_smallKPlaces : v19DeltaRoot15 ∈ smallKPlaces := by
  rw [mem_smallKPlaces_iff_under, v19DeltaRoot15_under_place]
  exact place_mem_smallRationalPlaces 19 (by norm_num) (by norm_num)

theorem v19DeltaRoot1_mem_smallKPlaces : v19DeltaRoot1 ∈ smallKPlaces := by
  rw [mem_smallKPlaces_iff_under, v19DeltaRoot1_under_place]
  exact place_mem_smallRationalPlaces 19 (by norm_num) (by norm_num)

#print axioms v19DeltaRoot15
#print axioms v19DeltaRoot1
#print axioms v19DeltaRoot15_mem_smallKPlaces
#print axioms v19DeltaRoot1_mem_smallKPlaces

end
end Elkies28.K28Evenness.Delta19SmallPrimes
