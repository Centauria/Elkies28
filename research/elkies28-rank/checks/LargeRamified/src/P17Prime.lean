import IntermediateFibres
import K28PrimeThree
import K28SmallPlaceOdd
import K28SmallRationalEnumeration
import K28LargeRamifiedFactorCover
import DeltaTransport

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open Elkies28.K28PrimeThree
open Elkies28.IntermediatePrimes
namespace Elkies28.ValuationCompleteness.Delta17
noncomputable section

local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

open Elkies28.LargeRamifiedFactorCover
open Elkies28.FactorRingTransport Elkies28.LargeRamifiedFactorCover
open Elkies28.K28ActualKummerCharacter Elkies28.K28SmallRamifiedScout
local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩
local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor
local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor


def deltaRoot8 : ZMod 17 := 8

def deltaQ8 : ℤ[X] := X - C 8

lemma deltaQ8_map : deltaQ8.map (Int.castRingHom (ZMod 17)) = X - C deltaRoot8 := by
  simp only [deltaQ8, map_sub, map_X, map_C]
  norm_num [deltaRoot8, Polynomial.C_ofNat]

lemma delta_hroot8 : (deltaPoly.map (Int.castRingHom (ZMod 17))).IsRoot deltaRoot8 := by
  simp [Polynomial.IsRoot, deltaPoly, deltaA, deltaB, deltaC, deltaRoot8]
  decide

lemma deltaQ8_mem : deltaQ8.map (Int.castRingHom (ZMod 17)) ∈
    RingOfIntegers.monicFactorsMod delta 17 := by
  rw [deltaQ8_map, RingOfIntegers.mem_monicFactorsMod_iff, minpoly_delta]
  exact ⟨irreducible_X_sub_C _, monic_X_sub_C _, dvd_iff_isRoot.mpr delta_hroot8⟩

def deltaPrime8 : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  let P := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_seventeen_dvd_exponent_delta).symm
    ⟨deltaQ8.map (Int.castRingHom (ZMod 17)), deltaQ8_mem⟩
  ⟨P, P.prop.1, Ideal.ne_bot_of_mem_primesOver
    (p := Ideal.span {(17 : ℤ)}) (by simp [NeZero.ne (17 : ℕ)]) P.prop⟩

lemma deltaPrime8_asIdeal : deltaPrime8.asIdeal =
    Ideal.span {(17 : 𝓞 K28Cubic.K), delta - (8 : 𝓞 K28Cubic.K)} := by
  let P := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_seventeen_dvd_exponent_delta).symm
    ⟨deltaQ8.map (Int.castRingHom (ZMod 17)), deltaQ8_mem⟩
  change P.1 = Ideal.span {(17 : 𝓞 K28Cubic.K), delta - (8 : 𝓞 K28Cubic.K)}
  rw [NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_seventeen_dvd_exponent_delta deltaQ8_mem]
  congr 1
  simp [deltaQ8, aeval_def, eval₂_at_apply]

local instance : deltaPrime8.asIdeal.LiesOver (Ideal.span {(17 : ℤ)}) := by
  let P := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_seventeen_dvd_exponent_delta).symm
    ⟨deltaQ8.map (Int.castRingHom (ZMod 17)), deltaQ8_mem⟩
  change P.1.LiesOver _
  exact P.2.2

lemma deltaPrime8_ramification : deltaPrime8.asIdeal.ramificationIdx ℤ = 1 := by
  let P := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_seventeen_dvd_exponent_delta).symm
    ⟨deltaQ8.map (Int.castRingHom (ZMod 17)), deltaQ8_mem⟩
  change P.1.ramificationIdx ℤ = 1
  have h := NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_seventeen_dvd_exponent_delta deltaQ8_mem
  have h' : P.1.ramificationIdx ℤ =
      multiplicity (X - C deltaRoot8) (deltaPoly.map (Int.castRingHom (ZMod 17))) := by
    simpa [P, minpoly_delta, deltaQ8_map] using h
  rw [h']
  have hp : deltaPoly.map (Int.castRingHom (ZMod 17)) ≠ 0 := by
    rw [← minpoly_delta]
    exact (Polynomial.Monic.map (Int.castRingHom (ZMod 17))
      (minpoly.monic (A := ℤ) (x := delta) (RingOfIntegers.isIntegral delta))).ne_zero
  have hm : multiplicity (X - C deltaRoot8) (deltaPoly.map (Int.castRingHom (ZMod 17))) =
      (deltaPoly.map (Int.castRingHom (ZMod 17))).rootMultiplicity deltaRoot8 := by
    rw [Polynomial.rootMultiplicity_eq_multiplicity, if_neg hp]
  rw [hm, deltaPoly_map_seventeen]
  simp only [seventeenFactors, Multiset.prod_cons, Multiset.prod_zero, mul_one]
  have hnz4 : (X + C 4 : (ZMod 17)[X]) ≠ 0 := by
    intro h
    have hc := congrArg (fun p : (ZMod 17)[X] => p.coeff 1) h
    norm_num [Polynomial.coeff_add] at hc
  have hnz9 : (X + C 9 : (ZMod 17)[X]) ≠ 0 := by
    intro h
    have hc := congrArg (fun p : (ZMod 17)[X] => p.coeff 1) h
    norm_num [Polynomial.coeff_add] at hc
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hnz4 (mul_ne_zero hnz4 hnz9)),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hnz4 hnz9)]
  have h4 : (X + C 4 : (ZMod 17)[X]) = X - C 13 := by
    have hc : (4 : ZMod 17) = - (13 : ZMod 17) := by decide
    rw [hc]
    simp [map_neg, sub_eq_add_neg]
  have h9 : (X + C 9 : (ZMod 17)[X]) = X - C deltaRoot8 := by
    have hc : (9 : ZMod 17) = -deltaRoot8 := by decide
    rw [hc]
    simp [map_neg, sub_eq_add_neg]
  rw [h4, h9]
  simp only [Polynomial.rootMultiplicity_X_sub_C]
  have hne : deltaRoot8 ≠ (13 : ZMod 17) := by decide
  simp [hne]

lemma deltaPrime8_inertia : deltaPrime8.asIdeal.inertiaDeg ℤ = 1 := by
  let P := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_seventeen_dvd_exponent_delta).symm
    ⟨deltaQ8.map (Int.castRingHom (ZMod 17)), deltaQ8_mem⟩
  change P.1.inertiaDeg ℤ = 1
  have h := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_seventeen_dvd_exponent_delta deltaQ8_mem
  have h' : P.1.inertiaDeg ℤ = (deltaQ8.map (Int.castRingHom (ZMod 17))).natDegree := by
    simpa [P] using h
  rw [h', deltaQ8_map]
  simpa [deltaRoot8] using (Polynomial.natDegree_X_sub_C (8 : ZMod 17))

lemma deltaPrime8_under :
    (ofK28 deltaPrime8).under (𝓞 ℚ) =
      Elkies28.K28RepeatedLiteral.place 17 (by norm_num) := by
  let P := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_seventeen_dvd_exponent_delta).symm
    ⟨deltaQ8.map (Int.castRingHom (ZMod 17)), deltaQ8_mem⟩
  have hprimes : deltaPrime8.asIdeal ∈
      (Ideal.span {(17 : ℤ)}).primesOver (𝓞 K28Cubic.K) := by
    change P.1 ∈ _
    exact P.2
  exact ofK28_under_place 17 (by norm_num) deltaPrime8 hprimes

lemma deltaPrime8_mem_smallKPlaces : deltaPrime8 ∈ smallKPlaces := by
  apply (mem_smallKPlaces_iff_under _).mpr
  rw [deltaPrime8_under]
  exact place_mem_smallRationalPlaces 17 (by norm_num) (by norm_num)

def deltaRoot13 : ZMod 17 := 13

def deltaQ13 : ℤ[X] := X - C 13

lemma deltaQ13_map : deltaQ13.map (Int.castRingHom (ZMod 17)) = X - C deltaRoot13 := by
  simp only [deltaQ13, map_sub, map_X, map_C]
  norm_num [deltaRoot13, Polynomial.C_ofNat]

lemma delta_hroot13 : (deltaPoly.map (Int.castRingHom (ZMod 17))).IsRoot deltaRoot13 := by
  simp [Polynomial.IsRoot, deltaPoly, deltaA, deltaB, deltaC, deltaRoot13]
  decide

lemma deltaQ13_mem : deltaQ13.map (Int.castRingHom (ZMod 17)) ∈
    RingOfIntegers.monicFactorsMod delta 17 := by
  rw [deltaQ13_map, RingOfIntegers.mem_monicFactorsMod_iff, minpoly_delta]
  exact ⟨irreducible_X_sub_C _, monic_X_sub_C _, dvd_iff_isRoot.mpr delta_hroot13⟩

def deltaPrime13 : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  let P := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_seventeen_dvd_exponent_delta).symm
    ⟨deltaQ13.map (Int.castRingHom (ZMod 17)), deltaQ13_mem⟩
  ⟨P, P.prop.1, Ideal.ne_bot_of_mem_primesOver
    (p := Ideal.span {(17 : ℤ)}) (by simp [NeZero.ne (17 : ℕ)]) P.prop⟩

lemma deltaPrime13_asIdeal : deltaPrime13.asIdeal =
    Ideal.span {(17 : 𝓞 K28Cubic.K), delta - (13 : 𝓞 K28Cubic.K)} := by
  let P := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_seventeen_dvd_exponent_delta).symm
    ⟨deltaQ13.map (Int.castRingHom (ZMod 17)), deltaQ13_mem⟩
  change P.1 = Ideal.span {(17 : 𝓞 K28Cubic.K), delta - (13 : 𝓞 K28Cubic.K)}
  rw [NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_seventeen_dvd_exponent_delta deltaQ13_mem]
  congr 1
  simp [deltaQ13, aeval_def, eval₂_at_apply]

local instance : deltaPrime13.asIdeal.LiesOver (Ideal.span {(17 : ℤ)}) := by
  let P := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_seventeen_dvd_exponent_delta).symm
    ⟨deltaQ13.map (Int.castRingHom (ZMod 17)), deltaQ13_mem⟩
  change P.1.LiesOver _
  exact P.2.2

lemma deltaPrime13_ramification : deltaPrime13.asIdeal.ramificationIdx ℤ = 2 := by
  let P := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_seventeen_dvd_exponent_delta).symm
    ⟨deltaQ13.map (Int.castRingHom (ZMod 17)), deltaQ13_mem⟩
  change P.1.ramificationIdx ℤ = 2
  have h := NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_seventeen_dvd_exponent_delta deltaQ13_mem
  have h' : P.1.ramificationIdx ℤ =
      multiplicity (X - C deltaRoot13) (deltaPoly.map (Int.castRingHom (ZMod 17))) := by
    simpa [P, minpoly_delta, deltaQ13_map] using h
  rw [h']
  have hp : deltaPoly.map (Int.castRingHom (ZMod 17)) ≠ 0 := by
    rw [← minpoly_delta]
    exact (Polynomial.Monic.map (Int.castRingHom (ZMod 17))
      (minpoly.monic (A := ℤ) (x := delta) (RingOfIntegers.isIntegral delta))).ne_zero
  have hm : multiplicity (X - C deltaRoot13) (deltaPoly.map (Int.castRingHom (ZMod 17))) =
      (deltaPoly.map (Int.castRingHom (ZMod 17))).rootMultiplicity deltaRoot13 := by
    rw [Polynomial.rootMultiplicity_eq_multiplicity, if_neg hp]
  rw [hm, deltaPoly_map_seventeen]
  simp only [seventeenFactors, Multiset.prod_cons, Multiset.prod_zero, mul_one]
  have hnz4 : (X + C 4 : (ZMod 17)[X]) ≠ 0 := by
    intro h
    have hc := congrArg (fun p : (ZMod 17)[X] => p.coeff 1) h
    norm_num [Polynomial.coeff_add] at hc
  have hnz9 : (X + C 9 : (ZMod 17)[X]) ≠ 0 := by
    intro h
    have hc := congrArg (fun p : (ZMod 17)[X] => p.coeff 1) h
    norm_num [Polynomial.coeff_add] at hc
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hnz4 (mul_ne_zero hnz4 hnz9)),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hnz4 hnz9)]
  have h4 : (X + C 4 : (ZMod 17)[X]) = X - C deltaRoot13 := by
    have hc : (4 : ZMod 17) = -deltaRoot13 := by decide
    rw [hc]
    simp [map_neg, sub_eq_add_neg]
  have h9 : (X + C 9 : (ZMod 17)[X]) = X - C (8 : ZMod 17) := by
    have hc : (9 : ZMod 17) = -(8 : ZMod 17) := by decide
    rw [hc]
    simp [map_neg, sub_eq_add_neg]
  rw [h4, h9]
  simp only [Polynomial.rootMultiplicity_X_sub_C]
  have hne : deltaRoot13 ≠ (8 : ZMod 17) := by change (13 : ZMod 17) ≠ 8; decide
  simp [deltaRoot13, show (13 : ZMod 17) ≠ 8 by decide]

lemma deltaPrime13_inertia : deltaPrime13.asIdeal.inertiaDeg ℤ = 1 := by
  let P := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_seventeen_dvd_exponent_delta).symm
    ⟨deltaQ13.map (Int.castRingHom (ZMod 17)), deltaQ13_mem⟩
  change P.1.inertiaDeg ℤ = 1
  have h := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_seventeen_dvd_exponent_delta deltaQ13_mem
  have h' : P.1.inertiaDeg ℤ = (deltaQ13.map (Int.castRingHom (ZMod 17))).natDegree := by
    simpa [P] using h
  rw [h', deltaQ13_map]
  simpa [deltaRoot13] using (Polynomial.natDegree_X_sub_C (13 : ZMod 17))

lemma deltaPrime13_under :
    (ofK28 deltaPrime13).under (𝓞 ℚ) =
      Elkies28.K28RepeatedLiteral.place 17 (by norm_num) := by
  let P := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_seventeen_dvd_exponent_delta).symm
    ⟨deltaQ13.map (Int.castRingHom (ZMod 17)), deltaQ13_mem⟩
  have hprimes : deltaPrime13.asIdeal ∈
      (Ideal.span {(17 : ℤ)}).primesOver (𝓞 K28Cubic.K) := by
    change P.1 ∈ _
    exact P.2
  exact ofK28_under_place 17 (by norm_num) deltaPrime13 hprimes

lemma deltaPrime13_mem_smallKPlaces : deltaPrime13 ∈ smallKPlaces := by
  apply (mem_smallKPlaces_iff_under _).mpr
  rw [deltaPrime13_under]
  exact place_mem_smallRationalPlaces 17 (by norm_num) (by norm_num)


#print axioms delta_transport
#print axioms delta_hroot8
#print axioms deltaPrime8_asIdeal
#print axioms deltaPrime8_ramification
#print axioms deltaPrime8_inertia
#print axioms deltaPrime8_under
#print axioms deltaPrime8_mem_smallKPlaces
#print axioms delta_hroot13
#print axioms deltaPrime13_asIdeal
#print axioms deltaPrime13_ramification
#print axioms deltaPrime13_inertia
#print axioms deltaPrime13_under
#print axioms deltaPrime13_mem_smallKPlaces

end
end Elkies28.ValuationCompleteness.Delta17
