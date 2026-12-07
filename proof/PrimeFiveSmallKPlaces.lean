import SmallRamifiedEnumeration
import K28PrimeFive

/-!
# The genuine maximal-order fibre above five

The original generator `theta` has repeated-root model `1,1,3` modulo five, but
five divides its order index.  Consequently `K28RepeatedRoots` is not applicable
to that model.  This file uses the repaired generator `K28PrimeFive.eta`, whose
Kummer--Dedekind hypothesis is proved in `K28PrimeFive`, and constructs the
three genuine primes over five.  Their transported images lie over the rational
place five and hence are members of the actual `smallKPlaces` support.
-/

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module

namespace Elkies28.K28SmallRamifiedScout.PrimeFive

noncomputable section

open Elkies28.K28PrimeThree
open Elkies28.K28PrimeFive
open Elkies28.K28RepeatedLiteral
open Elkies28.LargeRamifiedFactorCover
open Elkies28.K28ActualKummerCharacter
open Elkies28.K28SmallRamifiedScout

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain Elkies28.FactorRingTransport.FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsFractionRing Elkies28.FactorRingTransport.FactorIntegers
    Elkies28.FactorRingTransport.FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

local instance : (Ideal.span {(5 : ℤ)}).IsMaximal :=
  Int.ideal_span_isMaximal_of_prime 5

/-- Integral lifts of the three distinct linear factors of `eta` modulo five. -/
def Qtwo : ℤ[X] := X + C 2
def Qthree : ℤ[X] := X + C 3
def Qfour : ℤ[X] := X + C 4

lemma Qtwo_map : Qtwo.map (Int.castRingHom (ZMod 5)) = X + C 2 := by
  simp [Qtwo, C_ofNat]

lemma Qthree_map : Qthree.map (Int.castRingHom (ZMod 5)) = X + C 3 := by
  simp [Qthree, C_ofNat]

lemma Qfour_map : Qfour.map (Int.castRingHom (ZMod 5)) = X + C 4 := by
  simp [Qfour, C_ofNat]

lemma Qtwo_mem : Qtwo.map (Int.castRingHom (ZMod 5)) ∈
    RingOfIntegers.monicFactorsMod eta 5 := by
  change Qtwo.map (Int.castRingHom (ZMod 5)) ∈
    (normalizedFactors ((minpoly ℤ eta).map (Int.castRingHom (ZMod 5)))).toFinset
  rw [minpoly_eta, normalizedFactors_q_map_five, Qtwo_map]
  simp [fiveFactors]

lemma Qthree_mem : Qthree.map (Int.castRingHom (ZMod 5)) ∈
    RingOfIntegers.monicFactorsMod eta 5 := by
  change Qthree.map (Int.castRingHom (ZMod 5)) ∈
    (normalizedFactors ((minpoly ℤ eta).map (Int.castRingHom (ZMod 5)))).toFinset
  rw [minpoly_eta, normalizedFactors_q_map_five, Qthree_map]
  simp [fiveFactors]

lemma Qfour_mem : Qfour.map (Int.castRingHom (ZMod 5)) ∈
    RingOfIntegers.monicFactorsMod eta 5 := by
  change Qfour.map (Int.castRingHom (ZMod 5)) ∈
    (normalizedFactors ((minpoly ℤ eta).map (Int.castRingHom (ZMod 5)))).toFinset
  rw [minpoly_eta, normalizedFactors_q_map_five, Qfour_map]
  simp [fiveFactors]

/-- The three actual maximal-order primes supplied by Kummer--Dedekind for eta. -/
noncomputable def primeTwo : (Ideal.span {(5 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  primesOverFiveEquiv.symm ⟨Qtwo.map (Int.castRingHom (ZMod 5)), Qtwo_mem⟩

noncomputable def primeThree : (Ideal.span {(5 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  primesOverFiveEquiv.symm ⟨Qthree.map (Int.castRingHom (ZMod 5)), Qthree_mem⟩

noncomputable def primeFour : (Ideal.span {(5 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  primesOverFiveEquiv.symm ⟨Qfour.map (Int.castRingHom (ZMod 5)), Qfour_mem⟩

noncomputable def vTwo : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := primeTwo.1
  isPrime := primeTwo.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) primeTwo.2

noncomputable def vThree : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := primeThree.1
  isPrime := primeThree.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) primeThree.2

noncomputable def vFour : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := primeFour.1
  isPrime := primeFour.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) primeFour.2

lemma vTwo_eq_span : vTwo.asIdeal = Ideal.span
    {(5 : 𝓞 K28Cubic.K), aeval eta Qtwo} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_five_dvd_exponent_eta Qtwo_mem

lemma vThree_eq_span : vThree.asIdeal = Ideal.span
    {(5 : 𝓞 K28Cubic.K), aeval eta Qthree} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_five_dvd_exponent_eta Qthree_mem

lemma vFour_eq_span : vFour.asIdeal = Ideal.span
    {(5 : 𝓞 K28Cubic.K), aeval eta Qfour} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_five_dvd_exponent_eta Qfour_mem

/-- The three explicit primes are over the rational place five after transport. -/
theorem ofK28_vTwo_under : (ofK28 vTwo).under (𝓞 ℚ) = place 5 (by norm_num) := by
  apply ofK28_under_place
  exact primeTwo.2

theorem ofK28_vThree_under : (ofK28 vThree).under (𝓞 ℚ) = place 5 (by norm_num) := by
  apply ofK28_under_place
  exact primeThree.2

theorem ofK28_vFour_under : (ofK28 vFour).under (𝓞 ℚ) = place 5 (by norm_num) := by
  apply ofK28_under_place
  exact primeFour.2

/-- Actual membership in the retained bad-place support, not merely a modular root list. -/
theorem vTwo_mem_smallKPlaces : vTwo ∈ smallKPlaces := by
  apply (mem_smallKPlaces_iff_natGenerator_under vTwo).2
  rw [ofK28_vTwo_under, natGenerator_place]
  norm_num

theorem vThree_mem_smallKPlaces : vThree ∈ smallKPlaces := by
  apply (mem_smallKPlaces_iff_natGenerator_under vThree).2
  rw [ofK28_vThree_under, natGenerator_place]
  norm_num

theorem vFour_mem_smallKPlaces : vFour ∈ smallKPlaces := by
  apply (mem_smallKPlaces_iff_natGenerator_under vFour).2
  rw [ofK28_vFour_under, natGenerator_place]
  norm_num

/-- The modular factors are pairwise distinct. -/
lemma two_ne_three_factor : (X + C 2 : (ZMod 5)[X]) ≠ X + C 3 := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  norm_num only [eval_add, eval_X, eval_C, zero_add] at h'
  exact (by decide : (2 : ZMod 5) ≠ 3) h'

lemma two_ne_four_factor : (X + C 2 : (ZMod 5)[X]) ≠ X + C 4 := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  norm_num only [eval_add, eval_X, eval_C, zero_add] at h'
  exact (by decide : (2 : ZMod 5) ≠ 4) h'

lemma three_ne_four_factor : (X + C 3 : (ZMod 5)[X]) ≠ X + C 4 := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  norm_num only [eval_add, eval_X, eval_C, zero_add] at h'
  exact (by decide : (3 : ZMod 5) ≠ 4) h'

lemma primeTwo_ne_primeThree : primeTwo ≠ primeThree := by
  intro h
  have h' := congrArg primesOverFiveEquiv h
  simp only [primeTwo, primeThree, Equiv.apply_symm_apply] at h'
  have hf := congrArg Subtype.val h'
  change Qtwo.map (Int.castRingHom (ZMod 5)) =
    Qthree.map (Int.castRingHom (ZMod 5)) at hf
  rw [Qtwo_map, Qthree_map] at hf
  exact two_ne_three_factor hf

lemma primeTwo_ne_primeFour : primeTwo ≠ primeFour := by
  intro h
  have h' := congrArg primesOverFiveEquiv h
  simp only [primeTwo, primeFour, Equiv.apply_symm_apply] at h'
  have hf := congrArg Subtype.val h'
  change Qtwo.map (Int.castRingHom (ZMod 5)) =
    Qfour.map (Int.castRingHom (ZMod 5)) at hf
  rw [Qtwo_map, Qfour_map] at hf
  exact two_ne_four_factor hf

lemma primeThree_ne_primeFour : primeThree ≠ primeFour := by
  intro h
  have h' := congrArg primesOverFiveEquiv h
  simp only [primeThree, primeFour, Equiv.apply_symm_apply] at h'
  have hf := congrArg Subtype.val h'
  change Qthree.map (Int.castRingHom (ZMod 5)) =
    Qfour.map (Int.castRingHom (ZMod 5)) at hf
  rw [Qthree_map, Qfour_map] at hf
  exact three_ne_four_factor hf

lemma vTwo_ne_vThree : vTwo ≠ vThree := by
  intro h
  apply primeTwo_ne_primeThree
  apply Subtype.ext
  exact congrArg HeightOneSpectrum.asIdeal h

lemma vTwo_ne_vFour : vTwo ≠ vFour := by
  intro h
  apply primeTwo_ne_primeFour
  apply Subtype.ext
  exact congrArg HeightOneSpectrum.asIdeal h

lemma vThree_ne_vFour : vThree ≠ vFour := by
  intro h
  apply primeThree_ne_primeFour
  apply Subtype.ext
  exact congrArg HeightOneSpectrum.asIdeal h

lemma primeTwo_ideal_ne_primeThree_ideal :
    (primeTwo.1 : Ideal (𝓞 K28Cubic.K)) ≠ primeThree.1 := by
  intro h
  exact primeTwo_ne_primeThree (Subtype.ext h)

lemma primeTwo_ideal_ne_primeFour_ideal :
    (primeTwo.1 : Ideal (𝓞 K28Cubic.K)) ≠ primeFour.1 := by
  intro h
  exact primeTwo_ne_primeFour (Subtype.ext h)

lemma primeThree_ideal_ne_primeFour_ideal :
    (primeThree.1 : Ideal (𝓞 K28Cubic.K)) ≠ primeFour.1 := by
  intro h
  exact primeThree_ne_primeFour (Subtype.ext h)

/-- The displayed primes exhaust the genuine maximal-order fibre over five. -/
theorem primesOverFive_eq_triple :
    ((Ideal.span {(5 : ℤ)}).primesOver (𝓞 K28Cubic.K) : Set (Ideal (𝓞 K28Cubic.K))) =
      {primeTwo.1, primeThree.1, primeFour.1} := by
  have hcard : ({primeTwo.1, primeThree.1, primeFour.1} :
      Set (Ideal (𝓞 K28Cubic.K))).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨primeTwo.1, primeThree.1, primeFour.1,
      primeTwo_ideal_ne_primeThree_ideal, primeTwo_ideal_ne_primeFour_ideal,
      primeThree_ideal_ne_primeFour_ideal, rfl⟩
  symm
  apply Set.eq_of_subset_of_ncard_le
  · intro P hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl | rfl
    · exact primeTwo.2
    · exact primeThree.2
    · exact primeFour.2
  · rw [← Nat.card_coe_set_eq, card_primesOver_five, hcard]
  · exact IsDedekindDomain.primesOver_finite (Ideal.span {(5 : ℤ)}) (𝓞 K28Cubic.K)

/-- Scope certificate: the repeated-root formula describes the original order only. -/
theorem theta_repeated_root_one_model :
    K28Cubic.h.map (Int.castRingHom (ZMod 5)) =
      (K28RepeatedRoots.repeatedFactors (1 : ZMod 5)).prod := by
  apply K28RepeatedRoots.h_map_repeated <;> decide

#print axioms Elkies28.K28SmallRamifiedScout.PrimeFive.Qtwo_mem
#print axioms Elkies28.K28SmallRamifiedScout.PrimeFive.Qthree_mem
#print axioms Elkies28.K28SmallRamifiedScout.PrimeFive.Qfour_mem
#print axioms Elkies28.K28SmallRamifiedScout.PrimeFive.vTwo_eq_span
#print axioms Elkies28.K28SmallRamifiedScout.PrimeFive.vThree_eq_span
#print axioms Elkies28.K28SmallRamifiedScout.PrimeFive.vFour_eq_span
#print axioms Elkies28.K28SmallRamifiedScout.PrimeFive.ofK28_vTwo_under
#print axioms Elkies28.K28SmallRamifiedScout.PrimeFive.ofK28_vThree_under
#print axioms Elkies28.K28SmallRamifiedScout.PrimeFive.ofK28_vFour_under
#print axioms Elkies28.K28SmallRamifiedScout.PrimeFive.vTwo_mem_smallKPlaces
#print axioms Elkies28.K28SmallRamifiedScout.PrimeFive.vThree_mem_smallKPlaces
#print axioms Elkies28.K28SmallRamifiedScout.PrimeFive.vFour_mem_smallKPlaces
#print axioms Elkies28.K28SmallRamifiedScout.PrimeFive.vTwo_ne_vThree
#print axioms Elkies28.K28SmallRamifiedScout.PrimeFive.vTwo_ne_vFour
#print axioms Elkies28.K28SmallRamifiedScout.PrimeFive.vThree_ne_vFour
#print axioms Elkies28.K28SmallRamifiedScout.PrimeFive.primesOverFive_eq_triple
#print axioms Elkies28.K28SmallRamifiedScout.PrimeFive.theta_repeated_root_one_model

end

end Elkies28.K28SmallRamifiedScout.PrimeFive
