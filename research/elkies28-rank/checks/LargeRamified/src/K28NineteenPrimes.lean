import Delta19SmallPrimes

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28Nineteen

noncomputable section

open Elkies28.K28PrimeThree Elkies28.IntermediatePrimes
open Elkies28.K28Evenness.Delta19SmallPrimes

abbrev R := 𝓞 K28Cubic.K

local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : (Ideal.span {(19 : ℤ)}).IsMaximal :=
  Int.ideal_span_isMaximal_of_prime 19

noncomputable def simpleOver : (Ideal.span {(19 : ℤ)}).primesOver R :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_nineteen_dvd_exponent_delta).symm
      ⟨q15.map (Int.castRingHom (ZMod 19)), q15_mem⟩

noncomputable def ramifiedOver : (Ideal.span {(19 : ℤ)}).primesOver R :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_nineteen_dvd_exponent_delta).symm
      ⟨q1.map (Int.castRingHom (ZMod 19)), q1_mem⟩

abbrev simple : HeightOneSpectrum R := v19DeltaRoot15
abbrev ramified : HeightOneSpectrum R := v19DeltaRoot1

lemma simple_asIdeal : simple.asIdeal = simpleOver.1 := rfl
lemma ramified_asIdeal : ramified.asIdeal = ramifiedOver.1 := rfl

lemma simple_mem : simple.asIdeal ∈ (Ideal.span {(19 : ℤ)}).primesOver R := by
  rw [simple_asIdeal]
  exact simpleOver.2

lemma ramified_mem : ramified.asIdeal ∈ (Ideal.span {(19 : ℤ)}).primesOver R := by
  rw [ramified_asIdeal]
  exact ramifiedOver.2

lemma simple_liesOver : simple.asIdeal.LiesOver (Ideal.span {(19 : ℤ)}) := by
  rw [simple_asIdeal]
  exact simpleOver.2.2

lemma ramified_liesOver : ramified.asIdeal.LiesOver (Ideal.span {(19 : ℤ)}) := by
  rw [ramified_asIdeal]
  exact ramifiedOver.2.2

lemma q15_map : q15.map (Int.castRingHom (ZMod 19)) = X + C 4 := by
  simp [q15, map_ofNat]

lemma q1_map : q1.map (Int.castRingHom (ZMod 19)) = X + C 18 := by
  simp [q1, map_ofNat]

lemma factors_distinct : (X + C 4 : (ZMod 19)[X]) ≠ X + C 18 := by
  intro h
  have h0 := congrArg (Polynomial.eval 0) h
  norm_num only [eval_add, eval_X, eval_C, zero_add] at h0
  exact (by decide : (4 : ZMod 19) ≠ 18) h0

lemma delta_map_ne_zero : deltaPoly.map (Int.castRingHom (ZMod 19)) ≠ 0 :=
  (deltaPoly_monic.map _).ne_zero

lemma simple_ramification : simple.asIdeal.ramificationIdx ℤ = 1 := by
  rw [simple_asIdeal]
  change ((simpleOver.1 : Ideal R)).ramificationIdx ℤ = 1
  dsimp only [simpleOver]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_nineteen_dvd_exponent_delta q15_mem, minpoly_delta, q15_map,
    multiplicity_eq_count_normalizedFactors (by
      simpa only [sub_eq_add_neg, C_neg, neg_neg] using
        (irreducible_X_sub_C (-4 : ZMod 19))),
    normalizedFactors_deltaPoly_nineteen,
    (monic_X_add_C (4 : ZMod 19)).normalize_eq_self]
  simp [nineteenFactors, factors_distinct, factors_distinct.symm,
    (monic_X_add_C _).normalize_eq_self]
  decide

lemma ramified_ramification : ramified.asIdeal.ramificationIdx ℤ = 2 := by
  rw [ramified_asIdeal]
  change ((ramifiedOver.1 : Ideal R)).ramificationIdx ℤ = 2
  dsimp only [ramifiedOver]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_nineteen_dvd_exponent_delta q1_mem, minpoly_delta, q1_map,
    multiplicity_eq_count_normalizedFactors (by
      simpa only [sub_eq_add_neg, C_neg, neg_neg] using
        (irreducible_X_sub_C (-18 : ZMod 19))),
    normalizedFactors_deltaPoly_nineteen,
    (monic_X_add_C (18 : ZMod 19)).normalize_eq_self]
  simp [nineteenFactors, factors_distinct, factors_distinct.symm,
    (monic_X_add_C _).normalize_eq_self]

lemma primes_ne : ramified.asIdeal ≠ simple.asIdeal := by
  intro h
  have he := congrArg (fun I : Ideal R => I.ramificationIdx ℤ) h
  rw [ramified_ramification, simple_ramification] at he
  omega

lemma primesOver_eq_pair : (Ideal.span {(19 : ℤ)}).primesOver R =
    {ramified.asIdeal, simple.asIdeal} := by
  have hcard : ((Ideal.span {(19 : ℤ)}).primesOver R).ncard = 2 := by
    rw [← Nat.card_coe_set_eq]
    exact card_primesOver_nineteen
  symm
  apply Set.eq_of_subset_of_ncard_le
  · intro P hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl
    · exact ramified_mem
    · exact simple_mem
  · rw [hcard, Set.ncard_pair primes_ne]
  · exact IsDedekindDomain.primesOver_finite _ _

#print axioms simple_ramification
#print axioms ramified_ramification
#print axioms primesOver_eq_pair

end
end Elkies28.K28Nineteen
