import IntermediatePolynomial

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.IntermediatePrimes

noncomputable section

local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-- The two distinct monic irreducible factors modulo `17`, with the first one
occurring twice in the polynomial. -/
def seventeenFactors : Multiset ((ZMod 17)[X]) :=
  (X + C 4) ::ₘ (X + C 4) ::ₘ (X + C 9) ::ₘ 0

 theorem deltaPoly_map_seventeen :
    deltaPoly.map (Int.castRingHom (ZMod 17)) = seventeenFactors.prod := by
  change deltaPoly.map (Int.castRingHom (ZMod 17)) =
    (X + C 4) * ((X + C 4) * ((X + C 9) * 1))
  simp only [deltaPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 17) deltaB = 0 from by decide,
    show Int.castRingHom (ZMod 17) deltaA = 3 from by decide,
    show Int.castRingHom (ZMod 17) deltaC = 8 from by decide]
  simp only [C_0, C_1, zero_mul, add_zero, mul_one]
  simpa only [mul_one] using Elkies28.IntermediatePrimes.delta_mod_seventeen_factor

 theorem normalizedFactors_deltaPoly_seventeen :
    normalizedFactors (deltaPoly.map (Int.castRingHom (ZMod 17))) = seventeenFactors := by
  have hi : ∀ q ∈ seventeenFactors, Irreducible q := by
    intro q hq
    simp only [seventeenFactors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first
      | simpa only [sub_eq_add_neg, C_neg, neg_neg] using
          (irreducible_X_sub_C (-4 : ZMod 17))
      | simpa only [sub_eq_add_neg, C_neg, neg_neg] using
          (irreducible_X_sub_C (-9 : ZMod 17))
  rw [deltaPoly_map_seventeen, normalizedFactors_prod_eq seventeenFactors hi]
  simp only [seventeenFactors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_add_C (4 : ZMod 17)).normalize_eq_self,
    (monic_X_add_C (9 : ZMod 17)).normalize_eq_self]

/-- The two distinct monic irreducible factors modulo `19`, with the second one
occurring twice in the polynomial. -/
def nineteenFactors : Multiset ((ZMod 19)[X]) :=
  (X + C 4) ::ₘ (X + C 18) ::ₘ (X + C 18) ::ₘ 0

 theorem deltaPoly_map_nineteen :
    deltaPoly.map (Int.castRingHom (ZMod 19)) = nineteenFactors.prod := by
  change deltaPoly.map (Int.castRingHom (ZMod 19)) =
    (X + C 4) * ((X + C 18) * ((X + C 18) * 1))
  simp only [deltaPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 19) deltaB = 2 from by decide,
    show Int.castRingHom (ZMod 19) deltaA = 12 from by decide,
    show Int.castRingHom (ZMod 19) deltaC = 4 from by decide]
  exact Elkies28.IntermediatePrimes.delta_mod_nineteen_factor

 theorem normalizedFactors_deltaPoly_nineteen :
    normalizedFactors (deltaPoly.map (Int.castRingHom (ZMod 19))) = nineteenFactors := by
  have hi : ∀ q ∈ nineteenFactors, Irreducible q := by
    intro q hq
    simp only [nineteenFactors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first
      | simpa only [sub_eq_add_neg, C_neg, neg_neg] using
          (irreducible_X_sub_C (-4 : ZMod 19))
      | simpa only [sub_eq_add_neg, C_neg, neg_neg] using
          (irreducible_X_sub_C (-18 : ZMod 19))
  rw [deltaPoly_map_nineteen, normalizedFactors_prod_eq nineteenFactors hi]
  simp only [nineteenFactors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_add_C (4 : ZMod 19)).normalize_eq_self,
    (monic_X_add_C (18 : ZMod 19)).normalize_eq_self]


noncomputable def primesOverSeventeenEquiv :
    (Ideal.span {(17 : ℤ)}).primesOver (𝓞 K28Cubic.K) ≃
      RingOfIntegers.monicFactorsMod delta 17 :=
  NumberField.Ideal.primesOverSpanEquivMonicFactorsMod not_seventeen_dvd_exponent_delta

noncomputable def primesOverNineteenEquiv :
    (Ideal.span {(19 : ℤ)}).primesOver (𝓞 K28Cubic.K) ≃
      RingOfIntegers.monicFactorsMod delta 19 :=
  NumberField.Ideal.primesOverSpanEquivMonicFactorsMod not_nineteen_dvd_exponent_delta

 theorem card_primesOver_seventeen :
    Nat.card ((Ideal.span {(17 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2 := by
  rw [Nat.card_congr primesOverSeventeenEquiv, Nat.card_eq_fintype_card, Fintype.card_coe]
  change (normalizedFactors
    ((minpoly ℤ delta).map (Int.castRingHom (ZMod 17)))).toFinset.card = 2
  rw [minpoly_delta, normalizedFactors_deltaPoly_seventeen]
  have hne : (X + C 4 : (ZMod 17)[X]) ≠ X + C 9 := by
    intro h
    have h' := congrArg (Polynomial.eval 0) h
    norm_num only [eval_add, eval_X, eval_C, zero_add] at h'
    exact (by decide : (4 : ZMod 17) ≠ 9) h'
  simp [seventeenFactors, hne]

#print axioms Elkies28.IntermediatePrimes.card_primesOver_seventeen

 theorem card_primesOver_nineteen :
    Nat.card ((Ideal.span {(19 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2 := by
  rw [Nat.card_congr primesOverNineteenEquiv, Nat.card_eq_fintype_card, Fintype.card_coe]
  change (normalizedFactors
    ((minpoly ℤ delta).map (Int.castRingHom (ZMod 19)))).toFinset.card = 2
  rw [minpoly_delta, normalizedFactors_deltaPoly_nineteen]
  have hne : (X + C 4 : (ZMod 19)[X]) ≠ X + C 18 := by
    intro h
    have h' := congrArg (Polynomial.eval 0) h
    norm_num only [eval_add, eval_X, eval_C, zero_add] at h'
    exact (by decide : (4 : ZMod 19) ≠ 18) h'
  simp [nineteenFactors, hne]

#print axioms Elkies28.IntermediatePrimes.card_primesOver_seventeen
#print axioms Elkies28.IntermediatePrimes.card_primesOver_nineteen
#print axioms Elkies28.IntermediatePrimes.not_seventeen_dvd_exponent_delta
#print axioms Elkies28.IntermediatePrimes.not_nineteen_dvd_exponent_delta
#print axioms Elkies28.IntermediatePrimes.norm_delta_derivative_int
#print axioms Elkies28.IntermediatePrimes.minpoly_delta
#print axioms Elkies28.IntermediatePrimes.delta_generates

end
end Elkies28.IntermediatePrimes
