import ExponentDiscriminant
import PrattCertificates

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module

namespace Elkies28.K28RepeatedRoots

noncomputable section

open Elkies28.K28PrimeThree Elkies28.ExponentDiscriminant

/-- The multiset of linear factors attached to a double root `r` of a cubic
whose remaining root is `-2r`. -/
def repeatedFactors {p : ℕ} (r : ZMod p) : Multiset ((ZMod p)[X]) :=
  (X - C r) ::ₘ (X - C r) ::ₘ (X + C (2 * r)) ::ₘ 0

theorem h_map_repeated {p : ℕ} (r : ZMod p)
    (hA : Int.castRingHom (ZMod p) K28Cubic.cubA = -3 * r ^ 2)
    (hC : Int.castRingHom (ZMod p) K28Cubic.cubC = 2 * r ^ 3) :
    K28Cubic.h.map (Int.castRingHom (ZMod p)) = (repeatedFactors r).prod := by
  change K28Cubic.h.map (Int.castRingHom (ZMod p)) =
    (X - C r) * ((X - C r) * ((X + C (2 * r)) * 1))
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, hA, hC]
  simp only [map_neg, map_mul, map_pow, C_ofNat]
  ring

theorem normalizedFactors_h_map_repeated {p : ℕ} [Fact p.Prime] (r : ZMod p)
    (hA : Int.castRingHom (ZMod p) K28Cubic.cubA = -3 * r ^ 2)
    (hC : Int.castRingHom (ZMod p) K28Cubic.cubC = 2 * r ^ 3) :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod p))) = repeatedFactors r := by
  have hi : ∀ q ∈ repeatedFactors r, Irreducible q := by
    intro q hq
    simp only [repeatedFactors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact irreducible_X_sub_C r
    · exact irreducible_X_sub_C r
    · simpa only [sub_eq_add_neg, C_neg, neg_neg] using
        (irreducible_X_sub_C (-(2 * r)))
  rw [h_map_repeated r hA hC, normalizedFactors_prod_eq (repeatedFactors r) hi]
  simp only [repeatedFactors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_sub_C r).normalize_eq_self,
    (monic_X_add_C (2 * r)).normalize_eq_self]

/-- Actual K28 fibre above a prime with the verified repeated-root model. The
prime-ideal count is two even though the factor multiset has three entries:
Kummer--Dedekind removes repetitions by taking its underlying finset. -/
theorem card_primesOver_two {p : ℕ} [Fact p.Prime] (r : ZMod p)
    (hA : Int.castRingHom (ZMod p) K28Cubic.cubA = -3 * r ^ 2)
    (hC : Int.castRingHom (ZMod p) K28Cubic.cubC = 2 * r ^ 3)
    (hr : (3 : ZMod p) * r ≠ 0)
    (hexp : ¬ p ∣ RingOfIntegers.exponent theta) :
    Nat.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2 := by
  have hne : (X - C r : (ZMod p)[X]) ≠ X + C (2 * r) := by
    intro h
    have h' := congrArg (Polynomial.eval 0) h
    simp only [eval_sub, eval_X, eval_C, zero_sub, eval_add, zero_add] at h'
    apply hr
    linear_combination -h'
  have hfin : (repeatedFactors r).toFinset = {X - C r, X + C (2 * r)} := by
    simp [repeatedFactors]
  rw [Nat.card_congr (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp),
    Nat.card_eq_fintype_card, Fintype.card_coe]
  change (normalizedFactors
    ((minpoly ℤ theta).map (Int.castRingHom (ZMod p)))).toFinset.card = 2
  rw [minpoly_theta, normalizedFactors_h_map_repeated r hA hC, hfin,
    Finset.card_pair hne]

#print axioms Elkies28.K28RepeatedRoots.card_primesOver_two


/-- Exact scope control: the square-free discriminant criterion does not apply
at `17`, whose square divides the derivative norm. -/
theorem seventeen_sq_dvd_derivative :
    (17 : ℤ) ^ 2 ∣ 4 * K28Cubic.cubA ^ 3 + 27 * K28Cubic.cubC ^ 2 := by
  norm_num [K28Cubic.cubA, K28Cubic.cubC]

/-- Exact scope control at `19`; no unsupported coprimality is inferred from
its two modular roots. -/
theorem nineteen_sq_dvd_derivative :
    (19 : ℤ) ^ 2 ∣ 4 * K28Cubic.cubA ^ 3 + 27 * K28Cubic.cubC ^ 2 := by
  norm_num [K28Cubic.cubA, K28Cubic.cubC]

#print axioms Elkies28.K28RepeatedRoots.seventeen_sq_dvd_derivative
#print axioms Elkies28.K28RepeatedRoots.nineteen_sq_dvd_derivative

namespace Big48463

local instance : Fact (Nat.Prime 48463) := ⟨by norm_num⟩

theorem not_dvd_exponent : ¬ 48463 ∣ RingOfIntegers.exponent theta := by
  apply not_dvd_exponent_K28_of_not_sq_dvd
  norm_num [K28Cubic.cubA, K28Cubic.cubC]

theorem card_primesOver :
    Nat.card ((Ideal.span {(48463 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2 := by
  apply card_primesOver_two (r := (5956 : ZMod 48463)) (by decide) (by decide) (by decide)
  exact not_dvd_exponent

#print axioms Elkies28.K28RepeatedRoots.Big48463.not_dvd_exponent
#print axioms Elkies28.K28RepeatedRoots.Big48463.card_primesOver

end Big48463

namespace Big20650099

local instance : Fact (Nat.Prime 20650099) := ⟨by norm_num⟩

theorem not_dvd_exponent : ¬ 20650099 ∣ RingOfIntegers.exponent theta := by
  apply not_dvd_exponent_K28_of_not_sq_dvd
  norm_num [K28Cubic.cubA, K28Cubic.cubC]

theorem card_primesOver :
    Nat.card ((Ideal.span {(20650099 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2 := by
  apply card_primesOver_two (r := (3215712 : ZMod 20650099))
    (by decide) (by decide) (by decide)
  exact not_dvd_exponent

#print axioms Elkies28.K28RepeatedRoots.Big20650099.not_dvd_exponent
#print axioms Elkies28.K28RepeatedRoots.Big20650099.card_primesOver

end Big20650099

namespace BigP1

local instance : Fact (Nat.Prime ElkiesBK.P1) := ⟨Elkies28.Pratt.prime_P1⟩

theorem not_dvd_exponent : ¬ ElkiesBK.P1 ∣ RingOfIntegers.exponent theta := by
  apply not_dvd_exponent_K28_of_not_sq_dvd
  norm_num [K28Cubic.cubA, K28Cubic.cubC, ElkiesBK.P1]

theorem card_primesOver :
    Nat.card ((Ideal.span {(ElkiesBK.P1 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2 := by
  apply card_primesOver_two
    (r := (1742622396584901136396536192672733868182527 : ZMod ElkiesBK.P1))
    (by decide) (by decide) (by decide)
  exact not_dvd_exponent

#print axioms Elkies28.K28RepeatedRoots.BigP1.not_dvd_exponent
#print axioms Elkies28.K28RepeatedRoots.BigP1.card_primesOver

end BigP1

namespace BigP2

local instance : Fact (Nat.Prime ElkiesBK.P2) := ⟨Elkies28.Pratt.prime_P2⟩

theorem not_dvd_exponent : ¬ ElkiesBK.P2 ∣ RingOfIntegers.exponent theta := by
  apply not_dvd_exponent_K28_of_not_sq_dvd
  norm_num [K28Cubic.cubA, K28Cubic.cubC, ElkiesBK.P2]

theorem card_primesOver :
    Nat.card ((Ideal.span {(ElkiesBK.P2 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2 := by
  apply card_primesOver_two
    (r := (27189037545566384582859951550337650846254588316306419786777928987480344383074 :
      ZMod ElkiesBK.P2))
    (by decide) (by decide) (by decide)
  exact not_dvd_exponent

#print axioms Elkies28.K28RepeatedRoots.BigP2.not_dvd_exponent
#print axioms Elkies28.K28RepeatedRoots.BigP2.card_primesOver

end BigP2
end
end Elkies28.K28RepeatedRoots
