import K28RepeatedRoots
import Mathlib.RingTheory.ClassGroup.ExtendedHom
import Mathlib.RingTheory.DedekindDomain.SInteger

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module

namespace Elkies28.RepeatedFibre

noncomputable section

open Elkies28.K28PrimeThree Elkies28.ExponentDiscriminant
open Elkies28.K28RepeatedRoots

variable (p : ℕ) [Fact p.Prime] (r : ℤ)

local instance : (Ideal.span {(p : ℤ)}).IsMaximal :=
  Int.ideal_span_isMaximal_of_prime p

/-- Integral lifts of the repeated and simple linear factors. -/
def Qr : ℤ[X] := X - C r
def Qs : ℤ[X] := X + C (2 * r)

variable
  (hA : Int.castRingHom (ZMod p) K28Cubic.cubA = -3 * (r : ZMod p) ^ 2)
  (hC : Int.castRingHom (ZMod p) K28Cubic.cubC = 2 * (r : ZMod p) ^ 3)

include hA hC

lemma hmap : K28Cubic.h.map (Int.castRingHom (ZMod p)) =
    (repeatedFactors (r : ZMod p)).prod :=
  h_map_repeated (r : ZMod p) hA hC

lemma normalized_hmap : normalizedFactors
    (K28Cubic.h.map (Int.castRingHom (ZMod p))) = repeatedFactors (r : ZMod p) :=
  normalizedFactors_h_map_repeated (r : ZMod p) hA hC

omit hA hC in
lemma Qr_map : (Qr r).map (Int.castRingHom (ZMod p)) =
    X - C (r : ZMod p) := by simp [Qr]

omit hA hC in
lemma Qs_map : (Qs r).map (Int.castRingHom (ZMod p)) =
    X + C (2 * (r : ZMod p)) := by
  simp only [Qs, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
    Polynomial.map_mul, map_mul, map_ofNat]
  simp

lemma Qr_mem : (Qr r).map (Int.castRingHom (ZMod p)) ∈
    RingOfIntegers.monicFactorsMod theta p := by
  change (Qr r).map (Int.castRingHom (ZMod p)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod p)))).toFinset
  rw [minpoly_theta, normalized_hmap p r hA hC]
  simp [repeatedFactors, Qr]

lemma Qs_mem : (Qs r).map (Int.castRingHom (ZMod p)) ∈
    RingOfIntegers.monicFactorsMod theta p := by
  change (Qs r).map (Int.castRingHom (ZMod p)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod p)))).toFinset
  rw [minpoly_theta, normalized_hmap p r hA hC, Qs_map]
  simp [repeatedFactors]

variable (hexp : ¬ p ∣ RingOfIntegers.exponent theta)

include hexp

/-- The maximal-order prime attached to the repeated factor. -/
noncomputable def ramifiedPrime :
    (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp).symm
    ⟨(Qr r).map _, Qr_mem p r hA hC⟩

/-- The maximal-order prime attached to the simple factor. -/
noncomputable def simplePrime :
    (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp).symm
    ⟨(Qs r).map _, Qs_mem p r hA hC⟩

noncomputable def w : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := (ramifiedPrime p r hA hC hexp).1
  isPrime := (ramifiedPrime p r hA hC hexp).2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simpa using (Fact.out : p.Prime).ne_zero) (ramifiedPrime p r hA hC hexp).2

noncomputable def u : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := (simplePrime p r hA hC hexp).1
  isPrime := (simplePrime p r hA hC hexp).2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simpa using (Fact.out : p.Prime).ne_zero) (simplePrime p r hA hC hexp).2

lemma w_eq_span : (w p r hA hC hexp).asIdeal =
    Ideal.span {(p : 𝓞 K28Cubic.K), aeval theta (Qr r)} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    hexp (Qr_mem p r hA hC)

lemma u_eq_span : (u p r hA hC hexp).asIdeal =
    Ideal.span {(p : 𝓞 K28Cubic.K), aeval theta (Qs r)} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    hexp (Qs_mem p r hA hC)

variable (hr : (3 : ZMod p) * (r : ZMod p) ≠ 0)

include hr

omit hA hC hexp in
lemma factors_distinct_mul : (X - (r : (ZMod p)[X])) ≠
    X + C 2 * (r : (ZMod p)[X]) := by
  intro h
  have h0 := congrArg (fun q : (ZMod p)[X] => q.coeff 0) h
  simp at h0
  apply hr
  linear_combination -h0

lemma w_ramification : (w p r hA hC hexp).asIdeal.ramificationIdx ℤ = 2 := by
  change ((ramifiedPrime p r hA hC hexp).1 : Ideal (𝓞 K28Cubic.K)).ramificationIdx ℤ = 2
  dsimp only [ramifiedPrime]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    hexp (Qr_mem p r hA hC), minpoly_theta, Qr_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalized_hmap p r hA hC, (monic_X_sub_C (r : ZMod p)).normalize_eq_self]
  simp [repeatedFactors, factors_distinct_mul p r hr]

lemma u_ramification : (u p r hA hC hexp).asIdeal.ramificationIdx ℤ = 1 := by
  change ((simplePrime p r hA hC hexp).1 : Ideal (𝓞 K28Cubic.K)).ramificationIdx ℤ = 1
  dsimp only [simplePrime]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    hexp (Qs_mem p r hA hC), minpoly_theta, Qs_map,
    multiplicity_eq_count_normalizedFactors (by
      simpa only [sub_eq_add_neg, C_neg, neg_neg] using
        (irreducible_X_sub_C (-(2 * (r : ZMod p))))),
    normalized_hmap p r hA hC, (monic_X_add_C (2 * (r : ZMod p))).normalize_eq_self]
  simp [repeatedFactors, factors_distinct_mul p r hr, (factors_distinct_mul p r hr).symm]

lemma w_inertia : (w p r hA hC hexp).asIdeal.inertiaDeg ℤ = 1 := by
  change ((ramifiedPrime p r hA hC hexp).1 : Ideal (𝓞 K28Cubic.K)).inertiaDeg ℤ = 1
  dsimp only [ramifiedPrime]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    hexp (Qr_mem p r hA hC), Qr_map, natDegree_X_sub_C]

lemma u_inertia : (u p r hA hC hexp).asIdeal.inertiaDeg ℤ = 1 := by
  change ((simplePrime p r hA hC hexp).1 : Ideal (𝓞 K28Cubic.K)).inertiaDeg ℤ = 1
  dsimp only [simplePrime]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    hexp (Qs_mem p r hA hC), Qs_map, natDegree_X_add_C]

lemma w_ne_u : (w p r hA hC hexp).asIdeal ≠ (u p r hA hC hexp).asIdeal := by
  intro heq
  have he := congrArg (fun I : Ideal (𝓞 K28Cubic.K) ↦ I.ramificationIdx ℤ) heq
  rw [w_ramification p r hA hC hexp hr, u_ramification p r hA hC hexp hr] at he
  omega

/-- The two Kummer primes exhaust their rational-prime fibre. -/
theorem primesOver_eq_pair :
    (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K) =
      {(w p r hA hC hexp).asIdeal, (u p r hA hC hexp).asIdeal} := by
  have hw : (w p r hA hC hexp).asIdeal ∈
      (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K) := (ramifiedPrime p r hA hC hexp).2
  have hu : (u p r hA hC hexp).asIdeal ∈
      (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K) := (simplePrime p r hA hC hexp).2
  have hcard : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K)).ncard = 2 := by
    rw [← Nat.card_coe_set_eq]
    exact card_primesOver_two (r : ZMod p) hA hC hr hexp
  symm
  apply Set.eq_of_subset_of_ncard_le
  · intro P hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl
    · exact hw
    · exact hu
  · rw [hcard, Set.ncard_pair (w_ne_u p r hA hC hexp hr)]
  · exact IsDedekindDomain.primesOver_finite _ _

/-- The exact maximal-order decomposition `(p) = w²u`. -/
theorem span_eq_ramified_sq_mul_simple :
    Ideal.span {(p : 𝓞 K28Cubic.K)} =
      (w p r hA hC hexp).asIdeal ^ 2 * (u p r hA hC hexp).asIdeal := by
  have hfactor := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (p := Ideal.span {(p : ℤ)})
    (by simpa using (Fact.out : p.Prime).ne_zero)
  rw [Ideal.map_span] at hfactor
  simp only [Set.image_singleton] at hfactor
  simp only [primesOver_eq_pair p r hA hC hexp hr] at hfactor
  simpa [w_ne_u p r hA hC hexp hr, w_ramification p r hA hC hexp hr,
    u_ramification p r hA hC hexp hr] using hfactor

/-- Ordinary class relation induced by the exact ideal decomposition. -/
theorem classGroupMk_ramified_sq_mul_simple_eq_one :
    (w p r hA hC hexp).classGroupMk ^ 2 * (u p r hA hC hexp).classGroupMk = 1 := by
  change (ClassGroup.mk0 ⟨(w p r hA hC hexp).asIdeal,
      mem_nonZeroDivisors_of_ne_zero (w p r hA hC hexp).ne_bot⟩) ^ 2 *
    ClassGroup.mk0 ⟨(u p r hA hC hexp).asIdeal,
      mem_nonZeroDivisors_of_ne_zero (u p r hA hC hexp).ne_bot⟩ = 1
  rw [← map_pow, ← map_mul, ClassGroup.mk0_eq_one_iff]
  change ((w p r hA hC hexp).asIdeal ^ 2 * (u p r hA hC hexp).asIdeal).IsPrincipal
  rw [← span_eq_ramified_sq_mul_simple p r hA hC hexp hr]
  infer_instance

end
end Elkies28.RepeatedFibre

namespace Elkies28.LargeRamifiedDecompositions

noncomputable section

open Elkies28.K28PrimeThree Elkies28.ExponentDiscriminant
open Elkies28.K28RepeatedRoots Elkies28.RepeatedFibre

namespace P1

local instance : Fact (Nat.Prime ElkiesBK.P1) := ⟨Elkies28.Pratt.prime_P1⟩

def r : ℤ := 1742622396584901136396536192672733868182527

lemma hA : Int.castRingHom (ZMod ElkiesBK.P1) K28Cubic.cubA = -3 * (r : ZMod ElkiesBK.P1) ^ 2 := by
  decide
lemma hC : Int.castRingHom (ZMod ElkiesBK.P1) K28Cubic.cubC = 2 * (r : ZMod ElkiesBK.P1) ^ 3 := by
  decide
lemma hr : (3 : ZMod ElkiesBK.P1) * (r : ZMod ElkiesBK.P1) ≠ 0 := by decide

noncomputable def w : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  RepeatedFibre.w ElkiesBK.P1 r hA hC BigP1.not_dvd_exponent
noncomputable def u : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  RepeatedFibre.u ElkiesBK.P1 r hA hC BigP1.not_dvd_exponent

theorem primesOver_eq_pair :
    (Ideal.span {(ElkiesBK.P1 : ℤ)}).primesOver (𝓞 K28Cubic.K) = {w.asIdeal, u.asIdeal} := by
  simpa [w, u] using RepeatedFibre.primesOver_eq_pair
    ElkiesBK.P1 r hA hC BigP1.not_dvd_exponent hr

theorem span_eq_ramified_sq_mul_simple :
    Ideal.span {(ElkiesBK.P1 : 𝓞 K28Cubic.K)} = w.asIdeal ^ 2 * u.asIdeal := by
  simpa [w, u] using RepeatedFibre.span_eq_ramified_sq_mul_simple
    ElkiesBK.P1 r hA hC BigP1.not_dvd_exponent hr

theorem classGroupMk_ramified_sq_mul_simple_eq_one : w.classGroupMk ^ 2 * u.classGroupMk = 1 := by
  simpa [w, u] using RepeatedFibre.classGroupMk_ramified_sq_mul_simple_eq_one
    ElkiesBK.P1 r hA hC BigP1.not_dvd_exponent hr

theorem two_nsmul_ramified_add_simple_eq_zero :
    (2 : ℕ) • Additive.ofMul w.classGroupMk + Additive.ofMul u.classGroupMk = 0 := by
  change Additive.ofMul (w.classGroupMk ^ 2 * u.classGroupMk) = Additive.ofMul 1
  exact congrArg Additive.ofMul classGroupMk_ramified_sq_mul_simple_eq_one

theorem extendedHom_two_nsmul_ramified_add_simple_eq_zero
    (S₀ : Set (HeightOneSpectrum (𝓞 K28Cubic.K))) :
    (2 : ℕ) • Additive.ofMul
        (ClassGroup.extendedHom (𝓞 K28Cubic.K) (S₀.integer K28Cubic.K) w.classGroupMk) +
      Additive.ofMul
        (ClassGroup.extendedHom (𝓞 K28Cubic.K) (S₀.integer K28Cubic.K) u.classGroupMk) = 0 := by
  change Additive.ofMul
    ((ClassGroup.extendedHom (𝓞 K28Cubic.K) (S₀.integer K28Cubic.K) w.classGroupMk) ^ 2 *
      ClassGroup.extendedHom (𝓞 K28Cubic.K) (S₀.integer K28Cubic.K) u.classGroupMk) =
    Additive.ofMul 1
  rw [← map_pow, ← map_mul, classGroupMk_ramified_sq_mul_simple_eq_one, map_one]

end P1

namespace P2

local instance : Fact (Nat.Prime ElkiesBK.P2) := ⟨Elkies28.Pratt.prime_P2⟩

def r : ℤ := 27189037545566384582859951550337650846254588316306419786777928987480344383074

lemma hA : Int.castRingHom (ZMod ElkiesBK.P2) K28Cubic.cubA = -3 * (r : ZMod ElkiesBK.P2) ^ 2 := by
  decide
lemma hC : Int.castRingHom (ZMod ElkiesBK.P2) K28Cubic.cubC = 2 * (r : ZMod ElkiesBK.P2) ^ 3 := by
  decide
lemma hr : (3 : ZMod ElkiesBK.P2) * (r : ZMod ElkiesBK.P2) ≠ 0 := by decide

noncomputable def w : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  RepeatedFibre.w ElkiesBK.P2 r hA hC BigP2.not_dvd_exponent
noncomputable def u : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  RepeatedFibre.u ElkiesBK.P2 r hA hC BigP2.not_dvd_exponent

theorem primesOver_eq_pair :
    (Ideal.span {(ElkiesBK.P2 : ℤ)}).primesOver (𝓞 K28Cubic.K) = {w.asIdeal, u.asIdeal} := by
  simpa [w, u] using RepeatedFibre.primesOver_eq_pair
    ElkiesBK.P2 r hA hC BigP2.not_dvd_exponent hr

theorem span_eq_ramified_sq_mul_simple :
    Ideal.span {(ElkiesBK.P2 : 𝓞 K28Cubic.K)} = w.asIdeal ^ 2 * u.asIdeal := by
  simpa [w, u] using RepeatedFibre.span_eq_ramified_sq_mul_simple
    ElkiesBK.P2 r hA hC BigP2.not_dvd_exponent hr

theorem classGroupMk_ramified_sq_mul_simple_eq_one : w.classGroupMk ^ 2 * u.classGroupMk = 1 := by
  simpa [w, u] using RepeatedFibre.classGroupMk_ramified_sq_mul_simple_eq_one
    ElkiesBK.P2 r hA hC BigP2.not_dvd_exponent hr

theorem two_nsmul_ramified_add_simple_eq_zero :
    (2 : ℕ) • Additive.ofMul w.classGroupMk + Additive.ofMul u.classGroupMk = 0 := by
  change Additive.ofMul (w.classGroupMk ^ 2 * u.classGroupMk) = Additive.ofMul 1
  exact congrArg Additive.ofMul classGroupMk_ramified_sq_mul_simple_eq_one

theorem extendedHom_two_nsmul_ramified_add_simple_eq_zero
    (S₀ : Set (HeightOneSpectrum (𝓞 K28Cubic.K))) :
    (2 : ℕ) • Additive.ofMul
        (ClassGroup.extendedHom (𝓞 K28Cubic.K) (S₀.integer K28Cubic.K) w.classGroupMk) +
      Additive.ofMul
        (ClassGroup.extendedHom (𝓞 K28Cubic.K) (S₀.integer K28Cubic.K) u.classGroupMk) = 0 := by
  change Additive.ofMul
    ((ClassGroup.extendedHom (𝓞 K28Cubic.K) (S₀.integer K28Cubic.K) w.classGroupMk) ^ 2 *
      ClassGroup.extendedHom (𝓞 K28Cubic.K) (S₀.integer K28Cubic.K) u.classGroupMk) =
    Additive.ofMul 1
  rw [← map_pow, ← map_mul, classGroupMk_ramified_sq_mul_simple_eq_one, map_one]

end P2

#print axioms Elkies28.LargeRamifiedDecompositions.P1.span_eq_ramified_sq_mul_simple
#print axioms Elkies28.LargeRamifiedDecompositions.P1.classGroupMk_ramified_sq_mul_simple_eq_one
#print axioms Elkies28.LargeRamifiedDecompositions.P1.two_nsmul_ramified_add_simple_eq_zero
#print axioms Elkies28.LargeRamifiedDecompositions.P1.extendedHom_two_nsmul_ramified_add_simple_eq_zero
#print axioms Elkies28.LargeRamifiedDecompositions.P2.span_eq_ramified_sq_mul_simple
#print axioms Elkies28.LargeRamifiedDecompositions.P2.classGroupMk_ramified_sq_mul_simple_eq_one
#print axioms Elkies28.LargeRamifiedDecompositions.P2.two_nsmul_ramified_add_simple_eq_zero
#print axioms Elkies28.LargeRamifiedDecompositions.P2.extendedHom_two_nsmul_ramified_add_simple_eq_zero

end
end Elkies28.LargeRamifiedDecompositions
