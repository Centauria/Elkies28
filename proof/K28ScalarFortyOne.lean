/-
An actual scalar relation from the K28 retained relation matrix (zero-based row
133645): the product of all three degree-one primes above 41 is the principal
ideal `(41)`.  The primes below are named by the actual modular roots 0, 9, 32,
so they agree with the three raw columns in a suitable order.  All ideals belong
to the genuine maximal order `𝓞 K28Cubic.K`; Kummer--Dedekind is used only
after proving that 41 does not divide the conductor exponent.  There is no
class-group generation input.
-/
import K28PrimeThree

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28ScalarRelations

noncomputable section

open Elkies28.K28PrimeThree

local instance : Fact (Nat.Prime 41) := ⟨by norm_num⟩

/-- The conductor exponent is coprime to 41, certified by the derivative norm. -/
theorem not_fortyOne_dvd_exponent : ¬ 41 ∣ RingOfIntegers.exponent theta := by
  intro h
  have h' := h.trans (exponent_dvd_norm_derivative theta theta_generates)
  rw [norm_derivative_int] at h'
  norm_num [K28Cubic.cubA, K28Cubic.cubC] at h'

/-- Actual roots of the translated K28 cubic modulo 41. -/
def r0 : ℤ := 0
def r9 : ℤ := 9
def r32 : ℤ := 32

/-- Integral lifts of the three linear factors modulo 41. -/
def Q0 : ℤ[X] := X - C r0
def Q9 : ℤ[X] := X - C r9
def Q32 : ℤ[X] := X - C r32

lemma Q0_map : Q0.map (Int.castRingHom (ZMod 41)) = X - C (r0 : ZMod 41) := by
  simp [Q0]
lemma Q9_map : Q9.map (Int.castRingHom (ZMod 41)) = X - C (r9 : ZMod 41) := by
  simp [Q9]
lemma Q32_map : Q32.map (Int.castRingHom (ZMod 41)) = X - C (r32 : ZMod 41) := by
  simp [Q32]

/-- The full three-factor decomposition; its primes are the three retained
primes above 41 in the scalar raw row, in a suitable order. -/
def fortyOneFactors : Multiset ((ZMod 41)[X]) :=
  (X - C (r0 : ZMod 41)) ::ₘ (X - C (r9 : ZMod 41)) ::ₘ
    (X - C (r32 : ZMod 41)) ::ₘ 0

lemma h_map_fortyOne :
    K28Cubic.h.map (Int.castRingHom (ZMod 41)) = fortyOneFactors.prod := by
  change K28Cubic.h.map (Int.castRingHom (ZMod 41)) =
    (X - C (r0 : ZMod 41)) * ((X - C (r9 : ZMod 41)) *
      ((X - C (r32 : ZMod 41)) * 1))
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 41) K28Cubic.cubA = 1 by decide,
    show Int.castRingHom (ZMod 41) K28Cubic.cubC = 0 by decide]
  norm_num [r0, r9, r32]
  have hp : (C (9 : ZMod 41) : (ZMod 41)[X]) * C (32 : ZMod 41) = 1 := by
    simpa only [C_mul, C_1] using congrArg (C : ZMod 41 → (ZMod 41)[X])
      (show (9 : ZMod 41) * 32 = 1 by decide)
  have hs : (C (9 : ZMod 41) : (ZMod 41)[X]) + C (32 : ZMod 41) = 0 := by
    simpa only [C_add, C_0] using congrArg (C : ZMod 41 → (ZMod 41)[X])
      (show (9 : ZMod 41) + 32 = 0 by decide)
  linear_combination (X ^ 2 : (ZMod 41)[X]) * hs - X * hp

lemma normalizedFactors_h_map_fortyOne :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod 41))) = fortyOneFactors := by
  have hi : ∀ q ∈ fortyOneFactors, Irreducible q := by
    intro q hq
    simp only [fortyOneFactors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact irreducible_X_sub_C _
    · exact irreducible_X_sub_C _
    · exact irreducible_X_sub_C _
  rw [h_map_fortyOne, normalizedFactors_prod_eq fortyOneFactors hi]
  simp only [fortyOneFactors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_sub_C (r0 : ZMod 41)).normalize_eq_self,
    (monic_X_sub_C (r9 : ZMod 41)).normalize_eq_self,
    (monic_X_sub_C (r32 : ZMod 41)).normalize_eq_self]

lemma Q0_mem : Q0.map (Int.castRingHom (ZMod 41)) ∈
    RingOfIntegers.monicFactorsMod theta 41 := by
  change Q0.map (Int.castRingHom (ZMod 41)) ∈
    (normalizedFactors ((minpoly ℤ theta).map
      (Int.castRingHom (ZMod 41)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_fortyOne]
  simp [fortyOneFactors, Q0_map]

lemma Q9_mem : Q9.map (Int.castRingHom (ZMod 41)) ∈
    RingOfIntegers.monicFactorsMod theta 41 := by
  change Q9.map (Int.castRingHom (ZMod 41)) ∈
    (normalizedFactors ((minpoly ℤ theta).map
      (Int.castRingHom (ZMod 41)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_fortyOne]
  simp [fortyOneFactors, Q9_map]

lemma Q32_mem : Q32.map (Int.castRingHom (ZMod 41)) ∈
    RingOfIntegers.monicFactorsMod theta 41 := by
  change Q32.map (Int.castRingHom (ZMod 41)) ∈
    (normalizedFactors ((minpoly ℤ theta).map
      (Int.castRingHom (ZMod 41)))).toFinset
  rw [minpoly_theta, normalizedFactors_h_map_fortyOne]
  simp [fortyOneFactors, Q32_map]

/-- Genuine prime ideals of the maximal order associated to the three roots. -/
noncomputable def prime0 : (Ideal.span {(41 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_fortyOne_dvd_exponent).symm ⟨Q0.map _, Q0_mem⟩
noncomputable def prime9 : (Ideal.span {(41 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_fortyOne_dvd_exponent).symm ⟨Q9.map _, Q9_mem⟩
noncomputable def prime32 : (Ideal.span {(41 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_fortyOne_dvd_exponent).symm ⟨Q32.map _, Q32_mem⟩

lemma prime0_eq_span : prime0.1 = Ideal.span
    {(41 : 𝓞 K28Cubic.K), aeval theta Q0} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_fortyOne_dvd_exponent Q0_mem
lemma prime9_eq_span : prime9.1 = Ideal.span
    {(41 : 𝓞 K28Cubic.K), aeval theta Q9} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_fortyOne_dvd_exponent Q9_mem
lemma prime32_eq_span : prime32.1 = Ideal.span
    {(41 : 𝓞 K28Cubic.K), aeval theta Q32} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_fortyOne_dvd_exponent Q32_mem

lemma hmap_fortyOne_ne_zero : K28Cubic.h.map (Int.castRingHom (ZMod 41)) ≠ 0 :=
  (K28Cubic.h_monic.map _).ne_zero

lemma factors0_9_ne : (X - C (r0 : ZMod 41)) ≠ X - C (r9 : ZMod 41) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  have he : (r0 : ZMod 41) = r9 := by simpa using h'
  exact (by decide : (r0 : ZMod 41) ≠ r9) he
lemma factors0_32_ne : (X - C (r0 : ZMod 41)) ≠ X - C (r32 : ZMod 41) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  have he : (r0 : ZMod 41) = r32 := by simpa using h'
  exact (by decide : (r0 : ZMod 41) ≠ r32) he
lemma factors9_32_ne : (X - C (r9 : ZMod 41)) ≠ X - C (r32 : ZMod 41) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  have he : (r9 : ZMod 41) = r32 := by simpa using h'
  exact (by decide : (r9 : ZMod 41) ≠ r32) he

lemma root0_ne_root9 : (r0 : ZMod 41) ≠ r9 := by decide
lemma root0_ne_root32 : (r0 : ZMod 41) ≠ r32 := by decide
lemma root9_ne_root32 : (r9 : ZMod 41) ≠ r32 := by decide

lemma prime0_ramification : prime0.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime0]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_fortyOne_dvd_exponent Q0_mem, minpoly_theta, Q0_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_fortyOne, (monic_X_sub_C (r0 : ZMod 41)).normalize_eq_self]
  simp only [fortyOneFactors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne factors0_9_ne,
    Multiset.count_cons_of_ne factors0_32_ne, Multiset.count_zero]

lemma prime9_ramification : prime9.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime9]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_fortyOne_dvd_exponent Q9_mem, minpoly_theta, Q9_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_fortyOne, (monic_X_sub_C (r9 : ZMod 41)).normalize_eq_self]
  simp only [fortyOneFactors]
  rw [Multiset.count_cons_of_ne factors0_9_ne.symm, Multiset.count_cons_self,
    Multiset.count_cons_of_ne factors9_32_ne, Multiset.count_zero]

lemma prime32_ramification : prime32.1.ramificationIdx ℤ = 1 := by
  dsimp only [prime32]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_fortyOne_dvd_exponent Q32_mem, minpoly_theta, Q32_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    normalizedFactors_h_map_fortyOne, (monic_X_sub_C (r32 : ZMod 41)).normalize_eq_self]
  simp only [fortyOneFactors]
  rw [Multiset.count_cons_of_ne factors0_32_ne.symm,
    Multiset.count_cons_of_ne factors9_32_ne.symm, Multiset.count_cons_self,
    Multiset.count_zero]

lemma prime0_inertia : prime0.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime0]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_fortyOne_dvd_exponent Q0_mem, Q0_map, natDegree_X_sub_C]
lemma prime9_inertia : prime9.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime9]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_fortyOne_dvd_exponent Q9_mem, Q9_map, natDegree_X_sub_C]
lemma prime32_inertia : prime32.1.inertiaDeg ℤ = 1 := by
  dsimp only [prime32]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_fortyOne_dvd_exponent Q32_mem, Q32_map, natDegree_X_sub_C]

/-- The three displayed ideals exhaust the fibre above 41. -/
lemma primesOver_fortyOne_eq :
    (Ideal.span {(41 : ℤ)}).primesOver (𝓞 K28Cubic.K) =
      {prime0.1, prime9.1, prime32.1} := by
  classical
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    let P' : (Ideal.span {(41 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨P, hP⟩
    have hf := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_fortyOne_dvd_exponent P').2
    change (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_fortyOne_dvd_exponent P' : (ZMod 41)[X]) ∈
        (normalizedFactors ((minpoly ℤ theta).map
          (Int.castRingHom (ZMod 41)))).toFinset at hf
    rw [minpoly_theta, normalizedFactors_h_map_fortyOne] at hf
    have hf' : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
        not_fortyOne_dvd_exponent P' : (ZMod 41)[X]) =
          X - C (r0 : ZMod 41) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_fortyOne_dvd_exponent P' : (ZMod 41)[X]) = X - C (r9 : ZMod 41) ∨
        (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_fortyOne_dvd_exponent P' : (ZMod 41)[X]) = X - C (r32 : ZMod 41) := by
      simpa [fortyOneFactors] using hf
    rcases hf' with h17 | h19 | h21
    · have hs : P' = prime0 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_fortyOne_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime0, Q0_map] using h17
      exact Or.inl (congrArg Subtype.val hs)
    · have hs : P' = prime9 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_fortyOne_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime9, Q9_map] using h19
      exact Or.inr (Or.inl (congrArg Subtype.val hs))
    · have hs : P' = prime32 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
          not_fortyOne_dvd_exponent).injective
        apply Subtype.ext
        simpa [prime32, Q32_map] using h21
      exact Or.inr (Or.inr (congrArg Subtype.val hs))
  · intro hP
    rcases hP with rfl | hP
    · exact prime0.2
    rcases hP with rfl | hP
    · exact prime9.2
    subst P
    exact prime32.2

lemma prime0_ne_prime9 : prime0.1 ≠ prime9.1 := by
  intro h
  have hs : prime0 = prime9 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(41 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_fortyOne_dvd_exponent z : (ZMod 41)[X])) hs
  have he' : Q0.map (Int.castRingHom (ZMod 41)) = Q9.map (Int.castRingHom (ZMod 41)) := by
    simpa [prime0, prime9] using he
  rw [Q0_map, Q9_map] at he'
  exact factors0_9_ne he'
lemma prime0_ne_prime32 : prime0.1 ≠ prime32.1 := by
  intro h
  have hs : prime0 = prime32 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(41 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_fortyOne_dvd_exponent z : (ZMod 41)[X])) hs
  have he' : Q0.map (Int.castRingHom (ZMod 41)) = Q32.map (Int.castRingHom (ZMod 41)) := by
    simpa [prime0, prime32] using he
  rw [Q0_map, Q32_map] at he'
  exact factors0_32_ne he'
lemma prime9_ne_prime32 : prime9.1 ≠ prime32.1 := by
  intro h
  have hs : prime9 = prime32 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(41 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      not_fortyOne_dvd_exponent z : (ZMod 41)[X])) hs
  have he' : Q9.map (Int.castRingHom (ZMod 41)) = Q32.map (Int.castRingHom (ZMod 41)) := by
    simpa [prime9, prime32] using he
  rw [Q9_map, Q32_map] at he'
  exact factors9_32_ne he'

local instance span_fortyOne_isMaximal : (Ideal.span {(41 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (41 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (41 : ℤ))).isMaximal (by simp)

/-- The literal ideal identity behind raw relation row 133645. -/
theorem scalar_fortyOne_factorization :
    Ideal.span {(41 : 𝓞 K28Cubic.K)} = prime0.1 * prime9.1 * prime32.1 := by
  classical
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(41 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [primesOver_fortyOne_eq, Set.toFinset_insert,
    Set.toFinset_singleton] at hmap
  simpa [prime0_ramification, prime9_ramification, prime32_ramification,
    prime0_ne_prime9, prime0_ne_prime32, prime9_ne_prime32, mul_assoc] using hmap

/-- The same three primes as height-one spectrum points. -/
noncomputable def v0 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime0.1
  isPrime := prime0.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime0.2
noncomputable def v9 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime9.1
  isPrime := prime9.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime9.2
noncomputable def v32 : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := prime32.1
  isPrime := prime32.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) prime32.2

/-- The induced relation in the genuine ordinary ideal class group, using
Mathlib's ideal-class map directly. -/
theorem mk0_prime0_mul_prime9_mul_prime32 :
    ClassGroup.mk0 ⟨prime0.1, mem_nonZeroDivisors_of_ne_zero
      (Ideal.ne_bot_of_mem_primesOver (by simp) prime0.2)⟩ *
    ClassGroup.mk0 ⟨prime9.1, mem_nonZeroDivisors_of_ne_zero
      (Ideal.ne_bot_of_mem_primesOver (by simp) prime9.2)⟩ *
    ClassGroup.mk0 ⟨prime32.1, mem_nonZeroDivisors_of_ne_zero
      (Ideal.ne_bot_of_mem_primesOver (by simp) prime32.2)⟩ = 1 := by
  rw [← map_mul, ← map_mul, ClassGroup.mk0_eq_one_iff]
  change (prime0.1 * prime9.1 * prime32.1).IsPrincipal
  rw [← scalar_fortyOne_factorization]
  exact ⟨41, rfl⟩

/-- Additive `hA` shape for the scalar raw row: all three retained
coordinates have coefficient one and their sum vanishes. -/
theorem raw_row_133645_additive :
    (1 : ℤ) • Additive.ofMul (ClassGroup.mk0 ⟨prime0.1,
      mem_nonZeroDivisors_of_ne_zero (Ideal.ne_bot_of_mem_primesOver (by simp) prime0.2)⟩) +
    (1 : ℤ) • Additive.ofMul (ClassGroup.mk0 ⟨prime9.1,
      mem_nonZeroDivisors_of_ne_zero (Ideal.ne_bot_of_mem_primesOver (by simp) prime9.2)⟩) +
    (1 : ℤ) • Additive.ofMul (ClassGroup.mk0 ⟨prime32.1,
      mem_nonZeroDivisors_of_ne_zero (Ideal.ne_bot_of_mem_primesOver (by simp) prime32.2)⟩) = 0 := by
  simp only [one_zsmul]
  change Additive.ofMul (ClassGroup.mk0 ⟨prime0.1, _⟩ *
    ClassGroup.mk0 ⟨prime9.1, _⟩ * ClassGroup.mk0 ⟨prime32.1, _⟩) = Additive.ofMul 1
  rw [mk0_prime0_mul_prime9_mul_prime32]

#print axioms Elkies28.K28ScalarRelations.not_fortyOne_dvd_exponent
#print axioms Elkies28.K28ScalarRelations.h_map_fortyOne
#print axioms Elkies28.K28ScalarRelations.primesOver_fortyOne_eq
#print axioms Elkies28.K28ScalarRelations.scalar_fortyOne_factorization
#print axioms Elkies28.K28ScalarRelations.mk0_prime0_mul_prime9_mul_prime32
#print axioms Elkies28.K28ScalarRelations.raw_row_133645_additive

end
end Elkies28.K28ScalarRelations
