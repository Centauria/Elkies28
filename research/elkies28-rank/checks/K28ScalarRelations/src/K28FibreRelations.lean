import K28Special

/-!
# Principal class relations from a certified rational-prime fibre

This file proves only ideal arithmetic. The fibre sets and ramification
indices are explicit hypotheses to the general lemmas, and are discharged from
normalized-factor certificates for the exceptional scalar rows elsewhere.
-/

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28FibreRelations

noncomputable section

open Elkies28.GeneralKummer

variable {K : Type*} [Field K] [NumberField K]

noncomputable def primeOverV {p : ℕ} [Fact p.Prime]
    (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) : HeightOneSpectrum (𝓞 K) where
  asIdeal := P.1
  isPrime := P.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by
    have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    simpa using hp) P.2

lemma span_nat_ne_bot (p : ℕ) [Fact p.Prime] : Ideal.span {(p : ℤ)} ≠ 0 := by
  simpa using (Fact.out : p.Prime).ne_zero

/-- Two exhibited primes exhaust a fibre of cardinality two. -/
theorem primesOver_eq_pair_of_card (p : ℕ) [Fact p.Prime]
    (P0 P1 : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K))
    (hcard : Nat.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) = 2)
    (hne : P0.1 ≠ P1.1) :
    (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) = {P0.1, P1.1} := by
  letI : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by
      have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
      exact_mod_cast hp)).mpr
        (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime))).isMaximal (span_nat_ne_bot p)
  have hc : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 2 := by
    rw [← Nat.card_coe_set_eq]
    exact hcard
  symm
  apply Set.eq_of_subset_of_ncard_le
  · intro P hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl
    · exact P0.2
    · exact P1.2
  · rw [hc, Set.ncard_pair hne]
  · exact IsDedekindDomain.primesOver_finite _ _

/-- Three exhibited primes exhaust a fibre of cardinality three. -/
theorem primesOver_eq_triple_of_card (p : ℕ) [Fact p.Prime]
    (P0 P1 P2 : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K))
    (hcard : Nat.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) = 3)
    (h01 : P0.1 ≠ P1.1) (h02 : P0.1 ≠ P2.1) (h12 : P1.1 ≠ P2.1) :
    (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) = {P0.1, P1.1, P2.1} := by
  letI : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by
      have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
      exact_mod_cast hp)).mpr
        (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime))).isMaximal (span_nat_ne_bot p)
  have hc : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 3 := by
    rw [← Nat.card_coe_set_eq]
    exact hcard
  symm
  apply Set.eq_of_subset_of_ncard_le
  · intro P hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl | rfl
    · exact P0.2
    · exact P1.2
    · exact P2.2
  · have hnot : P0.1 ∉ ({P1.1, P2.1} : Set (Ideal (𝓞 K))) := by simp [h01, h02]
    rw [hc, Set.ncard_insert_of_notMem hnot, Set.ncard_pair h12]
  · exact IsDedekindDomain.primesOver_finite _ _

lemma primeOver_nonzero {p : ℕ} [Fact p.Prime]
    (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) : P.1 ∈ (Ideal (𝓞 K))⁰ :=
  mem_nonZeroDivisors_of_ne_zero
    (Ideal.ne_bot_of_mem_primesOver (by
      have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
      simpa using hp) P.2)

/-- Principal factorization from a totally split cubic fibre. -/
theorem split_factorization (p : ℕ) [Fact p.Prime]
    (P0 P1 P2 : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K))
    (hset : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) = {P0.1, P1.1, P2.1})
    (he0 : P0.1.ramificationIdx ℤ = 1) (he1 : P1.1.ramificationIdx ℤ = 1)
    (he2 : P2.1.ramificationIdx ℤ = 1)
    (h01 : P0.1 ≠ P1.1) (h02 : P0.1 ≠ P2.1) (h12 : P1.1 ≠ P2.1) :
    Ideal.span {(p : 𝓞 K)} = P0.1 * P1.1 * P2.1 := by
  classical
  letI : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by
      have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
      exact_mod_cast hp)).mpr
        (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime))).isMaximal (span_nat_ne_bot p)
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K) (S := ℤ) (p := Ideal.span {(p : ℤ)}) (span_nat_ne_bot p)
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [hset, Set.toFinset_insert, Set.toFinset_singleton] at hmap
  simpa [he0, he1, he2, h01, h02, h12, mul_assoc] using hmap

theorem split_class_relation (p : ℕ) [Fact p.Prime]
    (P0 P1 P2 : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K))
    (hset : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) = {P0.1, P1.1, P2.1})
    (he0 : P0.1.ramificationIdx ℤ = 1) (he1 : P1.1.ramificationIdx ℤ = 1)
    (he2 : P2.1.ramificationIdx ℤ = 1)
    (h01 : P0.1 ≠ P1.1) (h02 : P0.1 ≠ P2.1) (h12 : P1.1 ≠ P2.1) :
    (1 : ℤ) • Additive.ofMul (primeOverV P0).classGroupMk +
      (1 : ℤ) • Additive.ofMul (primeOverV P1).classGroupMk +
        (1 : ℤ) • Additive.ofMul (primeOverV P2).classGroupMk = 0 := by
  have hf := split_factorization p P0 P1 P2 hset he0 he1 he2 h01 h02 h12
  simp only [one_zsmul]
  change Additive.ofMul ((primeOverV P0).classGroupMk *
    (primeOverV P1).classGroupMk * (primeOverV P2).classGroupMk) = Additive.ofMul 1
  congr 1
  change ClassGroup.mk0 ⟨P0.1, primeOver_nonzero P0⟩ *
    ClassGroup.mk0 ⟨P1.1, primeOver_nonzero P1⟩ *
      ClassGroup.mk0 ⟨P2.1, primeOver_nonzero P2⟩ = 1
  rw [← map_mul, ← map_mul, ClassGroup.mk0_eq_one_iff]
  change (P0.1 * P1.1 * P2.1).IsPrincipal
  rw [← hf]
  exact ⟨p, rfl⟩

/-- Principal factorization with ramification pattern `(2,1)`. -/
theorem ramified21_factorization (p : ℕ) [Fact p.Prime]
    (P0 P1 : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K))
    (hset : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) = {P0.1, P1.1})
    (he0 : P0.1.ramificationIdx ℤ = 2) (he1 : P1.1.ramificationIdx ℤ = 1)
    (hne : P0.1 ≠ P1.1) : Ideal.span {(p : 𝓞 K)} = P0.1 ^ 2 * P1.1 := by
  classical
  letI : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by
      have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
      exact_mod_cast hp)).mpr
        (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime))).isMaximal (span_nat_ne_bot p)
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K) (S := ℤ) (p := Ideal.span {(p : ℤ)}) (span_nat_ne_bot p)
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [hset, Set.toFinset_insert, Set.toFinset_singleton] at hmap
  simpa [he0, he1, hne] using hmap

/-- The additive class relation `(2,1)` induced by the exact factorization. -/
theorem ramified21_class_relation (p : ℕ) [Fact p.Prime]
    (P0 P1 : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K))
    (hset : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) = {P0.1, P1.1})
    (he0 : P0.1.ramificationIdx ℤ = 2) (he1 : P1.1.ramificationIdx ℤ = 1)
    (hne : P0.1 ≠ P1.1) :
    (2 : ℤ) • Additive.ofMul (primeOverV P0).classGroupMk +
      (1 : ℤ) • Additive.ofMul (primeOverV P1).classGroupMk = 0 := by
  have hf := ramified21_factorization p P0 P1 hset he0 he1 hne
  have hmul : (primeOverV P0).classGroupMk ^ 2 * (primeOverV P1).classGroupMk = 1 := by
    change (ClassGroup.mk0 ⟨P0.1, primeOver_nonzero P0⟩) ^ 2 *
      ClassGroup.mk0 ⟨P1.1, primeOver_nonzero P1⟩ = 1
    rw [← map_pow, ← map_mul, ClassGroup.mk0_eq_one_iff]
    change (P0.1 ^ 2 * P1.1).IsPrincipal
    rw [← hf]
    exact ⟨p, rfl⟩
  rw [ofNat_smul_eq_nsmul ℤ 2, one_zsmul]
  change Additive.ofMul ((primeOverV P0).classGroupMk ^ 2 *
    (primeOverV P1).classGroupMk) = Additive.ofMul 1
  exact congrArg Additive.ofMul hmul

/-- Ramification formula for an arbitrary checked Kummer factor. -/
theorem primeOverQ_ramification {p : ℕ} [Fact p.Prime] (θ : 𝓞 K) (Q : ℤ[X])
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ)
    (hQ : Q.map (Int.castRingHom (ZMod p)) ∈
      NumberField.RingOfIntegers.monicFactorsMod θ p) :
    (primeOverQ θ p Q hexp hQ).1.ramificationIdx ℤ =
      multiplicity (Q.map (Int.castRingHom (ZMod p)))
        ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))) := by
  dsimp only [primeOverQ]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    hexp hQ]

/-- Distinct factors give distinct primes under the Kummer equivalence. -/
theorem primeOverQ_ne_of_map_ne {p : ℕ} [Fact p.Prime] (θ : 𝓞 K) (Q0 Q1 : ℤ[X])
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ)
    (hQ0 : Q0.map (Int.castRingHom (ZMod p)) ∈
      NumberField.RingOfIntegers.monicFactorsMod θ p)
    (hQ1 : Q1.map (Int.castRingHom (ZMod p)) ∈
      NumberField.RingOfIntegers.monicFactorsMod θ p)
    (hne : Q0.map (Int.castRingHom (ZMod p)) ≠ Q1.map (Int.castRingHom (ZMod p))) :
    (primeOverQ θ p Q0 hexp hQ0).1 ≠ (primeOverQ θ p Q1 hexp hQ1).1 := by
  intro h
  apply hne
  have hs : primeOverQ θ p Q0 hexp hQ0 = primeOverQ θ p Q1 hexp hQ1 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp z : (ZMod p)[X])) hs
  simpa [primeOverQ] using he

end
end Elkies28.K28FibreRelations

#print sig Elkies28.K28FibreRelations.split_class_relation
#print sig Elkies28.K28FibreRelations.ramified21_class_relation
#print sig Elkies28.K28FibreRelations.primeOverQ_ramification
#print axioms Elkies28.K28FibreRelations.split_class_relation
#print axioms Elkies28.K28FibreRelations.ramified21_class_relation
#print axioms Elkies28.K28FibreRelations.primeOverQ_ramification
#print axioms Elkies28.K28FibreRelations.ramified21_class_relation
