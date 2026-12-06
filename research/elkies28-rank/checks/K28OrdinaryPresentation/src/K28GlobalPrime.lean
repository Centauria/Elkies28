import K28PrimeThree

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28GlobalPrime

noncomputable section

open Elkies28.K28PrimeThree

/-- Evaluation of the translated monic K28 model modulo `p`. -/
def hEval (p : ℕ) (t : ZMod p) : ZMod p :=
  t ^ 3 + (K28Cubic.cubA : ZMod p) * t + (K28Cubic.cubC : ZMod p)

/-- The integral linear polynomial lifting `X - t`. -/
def linearLift (t : ℤ) : ℤ[X] := X - C t

lemma linearLift_map (p : ℕ) (t : ℤ) :
    (linearLift t).map (Int.castRingHom (ZMod p)) = X - C (t : ZMod p) := by
  simp [linearLift]

/-- A root modulo `p` gives a member of the Kummer--Dedekind factor set.
No factorization of the complementary quadratic is needed. -/
theorem linearLift_mem (p : ℕ) [Fact p.Prime] (t : ℤ)
    (ht : hEval p (t : ZMod p) = 0) :
    (linearLift t).map (Int.castRingHom (ZMod p)) ∈
      RingOfIntegers.monicFactorsMod theta p := by
  rw [linearLift_map, RingOfIntegers.mem_monicFactorsMod_iff, minpoly_theta]
  refine ⟨irreducible_X_sub_C _, monic_X_sub_C _, Polynomial.dvd_iff_isRoot.mpr ?_⟩
  simp only [IsRoot, K28Cubic.h, eval_add, eval_mul, eval_pow, eval_X, eval_C,
    Polynomial.eval_map, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  exact ht

/-- The actual maximal-order prime over `p` labelled by the translated root `t`. -/
noncomputable def primeOver (p : ℕ) [Fact p.Prime] (t : ℤ)
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent theta) (ht : hEval p (t : ZMod p) = 0) :
    (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp).symm
    ⟨(linearLift t).map (Int.castRingHom (ZMod p)), linearLift_mem p t ht⟩

lemma primeOver_eq_span (p : ℕ) [Fact p.Prime] (t : ℤ)
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent theta) (ht : hEval p (t : ZMod p) = 0) :
    (primeOver p t hexp ht).1 =
      Ideal.span {(p : 𝓞 K28Cubic.K), aeval theta (linearLift t)} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    hexp (linearLift_mem p t ht)

lemma primeOver_inertia (p : ℕ) [Fact p.Prime] (t : ℤ)
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent theta) (ht : hEval p (t : ZMod p) = 0) :
    (primeOver p t hexp ht).1.inertiaDeg ℤ = 1 := by
  dsimp only [primeOver]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    hexp (linearLift_mem p t ht), linearLift_map, natDegree_X_sub_C]

/-- The same actual prime, packaged as a height-one prime of the genuine maximal order. -/
noncomputable def prime (p : ℕ) [Fact p.Prime] (t : ℤ)
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent theta) (ht : hEval p (t : ZMod p) = 0) :
    HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := (primeOver p t hexp ht).1
  isPrime := (primeOver p t hexp ht).2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by
    have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    simpa using hp) (primeOver p t hexp ht).2

lemma prime_asIdeal (p : ℕ) [Fact p.Prime] (t : ℤ)
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent theta) (ht : hEval p (t : ZMod p) = 0) :
    (prime p t hexp ht).asIdeal = (primeOver p t hexp ht).1 := rfl

lemma prime_inertia (p : ℕ) [Fact p.Prime] (t : ℤ)
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent theta) (ht : hEval p (t : ZMod p) = 0) :
    (prime p t hexp ht).asIdeal.inertiaDeg ℤ = 1 :=
  primeOver_inertia p t hexp ht

#print axioms Elkies28.K28GlobalPrime.linearLift_mem
#print axioms Elkies28.K28GlobalPrime.primeOver_eq_span
#print axioms Elkies28.K28GlobalPrime.primeOver_inertia
#print axioms Elkies28.K28GlobalPrime.prime_inertia

end
end Elkies28.K28GlobalPrime
