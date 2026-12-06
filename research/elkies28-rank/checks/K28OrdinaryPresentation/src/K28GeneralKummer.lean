import K28GlobalPrime

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.GeneralKummer

noncomputable section

/-- Kummer--Dedekind prime attached to an arbitrary checked integral lift. -/
noncomputable def primeOverQ {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (Q : ℤ[X])
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ)
    (hQ : Q.map (Int.castRingHom (ZMod p)) ∈ NumberField.RingOfIntegers.monicFactorsMod θ p) :
    (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp).symm
    ⟨Q.map (Int.castRingHom (ZMod p)), hQ⟩

noncomputable def primeQ {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (Q : ℤ[X])
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ)
    (hQ : Q.map (Int.castRingHom (ZMod p)) ∈ NumberField.RingOfIntegers.monicFactorsMod θ p) :
    HeightOneSpectrum (𝓞 K) where
  asIdeal := (primeOverQ θ p Q hexp hQ).1
  isPrime := (primeOverQ θ p Q hexp hQ).2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by
    have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    simpa using hp) (primeOverQ θ p Q hexp hQ).2

theorem primeQ_mem {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (Q : ℤ[X])
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ)
    (hQ : Q.map (Int.castRingHom (ZMod p)) ∈ NumberField.RingOfIntegers.monicFactorsMod θ p) :
    (primeQ θ p Q hexp hQ).asIdeal ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) :=
  (primeOverQ θ p Q hexp hQ).2

theorem primeQ_eq_span {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (Q : ℤ[X])
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ)
    (hQ : Q.map (Int.castRingHom (ZMod p)) ∈ NumberField.RingOfIntegers.monicFactorsMod θ p) :
    (primeQ θ p Q hexp hQ).asIdeal = Ideal.span {(p : 𝓞 K), aeval θ Q} :=
  NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span hexp hQ

theorem primeQ_inertia {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (Q : ℤ[X])
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ)
    (hQ : Q.map (Int.castRingHom (ZMod p)) ∈ NumberField.RingOfIntegers.monicFactorsMod θ p) :
    (primeQ θ p Q hexp hQ).asIdeal.inertiaDeg ℤ = (Q.map (Int.castRingHom (ZMod p))).natDegree := by
  dsimp only [primeQ, primeOverQ]
  exact NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply hexp hQ

theorem primeQ_absNorm_of_degree_one {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (Q : ℤ[X])
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ)
    (hQ : Q.map (Int.castRingHom (ZMod p)) ∈ NumberField.RingOfIntegers.monicFactorsMod θ p)
    (hdeg : (Q.map (Int.castRingHom (ZMod p))).natDegree = 1) :
    (primeQ θ p Q hexp hQ).asIdeal.absNorm = p := by
  letI : (primeOverQ θ p Q hexp hQ).1.LiesOver (Ideal.span {(p : ℤ)}) :=
    (primeOverQ θ p Q hexp hQ).2.2
  have h := Ideal.pow_inertiaDeg p (primeOverQ θ p Q hexp hQ).1
  change p ^ (primeQ θ p Q hexp hQ).asIdeal.inertiaDeg ℤ =
    (primeQ θ p Q hexp hQ).asIdeal.absNorm at h
  rw [primeQ_inertia θ p Q hexp hQ, hdeg, pow_one] at h
  exact h.symm

#print axioms Elkies28.GeneralKummer.primeQ_mem
#print axioms Elkies28.GeneralKummer.primeQ_eq_span
#print axioms Elkies28.GeneralKummer.primeQ_inertia
#print axioms Elkies28.GeneralKummer.primeQ_absNorm_of_degree_one

end
end Elkies28.GeneralKummer
