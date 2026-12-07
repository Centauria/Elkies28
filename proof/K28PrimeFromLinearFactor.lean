import K28PrimeThree
import TauCeti.RingTheory.DedekindDomain.Factorization

/-!
# APIs immediately below an ordinary-prime parity certificate

The definitions here do **not** assert any numerical K28 factorization.  They
show that a generated `(p, root)` row has a genuine `HeightOneSpectrum` via
Kummer--Dedekind.  The last remaining numerical bridge is membership (and
non-membership at the successor power) of each integral relation factor.
-/

open scoped nonZeroDivisors
open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.ParityCertificate

noncomputable section

variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- Membership in exactly the `n`-th power determines the integer valuation. -/
theorem intValuation_eq_exp_neg_of_mem_pow_not_mem_pow_succ
    (v : HeightOneSpectrum R) {x : R} (hx : x ≠ 0) {n : ℕ}
    (hmem : x ∈ v.asIdeal ^ n) (hnot : x ∉ v.asIdeal ^ (n + 1)) :
    v.intValuation x = WithZero.exp (-(n : ℤ)) := by
  have hm : multiplicity v.asIdeal (Ideal.span {x}) = n :=
    multiplicity_eq_of_dvd_of_not_dvd (Ideal.dvd_span_singleton.mpr hmem)
      (fun hd => hnot (Ideal.dvd_span_singleton.mp hd))
  rw [v.intValuation_eq_exp_neg_multiplicity hx, hm]

/-- Fractional-ideal count version, directly usable by the even-count theorem. -/
theorem count_spanSingleton_algebraMap_eq_natCast_of_mem_pow_not_mem_pow_succ
    (v : HeightOneSpectrum R) {x : R} (hx : x ≠ 0) {n : ℕ}
    (hmem : x ∈ v.asIdeal ^ n) (hnot : x ∉ v.asIdeal ^ (n + 1)) :
    FractionalIdeal.count K v
      (FractionalIdeal.spanSingleton R⁰ (algebraMap R K x)) = (n : ℤ) := by
  rw [FractionalIdeal.count_spanSingleton_algebraMap_eq_neg_log_intValuation,
    intValuation_eq_exp_neg_of_mem_pow_not_mem_pow_succ v hx hmem hnot,
    WithZero.log_exp]
  simp

open Elkies28.K28PrimeThree

/-- A monic linear factor at a root of the monic K28 model modulo `p` is a
Kummer--Dedekind factor. -/
theorem linearFactor_mem_monicFactorsMod (p : ℕ) [Fact p.Prime]
    (r : ZMod p)
    (hr : (K28Cubic.h.map (Int.castRingHom (ZMod p))).IsRoot r) :
    X - C r ∈ NumberField.RingOfIntegers.monicFactorsMod theta p := by
  rw [NumberField.RingOfIntegers.mem_monicFactorsMod_iff, minpoly_theta]
  exact ⟨irreducible_X_sub_C r, monic_X_sub_C r, dvd_iff_isRoot.mpr hr⟩

/-- Construct the genuine height-one prime attached to a Kummer--Dedekind
factor.  This is an equivalence inverse, not an arbitrary ideal assumed prime. -/
def primeOverGenerator (θ : 𝓞 K28Cubic.K) (p : ℕ) [Fact p.Prime]
    (hexp : ¬p ∣ NumberField.RingOfIntegers.exponent θ)
    (Q : (ZMod p)[X]) (hQ : Q ∈ NumberField.RingOfIntegers.monicFactorsMod θ p) :
    HeightOneSpectrum (𝓞 K28Cubic.K) :=
  let P := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp).symm ⟨Q, hQ⟩
  ⟨P, P.prop.1, Ideal.ne_bot_of_mem_primesOver
    (p := Ideal.span {(p : ℤ)}) (by simp [NeZero.ne p]) P.prop⟩

/-- The constructed prime is the explicit two-generator ideal, so generated
membership certificates have a concrete target. -/
theorem primeOverGenerator_asIdeal_eq_span (θ : 𝓞 K28Cubic.K) (p : ℕ) [Fact p.Prime]
    (hexp : ¬p ∣ NumberField.RingOfIntegers.exponent θ)
    (Q : ℤ[X]) (hQ : Q.map (Int.castRingHom (ZMod p)) ∈
      NumberField.RingOfIntegers.monicFactorsMod θ p) :
    (primeOverGenerator θ p hexp (Q.map (Int.castRingHom (ZMod p))) hQ).asIdeal =
      Ideal.span {(p : 𝓞 K28Cubic.K), aeval θ Q} := by
  simpa only [primeOverGenerator] using
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span hexp hQ)

abbrev primeOverTheta := primeOverGenerator theta

theorem primeOverTheta_asIdeal_eq_span (p : ℕ) [Fact p.Prime]
    (hexp : ¬p ∣ NumberField.RingOfIntegers.exponent theta)
    (Q : ℤ[X]) (hQ : Q.map (Int.castRingHom (ZMod p)) ∈
      NumberField.RingOfIntegers.monicFactorsMod theta p) :
    (primeOverTheta p hexp (Q.map (Int.castRingHom (ZMod p))) hQ).asIdeal =
      Ideal.span {(p : 𝓞 K28Cubic.K), aeval theta Q} := by
  exact primeOverGenerator_asIdeal_eq_span theta p hexp Q hQ

#print axioms Elkies28.ParityCertificate.intValuation_eq_exp_neg_of_mem_pow_not_mem_pow_succ
#print axioms Elkies28.ParityCertificate.count_spanSingleton_algebraMap_eq_natCast_of_mem_pow_not_mem_pow_succ
#print axioms Elkies28.ParityCertificate.primeOverTheta_asIdeal_eq_span

end

end Elkies28.ParityCertificate
