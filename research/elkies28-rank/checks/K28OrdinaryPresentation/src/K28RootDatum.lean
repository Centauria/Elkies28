import K28GlobalPrime

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28RootDatum

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28GlobalPrime

/-- Evaluation of the original raw KSW model modulo `p`. -/
def rawEval (p : ℕ) (r : ZMod p) : ZMod p :=
  (K28Cubic.c1 : ZMod p) * r ^ 3 + (K28Cubic.c2 : ZMod p) * r ^ 2 +
    (K28Cubic.c3 : ZMod p) * r + (K28Cubic.c4 : ZMod p)

/-- The exact raw/translated model change for a labelled raw root. -/
theorem rawEval_model_change (p : ℕ) (r : ZMod p) (t : ZMod p)
    (hrt : -((K28Cubic.c1 : ZMod p) * r + (K28Cubic.k : ZMod p)) = t) :
    (K28Cubic.c1 : ZMod p) ^ 3 * rawEval p r = -(K28Cubic.c1 : ZMod p) * hEval p t := by
  rw [← hrt]
  norm_num [rawEval, hEval, K28Cubic.c1, K28Cubic.c2, K28Cubic.c3, K28Cubic.c4,
    K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]
  ring

/-- Conductor-coprime Kummer--Dedekind criterion for `theta`. -/
theorem not_dvd_exponent_of_norm (p : ℕ)
    (hp : ¬ p ∣ (4 * K28Cubic.cubA ^ 3 + 27 * K28Cubic.cubC ^ 2).natAbs) :
    ¬ p ∣ NumberField.RingOfIntegers.exponent theta := by
  intro h
  have h' := h.trans (Elkies28.K28PrimeThree.exponent_dvd_norm_derivative
    Elkies28.K28PrimeThree.theta Elkies28.K28PrimeThree.theta_generates)
  rw [Elkies28.K28PrimeThree.norm_derivative_int] at h'
  exact hp h'

/-- A fully checked root-labelled column.  `rawRoot` is the literal `r` label;
`translatedRoot` is the root of the monic polynomial used by Kummer--Dedekind. -/
structure Datum where
  rawColumn : ℕ
  rationalPrime : ℕ
  rawRoot : ℕ
  translatedRoot : ℤ
  prime : Nat.Prime rationalPrime
  exponent : ¬ rationalPrime ∣ NumberField.RingOfIntegers.exponent theta
  modelChange : -((K28Cubic.c1 : ZMod rationalPrime) * (rawRoot : ZMod rationalPrime) +
    (K28Cubic.k : ZMod rationalPrime)) = (translatedRoot : ZMod rationalPrime)
  root : hEval rationalPrime (translatedRoot : ZMod rationalPrime) = 0
  leading : (K28Cubic.c1 : ZMod rationalPrime) ≠ 0

/-- The raw label is a root of the original model, not just a positional label. -/
theorem Datum.raw_is_root (d : Datum) : rawEval d.rationalPrime (d.rawRoot : ZMod d.rationalPrime) = 0 := by
  letI : Fact d.rationalPrime.Prime := ⟨d.prime⟩
  have h := rawEval_model_change d.rationalPrime (d.rawRoot : ZMod d.rationalPrime)
    (d.translatedRoot : ZMod d.rationalPrime) d.modelChange
  rw [d.root, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 d.leading)

/-- The genuine maximal-order prime attached to a checked root-labelled column. -/
noncomputable def Datum.primeIdeal (d : Datum) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  letI : Fact d.rationalPrime.Prime := ⟨d.prime⟩
  Elkies28.K28GlobalPrime.prime d.rationalPrime d.translatedRoot d.exponent d.root

/-- The underlying ideal has the expected `(p, theta-t)` description. -/
theorem Datum.primeIdeal_eq_span (d : Datum) :
    d.primeIdeal.asIdeal = Ideal.span {(d.rationalPrime : 𝓞 K28Cubic.K),
      aeval theta (X - C d.translatedRoot)} := by
  letI : Fact d.rationalPrime.Prime := ⟨d.prime⟩
  exact primeOver_eq_span d.rationalPrime d.translatedRoot d.exponent d.root

/-- Every root-labelled column has residue degree one. -/
theorem Datum.primeIdeal_inertia (d : Datum) : d.primeIdeal.asIdeal.inertiaDeg ℤ = 1 := by
  letI : Fact d.rationalPrime.Prime := ⟨d.prime⟩
  exact Elkies28.K28GlobalPrime.prime_inertia d.rationalPrime d.translatedRoot d.exponent d.root


/-- The constructed point lies over its recorded rational prime. -/
theorem Datum.primeIdeal_mem (d : Datum) : d.primeIdeal.asIdeal ∈
    (Ideal.span {(d.rationalPrime : ℤ)}).primesOver (𝓞 K28Cubic.K) := by
  letI : Fact d.rationalPrime.Prime := ⟨d.prime⟩
  exact (primeOver d.rationalPrime d.translatedRoot d.exponent d.root).2

/-- Its absolute norm is the rational prime. -/
theorem Datum.primeIdeal_absNorm (d : Datum) : d.primeIdeal.asIdeal.absNorm = d.rationalPrime := by
  letI : Fact d.rationalPrime.Prime := ⟨d.prime⟩
  letI : (primeOver d.rationalPrime d.translatedRoot d.exponent d.root).1.LiesOver
      (Ideal.span {(d.rationalPrime : ℤ)}) :=
    (primeOver d.rationalPrime d.translatedRoot d.exponent d.root).2.2
  have h := Ideal.pow_inertiaDeg d.rationalPrime
    (primeOver d.rationalPrime d.translatedRoot d.exponent d.root).1
  rw [primeOver_inertia d.rationalPrime d.translatedRoot d.exponent d.root, pow_one] at h
  exact h.symm

end
end Elkies28.K28RootDatum
