import Mathlib

/-!
# Principal fractional ideals to finite-place valuations

Bounded interface for equation (11) in DKSW arXiv:2310.16399v1, p. 9.
The equality `(u) = ∏ v ^ d v` is an explicit hypothesis, not a theorem proved
here.  Its coefficients are read using `FractionalIdeal.count_finsuppProd`.
No ray-class group, annihilation, or global-unit statement is assumed.
-/

noncomputable section
open scoped nonZeroDivisors
open IsDedekindDomain WithZero

namespace DKSW.PrincipalDivisor

variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- The multiplicative valuation of a nonzero principal generator is recovered
from the prime factorization of its principal fractional ideal. -/
theorem valuation_inv_eq_exp_count (v : HeightOneSpectrum R) (x : K) (hx : x ≠ 0) :
    (v.valuation K x)⁻¹ =
      WithZero.exp (FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ x)) := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective R x
  obtain ⟨ha_ne, hb_ne⟩ : a ≠ 0 ∧ b ≠ 0 := by simpa using hx
  have h_span_eq : FractionalIdeal.spanSingleton R⁰
        (algebraMap R K a / algebraMap R K b) =
      FractionalIdeal.spanSingleton R⁰ (algebraMap R K b)⁻¹ *
        (Ideal.span {a} : Ideal R) := by
    rw [FractionalIdeal.coeIdeal_span_singleton, ← FractionalIdeal.div_spanSingleton,
      FractionalIdeal.spanSingleton_div_spanSingleton]
  rw [FractionalIdeal.count_well_defined K v
      (FractionalIdeal.spanSingleton_ne_zero_iff.2 hx) h_span_eq,
    map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_if_neg v ha_ne,
    HeightOneSpectrum.intValuation_if_neg v hb_ne,
    ← WithZero.exp_sub, ← WithZero.exp_neg, neg_sub_neg, neg_sub]

/-- The normalized additive order of `x` is exactly the coefficient of `(x)`.
Here `ord = -log` agrees with the summand in `DKSWDyadicUnits`. -/
theorem neg_log_valuation_eq_count (v : HeightOneSpectrum R) {x : K} (hx : x ≠ 0) :
    -(v.valuation K x).log =
      FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ x) := by
  have h := valuation_inv_eq_exp_count v x hx
  have hval : v.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  calc
    -(v.valuation K x).log = ((v.valuation K x)⁻¹).log := (WithZero.log_inv _).symm
    _ = (WithZero.exp (FractionalIdeal.count K v
        (FractionalIdeal.spanSingleton R⁰ x))).log := by rw [h]
    _ = FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ x) :=
      WithZero.log_exp _

/-- **Generator comparison for an honest (11)-shaped relation.**  The finitely
supported integer coefficients `d` are precisely the normalized orders of `u`.
The hypothesis is an equality of actual fractional ideals, not of abstract
coefficient vectors. -/
theorem neg_log_valuation_eq_of_principal_eq
    (d : HeightOneSpectrum R →₀ ℤ) (u : K) (hu : u ≠ 0)
    (h11 : FractionalIdeal.spanSingleton R⁰ u =
      d.prod (fun v n => (v.asIdeal : FractionalIdeal R⁰ K) ^ n))
    (v : HeightOneSpectrum R) :
    -(v.valuation K u).log = d v := by
  calc
    -(v.valuation K u).log =
        FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ u) :=
      neg_log_valuation_eq_count v hu
    _ = FractionalIdeal.count K v
        (d.prod (fun v n => (v.asIdeal : FractionalIdeal R⁰ K) ^ n)) := by rw [h11]
    _ = d v := FractionalIdeal.count_finsuppProd K v d

/-- The actual multiplicative finite-place valuation is `exp (-d_v)`. -/
theorem valuation_eq_exp_neg_of_principal_eq
    (d : HeightOneSpectrum R →₀ ℤ) (u : K) (hu : u ≠ 0)
    (h11 : FractionalIdeal.spanSingleton R⁰ u =
      d.prod (fun v n => (v.asIdeal : FractionalIdeal R⁰ K) ^ n))
    (v : HeightOneSpectrum R) :
    v.valuation K u = WithZero.exp (-(d v)) := by
  have hne : v.valuation K u ≠ 0 := (Valuation.ne_zero_iff _).2 hu
  have hlog : (v.valuation K u).log = -(d v) := by
    have h := neg_log_valuation_eq_of_principal_eq d u hu h11 v
    linarith
  calc
    v.valuation K u = WithZero.exp (v.valuation K u).log := (WithZero.exp_log hne).symm
    _ = WithZero.exp (-(d v)) := by rw [hlog]

/-- Off the support of the explicit divisor, the generator has valuation one
(equivalently additive order zero). -/
theorem valuation_eq_one_of_principal_eq_of_notMem_support
    (d : HeightOneSpectrum R →₀ ℤ) (u : K) (hu : u ≠ 0)
    (h11 : FractionalIdeal.spanSingleton R⁰ u =
      d.prod (fun v n => (v.asIdeal : FractionalIdeal R⁰ K) ^ n))
    {v : HeightOneSpectrum R} (hv : v ∉ d.support) :
    v.valuation K u = 1 := by
  rw [valuation_eq_exp_neg_of_principal_eq d u hu h11 v,
    Finsupp.notMem_support_iff.1 hv, neg_zero, WithZero.exp_zero]

/-- The regular two-place divisor occurring in the scalar model of (11).
No group action is needed for this coefficient readout. -/
def twoPrimeDivisor (P Q : HeightOneSpectrum R) (a b : ℤ) :
    HeightOneSpectrum R →₀ ℤ := Finsupp.single P a + Finsupp.single Q b

@[simp] theorem twoPrimeDivisor_left {P Q : HeightOneSpectrum R} (hPQ : P ≠ Q) (a b : ℤ) :
    twoPrimeDivisor P Q a b P = a := by simp [twoPrimeDivisor, hPQ]

@[simp] theorem twoPrimeDivisor_right {P Q : HeightOneSpectrum R} (hPQ : P ≠ Q) (a b : ℤ) :
    twoPrimeDivisor P Q a b Q = b := by simp [twoPrimeDivisor, hPQ]

@[simp] theorem twoPrimeDivisor_off {P Q w : HeightOneSpectrum R}
    (hwP : w ≠ P) (hwQ : w ≠ Q) (a b : ℤ) : twoPrimeDivisor P Q a b w = 0 := by
  simp [twoPrimeDivisor, hwP, hwQ]

/-- Positive support control: at `P` the conclusion is the chosen coefficient
`a`, not the off-orbit value zero. -/
theorem neg_log_at_first_of_principal_eq_twoPrime
    {P Q : HeightOneSpectrum R} (hPQ : P ≠ Q) (a b : ℤ) (u : K) (hu : u ≠ 0)
    (h11 : FractionalIdeal.spanSingleton R⁰ u =
      (twoPrimeDivisor P Q a b).prod
        (fun v n => (v.asIdeal : FractionalIdeal R⁰ K) ^ n)) :
    -(P.valuation K u).log = a := by
  rw [neg_log_valuation_eq_of_principal_eq _ u hu h11 P, twoPrimeDivisor_left hPQ]

/-- Off-orbit conclusion for the two-place model, directly in the value group
used by `FinPlace.valuation`. -/
theorem valuation_eq_one_off_twoPrimes
    {P Q w : HeightOneSpectrum R} (hwP : w ≠ P) (hwQ : w ≠ Q)
    (a b : ℤ) (u : K) (hu : u ≠ 0)
    (h11 : FractionalIdeal.spanSingleton R⁰ u =
      (twoPrimeDivisor P Q a b).prod
        (fun v n => (v.asIdeal : FractionalIdeal R⁰ K) ^ n)) :
    w.valuation K u = 1 := by
  rw [valuation_eq_exp_neg_of_principal_eq _ u hu h11 w,
    twoPrimeDivisor_off hwP hwQ, neg_zero, WithZero.exp_zero]

#print axioms valuation_inv_eq_exp_count
#print axioms neg_log_valuation_eq_count
#print axioms neg_log_valuation_eq_of_principal_eq
#print axioms valuation_eq_exp_neg_of_principal_eq
#print axioms valuation_eq_one_of_principal_eq_of_notMem_support
#print axioms neg_log_at_first_of_principal_eq_twoPrime
#print axioms valuation_eq_one_off_twoPrimes

end DKSW.PrincipalDivisor
