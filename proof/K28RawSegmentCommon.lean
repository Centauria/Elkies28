import K28PrimeThree

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28RawSegment

noncomputable section

/-- Evaluation of the translated monic K28 model modulo a numerical prime. -/
def hEval (p : ℕ) (t : ZMod p) : ZMod p :=
  t ^ 3 + (K28Cubic.cubA : ZMod p) * t + (K28Cubic.cubC : ZMod p)

/-- Evaluation of the original nonmonic raw relation-matrix model modulo `p`. -/
def rawEval (p : ℕ) (r : ZMod p) : ZMod p :=
  (K28Cubic.c1 : ZMod p) * r ^ 3 + (K28Cubic.c2 : ZMod p) * r ^ 2 +
    (K28Cubic.c3 : ZMod p) * r + (K28Cubic.c4 : ZMod p)

/-- Exact raw/translated-root convention: the label `r` is sent to
`t = -(c1*r+k)` modulo `p`, with columns and ideals ordered by raw `r`-label. -/
theorem rawEval_model_change (p : ℕ) (r t : ZMod p)
    (hrt : -((K28Cubic.c1 : ZMod p) * r + (K28Cubic.k : ZMod p)) = t) :
    (K28Cubic.c1 : ZMod p) ^ 3 * rawEval p r = -(K28Cubic.c1 : ZMod p) * hEval p t := by
  rw [← hrt]
  norm_num [rawEval, hEval, K28Cubic.c1, K28Cubic.c2, K28Cubic.c3, K28Cubic.c4,
    K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]
  ring

theorem rawRoot_is_root (p : ℕ) [Fact p.Prime] (r t : ZMod p)
    (hrt : -((K28Cubic.c1 : ZMod p) * r + (K28Cubic.k : ZMod p)) = t)
    (ht : hEval p t = 0) (hc1 : (K28Cubic.c1 : ZMod p) ≠ 0) : rawEval p r = 0 := by
  have h := rawEval_model_change p r t hrt
  rw [ht, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 hc1)

/-- Conductor-coprime check used by Kummer--Dedekind for the genuine maximal order. -/
theorem not_dvd_exponent_of_norm (p : ℕ)
    (hp : ¬ p ∣ (4 * K28Cubic.cubA ^ 3 + 27 * K28Cubic.cubC ^ 2).natAbs) :
    ¬ p ∣ RingOfIntegers.exponent Elkies28.K28PrimeThree.theta := by
  intro h
  have h' := h.trans (Elkies28.K28PrimeThree.exponent_dvd_norm_derivative
    Elkies28.K28PrimeThree.theta Elkies28.K28PrimeThree.theta_generates)
  rw [Elkies28.K28PrimeThree.norm_derivative_int] at h'
  exact hp h'

#print axioms Elkies28.K28RawSegment.rawEval_model_change
#print axioms Elkies28.K28RawSegment.rawRoot_is_root
#print axioms Elkies28.K28RawSegment.not_dvd_exponent_of_norm

end
end Elkies28.K28RawSegment
