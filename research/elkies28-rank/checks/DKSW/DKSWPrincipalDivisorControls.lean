import DKSWPrincipalDivisor

/-! Concrete positive/negative controls over `ℚ`, independent of DKSW. -/
noncomputable section
open scoped nonZeroDivisors
open IsDedekindDomain WithZero
open DKSW.PrincipalDivisor

namespace DKSW.PrincipalDivisor.RationalControl

private lemma prime_span_two : Prime (Ideal.span {(2 : ℤ)}) :=
  Ideal.prime_of_isPrime (Ideal.span_singleton_eq_bot.not.2 (by norm_num))
    ((Ideal.span_singleton_prime (by norm_num)).2 Int.prime_two)

private lemma prime_span_three : Prime (Ideal.span {(3 : ℤ)}) :=
  Ideal.prime_of_isPrime (Ideal.span_singleton_eq_bot.not.2 (by norm_num))
    ((Ideal.span_singleton_prime (by norm_num)).2 Int.prime_three)

/-- The genuine height-one prime `(2)` of `ℤ`. -/
def P2 : HeightOneSpectrum ℤ := HeightOneSpectrum.ofPrime prime_span_two

/-- The genuine height-one prime `(3)` of `ℤ`. -/
def P3 : HeightOneSpectrum ℤ := HeightOneSpectrum.ofPrime prime_span_three

@[simp] lemma P2_asIdeal : P2.asIdeal = Ideal.span {(2 : ℤ)} :=
  IsDedekindDomain.HeightOneSpectrum.ofPrime_asIdeal _

@[simp] lemma P3_asIdeal : P3.asIdeal = Ideal.span {(3 : ℤ)} :=
  IsDedekindDomain.HeightOneSpectrum.ofPrime_asIdeal _

lemma P3_ne_P2 : P3 ≠ P2 := by
  intro h
  have hi : Ideal.span {(3 : ℤ)} = Ideal.span {(2 : ℤ)} := by
    rw [← P3_asIdeal, ← P2_asIdeal, h]
  have hm : (2 : ℤ) ∈ Ideal.span {(3 : ℤ)} := by
    rw [hi]
    exact Ideal.mem_span_singleton_self _
  rw [Ideal.mem_span_singleton] at hm
  norm_num at hm

/-- An honest principal-ideal/prime-factorization relation for `(2 : ℚ)`.
This is the relation consumed below; it is neither an axiom nor a DKSW input. -/
lemma span_two_eq_prime :
    FractionalIdeal.spanSingleton ℤ⁰ (2 : ℚ) =
      (Finsupp.single P2 (1 : ℤ)).prod
        (fun v n => (v.asIdeal : FractionalIdeal ℤ⁰ ℚ) ^ n) := by
  classical
  simp only [Finsupp.prod_single_index, zpow_zero, zpow_one]
  rw [P2_asIdeal, FractionalIdeal.coeIdeal_span_singleton]
  norm_num [P2]

/-- Positive (on-support) control: the normalized additive order at `P2` is
one, not zero. -/
theorem order_at_P2 : -(P2.valuation ℚ (2 : ℚ)).log = 1 := by
  rw [neg_log_valuation_eq_of_principal_eq _ _ (by norm_num) span_two_eq_prime P2]
  simp

/-- Negative (off-support) control: at the distinct prime `P3`, the actual
multiplicative valuation is one. -/
theorem valuation_at_P3 : P3.valuation ℚ (2 : ℚ) = 1 := by
  apply valuation_eq_one_of_principal_eq_of_notMem_support _ _ (by norm_num)
    span_two_eq_prime
  simp [P3_ne_P2]

#print axioms span_two_eq_prime
#print axioms order_at_P2
#print axioms valuation_at_P3

end DKSW.PrincipalDivisor.RationalControl
