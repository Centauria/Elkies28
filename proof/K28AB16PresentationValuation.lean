import K28AB12PowerAnnihilator
import K28Audit.AxiomCheck

set_option maxRecDepth 1000000

/-!
# AB16: exact two-adic valuation of the actual presented cardinality

AB12 proved `Nat.card Presented = 2^20 * m` with `m` odd.  This module
records the resulting exact two-adic valuation, the exclusion of `2^21`,
and the equivalence between being below `2^21` and being exactly `2^20`.
These are unconditional facts about the literal presentation, independent
of the still-missing odd-part/global-index certificate.
-/

namespace Elkies28.K28AB16PresentationValuation

open K28IntegralKernelObstruction K28ModFourConsequence

noncomputable section

theorem presented_card_factorization_two :
    (Nat.card Presented).factorization 2 = 20 := by
  classical
  letI : Finite Presented := K28ActualModFourMath.finite_literal
  obtain ⟨m, hm_odd, hm⟩ :=
    K28AB12PowerAnnihilator.presented_card_eq_two_pow_twenty_mul_odd
  have hPne : Nat.card Presented ≠ 0 :=
    Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
  have hmne : m ≠ 0 := by
    intro hm0
    rw [hm, hm0, mul_zero] at hPne
    exact hPne rfl
  have hfac : (Nat.card Presented).factorization 2 =
      (2 ^ 20).factorization 2 + m.factorization 2 := by
    rw [hm, Nat.factorization_mul (pow_ne_zero 20 (by norm_num)) hmne]
    simp
  have hmfac : m.factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    exact hm_odd.not_two_dvd_nat
  have hpowfac : (2 ^ 20).factorization 2 = 20 :=
    Nat.factorization_pow_self Nat.prime_two
  calc
    (Nat.card Presented).factorization 2 =
        (2 ^ 20).factorization 2 + m.factorization 2 := hfac
    _ = 20 + 0 := by rw [hpowfac, hmfac]
    _ = 20 := add_zero 20

theorem presented_card_two_pow_dvd : 2 ^ 20 ∣ Nat.card Presented := by
  classical
  letI : Finite Presented := K28ActualModFourMath.finite_literal
  have hPne : Nat.card Presented ≠ 0 :=
    Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hPne).mpr
    (by rw [presented_card_factorization_two])

theorem presented_card_not_two_pow_succ_dvd :
    ¬ 2 ^ 21 ∣ Nat.card Presented := by
  classical
  letI : Finite Presented := K28ActualModFourMath.finite_literal
  have hPne : Nat.card Presented ≠ 0 :=
    Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
  intro h
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hPne).mp h
  rw [presented_card_factorization_two] at hle
  omega

theorem presented_card_eq_two_pow_twenty_of_lt_two_pow_succ
    (hlt : Nat.card Presented < 2 ^ 21) :
    Nat.card Presented = 2 ^ 20 := by
  classical
  letI : Finite Presented := K28ActualModFourMath.finite_literal
  obtain ⟨m, _hm_odd, hm⟩ :=
    K28AB12PowerAnnihilator.presented_card_eq_two_pow_twenty_mul_odd
  have hPne : Nat.card Presented ≠ 0 :=
    Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
  have hmne : m ≠ 0 := by
    intro hm0
    rw [hm, hm0, mul_zero] at hPne
    exact hPne rfl
  have hpow21 : 2 ^ 21 = 2 ^ 20 * 2 := by norm_num
  have hmle : m < 2 := by
    by_contra hmnot
    have hm2 : 2 ≤ m := Nat.le_of_not_lt hmnot
    have hge : 2 ^ 21 ≤ Nat.card Presented := by
      rw [hm, hpow21]
      exact Nat.mul_le_mul_left (2 ^ 20) hm2
    omega
  have hm1 : m = 1 := by omega
  rw [hm, hm1, mul_one]

theorem presented_card_lt_two_pow_succ_iff :
    Nat.card Presented < 2 ^ 21 ↔ Nat.card Presented = 2 ^ 20 := by
  constructor
  · exact presented_card_eq_two_pow_twenty_of_lt_two_pow_succ
  · intro h
    rw [h]
    norm_num

#print sig presented_card_factorization_two
#print sig presented_card_two_pow_dvd
#print sig presented_card_not_two_pow_succ_dvd
#print sig presented_card_eq_two_pow_twenty_of_lt_two_pow_succ
#print sig presented_card_lt_two_pow_succ_iff

#print axioms presented_card_factorization_two
#print axioms presented_card_two_pow_dvd
#print axioms presented_card_not_two_pow_succ_dvd
#print axioms presented_card_eq_two_pow_twenty_of_lt_two_pow_succ
#print axioms presented_card_lt_two_pow_succ_iff
assert_axioms_only
  presented_card_factorization_two
  presented_card_two_pow_dvd
  presented_card_not_two_pow_succ_dvd
  presented_card_eq_two_pow_twenty_of_lt_two_pow_succ
  presented_card_lt_two_pow_succ_iff

end

end Elkies28.K28AB16PresentationValuation
