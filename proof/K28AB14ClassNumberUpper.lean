import K28ActualTwoTorsionShort
import K28AB13ClassNumberGeneration
import K28Audit.AxiomCheck

set_option maxRecDepth 1000000

/-!
# AB14: an upper bound below `2^21` closes the class number and generation

The unconditional lower bound `2^20 ∣ classNumber K28` is available from
`K28ActualTwoTorsionShort`.  Consequently, any proof of
`classNumber K28 < 2^21` forces `classNumber K28 = 2^20`; under the actual
rows and mod-two generation, AB13 then supplies integral generation.
-/

namespace Elkies28.K28AB14ClassNumberUpper

open K28IntegralKernelObstruction K28ModFourConsequence
open K28OrdinarySemanticCompat

noncomputable section

/-- The unconditional `2^20` divisibility forces the class number to be `2^20`
as soon as it is known to be below `2^21`. -/
theorem ordinary_classNumber_eq_two_pow_twenty_of_lt_two_pow_succ
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    NumberField.classNumber K28Cubic.K = 2 ^ 20 := by
  have hdvd : 2 ^ 20 ∣ NumberField.classNumber K28Cubic.K :=
    (K28ActualTwoTorsionShort.twenty_le_twoRank_and_two_pow_twenty_dvd_classNumber).2
  obtain ⟨m, hm⟩ := hdvd
  have hpow21 : 2 ^ 21 = 2 ^ 20 * 2 := by norm_num
  have hmpos : 0 < m := by
    by_contra hm0
    have hmzero : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hmzero, mul_zero] at hm
    exact NumberField.classNumber_ne_zero K28Cubic.K hm
  have hmle : m ≤ 1 := by
    by_contra hm1
    have hm2 : 2 ≤ m := Nat.succ_le_of_lt (Nat.lt_of_not_le hm1)
    have hle : 2 ^ 21 ≤ NumberField.classNumber K28Cubic.K := by
      rw [hm, hpow21]
      exact Nat.mul_le_mul_left (2 ^ 20) hm2
    omega
  have hm1 : m = 1 := Nat.le_antisymm hmle hmpos
  rw [hm, hm1, mul_one]

/-- Under the actual rows and mod-two generation, an upper bound below `2^21`
for the class number yields actual integral generation. -/
theorem ordinaryPi_surjective_of_raw_relations_and_modTwo_surjective_lt_two_pow_succ
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hgen : Function.Surjective
      (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime))
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    Function.Surjective K28OrdinaryPresentation.ordinaryPi :=
  K28AB13ClassNumberGeneration.ordinaryPi_surjective_of_raw_relations_and_modTwo_surjective_classNumber
    hrows hgen
    (ordinary_classNumber_eq_two_pow_twenty_of_lt_two_pow_succ hlt)

#print sig ordinary_classNumber_eq_two_pow_twenty_of_lt_two_pow_succ
#print sig ordinaryPi_surjective_of_raw_relations_and_modTwo_surjective_lt_two_pow_succ
#print axioms ordinary_classNumber_eq_two_pow_twenty_of_lt_two_pow_succ
#print axioms ordinaryPi_surjective_of_raw_relations_and_modTwo_surjective_lt_two_pow_succ
assert_axioms_only
  ordinary_classNumber_eq_two_pow_twenty_of_lt_two_pow_succ
  ordinaryPi_surjective_of_raw_relations_and_modTwo_surjective_lt_two_pow_succ

end

end Elkies28.K28AB14ClassNumberUpper
