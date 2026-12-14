import K28JointIndependence
import K28ActualArithmetic
import K28Audit.AxiomCheck

open NumberField

noncomputable section

namespace Elkies28.K28JointIdealDimension

open Elkies28.K28HiddenCharacterBasis
open Elkies28.K28JointIndependence
open Elkies28.K28IntegralKernelObstruction

/-- The joint retained/hidden square-class family gives a strong power-of-two divisor
of the genuine ordinary class-group cardinality. -/
theorem two_pow_twenty_add_hiddenDim_dvd_natCard :
    2 ^ (20 + hiddenDim) ∣ Nat.card OrdinaryClassGroup28 := by
  exact (Nat.pow_dvd_pow 2 twenty_add_hiddenDim_le_twoRank).trans
    (ClassCount.two_pow_twoRank_dvd_card (C := OrdinaryClassGroup28))

/-- The same power of two divides the standard number-field class number. -/
theorem two_pow_twenty_add_hiddenDim_dvd_classNumber :
    2 ^ (20 + hiddenDim) ∣ NumberField.classNumber K28Cubic.K := by
  rw [← K28AnalyticClassNumber.natCard_ordinaryClassGroup]
  exact two_pow_twenty_add_hiddenDim_dvd_natCard

/-- The unconditional class-number consequence of the joint independence bound. -/
theorem two_pow_twenty_add_hiddenDim_le_classNumber :
    2 ^ (20 + hiddenDim) ≤ NumberField.classNumber K28Cubic.K := by
  exact Nat.le_of_dvd (NumberField.classNumber_pos K28Cubic.K)
    two_pow_twenty_add_hiddenDim_dvd_classNumber

/-- A strict rank gap upgrades the joint lower bound to a strict class-number bound. -/
theorem two_pow_twenty_add_hiddenDim_lt_classNumber_of_lt_twoRank
    (hr : 20 + hiddenDim < ClassCount.twoRank OrdinaryClassGroup28) :
    2 ^ (20 + hiddenDim) < NumberField.classNumber K28Cubic.K := by
  rw [← K28AnalyticClassNumber.natCard_ordinaryClassGroup]
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hr).trans_le
    (Nat.le_of_dvd Nat.card_pos
      (ClassCount.two_pow_twoRank_dvd_card (C := OrdinaryClassGroup28)))

#print sig two_pow_twenty_add_hiddenDim_dvd_natCard
#print sig two_pow_twenty_add_hiddenDim_dvd_classNumber
#print sig two_pow_twenty_add_hiddenDim_le_classNumber
#print sig two_pow_twenty_add_hiddenDim_lt_classNumber_of_lt_twoRank

#print axioms two_pow_twenty_add_hiddenDim_dvd_natCard
#print axioms two_pow_twenty_add_hiddenDim_dvd_classNumber
#print axioms two_pow_twenty_add_hiddenDim_le_classNumber
#print axioms two_pow_twenty_add_hiddenDim_lt_classNumber_of_lt_twoRank

assert_axioms_only two_pow_twenty_add_hiddenDim_dvd_natCard
  two_pow_twenty_add_hiddenDim_dvd_classNumber
assert_axioms_only two_pow_twenty_add_hiddenDim_le_classNumber
  two_pow_twenty_add_hiddenDim_lt_classNumber_of_lt_twoRank

end Elkies28.K28JointIdealDimension
