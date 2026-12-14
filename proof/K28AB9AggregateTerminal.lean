import K28AB8AggregateConsumer
import NonScalar.GeneratedAggregates.R000000R133640
import K28Audit.AxiomCheck

/-!
# Terminal instantiation of the accepted non-scalar ordinary aggregate

This is the only module that imports the generated non-scalar aggregate.  It
instantiates `K28AB8AggregateConsumer` with
`Elkies28.NonScalar.GeneratedAggregates.R000000R133640.ordinaryPiOn_0_133640`
and obtains the unconditional versions of the AB3--AB6 results (with only the
explicit `hgen` or `hcard` hypotheses where stated).  The parameterized proofs
live in `K28AB8AggregateConsumer.lean`, which is independent of this huge
import.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace Elkies28.K28AB9AggregateTerminal

noncomputable section

open Elkies28.K28OrdinaryPresentation Elkies28.K28OrdinarySemanticCompat
open Elkies28.K28IntegralKernelObstruction Elkies28.K28ModFourConsequence

/-- The accepted complete non-scalar interval. -/
theorem ordinaryPiOn_0_133640 :
    Elkies28.NonScalar.OrdinaryPiOn 0 133640 :=
  Elkies28.NonScalar.GeneratedAggregates.R000000R133640.ordinaryPiOn_0_133640

/-- All 149155 actual retained ordinary rows are principal ideals. -/
theorem ordinaryRows_all (i : Fin 149155) :
    ordinaryPi (FullData.A i) = 0 :=
  K28AB8AggregateConsumer.ordinaryRows_all ordinaryPiOn_0_133640 i

theorem fullDataModTwoRelations_le_ker_ordinaryPiModTwo :
    fullDataModTwoRelations ≤
      LinearMap.ker (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime) :=
  K28AB8AggregateConsumer.fullDataModTwoRelations_le_ker_ordinaryPiModTwo ordinaryPiOn_0_133640

theorem ordinary_modTwo_range_finrank_eq_twenty :
    Module.finrank (ZMod 2)
      (LinearMap.range (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime)) = 20 :=
  K28AB8AggregateConsumer.ordinary_modTwo_range_finrank_eq_twenty ordinaryPiOn_0_133640

theorem ordinary_modTwo_kernel_finrank_eq_92618 :
    Module.finrank (ZMod 2)
      (LinearMap.ker (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime)) = 92618 :=
  K28AB8AggregateConsumer.ordinary_modTwo_kernel_finrank_eq_92618 ordinaryPiOn_0_133640

theorem fullDataModTwoRelations_eq_ker_ordinaryPiModTwo :
    fullDataModTwoRelations =
      LinearMap.ker (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime) :=
  K28AB8AggregateConsumer.fullDataModTwoRelations_eq_ker_ordinaryPiModTwo ordinaryPiOn_0_133640

noncomputable def modTwoQuotientEquivRange :
    ((Fin 92638 → ZMod 2) ⧸ fullDataModTwoRelations) ≃ₗ[ZMod 2]
      LinearMap.range (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime) :=
  K28AB8AggregateConsumer.modTwoQuotientEquivRange ordinaryPiOn_0_133640

theorem ordinaryTwoPrimaryMap_injective :
    Function.Injective
      (K28AB2TwoPrimary.ordinaryTwoPrimaryMap ordinaryRows_all) :=
  K28AB8AggregateConsumer.ordinaryTwoPrimaryMap_injective ordinaryPiOn_0_133640

theorem twoPrimaryToOrdinary_injective :
    Function.Injective
      (K28AB4TwoPrimarySplit.twoPrimaryToOrdinary ordinaryRows_all) :=
  K28AB8AggregateConsumer.twoPrimaryToOrdinary_injective ordinaryPiOn_0_133640

theorem exists_leftInverse_twoPrimaryToOrdinary :
    ∃ r : OrdinaryClassGroup28 →+
        AddCommGroup.primaryComponent Presented 2,
      ∀ x, r (K28AB4TwoPrimarySplit.twoPrimaryToOrdinary ordinaryRows_all x) = x :=
  K28AB8AggregateConsumer.exists_leftInverse_twoPrimaryToOrdinary ordinaryPiOn_0_133640

noncomputable def ordinaryTwoPrimarySplit :
    OrdinaryClassGroup28 ≃+
      (Fin 20 → ZMod 2) ×
        (K28AB4TwoPrimarySplit.twoPrimaryRetraction ordinaryRows_all).ker :=
  K28AB8AggregateConsumer.ordinaryTwoPrimarySplit ordinaryPiOn_0_133640

noncomputable def twoPrimarySplit :
    OrdinaryClassGroup28 ≃+
      AddCommGroup.primaryComponent Presented 2 ×
        (K28AB4TwoPrimarySplit.twoPrimaryRetraction ordinaryRows_all).ker :=
  K28AB8AggregateConsumer.twoPrimarySplit ordinaryPiOn_0_133640

theorem ordinary_twoRank_eq_twenty_of_modTwo_surjective
    (hgen : Function.Surjective
      (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime)) :
    ClassCount.twoRank OrdinaryClassGroup28 = 20 :=
  K28AB8AggregateConsumer.ordinary_twoRank_eq_twenty_of_modTwo_surjective
    ordinaryPiOn_0_133640 hgen

theorem hiddenDim_eq_zero_of_modTwo_surjective
    (hgen : Function.Surjective
      (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime)) :
    Elkies28.K28HiddenCharacterBasis.hiddenDim = 0 :=
  K28AB8AggregateConsumer.hiddenDim_eq_zero_of_modTwo_surjective
    ordinaryPiOn_0_133640 hgen

theorem ordinaryTwoPrimaryMap_surjective_of_modTwo_surjective
    (hgen : Function.Surjective
      (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime)) :
    Function.Surjective
      (K28AB2TwoPrimary.ordinaryTwoPrimaryMap ordinaryRows_all) :=
  K28AB8AggregateConsumer.ordinaryTwoPrimaryMap_surjective_of_modTwo_surjective
    ordinaryPiOn_0_133640 hgen

theorem ordinary_twoPrimary_exp_two_of_modTwo_surjective
    (hgen : Function.Surjective
      (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime))
    (x : AddCommGroup.primaryComponent OrdinaryClassGroup28 2) :
    (2 : ℕ) • x = 0 :=
  K28AB8AggregateConsumer.ordinary_twoPrimary_exp_two_of_modTwo_surjective
    ordinaryPiOn_0_133640 hgen x

theorem ordinary_twoPrimary_card_of_modTwo_surjective
    (hgen : Function.Surjective
      (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime)) :
    Nat.card (AddCommGroup.primaryComponent OrdinaryClassGroup28 2) = 2 ^ 20 :=
  K28AB8AggregateConsumer.ordinary_twoPrimary_card_of_modTwo_surjective
    ordinaryPiOn_0_133640 hgen

noncomputable def ordinary_twoPrimary_equiv_of_modTwo_surjective
    (hgen : Function.Surjective
      (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime)) :
    AddCommGroup.primaryComponent OrdinaryClassGroup28 2 ≃+ (Fin 20 → ZMod 2) :=
  K28AB8AggregateConsumer.ordinary_twoPrimary_equiv_of_modTwo_surjective
    ordinaryPiOn_0_133640 hgen

theorem ordinary_classNumber_factorization_two_of_modTwo_surjective
    (hgen : Function.Surjective
      (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime)) :
    (NumberField.classNumber K28Cubic.K).factorization 2 = 20 :=
  K28AB8AggregateConsumer.ordinary_classNumber_factorization_two_of_modTwo_surjective
    ordinaryPiOn_0_133640 hgen

theorem ordinary_classNumber_two_pow_dvd_of_modTwo_surjective
    (hgen : Function.Surjective
      (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime)) :
    2 ^ 20 ∣ NumberField.classNumber K28Cubic.K :=
  K28AB8AggregateConsumer.ordinary_classNumber_two_pow_dvd_of_modTwo_surjective
    ordinaryPiOn_0_133640 hgen

theorem ordinary_classNumber_not_two_pow_succ_dvd_of_modTwo_surjective
    (hgen : Function.Surjective
      (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime)) :
    ¬ 2 ^ 21 ∣ NumberField.classNumber K28Cubic.K :=
  K28AB8AggregateConsumer.ordinary_classNumber_not_two_pow_succ_dvd_of_modTwo_surjective
    ordinaryPiOn_0_133640 hgen

theorem fullMatrixRelations_eq_ker_of_presented_card
    (hcard : Nat.card Presented = 2 ^ 20) :
    fullMatrixRelations = LinearMap.ker ordinaryPi :=
  K28AB8AggregateConsumer.fullMatrixRelations_eq_ker_of_presented_card
    ordinaryPiOn_0_133640 hcard

theorem exists_odd_nsmul_mem_fullMatrixRelations_of_mem_ker
    {x : OrdinaryCoordinates}
    (hx : x ∈ LinearMap.ker K28OrdinaryPresentation.ordinaryPi) :
    ∃ d : ℕ, Odd d ∧ d • x ∈ fullMatrixRelations :=
  K28AB8AggregateConsumer.exists_odd_nsmul_mem_fullMatrixRelations_of_mem_ker
    ordinaryPiOn_0_133640 hx

end

end Elkies28.K28AB9AggregateTerminal

#print sig Elkies28.K28AB9AggregateTerminal.ordinaryPiOn_0_133640
#print sig Elkies28.K28AB9AggregateTerminal.ordinaryRows_all
#print sig Elkies28.K28AB9AggregateTerminal.fullDataModTwoRelations_le_ker_ordinaryPiModTwo
#print sig Elkies28.K28AB9AggregateTerminal.ordinary_modTwo_range_finrank_eq_twenty
#print sig Elkies28.K28AB9AggregateTerminal.ordinary_modTwo_kernel_finrank_eq_92618
#print sig Elkies28.K28AB9AggregateTerminal.fullDataModTwoRelations_eq_ker_ordinaryPiModTwo
#print sig Elkies28.K28AB9AggregateTerminal.modTwoQuotientEquivRange
#print sig Elkies28.K28AB9AggregateTerminal.ordinaryTwoPrimaryMap_injective
#print sig Elkies28.K28AB9AggregateTerminal.twoPrimaryToOrdinary_injective
#print sig Elkies28.K28AB9AggregateTerminal.exists_leftInverse_twoPrimaryToOrdinary
#print sig Elkies28.K28AB9AggregateTerminal.ordinaryTwoPrimarySplit
#print sig Elkies28.K28AB9AggregateTerminal.twoPrimarySplit
#print sig Elkies28.K28AB9AggregateTerminal.ordinary_twoRank_eq_twenty_of_modTwo_surjective
#print sig Elkies28.K28AB9AggregateTerminal.hiddenDim_eq_zero_of_modTwo_surjective
#print sig Elkies28.K28AB9AggregateTerminal.ordinaryTwoPrimaryMap_surjective_of_modTwo_surjective
#print sig Elkies28.K28AB9AggregateTerminal.ordinary_twoPrimary_exp_two_of_modTwo_surjective
#print sig Elkies28.K28AB9AggregateTerminal.ordinary_twoPrimary_card_of_modTwo_surjective
#print sig Elkies28.K28AB9AggregateTerminal.ordinary_twoPrimary_equiv_of_modTwo_surjective
#print sig Elkies28.K28AB9AggregateTerminal.ordinary_classNumber_factorization_two_of_modTwo_surjective
#print sig Elkies28.K28AB9AggregateTerminal.ordinary_classNumber_two_pow_dvd_of_modTwo_surjective
#print sig Elkies28.K28AB9AggregateTerminal.ordinary_classNumber_not_two_pow_succ_dvd_of_modTwo_surjective
#print sig Elkies28.K28AB9AggregateTerminal.fullMatrixRelations_eq_ker_of_presented_card
#print sig Elkies28.K28AB9AggregateTerminal.exists_odd_nsmul_mem_fullMatrixRelations_of_mem_ker
#print axioms Elkies28.K28AB9AggregateTerminal.ordinaryPiOn_0_133640
#print axioms Elkies28.K28AB9AggregateTerminal.ordinaryRows_all
#print axioms Elkies28.K28AB9AggregateTerminal.fullDataModTwoRelations_le_ker_ordinaryPiModTwo
#print axioms Elkies28.K28AB9AggregateTerminal.ordinary_modTwo_range_finrank_eq_twenty
#print axioms Elkies28.K28AB9AggregateTerminal.ordinary_modTwo_kernel_finrank_eq_92618
#print axioms Elkies28.K28AB9AggregateTerminal.fullDataModTwoRelations_eq_ker_ordinaryPiModTwo
#print axioms Elkies28.K28AB9AggregateTerminal.modTwoQuotientEquivRange
#print axioms Elkies28.K28AB9AggregateTerminal.ordinaryTwoPrimaryMap_injective
#print axioms Elkies28.K28AB9AggregateTerminal.twoPrimaryToOrdinary_injective
#print axioms Elkies28.K28AB9AggregateTerminal.exists_leftInverse_twoPrimaryToOrdinary
#print axioms Elkies28.K28AB9AggregateTerminal.ordinaryTwoPrimarySplit
#print axioms Elkies28.K28AB9AggregateTerminal.twoPrimarySplit
#print axioms Elkies28.K28AB9AggregateTerminal.ordinary_twoRank_eq_twenty_of_modTwo_surjective
#print axioms Elkies28.K28AB9AggregateTerminal.hiddenDim_eq_zero_of_modTwo_surjective
#print axioms Elkies28.K28AB9AggregateTerminal.ordinaryTwoPrimaryMap_surjective_of_modTwo_surjective
#print axioms Elkies28.K28AB9AggregateTerminal.ordinary_twoPrimary_exp_two_of_modTwo_surjective
#print axioms Elkies28.K28AB9AggregateTerminal.ordinary_twoPrimary_card_of_modTwo_surjective
#print axioms Elkies28.K28AB9AggregateTerminal.ordinary_twoPrimary_equiv_of_modTwo_surjective
#print axioms Elkies28.K28AB9AggregateTerminal.ordinary_classNumber_factorization_two_of_modTwo_surjective
#print axioms Elkies28.K28AB9AggregateTerminal.ordinary_classNumber_two_pow_dvd_of_modTwo_surjective
#print axioms Elkies28.K28AB9AggregateTerminal.ordinary_classNumber_not_two_pow_succ_dvd_of_modTwo_surjective
#print axioms Elkies28.K28AB9AggregateTerminal.fullMatrixRelations_eq_ker_of_presented_card
#print axioms Elkies28.K28AB9AggregateTerminal.exists_odd_nsmul_mem_fullMatrixRelations_of_mem_ker
assert_axioms_only Elkies28.K28AB9AggregateTerminal.ordinaryPiOn_0_133640
assert_axioms_only Elkies28.K28AB9AggregateTerminal.ordinaryRows_all
assert_axioms_only Elkies28.K28AB9AggregateTerminal.fullDataModTwoRelations_le_ker_ordinaryPiModTwo
assert_axioms_only Elkies28.K28AB9AggregateTerminal.ordinary_modTwo_range_finrank_eq_twenty
assert_axioms_only Elkies28.K28AB9AggregateTerminal.ordinary_modTwo_kernel_finrank_eq_92618
assert_axioms_only Elkies28.K28AB9AggregateTerminal.fullDataModTwoRelations_eq_ker_ordinaryPiModTwo
assert_axioms_only Elkies28.K28AB9AggregateTerminal.modTwoQuotientEquivRange
assert_axioms_only Elkies28.K28AB9AggregateTerminal.ordinaryTwoPrimaryMap_injective
assert_axioms_only Elkies28.K28AB9AggregateTerminal.twoPrimaryToOrdinary_injective
assert_axioms_only Elkies28.K28AB9AggregateTerminal.exists_leftInverse_twoPrimaryToOrdinary
assert_axioms_only Elkies28.K28AB9AggregateTerminal.ordinaryTwoPrimarySplit
assert_axioms_only Elkies28.K28AB9AggregateTerminal.twoPrimarySplit
assert_axioms_only Elkies28.K28AB9AggregateTerminal.ordinary_twoRank_eq_twenty_of_modTwo_surjective
assert_axioms_only Elkies28.K28AB9AggregateTerminal.hiddenDim_eq_zero_of_modTwo_surjective
assert_axioms_only Elkies28.K28AB9AggregateTerminal.ordinaryTwoPrimaryMap_surjective_of_modTwo_surjective
assert_axioms_only Elkies28.K28AB9AggregateTerminal.ordinary_twoPrimary_exp_two_of_modTwo_surjective
assert_axioms_only Elkies28.K28AB9AggregateTerminal.ordinary_twoPrimary_card_of_modTwo_surjective
assert_axioms_only Elkies28.K28AB9AggregateTerminal.ordinary_twoPrimary_equiv_of_modTwo_surjective
assert_axioms_only Elkies28.K28AB9AggregateTerminal.ordinary_classNumber_factorization_two_of_modTwo_surjective
assert_axioms_only Elkies28.K28AB9AggregateTerminal.ordinary_classNumber_two_pow_dvd_of_modTwo_surjective
assert_axioms_only Elkies28.K28AB9AggregateTerminal.ordinary_classNumber_not_two_pow_succ_dvd_of_modTwo_surjective
assert_axioms_only Elkies28.K28AB9AggregateTerminal.fullMatrixRelations_eq_ker_of_presented_card
assert_axioms_only Elkies28.K28AB9AggregateTerminal.exists_odd_nsmul_mem_fullMatrixRelations_of_mem_ker
