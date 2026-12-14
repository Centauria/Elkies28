import K28AB7AggregateRows
import K28AB3ModTwoExact
import K28AB4TwoPrimarySplit
import K28AB5ModTwoGeneration
import K28AB6IntegralKernel
import K28Audit.AxiomCheck

/-!
# Consumption of the accepted non-scalar ordinary interval

This module takes the accepted interval as an explicit hypothesis and combines
it with the scalar tail to obtain all 149155 actual ordinary integer row
relations, then discharges the `hrows` premise of AB3--AB6.  Only `hgen`
(ordinary mod-two generation) remains in the two-primary structure statements,
and only `hcard` (`Nat.card Presented = 2 ^ 20`) remains in the integral-kernel
exactness statement.  The separate terminal module
`K28AB9AggregateTerminal` imports the generated aggregate theorem and applies
this consumer.

The huge aggregate import occurs only in `K28AB9AggregateTerminal`.  All
generic algebraic modules remain independent of the non-scalar proof tree.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace Elkies28.K28AB8AggregateConsumer

noncomputable section

open Elkies28.K28OrdinaryPresentation Elkies28.K28OrdinarySemanticCompat
open Elkies28.K28IntegralKernelObstruction Elkies28.K28ModFourConsequence

/-- All 149155 actual retained ordinary rows are principal ideals. -/
theorem ordinaryRows_all
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640) (i : Fin 149155) :
    ordinaryPi (FullData.A i) = 0 :=
  K28AB7AggregateRows.ordinaryRows_of_aggregate hfull i

theorem fullDataModTwoRelations_le_ker_ordinaryPiModTwo :
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640) ->
    fullDataModTwoRelations ≤
      LinearMap.ker (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime) :=
  fun hfull =>
    K28AB3ModTwoExact.fullDataModTwoRelations_le_ker_of_raw_relations
      (ordinaryRows_all hfull)

theorem ordinary_modTwo_range_finrank_eq_twenty :
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640) ->
    Module.finrank (ZMod 2)
      (LinearMap.range (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime)) = 20 :=
  fun hfull =>
    K28AB3ModTwoExact.ordinary_modTwo_range_finrank_eq_twenty_of_raw_relations
      (ordinaryRows_all hfull)

theorem ordinary_modTwo_kernel_finrank_eq_92618 :
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640) ->
    Module.finrank (ZMod 2)
      (LinearMap.ker (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime)) = 92618 :=
  fun hfull =>
    K28AB3ModTwoExact.ordinary_modTwo_kernel_finrank_eq_92618_of_raw_relations
      (ordinaryRows_all hfull)

theorem fullDataModTwoRelations_eq_ker_ordinaryPiModTwo :
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640) ->
    fullDataModTwoRelations =
      LinearMap.ker (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime) :=
  fun hfull =>
    K28AB3ModTwoExact.fullDataModTwoRelations_eq_ker_of_raw_relations
      (ordinaryRows_all hfull)

noncomputable def modTwoQuotientEquivRange :
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640) ->
    ((Fin 92638 → ZMod 2) ⧸ fullDataModTwoRelations) ≃ₗ[ZMod 2]
      LinearMap.range (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime) :=
  fun hfull =>
    K28AB3ModTwoExact.modTwoQuotientEquivRange_of_raw_relations
      (ordinaryRows_all hfull)

theorem ordinaryTwoPrimaryMap_injective :
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640) ->
    Function.Injective
      (K28AB2TwoPrimary.ordinaryTwoPrimaryMap (ordinaryRows_all hfull)) :=
  fun hfull =>
    K28AB4TwoPrimarySplit.ordinaryTwoPrimaryMap_injective (ordinaryRows_all hfull)

theorem twoPrimaryToOrdinary_injective :
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640) ->
    Function.Injective
      (K28AB4TwoPrimarySplit.twoPrimaryToOrdinary (ordinaryRows_all hfull)) :=
  fun hfull =>
    K28AB4TwoPrimarySplit.twoPrimaryToOrdinary_injective (ordinaryRows_all hfull)

theorem exists_leftInverse_twoPrimaryToOrdinary :
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640) ->
    ∃ r : OrdinaryClassGroup28 →+
        AddCommGroup.primaryComponent Presented 2,
      ∀ x, r (K28AB4TwoPrimarySplit.twoPrimaryToOrdinary (ordinaryRows_all hfull) x) = x :=
  fun hfull =>
    K28AB4TwoPrimarySplit.exists_leftInverse_twoPrimaryToOrdinary
      (ordinaryRows_all hfull)

noncomputable def ordinaryTwoPrimarySplit :
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640) ->
    OrdinaryClassGroup28 ≃+
      (Fin 20 → ZMod 2) ×
        (K28AB4TwoPrimarySplit.twoPrimaryRetraction (ordinaryRows_all hfull)).ker :=
  fun hfull =>
    K28AB4TwoPrimarySplit.ordinaryTwoPrimarySplit (ordinaryRows_all hfull)

noncomputable def twoPrimarySplit :
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640) ->
    OrdinaryClassGroup28 ≃+
      AddCommGroup.primaryComponent Presented 2 ×
        (K28AB4TwoPrimarySplit.twoPrimaryRetraction (ordinaryRows_all hfull)).ker :=
  fun hfull =>
    K28AB4TwoPrimarySplit.twoPrimarySplit (ordinaryRows_all hfull)

theorem ordinary_twoRank_eq_twenty_of_modTwo_surjective
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640)
    (hgen : Function.Surjective
      (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime)) :
    ClassCount.twoRank OrdinaryClassGroup28 = 20 :=
  K28AB5ModTwoGeneration.ordinary_twoRank_eq_twenty_of_raw_relations_and_modTwo_surjective
    (ordinaryRows_all hfull) hgen

theorem hiddenDim_eq_zero_of_modTwo_surjective
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640)
    (hgen : Function.Surjective
      (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime)) :
    Elkies28.K28HiddenCharacterBasis.hiddenDim = 0 :=
  K28AB5ModTwoGeneration.hiddenDim_eq_zero_of_raw_relations_and_modTwo_surjective
    (ordinaryRows_all hfull) hgen

theorem ordinaryTwoPrimaryMap_surjective_of_modTwo_surjective
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640)
    (hgen : Function.Surjective
      (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime)) :
    Function.Surjective
      (K28AB2TwoPrimary.ordinaryTwoPrimaryMap (ordinaryRows_all hfull)) :=
  K28AB5ModTwoGeneration.ordinaryTwoPrimaryMap_surjective_of_raw_relations_and_modTwo_surjective
    (ordinaryRows_all hfull) hgen

theorem ordinary_twoPrimary_exp_two_of_modTwo_surjective
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640)
    (hgen : Function.Surjective
      (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime))
    (x : AddCommGroup.primaryComponent OrdinaryClassGroup28 2) :
    (2 : ℕ) • x = 0 :=
  K28AB5ModTwoGeneration.ordinary_twoPrimary_exp_two_of_raw_relations_and_modTwo_surjective
    (ordinaryRows_all hfull) hgen x

theorem ordinary_twoPrimary_card_of_modTwo_surjective
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640)
    (hgen : Function.Surjective
      (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime)) :
    Nat.card (AddCommGroup.primaryComponent OrdinaryClassGroup28 2) = 2 ^ 20 :=
  K28AB5ModTwoGeneration.ordinary_twoPrimary_card_of_raw_relations_and_modTwo_surjective
    (ordinaryRows_all hfull) hgen

noncomputable def ordinary_twoPrimary_equiv_of_modTwo_surjective
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640)
    (hgen : Function.Surjective
      (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime)) :
    AddCommGroup.primaryComponent OrdinaryClassGroup28 2 ≃+ (Fin 20 → ZMod 2) :=
  K28AB5ModTwoGeneration.ordinary_twoPrimary_equiv_of_raw_relations_and_modTwo_surjective
    (ordinaryRows_all hfull) hgen

theorem ordinary_classNumber_factorization_two_of_modTwo_surjective
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640)
    (hgen : Function.Surjective
      (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime)) :
    (NumberField.classNumber K28Cubic.K).factorization 2 = 20 :=
  K28AB5ModTwoGeneration.ordinary_classNumber_factorization_two_of_raw_relations_and_modTwo_surjective
    (ordinaryRows_all hfull) hgen

theorem ordinary_classNumber_two_pow_dvd_of_modTwo_surjective
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640)
    (hgen : Function.Surjective
      (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime)) :
    2 ^ 20 ∣ NumberField.classNumber K28Cubic.K :=
  K28AB5ModTwoGeneration.ordinary_classNumber_two_pow_dvd_of_raw_relations_and_modTwo_surjective
    (ordinaryRows_all hfull) hgen

theorem ordinary_classNumber_not_two_pow_succ_dvd_of_modTwo_surjective
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640)
    (hgen : Function.Surjective
      (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime)) :
    ¬ 2 ^ 21 ∣ NumberField.classNumber K28Cubic.K :=
  K28AB5ModTwoGeneration.ordinary_classNumber_not_two_pow_succ_dvd_of_raw_relations_and_modTwo_surjective
    (ordinaryRows_all hfull) hgen

theorem fullMatrixRelations_eq_ker_of_presented_card
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640)
    (hcard : Nat.card Presented = 2 ^ 20) :
    fullMatrixRelations = LinearMap.ker ordinaryPi :=
  K28AB6IntegralKernel.fullMatrixRelations_eq_ker_of_raw_relations_and_presented_card
    (ordinaryRows_all hfull) hcard

theorem exists_odd_nsmul_mem_fullMatrixRelations_of_mem_ker
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640)
    {x : OrdinaryCoordinates}
    (hx : x ∈ LinearMap.ker K28OrdinaryPresentation.ordinaryPi) :
    ∃ d : ℕ, Odd d ∧ d • x ∈ fullMatrixRelations :=
  K28AB6IntegralKernel.exists_odd_nsmul_mem_fullMatrixRelations_of_mem_ker
    (ordinaryRows_all hfull) hx

end

end Elkies28.K28AB8AggregateConsumer

#print sig Elkies28.K28AB8AggregateConsumer.ordinaryRows_all
#print sig Elkies28.K28AB8AggregateConsumer.fullDataModTwoRelations_le_ker_ordinaryPiModTwo
#print sig Elkies28.K28AB8AggregateConsumer.ordinary_modTwo_range_finrank_eq_twenty
#print sig Elkies28.K28AB8AggregateConsumer.ordinary_modTwo_kernel_finrank_eq_92618
#print sig Elkies28.K28AB8AggregateConsumer.fullDataModTwoRelations_eq_ker_ordinaryPiModTwo
#print sig Elkies28.K28AB8AggregateConsumer.modTwoQuotientEquivRange
#print sig Elkies28.K28AB8AggregateConsumer.ordinaryTwoPrimaryMap_injective
#print sig Elkies28.K28AB8AggregateConsumer.twoPrimaryToOrdinary_injective
#print sig Elkies28.K28AB8AggregateConsumer.exists_leftInverse_twoPrimaryToOrdinary
#print sig Elkies28.K28AB8AggregateConsumer.ordinaryTwoPrimarySplit
#print sig Elkies28.K28AB8AggregateConsumer.twoPrimarySplit
#print sig Elkies28.K28AB8AggregateConsumer.ordinary_twoRank_eq_twenty_of_modTwo_surjective
#print sig Elkies28.K28AB8AggregateConsumer.hiddenDim_eq_zero_of_modTwo_surjective
#print sig Elkies28.K28AB8AggregateConsumer.ordinaryTwoPrimaryMap_surjective_of_modTwo_surjective
#print sig Elkies28.K28AB8AggregateConsumer.ordinary_twoPrimary_exp_two_of_modTwo_surjective
#print sig Elkies28.K28AB8AggregateConsumer.ordinary_twoPrimary_card_of_modTwo_surjective
#print sig Elkies28.K28AB8AggregateConsumer.ordinary_twoPrimary_equiv_of_modTwo_surjective
#print sig Elkies28.K28AB8AggregateConsumer.ordinary_classNumber_factorization_two_of_modTwo_surjective
#print sig Elkies28.K28AB8AggregateConsumer.ordinary_classNumber_two_pow_dvd_of_modTwo_surjective
#print sig Elkies28.K28AB8AggregateConsumer.ordinary_classNumber_not_two_pow_succ_dvd_of_modTwo_surjective
#print sig Elkies28.K28AB8AggregateConsumer.fullMatrixRelations_eq_ker_of_presented_card
#print sig Elkies28.K28AB8AggregateConsumer.exists_odd_nsmul_mem_fullMatrixRelations_of_mem_ker
assert_axioms_only Elkies28.K28AB8AggregateConsumer.ordinaryRows_all
#print axioms Elkies28.K28AB8AggregateConsumer.ordinaryRows_all
assert_axioms_only Elkies28.K28AB8AggregateConsumer.fullDataModTwoRelations_le_ker_ordinaryPiModTwo
#print axioms Elkies28.K28AB8AggregateConsumer.fullDataModTwoRelations_le_ker_ordinaryPiModTwo
assert_axioms_only Elkies28.K28AB8AggregateConsumer.ordinary_modTwo_range_finrank_eq_twenty
#print axioms Elkies28.K28AB8AggregateConsumer.ordinary_modTwo_range_finrank_eq_twenty
assert_axioms_only Elkies28.K28AB8AggregateConsumer.ordinary_modTwo_kernel_finrank_eq_92618
#print axioms Elkies28.K28AB8AggregateConsumer.ordinary_modTwo_kernel_finrank_eq_92618
assert_axioms_only Elkies28.K28AB8AggregateConsumer.fullDataModTwoRelations_eq_ker_ordinaryPiModTwo
#print axioms Elkies28.K28AB8AggregateConsumer.fullDataModTwoRelations_eq_ker_ordinaryPiModTwo
assert_axioms_only Elkies28.K28AB8AggregateConsumer.modTwoQuotientEquivRange
#print axioms Elkies28.K28AB8AggregateConsumer.modTwoQuotientEquivRange
assert_axioms_only Elkies28.K28AB8AggregateConsumer.ordinaryTwoPrimaryMap_injective
#print axioms Elkies28.K28AB8AggregateConsumer.ordinaryTwoPrimaryMap_injective
assert_axioms_only Elkies28.K28AB8AggregateConsumer.twoPrimaryToOrdinary_injective
#print axioms Elkies28.K28AB8AggregateConsumer.twoPrimaryToOrdinary_injective
assert_axioms_only Elkies28.K28AB8AggregateConsumer.exists_leftInverse_twoPrimaryToOrdinary
#print axioms Elkies28.K28AB8AggregateConsumer.exists_leftInverse_twoPrimaryToOrdinary
assert_axioms_only Elkies28.K28AB8AggregateConsumer.ordinaryTwoPrimarySplit
#print axioms Elkies28.K28AB8AggregateConsumer.ordinaryTwoPrimarySplit
assert_axioms_only Elkies28.K28AB8AggregateConsumer.twoPrimarySplit
#print axioms Elkies28.K28AB8AggregateConsumer.twoPrimarySplit
assert_axioms_only Elkies28.K28AB8AggregateConsumer.ordinary_twoRank_eq_twenty_of_modTwo_surjective
#print axioms Elkies28.K28AB8AggregateConsumer.ordinary_twoRank_eq_twenty_of_modTwo_surjective
assert_axioms_only Elkies28.K28AB8AggregateConsumer.hiddenDim_eq_zero_of_modTwo_surjective
#print axioms Elkies28.K28AB8AggregateConsumer.hiddenDim_eq_zero_of_modTwo_surjective
assert_axioms_only Elkies28.K28AB8AggregateConsumer.ordinaryTwoPrimaryMap_surjective_of_modTwo_surjective
#print axioms Elkies28.K28AB8AggregateConsumer.ordinaryTwoPrimaryMap_surjective_of_modTwo_surjective
assert_axioms_only Elkies28.K28AB8AggregateConsumer.ordinary_twoPrimary_exp_two_of_modTwo_surjective
#print axioms Elkies28.K28AB8AggregateConsumer.ordinary_twoPrimary_exp_two_of_modTwo_surjective
assert_axioms_only Elkies28.K28AB8AggregateConsumer.ordinary_twoPrimary_card_of_modTwo_surjective
#print axioms Elkies28.K28AB8AggregateConsumer.ordinary_twoPrimary_card_of_modTwo_surjective
assert_axioms_only Elkies28.K28AB8AggregateConsumer.ordinary_twoPrimary_equiv_of_modTwo_surjective
#print axioms Elkies28.K28AB8AggregateConsumer.ordinary_twoPrimary_equiv_of_modTwo_surjective
assert_axioms_only Elkies28.K28AB8AggregateConsumer.ordinary_classNumber_factorization_two_of_modTwo_surjective
#print axioms Elkies28.K28AB8AggregateConsumer.ordinary_classNumber_factorization_two_of_modTwo_surjective
assert_axioms_only Elkies28.K28AB8AggregateConsumer.ordinary_classNumber_two_pow_dvd_of_modTwo_surjective
#print axioms Elkies28.K28AB8AggregateConsumer.ordinary_classNumber_two_pow_dvd_of_modTwo_surjective
assert_axioms_only Elkies28.K28AB8AggregateConsumer.ordinary_classNumber_not_two_pow_succ_dvd_of_modTwo_surjective
#print axioms Elkies28.K28AB8AggregateConsumer.ordinary_classNumber_not_two_pow_succ_dvd_of_modTwo_surjective
assert_axioms_only Elkies28.K28AB8AggregateConsumer.fullMatrixRelations_eq_ker_of_presented_card
#print axioms Elkies28.K28AB8AggregateConsumer.fullMatrixRelations_eq_ker_of_presented_card
assert_axioms_only Elkies28.K28AB8AggregateConsumer.exists_odd_nsmul_mem_fullMatrixRelations_of_mem_ker
#print axioms Elkies28.K28AB8AggregateConsumer.exists_odd_nsmul_mem_fullMatrixRelations_of_mem_ker
