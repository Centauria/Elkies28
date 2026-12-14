import K28AB5ModTwoGeneration
import K28AB4TwoPrimarySplit
import K28AnalyticClassNumber
import K28Audit.AxiomCheck

set_option maxRecDepth 1000000

/-!
# AB13: class number `2^20` gives integral generation under mod-two generation

If the real ordinary class number is already known to be `2^20`, the mod-two
generation premise alone shows that the literal ordinary presentation map is
surjective.  The proof identifies the ordinary two-primary component with the
whole class group using AB5, then lifts a preimage in that component to a
literal coordinate vector.  No presentation-cardinality hypothesis is used.
-/

namespace Elkies28.K28AB13ClassNumberGeneration

open K28IntegralKernelObstruction K28ModFourConsequence
open K28OrdinarySemanticCompat K28AB4TwoPrimarySplit

noncomputable section

/-- Under all-row relations and mod-two generation, class number `2^20`
implies surjectivity of the actual ordinary presentation map. -/
theorem ordinaryPi_surjective_of_raw_relations_and_modTwo_surjective_classNumber
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hgen : Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime))
    (hclass : NumberField.classNumber K28Cubic.K = 2 ^ 20) :
    Function.Surjective K28OrdinaryPresentation.ordinaryPi := by
  letI : Finite Presented := K28ActualModFourMath.finite_literal
  have hCcard : Nat.card OrdinaryClassGroup28 = 2 ^ 20 := by
    rw [K28AnalyticClassNumber.natCard_ordinaryClassGroup]
    exact hclass
  have hCtwo_card :
      Nat.card (AddCommGroup.primaryComponent OrdinaryClassGroup28 2) =
        2 ^ 20 :=
    K28AB5ModTwoGeneration.ordinary_twoPrimary_card_of_raw_relations_and_modTwo_surjective
      hrows hgen
  have htop : AddCommGroup.primaryComponent OrdinaryClassGroup28 2 = ⊤ := by
    apply AddSubgroup.eq_top_of_card_eq
    rw [hCtwo_card, hCcard]
  have hsurjP2 :=
    K28AB5ModTwoGeneration.ordinaryTwoPrimaryMap_surjective_of_raw_relations_and_modTwo_surjective
      hrows hgen
  intro c
  let c2 : AddCommGroup.primaryComponent OrdinaryClassGroup28 2 :=
    ⟨c, by
      rw [htop]
      exact AddSubgroup.mem_top c⟩
  obtain ⟨y, hy⟩ := hsurjP2 c2
  have hyval : K28AB4TwoPrimarySplit.twoPrimaryToOrdinary hrows y = c := by
    rw [K28AB4TwoPrimarySplit.twoPrimaryToOrdinary_apply]
    exact congrArg Subtype.val hy
  obtain ⟨v, hv⟩ := fullMatrixRelations.mkQ_surjective (y : Presented)
  change (Submodule.Quotient.mk v : Presented) = (y : Presented) at hv
  refine ⟨v, ?_⟩
  calc
    K28OrdinaryPresentation.ordinaryPi v =
        K28AB2TwoPrimary.presentedToOrdinary hrows
          (Submodule.Quotient.mk v) :=
      (K28AB4TwoPrimarySplit.presentedToOrdinary_mkQ hrows v).symm
    _ = K28AB2TwoPrimary.presentedToOrdinary hrows (y : Presented) := by
      rw [hv]
    _ = c := by
      rw [K28AB4TwoPrimarySplit.twoPrimaryToOrdinary_apply] at hyval
      exact hyval

#print sig ordinaryPi_surjective_of_raw_relations_and_modTwo_surjective_classNumber
#print axioms ordinaryPi_surjective_of_raw_relations_and_modTwo_surjective_classNumber
assert_axioms_only ordinaryPi_surjective_of_raw_relations_and_modTwo_surjective_classNumber

end

end Elkies28.K28AB13ClassNumberGeneration
