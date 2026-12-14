import K28AB4TwoPrimarySplit
import K28AB10ClassNumber
import K28AB14ClassNumberUpper
import K28Audit.AxiomCheck

set_option maxRecDepth 1000000

/-!
# AB15: class group structure from the class number alone

AB4 split the actual ordinary class group as
`(Fin 20 -> ZMod 2) x D` under the all-row relations.  Once the class
number is known to be `2^20`, the retraction kernel `D` is trivial, so no
integral-generation hypothesis is needed to determine the group structure.
Combining this with AB14 also gives the structure under hrows, hgen, and an
upper bound below `2^21`.
-/

namespace Elkies28.K28AB15ClassGroupStructure

open K28IntegralKernelObstruction K28ModFourConsequence

noncomputable section

theorem ordinaryClassGroup_card_eq_two_pow_twenty_of_raw_relations_classNumber
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
  (hclass : NumberField.classNumber K28Cubic.K = 2 ^ 20) :
    Nat.card OrdinaryClassGroup28 = 2 ^ 20 := by
  rw [K28AnalyticClassNumber.natCard_ordinaryClassGroup]
  exact hclass

/-- Under the actual all-row relations and the class number `2^20`, the
ordinary class group is `(Fin 20 -> ZMod 2)`; no presentation cardinality,
generation, or determinant certificate is required. -/
noncomputable def ordinaryClassGroup_equiv_twoPow_of_raw_relations_classNumber
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hclass : NumberField.classNumber K28Cubic.K = 2 ^ 20) :
    OrdinaryClassGroup28 ≃+ (Fin 20 → ZMod 2) := by
  let F := Fin 20 → ZMod 2
  let P := AddCommGroup.primaryComponent Presented 2
  let f : F →+ OrdinaryClassGroup28 :=
    (K28AB4TwoPrimarySplit.twoPrimaryToOrdinary hrows).comp
      (K28ActualModFourMath.literal_twoPrimary_equiv.symm.toAddMonoidHom)
  have hf : Function.Injective f := by
    intro x y hxy
    apply K28ActualModFourMath.literal_twoPrimary_equiv.symm.injective
    apply K28AB4TwoPrimarySplit.twoPrimaryToOrdinary_injective hrows
    exact hxy
  have hcardF : Nat.card F = 2 ^ 20 := by
    simp only [F, Nat.card_fun, Nat.card_fin, Nat.card_zmod, pow_succ]
  have hcardC : Nat.card OrdinaryClassGroup28 = 2 ^ 20 :=
    ordinaryClassGroup_card_eq_two_pow_twenty_of_raw_relations_classNumber
      hrows hclass
  have hbij : Function.Bijective f :=
    hf.bijective_of_nat_card_le (by rw [hcardF, hcardC])
  exact (AddEquiv.ofBijective f hbij).symm

/-- Under hrows and a class-number upper bound below `2^21`, the ordinary
class group is `(Fin 20 -> ZMod 2)`.  No mod-two generation hypothesis is
needed: AB14 turns the upper bound into the exact class number. -/
noncomputable def ordinaryClassGroup_equiv_twoPow_of_raw_relations_lt_two_pow_succ
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    OrdinaryClassGroup28 ≃+ (Fin 20 → ZMod 2) :=
  ordinaryClassGroup_equiv_twoPow_of_raw_relations_classNumber hrows
    (K28AB14ClassNumberUpper.ordinary_classNumber_eq_two_pow_twenty_of_lt_two_pow_succ
      hlt)

/-- Cardinal form of the preceding statement. -/
theorem ordinaryClassGroup_card_eq_two_pow_twenty_of_raw_relations_lt_two_pow_succ
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    Nat.card OrdinaryClassGroup28 = 2 ^ 20 :=
  ordinaryClassGroup_card_eq_two_pow_twenty_of_raw_relations_classNumber hrows
    (K28AB14ClassNumberUpper.ordinary_classNumber_eq_two_pow_twenty_of_lt_two_pow_succ
      hlt)

/-- Once the class number is `2^20`, the two-primary restriction of the
actual presentation map is surjective: injectivity from AB4 plus equality of
the two finite cardinalities `2^20` suffice. -/
theorem twoPrimaryToOrdinary_surjective_of_raw_relations_classNumber
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hclass : NumberField.classNumber K28Cubic.K = 2 ^ 20) :
    Function.Surjective (K28AB4TwoPrimarySplit.twoPrimaryToOrdinary hrows) := by
  have hcardP : Nat.card (AddCommGroup.primaryComponent Presented 2) = 2 ^ 20 :=
    K28ActualModFourMath.literal_twoPrimary_card
  have hcardC : Nat.card OrdinaryClassGroup28 = 2 ^ 20 :=
    ordinaryClassGroup_card_eq_two_pow_twenty_of_raw_relations_classNumber hrows hclass
  have hinj := K28AB4TwoPrimarySplit.twoPrimaryToOrdinary_injective hrows
  exact (hinj.bijective_of_nat_card_le (by rw [hcardC, hcardP])).2

/-- With the class number equal to `2^20`, the actual presented two-primary
component maps surjectively onto `C/2C`, hence the real mod-two presentation is
surjective. -/
theorem ordinaryPiModTwo_surjective_of_raw_relations_classNumber
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hclass : NumberField.classNumber K28Cubic.K = 2 ^ 20) :
    Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime) := by
  have hsurj : Function.Surjective
      (K28AB4TwoPrimarySplit.twoPrimaryModTwo hrows) := by
    intro y
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective
      (TwoRankQuotient.twoMap OrdinaryClassGroup28).range y
    obtain ⟨x, hx⟩ :=
      twoPrimaryToOrdinary_surjective_of_raw_relations_classNumber hrows hclass c
    refine ⟨x, ?_⟩
    rw [K28AB4TwoPrimarySplit.twoPrimaryModTwo_apply]
    change ClassRankMatrix.modTwoQuot OrdinaryClassGroup28
      (K28AB4TwoPrimarySplit.twoPrimaryToOrdinary hrows x) =
      ClassRankMatrix.modTwoQuot OrdinaryClassGroup28 c
    rw [hx]
  have hrange : Set.range
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime) = Set.univ := by
    rw [← K28AB4TwoPrimarySplit.range_twoPrimaryModTwo_eq_range_ordinaryPiModTwo_of_raw_relations
      hrows, Set.range_eq_univ.mpr hsurj]
  exact Set.range_eq_univ.mp hrange

/-- Under the all-row relations and class-number `2^20`, the actual ordinary
presentation map is surjective.  Mod-two generation is no longer a separate
hypothesis. -/
theorem ordinaryPi_surjective_of_raw_relations_classNumber
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hclass : NumberField.classNumber K28Cubic.K = 2 ^ 20) :
    Function.Surjective K28OrdinaryPresentation.ordinaryPi :=
  K28AB13ClassNumberGeneration.ordinaryPi_surjective_of_raw_relations_and_modTwo_surjective_classNumber
    hrows (ordinaryPiModTwo_surjective_of_raw_relations_classNumber hrows hclass)
    hclass

/-- Class-number upper bound below `2^21` gives mod-two generation. -/
theorem ordinaryPiModTwo_surjective_of_raw_relations_lt_two_pow_succ
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime) :=
  ordinaryPiModTwo_surjective_of_raw_relations_classNumber hrows
    (K28AB14ClassNumberUpper.ordinary_classNumber_eq_two_pow_twenty_of_lt_two_pow_succ
      hlt)

/-- Final conditional A7 form: the all-row relations and the single numerical
bound `classNumber < 2^21` already imply surjectivity of the actual ordinary
presentation map. -/
theorem ordinaryPi_surjective_of_raw_relations_lt_two_pow_succ
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    Function.Surjective K28OrdinaryPresentation.ordinaryPi :=
  ordinaryPi_surjective_of_raw_relations_classNumber hrows
    (K28AB14ClassNumberUpper.ordinary_classNumber_eq_two_pow_twenty_of_lt_two_pow_succ
      hlt)

/-- Under hrows, mod-two generation, and a class-number upper bound below
`2^21`, the ordinary class group is `(Fin 20 -> ZMod 2)`. -/
noncomputable def ordinaryClassGroup_equiv_twoPow_of_raw_relations_modTwo_surjective_lt_two_pow_succ
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (_hgen : Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime))
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    OrdinaryClassGroup28 ≃+ (Fin 20 → ZMod 2) :=
  ordinaryClassGroup_equiv_twoPow_of_raw_relations_classNumber hrows
    (K28AB14ClassNumberUpper.ordinary_classNumber_eq_two_pow_twenty_of_lt_two_pow_succ
      hlt)

#print sig ordinaryClassGroup_card_eq_two_pow_twenty_of_raw_relations_classNumber
#print sig ordinaryClassGroup_equiv_twoPow_of_raw_relations_classNumber
#print sig ordinaryClassGroup_equiv_twoPow_of_raw_relations_lt_two_pow_succ
#print sig ordinaryClassGroup_card_eq_two_pow_twenty_of_raw_relations_lt_two_pow_succ
#print sig twoPrimaryToOrdinary_surjective_of_raw_relations_classNumber
#print sig ordinaryPiModTwo_surjective_of_raw_relations_classNumber
#print sig ordinaryPi_surjective_of_raw_relations_classNumber
#print sig ordinaryPiModTwo_surjective_of_raw_relations_lt_two_pow_succ
#print sig ordinaryPi_surjective_of_raw_relations_lt_two_pow_succ
#print sig ordinaryClassGroup_equiv_twoPow_of_raw_relations_modTwo_surjective_lt_two_pow_succ

#print axioms ordinaryClassGroup_card_eq_two_pow_twenty_of_raw_relations_classNumber
#print axioms ordinaryClassGroup_equiv_twoPow_of_raw_relations_classNumber
#print axioms ordinaryClassGroup_equiv_twoPow_of_raw_relations_lt_two_pow_succ
#print axioms ordinaryClassGroup_card_eq_two_pow_twenty_of_raw_relations_lt_two_pow_succ
#print axioms twoPrimaryToOrdinary_surjective_of_raw_relations_classNumber
#print axioms ordinaryPiModTwo_surjective_of_raw_relations_classNumber
#print axioms ordinaryPi_surjective_of_raw_relations_classNumber
#print axioms ordinaryPiModTwo_surjective_of_raw_relations_lt_two_pow_succ
#print axioms ordinaryPi_surjective_of_raw_relations_lt_two_pow_succ
#print axioms ordinaryClassGroup_equiv_twoPow_of_raw_relations_modTwo_surjective_lt_two_pow_succ
assert_axioms_only
  ordinaryClassGroup_card_eq_two_pow_twenty_of_raw_relations_classNumber
  ordinaryClassGroup_equiv_twoPow_of_raw_relations_classNumber
  ordinaryClassGroup_equiv_twoPow_of_raw_relations_lt_two_pow_succ
  ordinaryClassGroup_card_eq_two_pow_twenty_of_raw_relations_lt_two_pow_succ
  twoPrimaryToOrdinary_surjective_of_raw_relations_classNumber
  ordinaryPiModTwo_surjective_of_raw_relations_classNumber
  ordinaryPi_surjective_of_raw_relations_classNumber
  ordinaryPiModTwo_surjective_of_raw_relations_lt_two_pow_succ
  ordinaryPi_surjective_of_raw_relations_lt_two_pow_succ
  ordinaryClassGroup_equiv_twoPow_of_raw_relations_modTwo_surjective_lt_two_pow_succ

end

end Elkies28.K28AB15ClassGroupStructure
