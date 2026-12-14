import K28AB5ModTwoGeneration
import K28AB14ClassNumberUpper
import K28AB15ClassGroupStructure
import K28Audit.AxiomCheck

set_option maxRecDepth 1000000

/-! 
# AB17: unified conditional endpoint from the class-number upper bound

AB15 shows that `hrows` and the single numerical bound
`classNumber < 2^21` imply the actual ordinary class group is
`(Fin 20 -> ZMod 2)` and that the actual presentation map is surjective.
This module packages those consequences together with the mod-two and
two-primary conclusions of AB5, all under the same two hypotheses.

No presentation cardinality, integral generation, determinant certificate,
or ordinary class-number equality is assumed here.
-/

namespace Elkies28.K28AB17UpperBoundEndpoint

open K28OrdinarySemanticCompat K28OrdinaryPresentation
open K28IntegralKernelObstruction K28ModFourConsequence

noncomputable section

/-- The class-number upper bound below `2^21` gives the exact class number. -/
theorem ordinary_classNumber_eq_two_pow_twenty
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    NumberField.classNumber K28Cubic.K = 2 ^ 20 :=
  K28AB14ClassNumberUpper.ordinary_classNumber_eq_two_pow_twenty_of_lt_two_pow_succ hlt

/-- The actual mod-two presentation map is surjective. -/
theorem ordinaryPiModTwo_surjective
    (hrows : ∀ i, ordinaryPi (FullData.A i) = 0)
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime) :=
  K28AB15ClassGroupStructure.ordinaryPiModTwo_surjective_of_raw_relations_lt_two_pow_succ
    hrows hlt

/-- The actual ordinary presentation map is surjective. -/
theorem ordinaryPi_surjective
    (hrows : ∀ i, ordinaryPi (FullData.A i) = 0)
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    Function.Surjective K28OrdinaryPresentation.ordinaryPi :=
  K28AB15ClassGroupStructure.ordinaryPi_surjective_of_raw_relations_lt_two_pow_succ
    hrows hlt

/-- The ordinary class group is `(Fin 20 -> ZMod 2)`. -/
noncomputable def ordinaryClassGroup_equiv_twoPow
    (hrows : ∀ i, ordinaryPi (FullData.A i) = 0)
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    OrdinaryClassGroup28 ≃+ (Fin 20 → ZMod 2) :=
  K28AB15ClassGroupStructure.ordinaryClassGroup_equiv_twoPow_of_raw_relations_lt_two_pow_succ
    hrows hlt

/-- Cardinal form of the ordinary class-group structure. -/
theorem ordinaryClassGroup_card_eq_two_pow_twenty
    (hrows : ∀ i, ordinaryPi (FullData.A i) = 0)
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    Nat.card OrdinaryClassGroup28 = 2 ^ 20 :=
  K28AB15ClassGroupStructure.ordinaryClassGroup_card_eq_two_pow_twenty_of_raw_relations_lt_two_pow_succ
    hrows hlt

/-- The actual ordinary two-rank is twenty. -/
theorem ordinary_twoRank_eq_twenty
    (hrows : ∀ i, ordinaryPi (FullData.A i) = 0)
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    ClassCount.twoRank OrdinaryClassGroup28 = 20 :=
  K28AB5ModTwoGeneration.ordinary_twoRank_eq_twenty_of_raw_relations_and_modTwo_surjective
    hrows (ordinaryPiModTwo_surjective hrows hlt)

/-- There are no hidden quadratic characters. -/
theorem hiddenDim_eq_zero
    (hrows : ∀ i, ordinaryPi (FullData.A i) = 0)
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    Elkies28.K28HiddenCharacterBasis.hiddenDim = 0 :=
  K28AB5ModTwoGeneration.hiddenDim_eq_zero_of_raw_relations_and_modTwo_surjective
    hrows (ordinaryPiModTwo_surjective hrows hlt)

/-- The actual presented two-primary map is surjective. -/
theorem ordinaryTwoPrimaryMap_surjective
    (hrows : ∀ i, ordinaryPi (FullData.A i) = 0)
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    Function.Surjective (K28AB2TwoPrimary.ordinaryTwoPrimaryMap hrows) :=
  K28AB5ModTwoGeneration.ordinaryTwoPrimaryMap_surjective_of_raw_relations_and_modTwo_surjective
    hrows (ordinaryPiModTwo_surjective hrows hlt)

/-- The ordinary two-primary component has exponent two. -/
theorem ordinary_twoPrimary_exp_two
    (hrows : ∀ i, ordinaryPi (FullData.A i) = 0)
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21)
    (x : AddCommGroup.primaryComponent OrdinaryClassGroup28 2) :
    (2 : ℕ) • x = 0 :=
  K28AB5ModTwoGeneration.ordinary_twoPrimary_exp_two_of_raw_relations_and_modTwo_surjective
    hrows (ordinaryPiModTwo_surjective hrows hlt) x

/-- The ordinary two-primary component has cardinality `2^20`. -/
theorem ordinary_twoPrimary_card
    (hrows : ∀ i, ordinaryPi (FullData.A i) = 0)
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    Nat.card (AddCommGroup.primaryComponent OrdinaryClassGroup28 2) = 2 ^ 20 :=
  K28AB5ModTwoGeneration.ordinary_twoPrimary_card_of_raw_relations_and_modTwo_surjective
    hrows (ordinaryPiModTwo_surjective hrows hlt)

/-- The ordinary two-primary component is `(Fin 20 -> ZMod 2)`. -/
noncomputable def ordinary_twoPrimary_equiv
    (hrows : ∀ i, ordinaryPi (FullData.A i) = 0)
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    AddCommGroup.primaryComponent OrdinaryClassGroup28 2 ≃+ (Fin 20 → ZMod 2) :=
  K28AB5ModTwoGeneration.ordinary_twoPrimary_equiv_of_raw_relations_and_modTwo_surjective
    hrows (ordinaryPiModTwo_surjective hrows hlt)

end

end Elkies28.K28AB17UpperBoundEndpoint

#print sig Elkies28.K28AB17UpperBoundEndpoint.ordinary_classNumber_eq_two_pow_twenty
#print sig Elkies28.K28AB17UpperBoundEndpoint.ordinaryPiModTwo_surjective
#print sig Elkies28.K28AB17UpperBoundEndpoint.ordinaryPi_surjective
#print sig Elkies28.K28AB17UpperBoundEndpoint.ordinaryClassGroup_equiv_twoPow
#print sig Elkies28.K28AB17UpperBoundEndpoint.ordinaryClassGroup_card_eq_two_pow_twenty
#print sig Elkies28.K28AB17UpperBoundEndpoint.ordinary_twoRank_eq_twenty
#print sig Elkies28.K28AB17UpperBoundEndpoint.hiddenDim_eq_zero
#print sig Elkies28.K28AB17UpperBoundEndpoint.ordinaryTwoPrimaryMap_surjective
#print sig Elkies28.K28AB17UpperBoundEndpoint.ordinary_twoPrimary_exp_two
#print sig Elkies28.K28AB17UpperBoundEndpoint.ordinary_twoPrimary_card
#print sig Elkies28.K28AB17UpperBoundEndpoint.ordinary_twoPrimary_equiv

#print axioms Elkies28.K28AB17UpperBoundEndpoint.ordinary_classNumber_eq_two_pow_twenty
#print axioms Elkies28.K28AB17UpperBoundEndpoint.ordinaryPiModTwo_surjective
#print axioms Elkies28.K28AB17UpperBoundEndpoint.ordinaryPi_surjective
#print axioms Elkies28.K28AB17UpperBoundEndpoint.ordinaryClassGroup_equiv_twoPow
#print axioms Elkies28.K28AB17UpperBoundEndpoint.ordinaryClassGroup_card_eq_two_pow_twenty
#print axioms Elkies28.K28AB17UpperBoundEndpoint.ordinary_twoRank_eq_twenty
#print axioms Elkies28.K28AB17UpperBoundEndpoint.hiddenDim_eq_zero
#print axioms Elkies28.K28AB17UpperBoundEndpoint.ordinaryTwoPrimaryMap_surjective
#print axioms Elkies28.K28AB17UpperBoundEndpoint.ordinary_twoPrimary_exp_two
#print axioms Elkies28.K28AB17UpperBoundEndpoint.ordinary_twoPrimary_card
#print axioms Elkies28.K28AB17UpperBoundEndpoint.ordinary_twoPrimary_equiv

assert_axioms_only Elkies28.K28AB17UpperBoundEndpoint.ordinary_classNumber_eq_two_pow_twenty
assert_axioms_only Elkies28.K28AB17UpperBoundEndpoint.ordinaryPiModTwo_surjective
assert_axioms_only Elkies28.K28AB17UpperBoundEndpoint.ordinaryPi_surjective
assert_axioms_only Elkies28.K28AB17UpperBoundEndpoint.ordinaryClassGroup_equiv_twoPow
assert_axioms_only Elkies28.K28AB17UpperBoundEndpoint.ordinaryClassGroup_card_eq_two_pow_twenty
assert_axioms_only Elkies28.K28AB17UpperBoundEndpoint.ordinary_twoRank_eq_twenty
assert_axioms_only Elkies28.K28AB17UpperBoundEndpoint.hiddenDim_eq_zero
assert_axioms_only Elkies28.K28AB17UpperBoundEndpoint.ordinaryTwoPrimaryMap_surjective
assert_axioms_only Elkies28.K28AB17UpperBoundEndpoint.ordinary_twoPrimary_exp_two
assert_axioms_only Elkies28.K28AB17UpperBoundEndpoint.ordinary_twoPrimary_card
assert_axioms_only Elkies28.K28AB17UpperBoundEndpoint.ordinary_twoPrimary_equiv
