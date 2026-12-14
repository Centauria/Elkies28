import K28HiddenDimension
import K28JointIndependence
import K28Audit.AxiomCheck

set_option maxRecDepth 1000000

/-!
# AB1 rank consequences

The first result concerns only the range of the actual mod-two presentation:
all-row relations give its upper bound, while the joint retained/hidden
square-class family and the annihilator dimension formula give its lower bound.
The second result additionally assumes the existing integral generation premise
`hpi`; it is not an unconditional ordinary-exactness or class-number theorem.
-/

open NumberField

namespace Elkies28.K28AB1Final

open K28HiddenCharacterBasis K28JointIndependence
open K28OrdinarySemanticCompat

noncomputable section

/-- With all actual integral rows, the range of the ordinary mod-two map has
exactly twenty dimensions.  No ordinary generation premise is used. -/
theorem ordinary_range_finrank_eq_twenty_of_raw_relations
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    Module.finrank (ZMod 2) (LinearMap.range (ordinaryPiModTwo
      K28OrdinaryPresentation.ordinaryPrime)) = 20 := by
  have hdim := K28HiddenDimension.hiddenDim_add_range_finrank
  have hab := twentytwo_add_hiddenDim_le_twoRank_add_two
  change 22 + hiddenDim ≤
    ClassCount.twoRank K28OrdinarySemanticCompat.OrdinaryClassGroup + 2 at hab
  have hu := produced_finrank_range_le_twenty_of_raw_relations hrows
  omega

/-- If integral ordinary generation is supplied as well, the whole ordinary
class group has two-rank twenty.  The AB1 family supplies the lower bound that
used to be an additional explicit premise. -/
theorem ordinary_twoRank_eq_twenty_of_raw_relations_and_surjective
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hpi : Function.Surjective K28OrdinaryPresentation.ordinaryPi) :
    ClassCount.twoRank K28OrdinarySemanticCompat.OrdinaryClassGroup = 20 := by
  have hgen : Function.Surjective (ordinaryPiModTwo
      K28OrdinaryPresentation.ordinaryPrime) := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective
      (TwoRankQuotient.twoMap K28OrdinarySemanticCompat.OrdinaryClassGroup).range y
    obtain ⟨v, rfl⟩ := hpi x
    refine ⟨K28OrdinarySemanticCompat.rawRowModTwoHom v, ?_⟩
    rw [← K28OrdinarySemanticCompat.produced_ordinaryPi_eq_rankBridgePi]
    change K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime
          (K28OrdinarySemanticCompat.rawRowModTwo v) =
      ClassRankMatrix.modTwoQuot K28OrdinarySemanticCompat.OrdinaryClassGroup
        (K28OrdinarySemanticCompat.ordinaryPi K28OrdinaryPresentation.ordinaryPrime v)
    exact K28OrdinarySemanticCompat.ordinaryPiModTwo_rawRow
      K28OrdinaryPresentation.ordinaryPrime v
  have hdim := K28HiddenDimension.hiddenDim_add_range_finrank
  have hr : Module.finrank (ZMod 2) (LinearMap.range (ordinaryPiModTwo
      K28OrdinaryPresentation.ordinaryPrime)) =
      ClassCount.twoRank K28OrdinarySemanticCompat.OrdinaryClassGroup := by
    rw [LinearMap.range_eq_top.mpr hgen, finrank_top,
      TwoRankQuotient.finrank_quotient_range_eq_twoRank]
  have hab := twenty_add_hiddenDim_le_twoRank
  change 20 + hiddenDim ≤ ClassCount.twoRank K28OrdinarySemanticCompat.OrdinaryClassGroup at hab
  have hlow : 20 ≤ ClassCount.twoRank K28OrdinarySemanticCompat.OrdinaryClassGroup := by
    omega
  have hu := produced_finrank_range_le_twenty_of_raw_relations hrows
  rw [hr] at hu
  omega

end

#print sig ordinary_range_finrank_eq_twenty_of_raw_relations
#print sig ordinary_twoRank_eq_twenty_of_raw_relations_and_surjective
#print axioms ordinary_range_finrank_eq_twenty_of_raw_relations
#print axioms ordinary_twoRank_eq_twenty_of_raw_relations_and_surjective
assert_axioms_only ordinary_range_finrank_eq_twenty_of_raw_relations
  ordinary_twoRank_eq_twenty_of_raw_relations_and_surjective

end Elkies28.K28AB1Final
