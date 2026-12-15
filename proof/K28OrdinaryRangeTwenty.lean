import K28AB1Final
import K28OrdinaryAggregateBridge

/-!
# Ordinary mod-two range from the real non-scalar aggregate

This milestone connects the pending complete non-scalar interval
`OrdinaryPiOn 0 133640` to the AB1 conditional theorem.  It does not supply
that interval and it does not assume ordinary generation: the first theorem
computes the actual mod-two range from all integral row relations, while the
second theorem only restates AB1's independent integral-generation consequence.
-/

set_option maxRecDepth 1000000

namespace Elkies28.K28OrdinaryRangeTwenty

noncomputable section

/-- The actual retained-prime mod-two image has dimension twenty once the full
non-scalar interval is available. -/
theorem ordinaryRange_finrank_eq_twenty_of_aggregate
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640) :
    Module.finrank (ZMod 2)
      (LinearMap.range (Elkies28.K28OrdinarySemanticCompat.ordinaryPiModTwo
        Elkies28.K28OrdinaryPresentation.ordinaryPrime)) = 20 :=
  Elkies28.K28AB1Final.ordinary_range_finrank_eq_twenty_of_raw_relations
    (fun i => by
      simpa only [Matrix.row] using
        Elkies28.K28OrdinaryAggregateBridge.ordinaryRows_of_aggregate hfull i)

/-- The same aggregate, together with genuine integral ordinary generation,
gives the ordinary class group's two-rank.  The generation hypothesis is kept
visible and is not derived from the row relations. -/
theorem ordinaryTwoRank_eq_twenty_of_aggregate_and_surjective
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640)
    (hpi : Function.Surjective Elkies28.K28OrdinaryPresentation.ordinaryPi) :
    ClassCount.twoRank Elkies28.K28OrdinarySemanticCompat.OrdinaryClassGroup = 20 :=
  Elkies28.K28AB1Final.ordinary_twoRank_eq_twenty_of_raw_relations_and_surjective
    (fun i => by
      simpa only [Matrix.row] using
        Elkies28.K28OrdinaryAggregateBridge.ordinaryRows_of_aggregate hfull i)
    hpi

end

#check ordinaryRange_finrank_eq_twenty_of_aggregate
#check ordinaryTwoRank_eq_twenty_of_aggregate_and_surjective
#print axioms ordinaryRange_finrank_eq_twenty_of_aggregate
#print axioms ordinaryTwoRank_eq_twenty_of_aggregate_and_surjective
assert_axioms_only ordinaryRange_finrank_eq_twenty_of_aggregate
  ordinaryTwoRank_eq_twenty_of_aggregate_and_surjective

end Elkies28.K28OrdinaryRangeTwenty
