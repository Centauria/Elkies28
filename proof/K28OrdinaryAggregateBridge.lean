import NonScalar.OrdinaryPiOn
import K28LocalizedFiveEndpoint
import K28ScalarAllIntervals
import K28OrdinaryRankGeneration
import K28Audit.AxiomCheck

/-!
# The exact ordinary aggregate needed by the localized route

The pending complete non-scalar aggregate has the specific interface
`OrdinaryPiOn 0 133640`. Together with the already established scalar-tail
relations, that is precisely enough for all 149155 ordinary integer principal
relations. This file does not supply that pending aggregate or any generation
statement: both remain visible inputs in the final consumers.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace Elkies28.K28OrdinaryAggregateBridge

noncomputable section

open Elkies28.NonScalar Elkies28.K28OrdinaryPresentation Elkies28.K28ScalarFactorization
open Elkies28.K28OrdinarySemanticCompat
open Elkies28.K28LocalizedMod2Characters

/-- All ordinary integer rows follow from the genuine non-scalar interval
`[0,133640)` together with the independently proved scalar tail. -/
theorem ordinaryRows_of_aggregate
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640) (i : Fin 149155) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases hi : i.val < 133640
  · exact hfull i (Nat.zero_le i.val) hi
  · exact ordinaryPi_A_allScalarRows i (Nat.le_of_not_gt hi)

/-- With the pending full ordinary interval supplied, the real five-place
certificate gives the original curve bound with exactly its evaluation defect.
No claim that `ordinaryPi` is integrally surjective is made. -/
theorem rank_elkies28_le_twenty_eight_add_evaluationKernel_of_aggregate
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point ≤
      28 + Module.finrank (ZMod 2) (LinearMap.ker characterEvaluation) :=
  Elkies28.K28LocalizedFiveEndpoint.rank_elkies28_le_twenty_eight_add_evaluationKernel_of_rows
    (ordinaryRows_of_aggregate hfull)

/-- The original rank follows from the full non-scalar interval and genuine
ordinary modulo-square generation, retaining both inputs exactly. -/
theorem rank_elkies28_of_aggregate_and_ordinaryModTwo_surjective
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640)
    (hgen : Function.Surjective (ordinaryPiModTwo ordinaryPrime)) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28 :=
  Elkies28.K28OrdinaryRankGeneration.rank_elkies28_of_rows_and_ordinaryModTwo_surjective
    (ordinaryRows_of_aggregate hfull) hgen

end
end Elkies28.K28OrdinaryAggregateBridge

#print sig Elkies28.K28OrdinaryAggregateBridge.ordinaryRows_of_aggregate
#print sig Elkies28.K28OrdinaryAggregateBridge.rank_elkies28_le_twenty_eight_add_evaluationKernel_of_aggregate
#print sig Elkies28.K28OrdinaryAggregateBridge.rank_elkies28_of_aggregate_and_ordinaryModTwo_surjective
assert_axioms_only Elkies28.K28OrdinaryAggregateBridge.ordinaryRows_of_aggregate
assert_axioms_only Elkies28.K28OrdinaryAggregateBridge.rank_elkies28_le_twenty_eight_add_evaluationKernel_of_aggregate
assert_axioms_only Elkies28.K28OrdinaryAggregateBridge.rank_elkies28_of_aggregate_and_ordinaryModTwo_surjective
