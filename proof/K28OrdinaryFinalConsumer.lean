import K28OrdinaryAggregateBridge
import K28OrdinaryRangeTwenty
import NonScalar.GeneratedAggregates.R000000R133640

/-!
# Terminal consumption of the accepted non-scalar aggregate

This file is the single terminal consumer of the complete non-scalar interval.
It turns the accepted aggregate theorem into all 149155 ordinary integer row
relations, records the unconditional mod-two range calculation, and leaves the
real ordinary-mod-two generation hypothesis `hgen` visible in the original
rank theorem.  No generation statement is derived from the row relations.
-/

set_option maxRecDepth 1000000

namespace Elkies28.K28OrdinaryFinalConsumer

noncomputable section

open Elkies28.NonScalar
open Elkies28.K28OrdinaryPresentation
open Elkies28.K28OrdinarySemanticCompat

/-- The exact complete non-scalar interval supplied by the accepted aggregate. -/
theorem ordinaryPiOn_0_133640 :
    OrdinaryPiOn 0 133640 :=
  Elkies28.NonScalar.GeneratedAggregates.R000000R133640.ordinaryPiOn_0_133640

/-- All 149155 ordinary integer row relations, combining the non-scalar interval
with the scalar tail. -/
theorem ordinaryRows_all
    (i : Fin 149155) : ordinaryPi (FullData.A.row i) = 0 :=
  Elkies28.K28OrdinaryAggregateBridge.ordinaryRows_of_aggregate
    ordinaryPiOn_0_133640 i

/-- Unconditional instantiation of the AB1 mod-two range theorem from the real
aggregate. -/
theorem ordinaryRange_finrank_eq_twenty :
    Module.finrank (ZMod 2)
      (LinearMap.range (ordinaryPiModTwo ordinaryPrime)) = 20 :=
  Elkies28.K28OrdinaryRangeTwenty.ordinaryRange_finrank_eq_twenty_of_aggregate
    ordinaryPiOn_0_133640

/-- The original rank theorem with exactly one remaining mathematical input:
the real ordinary mod-two generation map is surjective. -/
theorem rank_elkies28_of_ordinaryModTwo_surjective
    (hgen : Function.Surjective (ordinaryPiModTwo ordinaryPrime)) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28 :=
  Elkies28.K28OrdinaryAggregateBridge.rank_elkies28_of_aggregate_and_ordinaryModTwo_surjective
    ordinaryPiOn_0_133640 hgen

end

#print sig ordinaryPiOn_0_133640
#print sig ordinaryRows_all
#print sig ordinaryRange_finrank_eq_twenty
#print sig rank_elkies28_of_ordinaryModTwo_surjective

/-! The terminal audit is deliberately performed on the final rank theorem.
Its proof term contains the accepted aggregate, the bridge and the conditional
range theorem, so a single `assert_axioms_only` covers every dependency used by
the final statement.  Auditing the intermediate theorems as well would traverse
the entire 133,640-row proof tree repeatedly; their conditional axiom reports
are already recorded in the component logs. -/
assert_axioms_only rank_elkies28_of_ordinaryModTwo_surjective

end Elkies28.K28OrdinaryFinalConsumer
