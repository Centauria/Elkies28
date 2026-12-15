import K28RouteEUnconditionalRank
import K28Audit.AxiomCheck

/-!
# Final audit of the unconditional rank-28 theorem

This module is the public kernel-checked audit entry point for the Elkies28
rank-28 result.  It checks the original theorem statement and records the
axiom dependencies of the final theorem together with the principal
intermediate conclusions consumed by it.

The rank theorem is proved in `K28RouteEUnconditionalRank` as the global root
declaration `rank_elkies28`.  It is not a theorem inside a namespace named
after that module.
-/

#check (rank_elkies28 :
  Module.finrank ℤ
    EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28)

#print sig rank_elkies28
#print axioms rank_elkies28
assert_axioms_only rank_elkies28

/-! ## Audited independent conclusions

These are the unconditional ordinary row and range results, together with the
Route E generation theorem, that the final theorem consumes.
-/

#check Elkies28.K28OrdinaryFinalConsumer.ordinaryPiOn_0_133640
#print sig Elkies28.K28OrdinaryFinalConsumer.ordinaryPiOn_0_133640
#print axioms Elkies28.K28OrdinaryFinalConsumer.ordinaryPiOn_0_133640
assert_axioms_only Elkies28.K28OrdinaryFinalConsumer.ordinaryPiOn_0_133640

#check Elkies28.K28OrdinaryFinalConsumer.ordinaryRows_all
#print sig Elkies28.K28OrdinaryFinalConsumer.ordinaryRows_all
#print axioms Elkies28.K28OrdinaryFinalConsumer.ordinaryRows_all
assert_axioms_only Elkies28.K28OrdinaryFinalConsumer.ordinaryRows_all

#check Elkies28.K28OrdinaryFinalConsumer.ordinaryRange_finrank_eq_twenty
#print sig Elkies28.K28OrdinaryFinalConsumer.ordinaryRange_finrank_eq_twenty
#print axioms Elkies28.K28OrdinaryFinalConsumer.ordinaryRange_finrank_eq_twenty
assert_axioms_only Elkies28.K28OrdinaryFinalConsumer.ordinaryRange_finrank_eq_twenty

#check Elkies28.RouteE.hgen_routeE_unconditional
#print sig Elkies28.RouteE.hgen_routeE_unconditional
#print axioms Elkies28.RouteE.hgen_routeE_unconditional
assert_axioms_only Elkies28.RouteE.hgen_routeE_unconditional
