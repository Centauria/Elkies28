import K28OrdinaryFinalConsumer
import RouteE.OAIERH

/-!
# The original rank-28 theorem from the local B and E terminals

This is the terminal file.  It consumes the all-rows aggregate consumer
(`K28OrdinaryFinalConsumer`) and the locally compiled E generation theorem
(`RouteE.hgen_routeE_unconditional`).  The single remaining mathematical
premise of the consumer is discharged here; no new axiom or hypothesis is
introduced.
-/

theorem rank_elkies28 :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28 :=
  Elkies28.K28OrdinaryFinalConsumer.rank_elkies28_of_ordinaryModTwo_surjective
    Elkies28.RouteE.hgen_routeE_unconditional

#print sig rank_elkies28
#print axioms rank_elkies28
assert_axioms_only rank_elkies28
