import RouteE.ZeroSumLimit
import RouteE.EntireQuotient
import RouteE.DirichletBridge
import RouteE.ERHCompletedBridge
import K28Audit.AxiomCheck

/-! Independent audit sheet for the Route E2 analytic chain.

Run with `lake env lean research/elkies28-rank/generation/route-e/E2_audit_check.lean`
from the repository root.  Checks the main theorem statements together with
their axiom footprints (all must be among `propext`, `Classical.choice`,
`Quot.sound`).
-/

open Elkies28.RouteE

#check @Elkies28.RouteE.tendsto_xiZeroPartialSum
#check @Elkies28.RouteE.xiLogDeriv_re_nonneg_of_ERH
#check @Elkies28.RouteE.xiLogDeriv_sub_re_nonneg_of_P_of_ERH'
#check @Elkies28.RouteE.threePoint_xiLogDerivReal_of_ERH
#check @Elkies28.RouteE.differentiable_entireQuotient
#check @Elkies28.RouteE.entireQuotient_ne_zero_of_ERH
#check @Elkies28.RouteE.k28GenerationAnalyticInput_of_entireQuotient
#check @Elkies28.RouteE.CompletedXiERH_of_entireWitness
#check @Elkies28.RouteE.CompletedXiERH_K28_of_witness
#check @Elkies28.RouteE.CompletedXiERH_rat_of_witness
#check @Elkies28.RouteE.CompletedXiERH_classQuadraticH_of_witness
#check @Elkies28.RouteE.QuadraticObstruction.real_chi

assert_axioms_only Elkies28.RouteE.tendsto_xiZeroPartialSum
assert_axioms_only Elkies28.RouteE.xiLogDeriv_re_nonneg_of_ERH
assert_axioms_only Elkies28.RouteE.xiLogDeriv_sub_re_nonneg_of_P_of_ERH'
assert_axioms_only Elkies28.RouteE.threePoint_xiLogDerivReal_of_ERH
assert_axioms_only Elkies28.RouteE.differentiable_entireQuotient
assert_axioms_only Elkies28.RouteE.entireQuotient_ne_zero_of_ERH
assert_axioms_only Elkies28.RouteE.k28GenerationAnalyticInput_of_entireQuotient
assert_axioms_only Elkies28.RouteE.CompletedXiERH_of_entireWitness
assert_axioms_only Elkies28.RouteE.CompletedXiERH_K28_of_witness
assert_axioms_only Elkies28.RouteE.CompletedXiERH_rat_of_witness
assert_axioms_only Elkies28.RouteE.CompletedXiERH_classQuadraticH_of_witness
assert_axioms_only Elkies28.RouteE.QuadraticObstruction.real_chi
