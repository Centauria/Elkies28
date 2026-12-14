import RouteE.OAIERH
import RouteE.FinalGeneration
import RouteE.GenerationWiring
import RouteE.FinalRank
import RouteE.Coverage.AllSmallPrimes
import OAI.NumberTheory.ExtendedRiemannHypothesis.Main
import K28Audit.AxiomCheck

/-!
# Route E4 independent audit sheet (compiled check, not a new development)

Run from the repository root with

  lake env lean research/elkies28-rank/generation/route-e/E4_audit_check.lean

It prints the exact signatures and kernel axiom sets of the Route E4 acceptance
milestones: the ported OpenAI ERH theorem, the unconditional mod-two generation
theorems, the retained-prime coverage theorem, and the E4 rank endpoints.
-/

open NumberField IsDedekindDomain
open scoped NumberField

#print sig OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine

#print sig Elkies28.RouteE.completedXiERH_K28_of_oai
#print sig Elkies28.RouteE.twoSpan_smallPrimeClasses_501264_unconditional
#print axioms Elkies28.RouteE.twoSpan_smallPrimeClasses_501264_unconditional
#print sig Elkies28.RouteE.hgen_routeE_unconditional
#print axioms Elkies28.RouteE.hgen_routeE_unconditional

#print sig RouteE.Coverage.allSmallPrimeCover
#print axioms RouteE.Coverage.allSmallPrimeCover

#print sig Elkies28.RouteE.hgen_of_ERH
#print sig Elkies28.RouteE.rank_elkies28_of_routeE_input
#print sig Elkies28.RouteE.rank_elkies28_of_routeE_unconditional
#print sig Elkies28.RouteE.rank_elkies28_of_prefix
#print axioms Elkies28.RouteE.rank_elkies28_of_routeE_unconditional
#print axioms Elkies28.RouteE.rank_elkies28_of_prefix

-- Root rank endpoint and scalar tail, for the final assembly record.
#print sig Elkies28.K28OrdinaryRankGeneration.rank_elkies28_of_rows_and_ordinaryModTwo_surjective
#print axioms Elkies28.K28OrdinaryRankGeneration.rank_elkies28_of_rows_and_ordinaryModTwo_surjective
#print sig Elkies28.K28ScalarFactorization.ordinaryPi_A_allScalarRows
#print axioms Elkies28.K28ScalarFactorization.ordinaryPi_A_allScalarRows
