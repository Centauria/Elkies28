import RouteE.FinalGeneration
import RouteE.GenerationWiring
import RouteE.IntegralGeneration
import RouteE.OAIERH
import K28ScalarAllIntervals
import K28Audit.AxiomCheck

/-!
# Route E rank endpoints

This module combines `RouteE.FinalGeneration` (analytic generation modulo two
at `501264` and retained-prime coverage) and `RouteE.OAIERH` (the ported
OpenAI ERH theorem) with the complete ordinary row relations to conclude the
rank of the original Elkies curve.

The row hypothesis `hrows` is a parameter and is never used in the proof of
`hgen`.  The final theorems separate two inputs:

* `hrows` — all ordinary row relations (the non-scalar aggregate `[0, 133640)`
  together with the scalar tail proved in `K28ScalarAllIntervals`), and
* nothing else: `hgen_routeE_unconditional` is proved unconditionally using
  the E0/E2/E3 chain.

`ordinaryRows_of_prefix` also reduces `hrows` to the non-scalar prefix
`i.val < 133640` alone, using the compiled scalar tail
`K28ScalarFactorization.ordinaryPi_A_allScalarRows` (available on this branch).
-/

open NumberField IsDedekindDomain
open scoped NumberField

namespace Elkies28.RouteE

noncomputable section

local instance finalRankAlgebraKΩ : Algebra K28Cubic.K New.Ω :=
  (New.Ω.fieldEmb K28Cubic.K).toAlgebra

/-- Rank endpoint with the complete ordinary row relations and scalar analytic
core as its only explicit inputs. -/
theorem rank_elkies28_of_routeE_analytic
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A.row i) = 0)
    (hcore : ∀ O : QuadraticObstruction 501264, K28GenerationAnalyticInput O) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28 :=
  K28OrdinaryRankGeneration.rank_elkies28_of_rows_and_ordinaryModTwo_surjective
    hrows (hgen_of_analytic hcore)

/-- Rank endpoint parameterized by the completed-xi ERH hypotheses and the
complete ordinary row relations. -/
theorem rank_elkies28_of_routeE_ERH
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A.row i) = 0)
    (hK : CompletedXiERH K28Cubic.K)
    (hQ : CompletedXiERH ℚ)
    (hH : ∀ O : QuadraticObstruction 501264,
      CompletedXiERH (K28Backward.classQuadraticH O.κ)) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28 :=
  K28OrdinaryRankGeneration.rank_elkies28_of_rows_and_ordinaryModTwo_surjective
    hrows (hgen_of_ERH hK hQ hH)

/-- The complete ordinary row relations follow from the non-scalar prefix
`i < 133640` together with the compiled scalar tail. -/
theorem ordinaryRows_of_prefix
    (hprefix : ∀ i : Fin 149155, i.val < 133640 →
      K28OrdinaryPresentation.ordinaryPi (FullData.A.row i) = 0) :
    ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A.row i) = 0 := by
  intro i
  by_cases hi : i.val < 133640
  · exact hprefix i hi
  · exact K28ScalarFactorization.ordinaryPi_A_allScalarRows i (le_of_not_gt hi)

/-- Rank endpoint with the complete ordinary row relations as the only
parameter; all analytic and ERH inputs are discharged unconditionally by
`hgen_routeE_unconditional`. -/
theorem rank_elkies28_of_routeE_unconditional
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A.row i) = 0) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28 :=
  K28OrdinaryRankGeneration.rank_elkies28_of_rows_and_ordinaryModTwo_surjective
    hrows hgen_routeE_unconditional

/-- Rank endpoint parameterized only by the non-scalar prefix rows
`i < 133640`; the scalar tail is discharged from the compiled branch. -/
theorem rank_elkies28_of_prefix
    (hprefix : ∀ i : Fin 149155, i.val < 133640 →
      K28OrdinaryPresentation.ordinaryPi (FullData.A.row i) = 0) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28 :=
  rank_elkies28_of_routeE_unconditional (ordinaryRows_of_prefix hprefix)

/-- P4 rank endpoint: the rank theorem follows from integral generation of the
ordinary class group (`surjective_ordinaryPi_routeE`) and the ordinary rows,
without using the E2 analytic-generation branch. -/
theorem rank_elkies28_of_routeE_integral
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A.row i) = 0) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28 :=
  K28OrdinaryRankGeneration.rank_elkies28_of_rows_and_ordinaryModTwo_surjective
    hrows surjective_ordinaryPiModTwo_routeE

/-- P4 rank endpoint parameterized only by the non-scalar prefix rows. -/
theorem rank_elkies28_of_prefix_integral
    (hprefix : ∀ i : Fin 149155, i.val < 133640 →
      K28OrdinaryPresentation.ordinaryPi (FullData.A.row i) = 0) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28 :=
  rank_elkies28_of_routeE_integral (ordinaryRows_of_prefix hprefix)

#print sig rank_elkies28_of_routeE_analytic
#print sig rank_elkies28_of_routeE_ERH
#print sig ordinaryRows_of_prefix
#print sig rank_elkies28_of_routeE_unconditional
#print sig rank_elkies28_of_prefix
#print sig rank_elkies28_of_routeE_integral
#print sig rank_elkies28_of_prefix_integral

assert_axioms_only rank_elkies28_of_routeE_analytic
assert_axioms_only rank_elkies28_of_routeE_ERH
assert_axioms_only ordinaryRows_of_prefix
assert_axioms_only rank_elkies28_of_routeE_unconditional
assert_axioms_only rank_elkies28_of_prefix
assert_axioms_only rank_elkies28_of_routeE_integral
assert_axioms_only rank_elkies28_of_prefix_integral

end
end Elkies28.RouteE
