import RouteE.Coverage.AllSmallPrimes
import RouteE.GenerationWiring
import RouteE.GenerationTheorem
import RouteE.DirichletBridge
import K28Audit.AxiomCheck

/-!
# Final Route E generation assembly

This file combines the proved retained-prime coverage theorem with the analytic
quadratic-obstruction alternative.  The scalar analytic input, or the three
completed-xi ERH hypotheses used to construct it, remains explicit.  In
particular, none of these theorems asserts ERH unconditionally.
-/

open NumberField IsDedekindDomain
open scoped NumberField

namespace Elkies28.RouteE

noncomputable section

/-- Proved retained-prime coverage turns BDF generation at `501264` into
surjectivity of the produced ordinary mod-two map. -/
theorem hgen_of_allSmallPrimeCover_and_twoSpan
    (hanalytic : F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
      (Additive.ofMul '' BDFExact.smallPrimeClasses K28Cubic.K 501264) = ⊤) :
    Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime) :=
  hgen_of_cover_and_analytic Coverage.allSmallPrimeCover hanalytic

/-- The scalar analytic core and the proved coverage theorem give ordinary
mod-two surjectivity; no separate coverage hypothesis remains. -/
theorem hgen_of_analytic
    (hcore : ∀ O : QuadraticObstruction 501264, K28GenerationAnalyticInput O) :
    Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime) :=
  hgen_of_allSmallPrimeCover_and_twoSpan
    (twoSpan_smallPrimeClasses_501264_of_analytic hcore)

/-- Completed-xi ERH for the base, rational, and every possible quadratic field
rules out the quadratic obstruction at `501264`.  Character real-valuedness and
the entire gamma quotient are proved, not additional hypotheses. -/
theorem twoSpan_smallPrimeClasses_501264_of_ERH
    (hK : CompletedXiERH K28Cubic.K)
    (hQ : CompletedXiERH ℚ)
    (hH : ∀ O : QuadraticObstruction 501264,
      CompletedXiERH (K28Backward.classQuadraticH O.κ)) :
    F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
      (Additive.ofMul '' BDFExact.smallPrimeClasses K28Cubic.K 501264) = ⊤ := by
  apply twoSpan_smallPrimeClasses_501264_of_analytic
  intro O
  exact k28GenerationAnalyticInput_of_entireQuotient O (by norm_num)
    hK (hH O) hQ O.real_chi

/-- ERH for the three relevant fields and proved retained-prime coverage imply
surjectivity of the actual produced ordinary mod-two map. -/
theorem hgen_of_ERH
    (hK : CompletedXiERH K28Cubic.K)
    (hQ : CompletedXiERH ℚ)
    (hH : ∀ O : QuadraticObstruction 501264,
      CompletedXiERH (K28Backward.classQuadraticH O.κ)) :
    Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime) :=
  hgen_of_allSmallPrimeCover_and_twoSpan
    (twoSpan_smallPrimeClasses_501264_of_ERH hK hQ hH)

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

#print sig hgen_of_allSmallPrimeCover_and_twoSpan
#print sig hgen_of_analytic
#print sig twoSpan_smallPrimeClasses_501264_of_ERH
#print sig hgen_of_ERH
#print sig rank_elkies28_of_routeE_analytic
#print sig rank_elkies28_of_routeE_ERH

assert_axioms_only hgen_of_allSmallPrimeCover_and_twoSpan
assert_axioms_only hgen_of_analytic
assert_axioms_only twoSpan_smallPrimeClasses_501264_of_ERH
assert_axioms_only hgen_of_ERH
assert_axioms_only rank_elkies28_of_routeE_analytic
assert_axioms_only rank_elkies28_of_routeE_ERH

end
end Elkies28.RouteE
