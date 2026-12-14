import K28OrdinaryRankGeneration
import RouteE.GenerationSurjectivity
import K28Audit.AxiomCheck

/-!
# Route E generation wiring

This module contains no analytic or retained-prime coverage proof.  It
transports those two explicit inputs (via `RouteE.GenerationSurjectivity`) to
surjectivity of the produced ordinary mod-two map, and then combines that
surjectivity with the complete ordinary row relations to obtain the rank of
the original Elkies curve.
-/

open NumberField IsDedekindDomain
open scoped NumberField

namespace Elkies28.RouteE

noncomputable section

/-- Route E's rank endpoint.  The complete row relations, retained-prime
coverage, and analytic generation at `501264` remain independent explicit
inputs; no integral generation or row-kernel exactness is asserted. -/
theorem rank_elkies28_of_routeE_input
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A.row i) = 0)
    (hcover : ∀ v : HeightOneSpectrum (𝓞 K28Cubic.K),
      v.asIdeal.absNorm < 501264 → v.asIdeal.absNorm.Prime →
        ∃ j : Fin 92638,
          K28OrdinaryPresentation.ordinaryClass j =
            K28OrdinarySemanticCompat.ordinaryClassOfPrime v)
    (hanalytic : F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
      (Additive.ofMul '' BDFExact.smallPrimeClasses K28Cubic.K 501264) = ⊤) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28 := by
  apply K28OrdinaryRankGeneration.rank_elkies28_of_rows_and_ordinaryModTwo_surjective
  · intro i
    exact hrows i
  · exact hgen_of_cover_and_analytic hcover hanalytic

#print sig rank_elkies28_of_routeE_input

assert_axioms_only rank_elkies28_of_routeE_input

end
end Elkies28.RouteE
