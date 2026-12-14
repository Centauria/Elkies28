import K28OrdinaryRankGeneration
import OrdinaryMinkowskiGeneration
import K28Audit.AxiomCheck

/-!
# Route E generation wiring

This module contains no analytic or retained-prime coverage proof.  It transports
those two explicit inputs to surjectivity of the produced ordinary mod-two map,
and then combines that surjectivity with the complete ordinary row relations to
obtain the rank of the original Elkies curve.
-/

open NumberField IsDedekindDomain
open scoped NumberField

namespace Elkies28.RouteE

noncomputable section

/-- Enlarging a factor base preserves generation modulo squares. -/
theorem twoSpan_eq_top_of_subset {C : Type*} [AddCommGroup C] {S T : Set C}
    (hST : S ⊆ T) (hS : F2Duality.twoSpan C S = ⊤) :
    F2Duality.twoSpan C T = ⊤ := by
  apply top_unique
  rw [← hS]
  exact F2Duality.twoSpan_mono C hST

/-- Retained-prime coverage puts every degree-one prime class below `501264`
in the range of the produced ordinary classes. -/
theorem smallPrimeClasses_subset_range_ordinaryClass_of_cover
    (hcover : ∀ v : HeightOneSpectrum (𝓞 K28Cubic.K),
      v.asIdeal.absNorm < 501264 → v.asIdeal.absNorm.Prime →
        ∃ j : Fin 92638,
          K28OrdinaryPresentation.ordinaryClass j =
            K28OrdinarySemanticCompat.ordinaryClassOfPrime v) :
    Additive.ofMul ''
        K28BFDCoverage.primeNormSmallPrimeClasses K28Cubic.K 501264 ⊆
      Set.range K28OrdinaryPresentation.ordinaryClass := by
  rintro _ ⟨v, ⟨hvT, hvprime⟩, rfl⟩
  obtain ⟨j, hj⟩ := hcover v hvT hvprime
  refine ⟨j, ?_⟩
  simpa only [K28OrdinarySemanticCompat.ordinaryClassOfPrime] using hj

/-- Generation of the prime-norm BDF factor base modulo squares transports to
any covered retained-prime range containing that factor base. -/
theorem twoSpan_range_ordinaryClass_eq_top_of_twoSpan_primeNorm
    (hcover : ∀ v : HeightOneSpectrum (𝓞 K28Cubic.K),
      v.asIdeal.absNorm < 501264 → v.asIdeal.absNorm.Prime →
        ∃ j : Fin 92638,
          K28OrdinaryPresentation.ordinaryClass j =
            K28OrdinarySemanticCompat.ordinaryClassOfPrime v)
    (h : F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
      (Additive.ofMul ''
        K28BFDCoverage.primeNormSmallPrimeClasses K28Cubic.K 501264) = ⊤) :
    F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
      (Set.range K28OrdinaryPresentation.ordinaryClass) = ⊤ :=
  twoSpan_eq_top_of_subset
    (smallPrimeClasses_subset_range_ordinaryClass_of_cover hcover) h

/-- E3 retained coverage and the analytic BDF generation statement at `501264`
together imply surjectivity of the actual produced ordinary mod-two map. -/
theorem hgen_of_cover_and_analytic
    (hcover : ∀ v : HeightOneSpectrum (𝓞 K28Cubic.K),
      v.asIdeal.absNorm < 501264 → v.asIdeal.absNorm.Prime →
        ∃ j : Fin 92638,
          K28OrdinaryPresentation.ordinaryClass j =
            K28OrdinarySemanticCompat.ordinaryClassOfPrime v)
    (hanalytic : F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
      (Additive.ofMul '' BDFExact.smallPrimeClasses K28Cubic.K 501264) = ⊤) :
    Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime) := by
  have hprime : F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
      (Additive.ofMul ''
        K28BFDCoverage.primeNormSmallPrimeClasses K28Cubic.K 501264) = ⊤ := by
    rw [← OrdinaryGeneration.k28_twoSpan_smallPrimeClasses_eq_primeNorm 501264]
    exact hanalytic
  exact K28OrdinarySemanticCompat.produced_surjective_ordinaryPiModTwo_iff_twoSpan.mpr
    (twoSpan_range_ordinaryClass_eq_top_of_twoSpan_primeNorm hcover hprime)

/-- Route E's rank endpoint.  The complete row relations, retained-prime
coverage, and analytic generation at `501264` remain independent explicit
inputs; no integral generation or row-kernel exactness is asserted. -/
theorem rank_elkies28_of_routeE_input
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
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

#print sig twoSpan_eq_top_of_subset
#print sig smallPrimeClasses_subset_range_ordinaryClass_of_cover
#print sig twoSpan_range_ordinaryClass_eq_top_of_twoSpan_primeNorm
#print sig hgen_of_cover_and_analytic
#print sig rank_elkies28_of_routeE_input

assert_axioms_only twoSpan_eq_top_of_subset
assert_axioms_only smallPrimeClasses_subset_range_ordinaryClass_of_cover
assert_axioms_only twoSpan_range_ordinaryClass_eq_top_of_twoSpan_primeNorm
assert_axioms_only hgen_of_cover_and_analytic
assert_axioms_only rank_elkies28_of_routeE_input

end
end Elkies28.RouteE
