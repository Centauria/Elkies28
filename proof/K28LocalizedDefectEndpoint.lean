import K28LocalizedRankDefect
import K28LocalizedMod2Bound
import K28Audit.AxiomCheck

/-!
# The original Elkies curve bound with the precise localized character defect

This is the B0/B2 consumer. Every supplied ordinary integral row is still an
input. The five-dimensional small-prime restriction is a separate explicit
certificate; no ordinary integral surjectivity, exact integral kernel, or
vanishing defect is assumed. At zero evaluated-character defect the previously
established unconditional rank lower bound closes the remaining two-sided goal.
-/

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.K28LocalizedDefectEndpoint

open Elkies28.FactorRingTransport
open Elkies28.LargeRamifiedFactorCover
open Elkies28.K28OrdinaryPresentation
open Elkies28.K28LocalizedMod2Characters
open Elkies28.K28LocalizedMod2Bound

noncomputable section

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsIntegralClosure FactorIntegers (𝓞 ℚ) FactorField :=
  integralClosure.isIntegralClosure _ _

local instance : Finite (ClassGroup FactorIntegers) :=
  NumberField.finite_classGroup_integralClosure ℚ FactorField

local instance : Finite (ClassGroup (smallPlaces.integer FactorField)) := by
  exact Finite.of_surjective (ClassGroup.extendedHom FactorIntegers _)
    (IsDedekindDomain.SInteger.extendedHom_surjective FactorField smallPlaces)

local instance : Fintype (Additive (ClassGroup (smallPlaces.integer FactorField))) :=
  Fintype.ofFinite _

/-- On the genuine original curve, enough principal rows and a five-dimensional
small-place restriction imply the upper bound with the actual evaluation kernel.
Nothing in the proof replaces that kernel by a new generation axiom. -/
theorem rank_le_twenty_eight_add_evaluationKernel_of_rows
    {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Matrix ι (Fin 20) (ZMod 2))
    (hC : NSmallRestrictionCertificate C)
    (hrank : 5 ≤ Module.finrank (ZMod 2) (LinearMap.range C.mulVecLin))
    (hrows : ∀ i, ordinaryPi (FullData.A.row i) = 0) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point ≤
      28 + Module.finrank (ZMod 2) (LinearMap.ker characterEvaluation) := by
  apply Elkies28.K28LocalizedRankDefect.rank_elkies28_le_twenty_eight_add_defect_of_small_class
    (Module.finrank (ZMod 2) (LinearMap.ker characterEvaluation))
  change ClassCount.twoRank
    (Additive (ClassGroup (smallPlaces.integer FactorField))) ≤
      15 + Module.finrank (ZMod 2) (LinearMap.ker characterEvaluation)
  rw [← TwoRankQuotient.finrank_quotient_range_eq_twoRank]
  exact finrank_V0_le_fifteen_add_finrank_ker_characterEvaluation C hC hrank hrows

/-- The zero-defect specialization uses the same supplied rows and genuine
small restriction, then invokes the independently proved lower bound 28. -/
theorem rank_of_rows_and_zero_evaluationKernel
    {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Matrix ι (Fin 20) (ZMod 2))
    (hC : NSmallRestrictionCertificate C)
    (hrank : 5 ≤ Module.finrank (ZMod 2) (LinearMap.range C.mulVecLin))
    (hrows : ∀ i, ordinaryPi (FullData.A.row i) = 0)
    (hdefect : LinearMap.ker characterEvaluation = ⊥) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28 := by
  apply Elkies28.K28LocalizedSmallEndpoint.rank_elkies28_of_small_class15
  change ClassCount.twoRank
    (Additive (ClassGroup (smallPlaces.integer FactorField))) ≤ 15
  rw [← TwoRankQuotient.finrank_quotient_range_eq_twoRank]
  have h := finrank_V0_le_fifteen_add_finrank_ker_characterEvaluation C hC hrank hrows
  rw [hdefect] at h
  simpa using h

end
end Elkies28.K28LocalizedDefectEndpoint

#print sig Elkies28.K28LocalizedDefectEndpoint.rank_le_twenty_eight_add_evaluationKernel_of_rows
#print sig Elkies28.K28LocalizedDefectEndpoint.rank_of_rows_and_zero_evaluationKernel
assert_axioms_only Elkies28.K28LocalizedDefectEndpoint.rank_le_twenty_eight_add_evaluationKernel_of_rows
assert_axioms_only Elkies28.K28LocalizedDefectEndpoint.rank_of_rows_and_zero_evaluationKernel
