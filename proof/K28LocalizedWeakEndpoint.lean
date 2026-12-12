import K28LocalizedFiveEndpoint
import K28LocalizedRowBound
import K28Audit.AxiomCheck

/-!
# The original curve endpoint using genuinely localized matrix relations

This consumer does not require every ordinary integral relation, ordinaryPi
surjectivity, or exact equality with an integral kernel. Its row premise is the
actual vanishing equation for every character of the small S-integer class
square quotient. The actual evaluation kernel remains a separate input.
-/

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.K28LocalizedWeakEndpoint

open Elkies28.FactorRingTransport
open Elkies28.LargeRamifiedFactorCover
open Elkies28.K28OrdinaryPresentation
open Elkies28.K28LocalizedMod2Characters
open Elkies28.K28LocalizedMod2Bound
open Elkies28.K28LocalizedRows
open Elkies28.K28SmallFiveCertificate

noncomputable section
set_option maxRecDepth 100000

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

/-- The five genuine small-prime coordinates already give the numerical matrix
certificate. Only genuine localized row equations and evaluation generation
remain, rather than the complete ordinary integral presentation. -/
theorem finrank_V0_le_fifteen_add_evaluationKernel_of_localizedRows
    (hrows : localizedRowRelations) :
    Module.finrank (ZMod 2) ModTwoClassGroup ≤
      15 + Module.finrank (ZMod 2) (LinearMap.ker characterEvaluation) :=
  Elkies28.K28LocalizedRows.finrank_V0_le_fifteen_add_evaluationKernel_of_localizedRows
    (smallPrimeColumnRestriction coord)
    Elkies28.K28LocalizedFiveEndpoint.five_nsCertificate
    five_le_rank_fiveRestriction hrows

/-- On the original Elkies curve, localized rows bound the rank by 28 plus the
actual character-evaluation defect. There is no asserted vanishing of it. -/
theorem rank_elkies28_le_twenty_eight_add_evaluationKernel_of_localizedRows
    (hrows : localizedRowRelations) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point ≤
      28 + Module.finrank (ZMod 2) (LinearMap.ker characterEvaluation) := by
  apply Elkies28.K28LocalizedRankDefect.rank_elkies28_le_twenty_eight_add_defect_of_small_class
    (Module.finrank (ZMod 2) (LinearMap.ker characterEvaluation))
  change ClassCount.twoRank
    (Additive (ClassGroup (smallPlaces.integer FactorField))) ≤
      15 + Module.finrank (ZMod 2) (LinearMap.ker characterEvaluation)
  rw [← TwoRankQuotient.finrank_quotient_range_eq_twoRank]
  exact Elkies28.K28LocalizedRows.finrank_V0_le_fifteen_add_evaluationKernel_of_localizedRows
    (smallPrimeColumnRestriction coord)
    Elkies28.K28LocalizedFiveEndpoint.five_nsCertificate
    five_le_rank_fiveRestriction hrows

/-- With zero actual evaluation kernel and genuine localized row equations,
the previously proved rank lower bound closes the exact original equation. -/
theorem rank_elkies28_of_localizedRows_and_zero_evaluationKernel
    (hrows : localizedRowRelations)
    (hdefect : LinearMap.ker characterEvaluation = ⊥) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28 := by
  apply Elkies28.K28LocalizedSmallEndpoint.rank_elkies28_of_small_class15
  change ClassCount.twoRank
    (Additive (ClassGroup (smallPlaces.integer FactorField))) ≤ 15
  rw [← TwoRankQuotient.finrank_quotient_range_eq_twoRank]
  have h := Elkies28.K28LocalizedRows.finrank_V0_le_fifteen_add_evaluationKernel_of_localizedRows
    (smallPrimeColumnRestriction coord)
    Elkies28.K28LocalizedFiveEndpoint.five_nsCertificate
    five_le_rank_fiveRestriction hrows
  rw [hdefect] at h
  simpa using h

end
end Elkies28.K28LocalizedWeakEndpoint

#print sig Elkies28.K28LocalizedWeakEndpoint.finrank_V0_le_fifteen_add_evaluationKernel_of_localizedRows
#print sig Elkies28.K28LocalizedWeakEndpoint.rank_elkies28_le_twenty_eight_add_evaluationKernel_of_localizedRows
#print sig Elkies28.K28LocalizedWeakEndpoint.rank_elkies28_of_localizedRows_and_zero_evaluationKernel
assert_axioms_only Elkies28.K28LocalizedWeakEndpoint.finrank_V0_le_fifteen_add_evaluationKernel_of_localizedRows
assert_axioms_only Elkies28.K28LocalizedWeakEndpoint.rank_elkies28_le_twenty_eight_add_evaluationKernel_of_localizedRows
assert_axioms_only Elkies28.K28LocalizedWeakEndpoint.rank_elkies28_of_localizedRows_and_zero_evaluationKernel
