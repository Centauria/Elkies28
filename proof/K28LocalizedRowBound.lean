import K28LocalizedMod2Bound
import LocalizedEvaluationBoundCore
import K28Audit.AxiomCheck

/-!
# Bounds from genuine localized row relations

The arithmetic input here is the vanishing of the actual mod-two matrix rows on
actual small-place class-group characters. Ordinary integral rows are a
sufficient supplied proof, but this interface does not require proving their
complete integer presentation or an ordinary integral surjectivity theorem.
-/

open Polynomial NumberField IsDedekindDomain
open Elkies28 Elkies28.FactorRingTransport
open Elkies28.K28LocalizedMod2Characters Elkies28.K28LocalizedMod2Bound

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000

namespace Elkies28.K28LocalizedRows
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
local instance : Finite (ClassGroup (Elkies28.LargeRamifiedFactorCover.smallPlaces.integer
    FactorField)) := by
  exact Finite.of_surjective (ClassGroup.extendedHom FactorIntegers _)
    (IsDedekindDomain.SInteger.extendedHom_surjective FactorField
      Elkies28.LargeRamifiedFactorCover.smallPlaces)
local instance : Fintype (Additive (ClassGroup
    (Elkies28.LargeRamifiedFactorCover.smallPlaces.integer FactorField))) :=
  Fintype.ofFinite _
local instance : Finite Character :=
  Finite.of_injective
    (fun χ : Character => (fun (v : ModTwoClassGroup) => χ v))
    (by
      intro χ χ' heq
      ext v
      exact congrFun heq v)

/-- Every genuine localized character satisfies every retained matrix row.
This is strictly a condition on real F2-valued characters, not a rename of
ordinary integral surjectivity or completeness of the relation lattice. -/
def localizedRowRelations : Prop :=
  ∀ χ : Character, ∀ i : Fin 149155,
    Elkies28.K28TwoLocal.Amod.mulVec (characterEvaluation χ) i = 0

/-- The ordinary integer principal rows supply the localized row equations,
using the already checked character sum and the actual right-kernel theorem. -/
theorem localizedRowRelations_of_ordinaryPi_rows
    (hrows : ∀ i, Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A.row i) = 0) :
    localizedRowRelations := by
  intro χ i
  have hmem := characterEvaluation_mem_range_Nmod_of_ordinaryPi_rows χ hrows
  rw [← Elkies28.K28TwoLocal.ker_eq_Nrange] at hmem
  have hzero := LinearMap.mem_ker.mp hmem
  exact congrFun hzero i

/-- Actual localized row equations put character evaluations in the certified
Nmod range by equality of the right kernels alone; no ordinary surjectivity. -/
theorem characterEvaluation_range_le_Nrange_of_localizedRows
    (hrows : localizedRowRelations) :
    LinearMap.range characterEvaluation ≤ LinearMap.range Elkies28.K28TwoLocal.Nmod.mulVecLin := by
  rintro _ ⟨χ, rfl⟩
  rw [← Elkies28.K28TwoLocal.ker_eq_Nrange]
  rw [LinearMap.mem_ker]
  funext i
  exact hrows χ i

/-- The same five-coordinate budget works directly with the genuine localized
row equations and the actual evaluation defect. -/
theorem finrank_V0_le_fifteen_add_evaluationKernel_of_localizedRows
    {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Matrix ι (Fin 20) (ZMod 2))
    (hC : NSmallRestrictionCertificate C)
    (hrank : 5 ≤ Module.finrank (ZMod 2) (LinearMap.range C.mulVecLin))
    (hrows : localizedRowRelations) :
    Module.finrank (ZMod 2) ModTwoClassGroup ≤
      15 + Module.finrank (ZMod 2) (LinearMap.ker characterEvaluation) := by
  rw [(Subspace.dual_finrank_eq (V := ModTwoClassGroup)).symm]
  exact Elkies28.LocalizedEvaluationBoundCore.finrank_le_fifteen_add_finrank_ker_of_restriction
    characterEvaluation Elkies28.K28TwoLocal.Nmod.mulVecLin C.mulVecLin
    Elkies28.K28TwoLocal.Nmod_mulVec_injective
    (characterEvaluation_range_le_Nrange_of_localizedRows hrows)
    (fun χ c hc => hC χ c hc.symm) Elkies28.K28TwoLocal.Nrange_finrank hrank

end
end Elkies28.K28LocalizedRows

#print sig Elkies28.K28LocalizedRows.localizedRowRelations
#print sig Elkies28.K28LocalizedRows.localizedRowRelations_of_ordinaryPi_rows
#print sig Elkies28.K28LocalizedRows.characterEvaluation_range_le_Nrange_of_localizedRows
#print sig Elkies28.K28LocalizedRows.finrank_V0_le_fifteen_add_evaluationKernel_of_localizedRows
assert_axioms_only Elkies28.K28LocalizedRows.localizedRowRelations_of_ordinaryPi_rows
assert_axioms_only Elkies28.K28LocalizedRows.characterEvaluation_range_le_Nrange_of_localizedRows
assert_axioms_only Elkies28.K28LocalizedRows.finrank_V0_le_fifteen_add_evaluationKernel_of_localizedRows
