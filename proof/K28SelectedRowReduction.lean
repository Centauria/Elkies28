import K28ScalarAllIntervals
import K28LocalizedWeakEndpoint
import K28Audit.AxiomCheck

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000

/-!
# Conditional reduction to the selected immutable row family

The selected-to-full right-kernel inclusion is an explicit hypothesis.  No
selected kernel certificate is asserted here.  Ordinary principal relations are
used only to prove the corresponding localized character equations; they are
not identified with a complete integral kernel or with generation.
-/

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.K28SelectedRowReduction

open Elkies28.FactorRingTransport
open Elkies28.LargeRamifiedFactorCover
open Elkies28.K28TwoLocal
open Elkies28.K28LocalizedMod2Characters
open Elkies28.K28LocalizedRows

noncomputable section

/-- The 77,103-row non-scalar prefix followed by all 15,515 scalar rows. -/
def selectedRow (i : Fin 92618) : Fin 149155 :=
  if hi : i.val < 77103 then
    ⟨i.val, by omega⟩
  else
    ⟨133640 + (i.val - 77103), by omega⟩

@[simp] theorem selectedRow_val_of_lt (i : Fin 92618) (hi : i.val < 77103) :
    (selectedRow i).val = i.val := by
  simp [selectedRow, hi]

@[simp] theorem selectedRow_val_of_not_lt (i : Fin 92618) (hi : ¬ i.val < 77103) :
    (selectedRow i).val = 133640 + (i.val - 77103) := by
  simp [selectedRow, hi]

/-- The complete localized-row obligation restricted to the immutable family. -/
def selectedRowsOrdinaryRelations : Prop :=
  ∀ k, Elkies28.K28OrdinaryPresentation.ordinaryPi
    (FullData.A.row (selectedRow k)) = 0

/-- Every selected scalar-tail relation is supplied by the existing complete
scalar-row interval proof, independently of any right-kernel inclusion. -/
theorem selectedRowsOrdinaryRelations_tail (k : Fin 92618) (hk : 77103 ≤ k.val) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi
      (FullData.A.row (selectedRow k)) = 0 := by
  apply Elkies28.K28ScalarFactorization.ordinaryPi_A_allScalarRows
  rw [selectedRow_val_of_not_lt k (Nat.not_lt.mpr hk)]
  omega

/-- Only the non-scalar prefix remains to be supplied to assemble all selected
ordinary relations.  This theorem does not prove that external prefix input. -/
theorem selectedRowsOrdinaryRelations_of_prefix
    (hprefix : ∀ k : Fin 92618, k.val < 77103 →
      Elkies28.K28OrdinaryPresentation.ordinaryPi
        (FullData.A.row (selectedRow k)) = 0) :
    selectedRowsOrdinaryRelations := by
  intro k
  by_cases hk : k.val < 77103
  · exact hprefix k hk
  · exact selectedRowsOrdinaryRelations_tail k (Nat.le_of_not_gt hk)

/-- The actual selected mod-two matrix; its columns are not reordered. -/
noncomputable def S : Matrix (Fin 92618) (Fin 92638) (ZMod 2) :=
  Amod.submatrix selectedRow id

/-- Selected ordinary relations give exactly the selected localized row
vanishing equations, one proved relation at a time. -/
theorem selected_S_mulVec_characterEvaluation
    (χ : Character) (hrows : selectedRowsOrdinaryRelations) :
    S.mulVec (characterEvaluation χ) = 0 := by
  funext k
  change Amod.mulVec (characterEvaluation χ) (selectedRow k) = 0
  exact Amod_mulVec_characterEvaluation_coordinate_of_row
    χ (selectedRow k) (hrows k)

/-- A genuine selected-to-full right-kernel inclusion, together with the
selected ordinary relations, proves the full genuine localized-row obligation.
The kernel inclusion is not inferred from the character equations. -/
theorem localizedRowRelations_of_selectedRows
    (hkernel : ∀ x : Fin 92638 → ZMod 2, S.mulVec x = 0 → Amod.mulVec x = 0)
    (hrows : selectedRowsOrdinaryRelations) :
    localizedRowRelations := by
  intro χ i
  have hA := hkernel (characterEvaluation χ)
    (selected_S_mulVec_characterEvaluation χ hrows)
  exact congrFun hA i

/-- The selected reduction places evaluated characters in the certified Nmod
range via the existing full-kernel equality, not via ordinary-Pi surjectivity. -/
theorem characterEvaluation_range_le_Nrange_of_selectedRows
    (hkernel : ∀ x : Fin 92638 → ZMod 2, S.mulVec x = 0 → Amod.mulVec x = 0)
    (hrows : selectedRowsOrdinaryRelations) :
    LinearMap.range characterEvaluation ≤ LinearMap.range Nmod.mulVecLin :=
  characterEvaluation_range_le_Nrange_of_localizedRows
    (localizedRowRelations_of_selectedRows hkernel hrows)

/-- The real small-localized class rank is bounded by `15 + δ`, where `δ` is
kept as the actual character-evaluation kernel dimension. -/
theorem finrank_V0_le_fifteen_add_evaluationKernel_of_selectedRows
    (hkernel : ∀ x : Fin 92638 → ZMod 2, S.mulVec x = 0 → Amod.mulVec x = 0)
    (hrows : selectedRowsOrdinaryRelations) :
    Module.finrank (ZMod 2) ModTwoClassGroup ≤
      15 + Module.finrank (ZMod 2) (LinearMap.ker characterEvaluation) :=
  Elkies28.K28LocalizedWeakEndpoint.finrank_V0_le_fifteen_add_evaluationKernel_of_localizedRows
    (localizedRowRelations_of_selectedRows hkernel hrows)

/-- Original-curve upper-defect consumer of the selected-row reduction. -/
theorem rank_elkies28_le_twenty_eight_add_evaluationKernel_of_selectedRows
    (hkernel : ∀ x : Fin 92638 → ZMod 2, S.mulVec x = 0 → Amod.mulVec x = 0)
    (hrows : selectedRowsOrdinaryRelations) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point ≤
      28 + Module.finrank (ZMod 2) (LinearMap.ker characterEvaluation) :=
  Elkies28.K28LocalizedWeakEndpoint.rank_elkies28_le_twenty_eight_add_evaluationKernel_of_localizedRows
    (localizedRowRelations_of_selectedRows hkernel hrows)

/-- With an independently proved zero evaluation kernel, the selected reduction
closes the exact original rank through the existing lower-bound endpoint. -/
theorem rank_elkies28_of_selectedRows_and_zero_evaluationKernel
    (hkernel : ∀ x : Fin 92638 → ZMod 2, S.mulVec x = 0 → Amod.mulVec x = 0)
    (hrows : selectedRowsOrdinaryRelations)
    (hdefect : LinearMap.ker characterEvaluation = ⊥) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28 :=
  Elkies28.K28LocalizedWeakEndpoint.rank_elkies28_of_localizedRows_and_zero_evaluationKernel
    (localizedRowRelations_of_selectedRows hkernel hrows) hdefect

end
end Elkies28.K28SelectedRowReduction

#print sig Elkies28.K28SelectedRowReduction.selectedRow
#print sig Elkies28.K28SelectedRowReduction.selectedRowsOrdinaryRelations
#print sig Elkies28.K28SelectedRowReduction.selectedRowsOrdinaryRelations_tail
#print sig Elkies28.K28SelectedRowReduction.selectedRowsOrdinaryRelations_of_prefix
#print sig Elkies28.K28SelectedRowReduction.S
#print sig Elkies28.K28SelectedRowReduction.selected_S_mulVec_characterEvaluation
#print sig Elkies28.K28SelectedRowReduction.localizedRowRelations_of_selectedRows
#print sig Elkies28.K28SelectedRowReduction.characterEvaluation_range_le_Nrange_of_selectedRows
#print sig Elkies28.K28SelectedRowReduction.finrank_V0_le_fifteen_add_evaluationKernel_of_selectedRows
#print sig Elkies28.K28SelectedRowReduction.rank_elkies28_le_twenty_eight_add_evaluationKernel_of_selectedRows
#print sig Elkies28.K28SelectedRowReduction.rank_elkies28_of_selectedRows_and_zero_evaluationKernel

assert_axioms_only Elkies28.K28SelectedRowReduction.selectedRowsOrdinaryRelations_tail
assert_axioms_only Elkies28.K28SelectedRowReduction.selectedRowsOrdinaryRelations_of_prefix
assert_axioms_only Elkies28.K28SelectedRowReduction.selected_S_mulVec_characterEvaluation
assert_axioms_only Elkies28.K28SelectedRowReduction.localizedRowRelations_of_selectedRows
assert_axioms_only Elkies28.K28SelectedRowReduction.characterEvaluation_range_le_Nrange_of_selectedRows
assert_axioms_only Elkies28.K28SelectedRowReduction.finrank_V0_le_fifteen_add_evaluationKernel_of_selectedRows
assert_axioms_only Elkies28.K28SelectedRowReduction.rank_elkies28_le_twenty_eight_add_evaluationKernel_of_selectedRows
assert_axioms_only Elkies28.K28SelectedRowReduction.rank_elkies28_of_selectedRows_and_zero_evaluationKernel
