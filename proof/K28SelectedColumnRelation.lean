import K28PrimitiveIntSupport
import Mathlib.Data.Matrix.Mul
import K28Audit.AxiomCheck

namespace Elkies28.K28SelectedColumnRelation

set_option maxRecDepth 4000
set_option maxHeartbeats 100000000

open scoped Matrix BigOperators
open Elkies28.K28SelectedRowLiteralData
open Elkies28.K28PrimitiveIntSupport

private abbrev rowFour : Fin 149155 := ⟨4, by decide⟩

/-- Actual support completion is required for each of all 92638 columns. -/
structure Evidence (q : Nat → Int) (det : Int) (terms : Nat → List Term) : Prop where
  checked : ∀ j : Fin 92638, blockOK q j.val (terms j.val) det = true
  support : ∀ j : Fin 92638,
    (((terms j.val).map sparseTerm).map Prod.fst).toFinset =
      columnSupport 92638 q (actualA · j.val)

/-- A vector relation for literal selected rows, conditional on checked complete support. -/
theorem vecMul_of_evidence {q : Nat → Int} {det : Int} {terms : Nat → List Term}
    (h : Evidence q det terms) :
    (fun slot : Fin 92638 => q slot.val) ᵥ* selectedMatrix = det • FullData.A rowFour := by
  apply funext
  intro j
  change ∑ i : Fin 92638, q i.val * selectedMatrix i j = det * FullData.A rowFour j
  exact full_selected_matrix_relation (h.checked j) (h.support j)

#print sig vecMul_of_evidence
#print axioms vecMul_of_evidence
assert_axioms_only vecMul_of_evidence

end Elkies28.K28SelectedColumnRelation
