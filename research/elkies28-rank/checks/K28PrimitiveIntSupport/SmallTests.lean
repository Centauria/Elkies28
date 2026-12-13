import K28PrimitiveIntSupport
import K28Audit.AxiomCheck

namespace Elkies28.K28PrimitiveIntSupport.SmallTests
open scoped BigOperators
open Elkies28.PackedCSR
open Elkies28.K28SelectedRowLiteralData

private def q : Nat → Int := fun i => ![2,-1,0,-4] ⟨i % 4, by omega⟩
private def a : Nat → Nat → Int := fun i j =>
  ![![2,0,4], ![0,4,0], ![5,5,5], ![1,-1,2]]
    ⟨i % 4, by omega⟩ ⟨j % 3, by omega⟩
private def terms (j : Nat) : List (Nat × Int) :=
  match j with
  | 0 => [(0,2), (3,1)]
  | 1 => [(1,4), (3,-1)]
  | 2 => [(0,4), (3,2)]
  | _ => []

private theorem valid_all (j : Nat) (hj : j < 3) : columnOK q (a · j) 4 (terms j) = true := by
  interval_cases j <;> decide +kernel

private theorem total : ∑ j ∈ Finset.range 3, (terms j).length =
    ∑ i ∈ Finset.range 4, if q i = 0 then 0 else (rowSupport 3 (a i)).card := by decide

private theorem complete (j : Fin 3) : ((terms j.val).map Prod.fst).toFinset =
    columnSupport 4 q (a · j.val) := support_complete valid_all total j

theorem positive (j : Fin 3) : ∑ i : Fin 4, q i.val * a i.val j = 0 := by
  rw [← columnSum_eq_full (valid_all j.val j.isLt) (complete j)]
  fin_cases j <;> decide +kernel

private def badDuplicate : List (Nat × Int) := [(0,2), (0,2), (3,1)]
private def badWrongEntry : List (Nat × Int) := [(0,-99), (3,1)]
private def badDescending : List (Nat × Int) := [(3,1), (0,2)]
private def badMissing : List (Nat × Int) := [(0,2)]
private def badZeroCoefficient : List (Nat × Int) := [(0,2), (2,5), (3,1)]

private theorem duplicate_rejected : columnOK q (a · 0) 4 badDuplicate = false := by decide
private theorem wrong_entry_rejected : columnOK q (a · 0) 4 badWrongEntry = false := by decide
private theorem descending_rejected : columnOK q (a · 0) 4 badDescending = false := by decide
private theorem zero_coefficient_rejected : columnOK q (a · 0) 4 badZeroCoefficient = false := by decide
private theorem missing_is_locally_valid_but_sum_is_wrong :
    columnOK q (a · 0) 4 badMissing = true ∧ columnSum q (a · 0) badMissing = 4 := by decide
private theorem missing_fails_global_count :
    ∑ j ∈ Finset.range 3, (if j = 0 then badMissing else terms j).length ≠
    ∑ i ∈ Finset.range 4, if q i = 0 then 0 else (rowSupport 3 (a i)).card := by decide

/-- These slots really are in the committed selected-table payload. -/
private theorem selected_probe :
    selectedRow 0 = 0 ∧ selectedRow 1 = 1 ∧ selectedRow 92637 = 149154 := by decide +kernel

private theorem sentinel_ne_selected (slot : Fin 92638) : sourceRow slot.val ≠ sourceRow 92638 := by
  intro h
  have hl : sourceRow slot.val = selectedLiteral slot := by
    unfold sourceRow
    rw [dif_pos slot.isLt]
  have hr : sourceRow 92638 = (⟨4, by decide⟩ : Fin 149155) := by
    rfl
  exact selectedLiteral_ne_rowFour slot (hl.symm.trans (h.trans hr))

private theorem term_zero_coefficient_rejected {column : Nat} {t : Term}
    (h : termOK (fun _ => 0) column t = true) : False := by
  simp only [termOK, zero_mul, ne_eq, not_true_eq_false, decide_false,
    Bool.and_false, and_false, Bool.false_eq_true] at h

#print sig support_complete
#print sig columnSum_eq_full
#print sig columnZero_eq_full
#print sig block_columnOK
#print sig bounded_matrix_relation
#print sig full_selected_column_relation
#print sig selectedLiteral_ne_rowFour
#print axioms positive
#print axioms duplicate_rejected
#print axioms wrong_entry_rejected
#print axioms missing_fails_global_count
#print axioms support_complete
#print axioms columnSum_eq_full
#print axioms columnZero_eq_full
#print axioms block_columnOK
#print axioms bounded_matrix_relation
#print axioms full_selected_column_relation
#print axioms selectedLiteral_ne_rowFour
assert_axioms_only support_complete columnSum_eq_full columnZero_eq_full block_columnOK
  bounded_matrix_relation full_selected_column_relation selectedLiteral_ne_rowFour positive
  duplicate_rejected wrong_entry_rejected missing_fails_global_count sentinel_ne_selected

end Elkies28.K28PrimitiveIntSupport.SmallTests
