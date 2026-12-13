import K28CompactColumnIncidence
set_option maxRecDepth 100000
namespace Elkies28.K28ActualSupportCount
open K28PrimitiveIntSupport K28SelectedRowLiteralData

/-- Exact projection of an actual audited selected row has the required card.
There is no new row data and no coefficient or index assumption in this theorem. -/
theorem actualA_row_support_card (slot : Nat) (hs : slot < 92638) :
    (rowSupport 92638 (actualA slot)).card =
      (rowProject (selectedLiteral ⟨slot,hs⟩)).length := by
  have he : actualA slot = finDefault (FullData.A (selectedLiteral ⟨slot,hs⟩)) := by
    funext j
    simp only [actualA, finDefault, sourceRow]
    split <;> rfl
  rw [he, ← row_support_card (rowCoverage_all_selected ⟨slot,hs⟩)]

/-- Recomputed row counts are interpreted via the audited retained projection.
Only slots with nonzero coefficient need to occur. -/
def rowCountsCorrect (q : Nat → ℤ) (rows : Nat → Nat) : Prop :=
  ∀ (i : Fin 92638), q i.val ≠ 0 →
    rows i.val = (rowProject (selectedLiteral i)).length

/-- Transposing counted supports is exact, not a sample or a cardinality proxy.
This supplies the global-support premise of the signed compact-column relation
without assuming an integer determinant, a class number, or ordinary generation.
The valid local blocks and the row-count arithmetic are explicit inputs. -/
theorem compact_support_complete_of_rowCounts
    {q : Nat → ℤ} {ts : Nat → List K28PrimitiveIntSupport.Term}
    {rows : Nat → Nat}
    (hvalid : ∀ j < 92638, blockOK q j (ts j) 0 = true)
    (hrow : rowCountsCorrect q rows)
    (htotal : ∑ j ∈ Finset.range 92638, (ts j).length =
      ∑ i ∈ Finset.range 92638, if q i = 0 then 0 else rows i) (j : Fin 92638) :
    (((ts j.val).map sparseTerm).map Prod.fst).toFinset =
      columnSupport 92638 q (actualA · j.val) := by
  apply support_complete (ts := fun j => (ts j).map sparseTerm)
    (hvalid := fun j hj => block_columnOK (hvalid j hj))
  simp only [List.length_map, htotal]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hz : q i = 0
  · simp only [hz, if_true]
  · simp only [hz, if_false, List.length_map]
    have hs := Finset.mem_range.mp hi
    exact (hrow ⟨i, hs⟩ hz).trans (actualA_row_support_card i hs).symm

#print sig actualA_row_support_card
#print sig compact_support_complete_of_rowCounts
#print axioms actualA_row_support_card
#print axioms compact_support_complete_of_rowCounts
assert_axioms_only actualA_row_support_card compact_support_complete_of_rowCounts

end Elkies28.K28ActualSupportCount
