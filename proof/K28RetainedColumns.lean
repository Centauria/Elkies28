import K28RetainedColumns.AllEntryChecks
import K28RetainedColumns.OrderChecks
import K28RetainedColumns.DroppedSemantics

/-! Complete original/retained indexing for the actual signed raw matrix.

This is an indexing and zero-column-deletion result only.  It constructs no
maximal-order prime, asserts no ordinary class relation, and claims no class
 generation or integral-kernel exactness. -/

namespace Elkies28.K28RetainedColumns

open Elkies28.FlatLead Elkies28.PackedCSR

noncomputable section

/-- Exact range criterion for the retained `Fin 92638` map using signed integer
entries, not merely their parities. -/
theorem keep_exact_integer (c : Fin 92945) :
    c ∈ Set.range FullData.keep ↔ ∃ i : Fin 149155,
      (raw 131072 32 FullData.rowCode) i c ≠ 0 :=
  keep_exact_integer_of_allRows Checks.all_entries_all c

/-- The accepted retained enumeration is strictly increasing in original order. -/
theorem keep_strictMono : StrictMono FullData.keep :=
  keep_strictMono_of_order Checks.keep_order_all

/-- Ordered equivalence between literal retained indices and their original
column range. -/
noncomputable def retainedOrderIso : Fin 92638 ≃o Set.range FullData.keep :=
  keep_strictMono.orderIso FullData.keep

@[simp] theorem retainedOrderIso_apply (j : Fin 92638) :
    ((retainedOrderIso j : Set.range FullData.keep) : Fin 92945) = FullData.keep j :=
  rfl

/-- Every raw integer row is the zero extension of its retained `FullData.A` row. -/
theorem rawRow_eq_zero_extend (i : Fin 149155) :
    (raw 131072 32 FullData.rowCode).row i = zeroExtend (FullData.A.row i) :=
  rawRow_eq_zeroExtend_of_allRows Checks.all_entries_all i

/-- The typed dropped range is precisely the retained-range complement. -/
theorem dropped_range_exact :
    Set.range dropped = (Set.range FullData.keep)ᶜ :=
  range_dropped_eq_compl Checks.all_entries_all

/-- Every listed dropped original column is zero in every actual signed row. -/
theorem dropped_column_zero (j : Fin 307) (i : Fin 149155) :
    (raw 131072 32 FullData.rowCode) i (dropped j) = 0 := by
  have hc : dropped j ∈ {c : Fin 92945 | ∀ i : Fin 149155,
      (raw 131072 32 FullData.rowCode) i c = 0} := by
    rw [zero_columns_eq_range_dropped Checks.all_entries_all]
    exact ⟨j, rfl⟩
  exact hc i

/-- Conversely, every genuinely zero original column occurs in the literal
`Fin 307` dropped enumeration. -/
theorem zero_column_mem_dropped (c : Fin 92945)
    (hc : ∀ i : Fin 149155, (raw 131072 32 FullData.rowCode) i c = 0) :
    c ∈ Set.range dropped := by
  rw [← zero_columns_eq_range_dropped Checks.all_entries_all]
  exact hc

/-- The exact set of zero original columns is the typed dropped range. -/
theorem zero_columns_exact :
    {c : Fin 92945 | ∀ i : Fin 149155,
      (raw 131072 32 FullData.rowCode) i c = 0} = Set.range dropped :=
  zero_columns_eq_range_dropped Checks.all_entries_all

/-- Literal bijection between dropped indices and genuinely zero original columns. -/
noncomputable def droppedZeroEquiv :
    Fin 307 ≃ {c : Fin 92945 // ∀ i : Fin 149155,
      (raw 131072 32 FullData.rowCode) i c = 0} :=
  droppedEquivZero Checks.all_entries_all

/-- Exactly 307 original columns are deleted, and exactly those columns are
zero on all 149155 raw signed integer rows. -/
theorem deleted_zero_column_card :
    Fintype.card {c : Fin 92945 // ∀ i : Fin 149155,
      (raw 131072 32 FullData.rowCode) i c = 0} = 307 :=
  zero_column_card Checks.all_entries_all

/-- First deleted original column: this is a definitional audit of retained
index 41782, whose predecessor still has the same original index. -/
theorem keep_at_first_deletion :
    FullData.keep ⟨41781, by decide⟩ = ⟨41781, by decide⟩ ∧
    FullData.keep ⟨41782, by decide⟩ = ⟨41783, by decide⟩ := by
  decide +kernel

/-- The first dropped enumeration entry is original column 41782. -/
theorem dropped_first : dropped ⟨0, by decide⟩ = ⟨41782, by decide⟩ := by
  apply Fin.ext
  rfl

end
end Elkies28.K28RetainedColumns

#print sig Elkies28.K28RetainedColumns.keep_exact_integer
#print sig Elkies28.K28RetainedColumns.keep_strictMono
#print sig Elkies28.K28RetainedColumns.retainedOrderIso
#print sig Elkies28.K28RetainedColumns.retainedOrderIso_apply
#print sig Elkies28.K28RetainedColumns.rawRow_eq_zero_extend
#print sig Elkies28.K28RetainedColumns.dropped_range_exact
#print sig Elkies28.K28RetainedColumns.dropped_column_zero
#print sig Elkies28.K28RetainedColumns.zero_column_mem_dropped
#print sig Elkies28.K28RetainedColumns.zero_columns_exact
#print sig Elkies28.K28RetainedColumns.droppedZeroEquiv
#print sig Elkies28.K28RetainedColumns.deleted_zero_column_card
#print sig Elkies28.K28RetainedColumns.keep_at_first_deletion
#print sig Elkies28.K28RetainedColumns.dropped_first

#print axioms Elkies28.K28RetainedColumns.keep_exact_integer
#print axioms Elkies28.K28RetainedColumns.keep_strictMono
#print axioms Elkies28.K28RetainedColumns.retainedOrderIso
#print axioms Elkies28.K28RetainedColumns.rawRow_eq_zero_extend
#print axioms Elkies28.K28RetainedColumns.dropped_range_exact
#print axioms Elkies28.K28RetainedColumns.dropped_column_zero
#print axioms Elkies28.K28RetainedColumns.zero_column_mem_dropped
#print axioms Elkies28.K28RetainedColumns.zero_columns_exact
#print axioms Elkies28.K28RetainedColumns.droppedZeroEquiv
#print axioms Elkies28.K28RetainedColumns.deleted_zero_column_card
#print axioms Elkies28.K28RetainedColumns.keep_at_first_deletion
#print axioms Elkies28.K28RetainedColumns.dropped_first
