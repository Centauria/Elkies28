import K28PrimitiveIntSupport
import K28Audit.AxiomCheck
/-! Compact sparse sparse-incidence checks connected to the real selected rows.
This supplies no support-completeness, numerical determinant, class-number,
or surjectivity claim. -/
namespace Elkies28.K28CompactColumnIncidence
open Elkies28 K28PrimitiveIntSupport K28SelectedRowLiteralData

structure SparseIncident where
  slot : Nat
  position : Nat
  field : Nat
  deriving DecidableEq

abbrev sparseTermValue (q : Nat → Int) (e : SparseIncident) : Int :=
  q e.slot * PackedCSR.signed e.field

def sparseIncident_asTerm (q : Nat → Int) (e : SparseIncident) : Term :=
  { slot := e.slot
    position := e.position
    field := e.field
    value := sparseTermValue q e }

/-- A compact entry uses the literal source row, signed field, and nonzero q. -/
def sparseIncidentOK (column : Nat) (e : SparseIncident) : Bool :=
  decide (e.slot < 92638) &&
  (PackedCSR.rowOK 92945 131072 32 (FullData.rowCode (selectedRow e.slot)) &&
  decide (selectedRow e.slot ≠ 4 ∧ e.position < FullData.rowCode (selectedRow e.slot) % 131072 ∧
    PackedCSR.entryAt (FullData.rowCode (selectedRow e.slot)) e.position =
    (FullData.keepCode column,e.field) ∧ 2 ≤ e.field))

private theorem signed_ne_of_two_le (field : Nat) (h : 2 ≤ field) : PackedCSR.signed field ≠ 0 := by
  rw [show PackedCSR.signed field = if field % 2 = 0 then ((field / 2 : Nat) : Int) else
    -((field / 2 : Nat) : Int) from rfl]
  split <;> rename_i hp <;> omega

theorem sparseIncidentOK_sound {q : Nat → Int} {column : Nat} {e : SparseIncident}
    (hq : q e.slot ≠ 0) (h : sparseIncidentOK column e = true) :
    termOK q column (sparseIncident_asTerm q e) = true := by
  simp only [sparseIncidentOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have hc : e.slot < 92638 := h.1
  have hr : PackedCSR.rowOK 92945 131072 32 (FullData.rowCode (selectedRow e.slot)) = true := h.2.1
  have hn : selectedRow e.slot ≠ 4 := h.2.2.1
  have hp : e.position < FullData.rowCode (selectedRow e.slot) % 131072 := h.2.2.2.1
  have he : PackedCSR.entryAt (FullData.rowCode (selectedRow e.slot)) e.position =
      (FullData.keepCode column,e.field) := h.2.2.2.2.1
  have hf : 2 ≤ e.field := h.2.2.2.2.2
  change PackedCSR.rowOK 92945 131072 32 (FullData.rowCode (selectedRow e.slot)) &&
    decide (e.slot < 92638 ∧ selectedRow e.slot ≠ 4 ∧
    e.position < FullData.rowCode (selectedRow e.slot) % 131072 ∧
    PackedCSR.entryAt (FullData.rowCode (selectedRow e.slot)) e.position =
      (FullData.keepCode column,e.field) ∧ 2 ≤ e.field ∧
    sparseTermValue q e = q e.slot * PackedCSR.signed e.field ∧
    q e.slot * PackedCSR.signed e.field ≠ 0) = true
  rw [Bool.and_eq_true]
  constructor
  · exact hr
  · simp only [decide_eq_true_eq]
    exact ⟨hc, hn, hp, he, hf, trivial, mul_ne_zero hq (signed_ne_of_two_le e.field hf)⟩

/-- Exact full-column checker, retaining the distinction between a zero
coefficient and a nonzero matrix entry. -/
def sparseColumnOK (q : Nat → Int) (column : Nat) (det : Int) (es : List SparseIncident) : Bool :=
  decide (column < 92638) &&
  ordered (es.map SparseIncident.slot) &&
  es.all (fun e => decide (q e.slot ≠ 0) && sparseIncidentOK column e) &&
  decide ((es.map (sparseTermValue q)).sum =
    det * PackedCSR.lookup (PackedCSR.decode 131072 32 (FullData.rowCode 4)) (FullData.keepCode column))

/-- Compact sparse verification implies the shared exact block checker.  This
does not assert support completeness for any generated list. -/
theorem sparseColumnOK_block {q : Nat → Int} {column : Nat} {det : Int} {es : List SparseIncident}
    (h : sparseColumnOK q column det es = true) :
    blockOK q column (es.map (sparseIncident_asTerm q)) det = true := by
  simp only [sparseColumnOK, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [blockOK]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
  · simp only [decide_eq_true_eq]
    exact h.1.1.1
  · have hot : ordered (es.map SparseIncident.slot) = true := h.1.1.2
    simpa only [List.map_map, sparseIncident_asTerm, Function.comp_def] using hot
  · rw [List.all_eq_true]
    intro t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    have hv := List.all_eq_true.mp h.1.2 e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    exact sparseIncidentOK_sound hv.1 hv.2
  · simp only [decide_eq_true_eq]
    simpa only [List.map_map, sparseIncident_asTerm, Function.comp_def] using h.2

theorem compact_column_relation {q : Nat → ℤ} {column : Fin 92638}
    {det : ℤ} {es : List SparseIncident} (h : sparseColumnOK q column det es = true)
    (hfull : (es.map SparseIncident.slot).toFinset =
      columnSupport 92638 q (actualA · column)) :
    ∑ slot : Fin 92638, q slot.val * selectedMatrix slot column = det * FullData.A ⟨4, by decide⟩ column := by
  apply full_selected_matrix_relation (sparseColumnOK_block h)
  simpa only [List.map_map, Function.comp_def, sparseTerm, sparseIncident_asTerm] using hfull

#print sig SparseIncident
#print sig sparseIncidentOK_sound
#print sig sparseColumnOK_block
#print sig compact_column_relation
#print axioms sparseIncidentOK_sound
#print axioms sparseColumnOK_block
#print axioms compact_column_relation
assert_axioms_only sparseIncidentOK_sound sparseColumnOK_block compact_column_relation

end Elkies28.K28CompactColumnIncidence
