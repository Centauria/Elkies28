import K28PrimitiveIntSupport
import K28Audit.AxiomCheck

/-!
# Bounded modular relations on the actual selected literal rows

A `ModTerm` points directly into the signed packed source row.  The checker
validates its selected slot, direct position, retained raw column and field.
It then checks a sum modulo `p`; no giant integer is embedded in the kernel.
The conclusion is a bounded sparse sum, not a complete-support assertion.
-/
namespace Elkies28.K28PrimitiveModular

open Elkies28.K28PrimitiveIntSupport
open Elkies28.K28SelectedRowLiteralData

/-- A direct incidence in one actual packed selected row. -/
structure ModTerm where
  slot : Nat
  position : Nat
  field : Nat
  deriving Repr

/-- The coefficient is modulo `p`; zero coefficients are not included. -/
def termOK {p : Nat} (q : Nat → ZMod p) (column : Nat) (t : ModTerm) : Bool :=
  decide (t.slot < 92638 ∧
    t.position < FullData.rowCode (selectedRow t.slot) % 131072 ∧
    PackedCSR.entryAt (FullData.rowCode (selectedRow t.slot)) t.position =
      (FullData.keepCode column, t.field) ∧
    q t.slot ≠ 0 ∧ PackedCSR.signed t.field ≠ 0 ∧
    q t.slot * (PackedCSR.signed t.field : ZMod p) ≠ 0)

/-- The small value of one checked incidence in `ZMod p`. -/
def value {p : Nat} (q : Nat → ZMod p) (t : ModTerm) : ZMod p :=
  q t.slot * (PackedCSR.signed t.field : ZMod p)

/-- All terms and the excluded-row right-hand side are checked modulo `p`. -/
def blockOK {p : Nat} (q : Nat → ZMod p) (column : Nat)
    (ts : List ModTerm) (denominator : ZMod p) : Bool :=
  decide (column < 92638) && ordered (ts.map ModTerm.slot) &&
  (ts.all (termOK q column) &&
  decide ((ts.map (value q)).sum =
    denominator * (PackedCSR.lookup (PackedCSR.decode 131072 32
      (FullData.rowCode 4)) (FullData.keepCode column) : ZMod p)))

private theorem block_bounds {p : Nat} {q : Nat → ZMod p} {column : Nat}
    {ts : List ModTerm} {denominator : ZMod p}
    (h : blockOK q column ts denominator = true) : column < 92638 := by
  simp only [blockOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

private theorem block_terms {p : Nat} {q : Nat → ZMod p} {column : Nat}
    {ts : List ModTerm} {denominator : ZMod p}
    (h : blockOK q column ts denominator = true) :
    ∀ t ∈ ts, termOK q column t = true := by
  simp only [blockOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact fun t ht => List.all_eq_true.mp h.2.1 t ht

private theorem term_parts {p : Nat} {q : Nat → ZMod p} {column : Nat}
    {t : ModTerm} (h : termOK q column t = true) :
    t.slot < 92638 ∧
    t.position < FullData.rowCode (selectedRow t.slot) % 131072 ∧
    PackedCSR.entryAt (FullData.rowCode (selectedRow t.slot)) t.position =
      (FullData.keepCode column, t.field) ∧
    q t.slot ≠ 0 ∧ PackedCSR.signed t.field ≠ 0 ∧
    q t.slot * (PackedCSR.signed t.field : ZMod p) ≠ 0 := by
  simpa only [termOK, decide_eq_true_eq] using h

private theorem selected_rowOK (slot : Nat) (hs : slot < 92638) :
    PackedCSR.rowOK 92945 131072 32 (FullData.rowCode (selectedRow slot)) = true := by
  have hc := rowCoverage_all_selected (⟨slot, hs⟩ : Fin 92638)
  change (PackedCSR.rowOK 92945 131072 32 (FullData.rowCode (selectedRow slot)) && _) = true at hc
  exact (Bool.and_eq_true_iff.mp hc).1

theorem actual_entry {p : Nat} {q : Nat → ZMod p} {column : Nat}
    {t : ModTerm} (h : termOK q column t = true) (hc : column < 92638) :
    actualA t.slot column = PackedCSR.signed t.field := by
  have hp := term_parts h
  have hm : (FullData.keepCode column, t.field) ∈
      PackedCSR.decode 131072 32 (FullData.rowCode (selectedRow t.slot)) := by
    rw [← hp.2.2.1]
    exact PackedCSR.entryAt_mem_decode _ _ hp.2.1
  have he := PackedCSR.lookup_eq_signed_of_mem
    (PackedCSR.rowOK_unique (selected_rowOK t.slot hp.1)) hm
  simp only [actualA, dif_pos hc]
  change PackedCSR.lookup (PackedCSR.decode 131072 32
    (FullData.rowCode (sourceRow t.slot).val)) (FullData.keep ⟨column, hc⟩).val = _
  simpa only [sourceRow, dif_pos hp.1, selectedLiteral_apply, FullData.keep, Fin.val_mk] using he

private theorem block_rhs {p : Nat} {q : Nat → ZMod p} {column : Nat}
    {ts : List ModTerm} {denominator : ZMod p}
    (h : blockOK q column ts denominator = true) :
    (ts.map (value q)).sum = denominator *
      (PackedCSR.lookup (PackedCSR.decode 131072 32 (FullData.rowCode 4))
        (FullData.keepCode column) : ZMod p) := by
  simp only [blockOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2.2

/-- A checked modular block is a sparse relation on the actual selected rows.
No support-completeness, determinant, integer-index or class-number conclusion
is hidden in this statement. -/
theorem bounded_modular_relation {p : Nat} {q : Nat → ZMod p} {column : Nat}
    {ts : List ModTerm} {denominator : ZMod p}
    (h : blockOK q column ts denominator = true) :
    (ts.map (fun t => q t.slot * (actualA t.slot column : ZMod p))).sum =
      denominator * (actualA 92638 column : ZMod p) := by
  have hc := block_bounds h
  calc
    _ = (ts.map (value q)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro t ht
      rw [actual_entry (block_terms h t ht) hc]
      rfl
    _ = denominator * (PackedCSR.lookup (PackedCSR.decode 131072 32
        (FullData.rowCode 4)) (FullData.keepCode column) : ZMod p) := block_rhs h
    _ = _ := by
      simp only [actualA, dif_pos hc, sourceRow, dif_neg (Nat.lt_irrefl 92638)]
      rfl

#print sig ModTerm
#print sig termOK
#print sig value
#print sig blockOK
#print sig actual_entry
#print sig bounded_modular_relation
#print axioms ModTerm
#print axioms termOK
#print axioms value
#print axioms blockOK
#print axioms actual_entry
#print axioms bounded_modular_relation
assert_axioms_only ModTerm termOK value blockOK actual_entry bounded_modular_relation

end Elkies28.K28PrimitiveModular
