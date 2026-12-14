import K28PrimitiveModularSupport
import K28Audit.AxiomCheck

/-!
# From a checked complete support to a full modular column

The support hypothesis is an explicit proposition.  It is proved by a concrete
kernel computation in the separate small data module, not hidden in a `Fact`,
structure field or external certificate assumption.
-/
namespace Elkies28.K28PrimitiveModular

open scoped BigOperators
open Elkies28.K28PrimitiveIntSupport
open Elkies28.K28SelectedRowLiteralData

/-- Only the slot and actual signed entry are retained in the sparse support. -/
def sparseEntry {p : Nat} (t : ModTerm) : Nat × ZMod p :=
  (t.slot, (PackedCSR.signed t.field : ZMod p))

/-- The complete nonzero modular support of one actual matrix column. -/
def modularColumnSupport {p : Nat} (q : Nat → ZMod p) (column : Nat) : Finset Nat :=
  (Finset.range 92638).filter fun slot =>
    q slot * (actualA slot column : ZMod p) ≠ 0

/-- Outside the listed slots, a zero raw entry needs no coefficient lookup.
At a nonzero raw entry we must instead check that the modular coefficient is zero. -/
def zeroOutside {p : Nat} (q : Nat → ZMod p)
    (column : Nat) (allowed : List Nat) (slot : Nat) : Bool :=
  if slot ∈ allowed then true else
    if actualA slot column = 0 then true else decide (q slot = 0)

/-- A kernel-reducible zero-outside check, avoiding a giant `Finset` decision. -/
def zeroOutsideOK {p : Nat} (q : Nat → ZMod p)
    (column : Nat) (allowed : List Nat) : Bool :=
  FlatLead.scan (zeroOutside q column allowed) 0 92638

theorem zeroOutsideOK_sound {p : Nat} {q : Nat → ZMod p} {column : Nat}
    {allowed : List Nat} (h : zeroOutsideOK q column allowed = true) :
    ∀ slot < 92638, slot ∉ allowed →
      q slot * (actualA slot column : ZMod p) = 0 := by
  intro slot hs hnot
  have hf : zeroOutside q column allowed slot = true :=
    FlatLead.scan_sound h (Nat.zero_le slot) (by omega)
  simp only [zeroOutside, if_neg hnot] at hf
  split at hf
  · rename_i hz
    rw [hz]
    simp
  · have hq : q slot = 0 := of_decide_eq_true hf
    rw [hq]
    simp

/-- The bounded checked terms and a zero-outside certificate give exact support. -/
theorem complete_support_of_zero_outside {p : Nat} {q : Nat → ZMod p} {column : Nat}
    {ts : List ModTerm} {denominator : ZMod p}
    (h : blockOK q column ts denominator = true)
    (hzero : ∀ slot < 92638, slot ∉ ts.map ModTerm.slot →
      q slot * (actualA slot column : ZMod p) = 0) :
    (((ts.map (sparseEntry (p := p))).map Prod.fst).toFinset =
      modularColumnSupport q column) := by
  have hp := h
  simp only [blockOK, Bool.and_eq_true, decide_eq_true_eq] at hp
  have hc : column < 92638 := hp.1.1
  have ht : ∀ t ∈ ts, termOK q column t = true := fun t ht =>
    List.all_eq_true.mp hp.2.1 t ht
  ext slot
  constructor
  · intro hmem
    obtain ⟨entry, hentry, hslot⟩ :=
      List.mem_map.mp (List.mem_toFinset.mp hmem)
    obtain ⟨t, htmem, heq⟩ := List.mem_map.mp hentry
    subst entry
    change t.slot = slot at hslot
    subst slot
    have hok := ht t htmem
    have hparts : t.slot < 92638 ∧
        t.position < FullData.rowCode (selectedRow t.slot) % 131072 ∧
        PackedCSR.entryAt (FullData.rowCode (selectedRow t.slot)) t.position =
          (FullData.keepCode column, t.field) ∧
        q t.slot ≠ 0 ∧ PackedCSR.signed t.field ≠ 0 ∧
        q t.slot * (PackedCSR.signed t.field : ZMod p) ≠ 0 := by
      simpa only [termOK, decide_eq_true_eq] using hok
    simp only [modularColumnSupport, Finset.mem_filter, Finset.mem_range]
    refine ⟨hparts.1, ?_⟩
    rw [actual_entry hok hc]
    exact hparts.2.2.2.2.2
  · intro hmem
    rw [modularColumnSupport, Finset.mem_filter] at hmem
    have hs : slot < 92638 := Finset.mem_range.mp hmem.1
    have hne := hmem.2
    have hmem : slot ∈ ts.map ModTerm.slot := by
      by_contra hn
      exact hne (hzero slot hs hn)
    obtain ⟨t, htmem, hslot⟩ := List.mem_map.mp hmem
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨(t.slot, (PackedCSR.signed t.field : ZMod p)), ?_, hslot⟩
    exact List.mem_map.mpr ⟨t, htmem, rfl⟩

/-- If a checked sparse list has exactly the nonzero modular support, its sum is
all 92638 terms.  The right-hand side is supplied by the same bounded checker. -/
theorem full_modular_column_relation {p : Nat} {q : Nat → ZMod p} {column : Nat}
    {ts : List ModTerm} {denominator : ZMod p}
    (h : blockOK q column ts denominator = true)
    (hfull : (((ts.map (sparseEntry (p := p))).map Prod.fst).toFinset =
      modularColumnSupport q column)) :
    (∑ slot : Fin 92638, q slot.val * (actualA slot.val column : ZMod p)) =
      denominator * (actualA 92638 column : ZMod p) := by
  calc
    (∑ slot : Fin 92638, q slot.val * (actualA slot.val column : ZMod p)) =
        ∑ slot ∈ Finset.range 92638, q slot * (actualA slot column : ZMod p) :=
      Fin.sum_univ_eq_sum_range
        (fun slot : Nat => q slot * (actualA slot column : ZMod p)) 92638
    _ = ∑ slot ∈ modularColumnSupport q column,
        q slot * (actualA slot column : ZMod p) := by
      rw [modularColumnSupport, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro slot hs
      by_cases hz : q slot * (actualA slot column : ZMod p) = 0 <;> simp [hz]
    _ = ∑ slot ∈ (((ts.map (sparseEntry (p := p))).map Prod.fst).toFinset),
        q slot * (actualA slot column : ZMod p) :=
      congrArg (fun support : Finset Nat =>
        ∑ slot ∈ support, q slot * (actualA slot column : ZMod p)) hfull.symm
    _ = ((((ts.map (sparseEntry (p := p))).map Prod.fst).map fun slot =>
        q slot * (actualA slot column : ZMod p)).sum) := by
      apply List.sum_toFinset
      have hp := h
      simp only [blockOK, Bool.and_eq_true, decide_eq_true_eq] at hp
      have hn : (ts.map ModTerm.slot).Nodup := ordered_nodup hp.1.2
      simpa only [List.map_map, Function.comp_def, sparseEntry] using hn
    _ = (ts.map (fun t => q t.slot * (actualA t.slot column : ZMod p))).sum := by
      simp only [List.map_map, Function.comp_def, sparseEntry]
    _ = _ := bounded_modular_relation h

#print sig sparseEntry
#print sig modularColumnSupport
#print sig zeroOutside
#print sig zeroOutsideOK
#print sig zeroOutsideOK_sound
#print sig complete_support_of_zero_outside
#print sig full_modular_column_relation
#print axioms sparseEntry
#print axioms modularColumnSupport
#print axioms zeroOutside
#print axioms zeroOutsideOK
#print axioms zeroOutsideOK_sound
#print axioms complete_support_of_zero_outside
#print axioms full_modular_column_relation
assert_axioms_only sparseEntry modularColumnSupport zeroOutside zeroOutsideOK zeroOutsideOK_sound
  complete_support_of_zero_outside full_modular_column_relation

end Elkies28.K28PrimitiveModular
