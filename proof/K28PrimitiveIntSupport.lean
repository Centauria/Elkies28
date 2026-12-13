import K28SelectedRowLiteralData
import K28PackedEntryAt
import K28RetainedColumns.AllEntryChecks
import K28RetainedColumns.SemanticsCore
import K28RowOKJoin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Bounded exact integer support and sparse-relation infrastructure.

The generic component proves support completeness from strictly ordered local
lists plus a global cardinality equality.  The literal component checks direct
slots in the packed, signed `FullData` rows against `selectedLiteral`.  A valid
bounded block is not, by itself, an all-92638-column theorem.
-/
namespace Elkies28.K28PrimitiveIntSupport

open scoped BigOperators
open Elkies28.PackedCSR
open Elkies28.K28SelectedRowLiteralData

/-- Strictly increasing natural-number row/slot indices. -/
def orderedFrom (previous : Nat) : List Nat → Bool
  | [] => true
  | next :: rest => previous < next && orderedFrom next rest

def ordered : List Nat → Bool
  | [] => true
  | next :: rest => orderedFrom next rest

private theorem orderedFrom_mem {a : Nat} {xs : List Nat} (h : orderedFrom a xs = true)
    {x : Nat} (hx : x ∈ xs) : a < x := by
  cases xs with
  | nil => contradiction
  | cons b bs =>
    simp only [orderedFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact h.1.trans (orderedFrom_mem h.2 hx)

private theorem orderedFrom_nodup {a : Nat} {xs : List Nat}
    (h : orderedFrom a xs = true) : xs.Nodup := by
  cases xs with
  | nil => exact List.nodup_nil
  | cons b bs =>
    simp only [orderedFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.nodup_cons.mpr
      ⟨fun hm => Nat.lt_irrefl _ (orderedFrom_mem h.2 hm), orderedFrom_nodup h.2⟩

theorem ordered_nodup {xs : List Nat} (h : ordered xs = true) : xs.Nodup := by
  cases xs with
  | nil => exact List.nodup_nil
  | cons b bs =>
    change orderedFrom b bs = true at h
    exact List.nodup_cons.mpr
      ⟨fun hm => Nat.lt_irrefl b (orderedFrom_mem h hm), orderedFrom_nodup h⟩

/-- Sparse terms carry `(row, matrix entry)`, not a trusted product. -/
def columnOK (q : Nat → ℤ) (a : Nat → ℤ)
    (rowCount : Nat) (ts : List (Nat × ℤ)) : Bool :=
  ordered (ts.map Prod.fst) && ts.all fun t => decide
    (t.1 < rowCount ∧ a t.1 = t.2 ∧ q t.1 * a t.1 ≠ 0)

def columnSum (q a : Nat → ℤ) (ts : List (Nat × ℤ)) : ℤ :=
  ((ts.map Prod.fst).map fun i => q i * a i).sum

def rowSupport (columnCount : Nat) (a : Nat → ℤ) : Finset Nat :=
  (Finset.range columnCount).filter fun j => a j ≠ 0

def columnSupport (rowCount : Nat) (q a : Nat → ℤ) : Finset Nat :=
  (Finset.range rowCount).filter fun i => q i * a i ≠ 0

private theorem columnOK_sound {m : Nat} {q a : Nat → ℤ}
    {ts : List (Nat × ℤ)} (h : columnOK q a m ts = true) :
    (ts.map Prod.fst).Nodup ∧ (ts.map Prod.fst).toFinset ⊆ columnSupport m q a := by
  simp only [columnOK, Bool.and_eq_true] at h
  refine ⟨ordered_nodup h.1, ?_⟩
  intro i hi
  rcases List.mem_map.mp (List.mem_toFinset.mp hi) with ⟨t, ht, rfl⟩
  have hh := List.all_eq_true.mp h.2 t ht
  simp only [decide_eq_true_eq] at hh
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hh.1, hh.2.2⟩

private theorem sum_support_card (m n : Nat) (q : Nat → ℤ) (a : Nat → Nat → ℤ) :
    ∑ j ∈ Finset.range n, (columnSupport m q (a · j)).card =
    ∑ i ∈ Finset.range m, if q i = 0 then 0 else (rowSupport n (a i)).card := by
  simp only [columnSupport, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : q i = 0 <;> simp [h, rowSupport, Finset.card_filter]

/-- A failed, omitted or duplicate term cannot be hidden by a sampled check. -/
theorem support_complete {m n : Nat} {q : Nat → ℤ} {a : Nat → Nat → ℤ}
    {ts : Nat → List (Nat × ℤ)}
    (hvalid : ∀ j < n, columnOK q (a · j) m (ts j) = true)
    (htotal : ∑ j ∈ Finset.range n, (ts j).length =
      ∑ i ∈ Finset.range m, if q i = 0 then 0 else (rowSupport n (a i)).card)
    (j : Fin n) : ((ts j.val).map Prod.fst).toFinset = columnSupport m q (a · j.val) := by
  have hs k (hk : k ∈ Finset.range n) := columnOK_sound (hvalid k (Finset.mem_range.mp hk))
  have hj := Finset.mem_range.mpr j.isLt
  apply Finset.eq_of_subset_of_card_le (hs j.val hj).2
  by_contra! h
  have hlt : (∑ k ∈ Finset.range n, (((ts k).map Prod.fst).toFinset).card) <
      ∑ k ∈ Finset.range n, (columnSupport m q (a · k)).card :=
    Finset.sum_lt_sum (fun k hk => Finset.card_le_card (hs k hk).2) ⟨j.val, hj, h⟩
  rw [sum_support_card] at hlt
  have he : (∑ k ∈ Finset.range n, (((ts k).map Prod.fst).toFinset).card) =
      ∑ k ∈ Finset.range n, (ts k).length := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [List.toFinset_card_of_nodup (hs k hk).1, List.length_map]
  rw [he, htotal] at hlt
  exact (lt_irrefl _ hlt)

/-- With complete support the sparse sum is the full finite integer dot product. -/
theorem columnSum_eq_full {m : Nat} {q a : Nat → ℤ}
    {ts : List (Nat × ℤ)} (hvalid : columnOK q a m ts = true)
    (hfull : (ts.map Prod.fst).toFinset = columnSupport m q a) :
    columnSum q a ts = ∑ i : Fin m, q i.val * a i.val := by
  have h := columnOK_sound hvalid
  rw [columnSum, ← List.sum_toFinset _ h.1, hfull, Fin.sum_univ_eq_sum_range
    (fun i : Nat => q i * a i)]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi hn
  have hp : ¬ q i * a i ≠ 0 := fun hp => hn (Finset.mem_filter.mpr ⟨hi, hp⟩)
  simp only [ne_eq, not_not] at hp
  exact hp

theorem columnZero_eq_full {m : Nat} {q a : Nat → ℤ} {ts : List (Nat × ℤ)}
    (hvalid : columnOK q a m ts = true)
    (hfull : (ts.map Prod.fst).toFinset = columnSupport m q a)
    (hzero : columnSum q a ts = 0) : ∑ i : Fin m, q i.val * a i.val = 0 :=
  (columnSum_eq_full hvalid hfull).symm.trans hzero

/-- `rawProject` accepts precisely packed raw entries in the retained projection. -/
def rawProject (e : Entry) : Option (Fin 92638) :=
  if hi : FullData.invCode e.1 < 92638 then
    if (FullData.keep ⟨FullData.invCode e.1, hi⟩).val = e.1 then
      some ⟨FullData.invCode e.1, hi⟩
    else none
  else none

/-- The physical packed row at literal row number `r` decodes successfully, and
every decoded raw entry belongs to the retained 92638-column projection. -/
public def coverage (r : Nat) : Bool :=
  PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r) &&
  (PackedCSR.decode 131072 32 (FullData.rowCode r)).all
    (fun e => (rawProject e).isSome)

private theorem decoded_bounded {r : Nat} (h : coverage r = true) :
    ∀ e ∈ PackedCSR.decode 131072 32 (FullData.rowCode r),
      e.1 < 92945 ∧ 2 ≤ e.2 := by
  simp only [coverage, PackedCSR.rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  intro e he
  have heh := List.all_eq_true.mp h.1.1.1.2 e he
  simpa only [decide_eq_true_eq] using heh

theorem rawProject_sound {e : Entry} {j : Fin 92638}
    (h : rawProject e = some j) {r : Fin 149155}
    (hu : UniqueCols (PackedCSR.decode 131072 32 (FullData.rowCode r.val)))
    (he : e ∈ PackedCSR.decode 131072 32 (FullData.rowCode r.val)) :
    FullData.A r j = PackedCSR.signed e.2 := by
  simp only [rawProject] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  have hj := Option.some.inj h
  have hraw : (FullData.keep ⟨FullData.invCode e.1, ‹_›⟩).val = e.1 := by assumption
  subst j
  simpa [FullData.A, PackedCSR.project_apply, hraw] using
    PackedCSR.lookup_eq_signed_of_mem hu he

private theorem rawProject_kept_raw {e : Entry} {j : Fin 92638}
    (h : rawProject e = some j) : e.1 = (FullData.keep j).val := by
  simp only [rawProject] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  have hj := Option.some.inj h
  have hraw : (FullData.keep ⟨FullData.invCode e.1, ‹_›⟩).val = e.1 := by assumption
  subst j
  exact hraw.symm

private theorem rawProject_injective {e f : Entry} {j : Fin 92638}
    (he : rawProject e = some j) (hf : rawProject f = some j) : e.1 = f.1 := by
  rw [rawProject_kept_raw he, rawProject_kept_raw hf]

private theorem signed_nonzero {k : Nat} (h : 2 ≤ k) : PackedCSR.signed k ≠ 0 := by
  cases k with
  | zero => omega
  | succ n => simp [PackedCSR.signed]; split <;> omega

def finDefault (a : Fin 92638 → Int) (j : Nat) : Int :=
  if hj : j < 92638 then a ⟨j,hj⟩ else 0

def rowProject (r : Fin 149155) : List Nat :=
  (PackedCSR.decode 131072 32 (FullData.rowCode r.val)).map
    (fun e => FullData.invCode e.1)

/-- Existing all-entry and round-trip audits discharge projection on demand. -/
private theorem rowCoverage_of_audits (r : Fin 149155)
    (hrow : PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r.val) = true) :
    coverage r.val = true := by
  simp only [coverage, hrow, Bool.true_and]
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨hi, hk⟩ := K28RetainedColumns.raw_projectable_of_allRows
    K28RetainedColumns.Checks.all_entries_all r he
  simp only [rawProject, hi, dif_pos, hk, if_true, Option.isSome_some]

/-- The coverage input is discharged by existing audited rows and projections,
    without introducing another large Boolean computation. -/
theorem rowCoverage_all_selected (slot : Fin 92638) :
    coverage (selectedRow slot.val) = true :=
  rowCoverage_of_audits (selectedLiteral slot)
    (K28TwoLocal.allRowOK (selectedLiteral slot))

theorem rowCoverage_rowFour : coverage 4 = true :=
  rowCoverage_of_audits (⟨4, by decide⟩ : Fin 149155)
    (K28TwoLocal.allRowOK ⟨4, by decide⟩)


private theorem rawProject_repr {e : Entry} (h : (rawProject e).isSome = true) :
    ∃ hi : FullData.invCode e.1 < 92638,
      rawProject e = some ⟨FullData.invCode e.1,hi⟩ := by
  have hi : FullData.invCode e.1 < 92638 := by
    simp only [rawProject] at h
    split at h <;> try contradiction
    assumption
  refine ⟨hi, ?_⟩
  simp only [rawProject, dif_pos hi]
  by_cases hk : (FullData.keep ⟨FullData.invCode e.1,hi⟩).val = e.1
  · simp only [if_pos hk]
  · simp only [rawProject, dif_pos hi, if_neg hk, Option.isSome_none,
      Bool.false_eq_true] at h

private theorem signed_injective {a b : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : PackedCSR.signed a = PackedCSR.signed b) : a = b := by
  simp only [PackedCSR.signed] at h
  split at h <;> split at h <;> omega

private theorem row_project_nodup {r : Fin 149155} (h : coverage r.val = true) :
    (rowProject r).Nodup := by
  simp only [rowProject]
  have hu : (PackedCSR.decode 131072 32 (FullData.rowCode r.val)).map Prod.fst |>.Nodup :=
    PackedCSR.rowOK_unique (Bool.and_eq_true_iff.mp h).1
  apply List.Nodup.map_on (l := PackedCSR.decode 131072 32 (FullData.rowCode r.val)) ?_
    (List.Nodup.of_map Prod.fst hu)
  intro e he f hf heq
  have hce : (rawProject e).isSome := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 e he
  have hcf : (rawProject f).isSome := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 f hf
  obtain ⟨hie,hpe⟩ := rawProject_repr hce
  obtain ⟨hif,hpf⟩ := rawProject_repr hcf
  have hef : (⟨FullData.invCode e.1,hie⟩ : Fin 92638) = ⟨FullData.invCode f.1,hif⟩ :=
    Fin.ext heq
  rw [hef] at hpe
  have hr := rawProject_injective hpe hpf
  have hse := PackedCSR.lookup_eq_signed_of_mem (PackedCSR.rowOK_unique (Bool.and_eq_true_iff.mp h).1) he
  have hsf := PackedCSR.lookup_eq_signed_of_mem (PackedCSR.rowOK_unique (Bool.and_eq_true_iff.mp h).1) hf
  rw [hr, hsf] at hse
  exact Prod.ext hr (signed_injective (decoded_bounded h e he).2 (decoded_bounded h f hf).2 hse.symm)

theorem row_support_eq {r : Fin 149155} (h : coverage r.val = true) :
    rowSupport 92638 (finDefault (FullData.A r)) = (rowProject r).toFinset := by
  ext j
  simp only [rowSupport, Finset.mem_filter, Finset.mem_range,
    rowProject, List.mem_toFinset, List.mem_map]
  constructor
  · intro hv
    have hj := hv.1
    rw [finDefault, dif_pos hj] at hv
    have hm : (FullData.keep ⟨j,hj⟩).val ∈
        (PackedCSR.decode 131072 32 (FullData.rowCode r.val)).map Prod.fst := by
      by_contra hn
      exact hv.2 (PackedCSR.lookup_eq_zero_of_notMem hn)
    rcases List.mem_map.mp hm with ⟨e, he, hraw⟩
    refine ⟨e, he, ?_⟩
    rw [hraw, FullData.inv_keep]
  · rintro ⟨e, he, hj⟩
    have hcAll := (Bool.and_eq_true_iff.mp h).2
    have hc : (rawProject e).isSome = true := List.all_eq_true.mp hcAll e he
    obtain ⟨hi,hk⟩ := rawProject_repr hc
    have hs := rawProject_sound hk (PackedCSR.rowOK_unique (Bool.and_eq_true_iff.mp h).1) he
    have hb := decoded_bounded h e he
    subst j
    refine ⟨hi, ?_⟩
    simp only [finDefault, dif_pos hi]
    rw [hs]
    exact signed_nonzero hb.2

theorem row_support_card {r : Fin 149155} (h : coverage r.val = true) :
    (rowProject r).length = (rowSupport 92638 (finDefault (FullData.A r))).card := by
  rw [row_support_eq h, List.toFinset_card_of_nodup (row_project_nodup h)]

/-- A public restricted-interface form of the actual row support equality. -/
theorem row_support_eq_of_coverage (r : Fin 149155)
    (h : coverage r.val = true) :
    rowSupport 92638 (fun j => if hj : j < 92638 then FullData.A r ⟨j,hj⟩ else 0) =
      (rowProject r).toFinset :=
  row_support_eq h

/-- The row at slots `0..92637` is the committed selected row; the next and all
out-of-range slots deliberately denote the literal row four. -/
def sourceRow (slot : Nat) : Fin 149155 :=
  if hs : slot < 92638 then selectedLiteral ⟨slot, hs⟩ else ⟨4, by decide⟩

/-- Natural-number interface used by the generic support checker. -/
def actualA (slot column : Nat) : Int :=
  if hc : column < 92638 then FullData.A (sourceRow slot) ⟨column, hc⟩ else 0

/-- The selected matrix is definitionally this natural interface on a finite index. -/
theorem actualA_selected (slot column : Fin 92638) :
    actualA slot.val column.val = selectedMatrix slot column := by
  rw [actualA, dif_pos column.isLt, sourceRow, dif_pos slot.isLt]
  rfl

theorem actualA_rowFour (column : Fin 92638) :
    actualA 92638 column.val = FullData.A ⟨4, by decide⟩ column := by
  rw [actualA, dif_pos column.isLt, sourceRow, dif_neg (Nat.lt_irrefl 92638)]

/-- Slot `92638` is the distinguished row four, never a selected coefficient. -/
def withRowFour (q : Nat → Int) (det : Int) (slot : Nat) : Int :=
  if slot < 92638 then q slot else -det

theorem withRowFour_selected (q : Nat → Int) (det : Int)
    (slot : Fin 92638) : withRowFour q det slot.val = q slot.val := by
  simp only [withRowFour, slot.isLt, if_true]

theorem withRowFour_rowFour (q : Nat → Int) (det : Int) :
    withRowFour q det 92638 = -det := by
  simp only [withRowFour, Nat.lt_irrefl, if_false]

/-- A literal term refers to a selected slot and one direct packed-row position.
The large coefficient occurs only in `q`, rather than being copied into every
incidence record. -/
structure Term where
  slot : Nat
  position : Nat
  field : Nat
  value : Int
  deriving Repr

def termOK (q : Nat → Int) (column : Nat) (t : Term) : Bool :=
  PackedCSR.rowOK 92945 131072 32 (FullData.rowCode (selectedRow t.slot)) &&
  decide (t.slot < 92638 ∧ selectedRow t.slot ≠ 4 ∧
    t.position < FullData.rowCode (selectedRow t.slot) % 131072 ∧
    PackedCSR.entryAt (FullData.rowCode (selectedRow t.slot)) t.position =
      (FullData.keepCode column, t.field) ∧
    2 ≤ t.field ∧ t.value = q t.slot * PackedCSR.signed t.field ∧
    q t.slot * PackedCSR.signed t.field ≠ 0)

def sparseTerm (t : Term) : Nat × Int := (t.slot, PackedCSR.signed t.field)

def blockOK (q : Nat → Int) (column : Nat) (ts : List Term) (det : Int) : Bool :=
  decide (column < 92638) && ordered (ts.map Term.slot) &&
  (ts.all (fun t => termOK q column t) &&
  decide ((ts.map Term.value).sum =
    det * PackedCSR.lookup (PackedCSR.decode 131072 32 (FullData.rowCode 4))
      (FullData.keepCode column)))

private theorem termOK_parts {q : Nat → Int} {column : Nat} {t : Term}
    (h : termOK q column t = true) :
    t.slot < 92638 ∧ selectedRow t.slot ≠ 4 ∧
    t.position < FullData.rowCode (selectedRow t.slot) % 131072 ∧
    PackedCSR.entryAt (FullData.rowCode (selectedRow t.slot)) t.position =
      (FullData.keepCode column, t.field) ∧
    2 ≤ t.field ∧ t.value = q t.slot * PackedCSR.signed t.field ∧
    q t.slot * PackedCSR.signed t.field ≠ 0 := by
  simp only [termOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

private theorem termOK_canonical {q : Nat → Int} {column : Nat} {t : Term}
    (h : termOK q column t = true) :
    PackedCSR.rowOK 92945 131072 32 (FullData.rowCode (selectedRow t.slot)) = true :=
  (Bool.and_eq_true_iff.mp h).1

private theorem actual_entry {column : Nat} {t : Term} {q : Nat → Int}
    (h : termOK q column t = true) (hc : column < 92638) :
    actualA t.slot column = PackedCSR.signed t.field := by
  have hp := termOK_parts h
  have he : PackedCSR.lookup (PackedCSR.decode 131072 32
      (FullData.rowCode (selectedRow t.slot))) (FullData.keepCode column) =
      PackedCSR.signed t.field := by
    calc
      _ = PackedCSR.lookup (PackedCSR.decode 131072 32 (FullData.rowCode (selectedRow t.slot)))
          (PackedCSR.entryAt (FullData.rowCode (selectedRow t.slot)) t.position).1 :=
        congrArg (fun raw => PackedCSR.lookup (PackedCSR.decode 131072 32
          (FullData.rowCode (selectedRow t.slot))) raw) (congrArg Prod.fst hp.2.2.2.1).symm
      _ = PackedCSR.signed (PackedCSR.entryAt (FullData.rowCode (selectedRow t.slot)) t.position).2 :=
        PackedCSR.lookup_eq_signed_entryAt (termOK_canonical h) hp.2.2.1 rfl
      _ = _ := congrArg (fun field => PackedCSR.signed field) (congrArg Prod.snd hp.2.2.2.1)
  simp only [actualA, dif_pos hc]
  change PackedCSR.lookup (PackedCSR.decode 131072 32
    (FullData.rowCode (sourceRow t.slot).val)) (FullData.keep ⟨column, hc⟩).val = _
  simpa only [sourceRow, dif_pos hp.1, selectedLiteral_apply, FullData.keep, Fin.val_mk] using he

private theorem actual_contribution {q : Nat → Int} {column : Nat} {t : Term}
    (h : termOK q column t = true) (hc : column < 92638) :
    q t.slot * actualA t.slot column = t.value := by
  rw [actual_entry h hc]
  exact (termOK_parts h).2.2.2.2.2.1.symm

private theorem block_bounds {q : Nat → Int} {column : Nat} {ts : List Term} {det : Int}
    (h : blockOK q column ts det = true) : column < 92638 := by
  simp only [blockOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

private theorem block_terms {q : Nat → Int} {column : Nat} {ts : List Term} {det : Int}
    (h : blockOK q column ts det = true) : ∀ t ∈ ts, termOK q column t = true := by
  simp only [blockOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact fun t ht => List.all_eq_true.mp h.2.1 t ht

private theorem block_rhs {q : Nat → Int} {column : Nat} {ts : List Term} {det : Int}
    (h : blockOK q column ts det = true) :
    (ts.map Term.value).sum =
    det * PackedCSR.lookup (PackedCSR.decode 131072 32 (FullData.rowCode 4))
      (FullData.keepCode column) := by
  simp only [blockOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2.2

/-- Literal direct-slot checks imply the generic support/entry predicate. -/
theorem block_columnOK {q : Nat → Int} {column : Nat} {ts : List Term} {det : Int}
    (h : blockOK q column ts det = true) :
    columnOK q (actualA · column) 92638 (ts.map sparseTerm) = true := by
  have hc := block_bounds h
  have ho : ordered (ts.map Term.slot) = true := by
    have hs := h
    simp only [blockOK, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact hs.1.2
  simp only [columnOK]
  change (ordered ((ts.map sparseTerm).map Prod.fst) &&
    (ts.map sparseTerm).all (fun u => decide
      (u.1 < 92638 ∧ actualA u.1 column = u.2 ∧ q u.1 * actualA u.1 column ≠ 0))) = true
  rw [Bool.and_eq_true]
  constructor
  · simpa only [List.map_map, sparseTerm, Function.comp_def] using ho
  · apply List.all_eq_true.mpr
    intro u hu
    rcases List.mem_map.mp hu with ⟨t, ht, rfl⟩
    have hp := termOK_parts (block_terms h t ht)
    have he : actualA t.slot column = PackedCSR.signed t.field := actual_entry (block_terms h t ht) hc
    change decide (t.slot < 92638 ∧ actualA t.slot column = PackedCSR.signed t.field ∧
      q t.slot * actualA t.slot column ≠ 0) = true
    rw [decide_eq_true_eq]
    refine ⟨hp.1, he, ?_⟩
    rw [he]
    exact hp.2.2.2.2.2.2

/-- A bounded block is an exact sum over the real selected `FullData.A` rows. -/
theorem bounded_matrix_relation {q : Nat → Int} {column : Nat} {ts : List Term} {det : Int}
    (h : blockOK q column ts det = true) :
    (ts.map (fun t => q t.slot * actualA t.slot column)).sum =
      det * actualA 92638 column := by
  have hc := block_bounds h
  calc
    _ = (ts.map Term.value).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro t ht
      exact actual_contribution (block_terms h t ht) hc
    _ = _ := by
      rw [block_rhs h]
      simp only [actualA, dif_pos hc, sourceRow]
      rfl

/-- One checked nonzero contribution is indeed in the column support. This is
only one direction of support completeness, not a full-support certificate. -/
theorem coefficient_column_only {q : Nat → Int} (column slot : Nat) (hslot : slot < 92638) (hcolumn : column < 92638)
    (hnz : q slot ≠ 0)
    (hr : selectedRow slot = 149154)
    (hraw : FullData.keepCode column = 92944) :
    {slot} ⊆ columnSupport 92638 q (actualA · column) := by
  have hentry : PackedCSR.entryAt (FullData.rowCode 149154) 2 = (FullData.keepCode column, 2) := by
    rw [hraw]
    decide +kernel
  have cover : PackedCSR.entryAt (FullData.rowCode 149154) 2 ∈
      PackedCSR.decode 131072 32 (FullData.rowCode 149154) := by
    decide +kernel
  have hc : (FullData.keep ⟨column, hcolumn⟩).val = FullData.keepCode column := rfl
  have hp : FullData.invCode (FullData.keepCode column) = column := by
    change FullData.invCode ((FullData.keep ⟨column, hcolumn⟩).val) = column
    rw [FullData.inv_keep]
  have project : rawProject (FullData.keepCode column, 2) = some ⟨column, hcolumn⟩ := by
    simp only [rawProject, hp, hcolumn, dif_pos, hc, if_true, Option.some.injEq]
  have heq : (FullData.rowCode (selectedLiteral ⟨slot, hslot⟩).val) =
      FullData.rowCode 149154 := by
    rw [show (selectedLiteral ⟨slot, hslot⟩).val = selectedRow slot from rfl, hr]
  rw [hentry, ← heq] at cover
  have hs := rawProject_sound (e := (FullData.keepCode column,2)) (j := ⟨column, by omega⟩)
    project
    (PackedCSR.rowOK_unique (K28TwoLocal.allRowOK (selectedLiteral ⟨slot, by omega⟩)))
    cover
  intro i hi
  simp only [Finset.mem_singleton] at hi
  subst i
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hslot, mul_ne_zero hnz ?_⟩
  show actualA slot column ≠ 0
  rw [actualA, dif_pos (by omega), sourceRow, dif_pos (by omega)]
  change FullData.A (selectedLiteral ⟨slot, by omega⟩) ⟨column, by omega⟩ ≠ 0
  rw [hs]
  norm_num [PackedCSR.signed]

/-- If finite support has also been completed, the bounded sparse block becomes
the full integer selected-row combination, equal to `det` times row four. -/
theorem full_selected_column_relation {q : Nat → Int} {column : Nat} {ts : List Term} {det : Int}
    (h : blockOK q column ts det = true)
    (hfull : (((ts.map sparseTerm).map Prod.fst).toFinset =
      columnSupport 92638 q (actualA · column))) :
    (∑ slot : Fin 92638, q slot.val * actualA slot.val column) = det * actualA 92638 column := by
  rw [← columnSum_eq_full (block_columnOK h) hfull]
  rw [show columnSum q (actualA · column) (ts.map sparseTerm) =
      (ts.map (fun t => q t.slot * actualA t.slot column)).sum by
    simp only [columnSum, List.map_map]
    rfl]
  exact bounded_matrix_relation h

theorem full_selected_matrix_relation {q : Nat → Int} {column : Fin 92638}
    {ts : List Term} {det : Int}
    (h : blockOK q column.val ts det = true)
    (hfull : (((ts.map sparseTerm).map Prod.fst).toFinset =
      columnSupport 92638 q (actualA · column.val))) :
    (∑ slot : Fin 92638, q slot.val * selectedMatrix slot column) =
      det * FullData.A ⟨4, by decide⟩ column := by
  rw [← actualA_rowFour column]
  have hr := full_selected_column_relation h hfull
  rw [← Finset.sum_congr rfl (fun i _ => congrArg (fun a => q i.val * a) (actualA_selected i column))]
  exact hr

/-- Row four is definitionally disjoint from every selected literal row. -/
theorem selectedLiteral_ne_rowFour (slot : Fin 92638) : selectedLiteral slot ≠ ⟨4, by decide⟩ := by
  intro he
  have heval : selectedRow slot.val = 4 := congrArg Fin.val he
  by_cases hslot : slot.val < 4
  · interval_cases hv : slot.val <;> contradiction
  · have hge : (4 : Fin 92638) ≤ slot := Fin.le_iff_val_le_val.mpr (Nat.le_of_not_gt hslot)
    have hm := selectedLiteral_strictMono.monotone hge
    change selectedRow 4 ≤ selectedRow slot.val at hm
    have hfive : selectedRow 4 = 6 := by decide +kernel
    omega


#print sig support_complete
#print sig columnSum_eq_full
#print sig columnZero_eq_full
#print sig rawProject_sound
#print sig row_support_eq
#print sig block_columnOK
#print sig bounded_matrix_relation
#print sig actualA_selected
#print axioms actualA_selected
#print sig full_selected_column_relation
#print sig selectedLiteral_ne_rowFour
#print sig withRowFour_selected
#print axioms rowCoverage_all_selected
#print axioms rowCoverage_of_audits
#print axioms K28RetainedColumns.Checks.all_entries_all
#print axioms K28RetainedColumns.raw_projectable_of_allRows
#print sig rowCoverage_all_selected
#print sig rowCoverage_rowFour
#print sig withRowFour_rowFour

#print axioms support_complete
#print axioms columnSum_eq_full
#print axioms columnZero_eq_full
#print axioms rawProject_sound
#print axioms row_support_eq
#print axioms block_columnOK
#print axioms bounded_matrix_relation
#print axioms full_selected_column_relation
#print sig row_support_eq_of_coverage
#print axioms row_support_eq_of_coverage
#print sig coefficient_column_only
#print axioms coefficient_column_only
#print sig full_selected_matrix_relation
#print axioms full_selected_matrix_relation
#print axioms selectedLiteral_ne_rowFour
#print axioms withRowFour_selected
#print axioms withRowFour_rowFour

assert_axioms_only support_complete columnSum_eq_full columnZero_eq_full rawProject_sound
  row_support_eq block_columnOK bounded_matrix_relation full_selected_column_relation
  full_selected_matrix_relation selectedLiteral_ne_rowFour withRowFour_selected withRowFour_rowFour
  rowCoverage_all_selected rowCoverage_rowFour coefficient_column_only
  row_support_eq_of_coverage

end Elkies28.K28PrimitiveIntSupport
