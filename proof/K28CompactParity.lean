import K28ModFourDirect
import Mathlib.Data.ZMod.Basic

/-!
# Compact sparse certificates for the transposed mod-two right action

`w i : Mask` proposes any finitely many row-combination lanes, hence also a
candidate matrix `rowWeights w k : Matrix (Fin 149155) (Fin k) (ZMod 2)`.
`positions c` proposes packed `(row,slot)` positions of raw column `c`.

`maskOKSupp` checks the list with a constant nonzero weight at every *used*
row. Thus its count depends only on `nonzero (w i)`, not on the particular
residue of a proposed right kernel vector. The candidate-zero rows contribute
zero and need not be scanned for completeness. No dense product is evaluated.
The output is `FullData.A.transpose * rowWeights w k = 0`, or equivalently the
usual right-kernel product against the transpose of the proposed matrix.

No rank, completeness of the proposed kernel, or identity-minor assertion is
made here. Literal row-code adapters use `directPieceWith_sound`.
-/

namespace Elkies28.K28CompactParity

open K28ModFourDirect K28ModFourInput K28ModFourChecker PackedCSR
open scoped BigOperators Matrix
set_option maxRecDepth 24000
set_option maxHeartbeats 0

/-- Coverage sees used rows but not the numerical candidate residues. -/
abbrev maskOKSupp (rowCode : Nat → Nat) (w : Nat → Mask)
    (positions : Nat → List Nat) (c : Nat) : Bool :=
  (checkSlotsWith rowCode (fun i => if nonzero (w i) then (0, 1) else (0, 0))
    c 149155 0 (positions c) (0, 0)).isSome

private theorem supportMask_nonzero {w : Nat → Mask} (i : Nat) :
    nonzero (if nonzero (w i) then (0, 1) else (0, 0)) = nonzero (w i) := by
  cases h : nonzero (w i) <;> simp [nonzero]

private theorem scan_of_pointwise {check : Nat → Bool} {start count : Nat}
    (h : ∀ i, start ≤ i → i < start + count → check i = true) :
    FlatLead.scan check start count = true := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    simp only [FlatLead.scan, Bool.and_eq_true]
    exact ⟨h start (Nat.le_refl _) (by omega),
      ih fun i hlo hhi => h i (by omega) (by omega)⟩

private theorem used_rows_of_full {w : Nat → Mask}
    (hrow : ∀ i < 149155, rowOK 92945 131072 32 (FullData.rowCode i) = true) :
    FlatLead.scan (usedRowOK w) 0 149155 = true := by
  apply scan_of_pointwise
  intro i _ hi
  by_cases hw : nonzero (w i) = true
  · simpa [usedRowOKWith, hw] using hrow i hi
  · simp [usedRowOKWith, hw]

private theorem lookup_ne_zero_of_mem {es : List Entry} {e : Entry}
    (hu : UniqueCols es) (he : e ∈ es) (hb : 2 ≤ e.2) : lookup es e.1 ≠ 0 := by
  rw [lookup_eq_signed_of_mem hu he, signed]
  have hd : 0 < e.2 / 2 := by omega
  split <;> omega

private theorem fullRowCount_eq_card {i : Nat}
    (h : rowOK 92945 131072 32 (FullData.rowCode i) = true) :
    rawCount i = (rowSupport 92945 rawEntry i).card := by
  let es := decode 131072 32 (FullData.rowCode i)
  have hu : (es.map Prod.fst).Nodup := rowOK_unique h
  have hp : ∀ e ∈ es, e.1 < 92945 ∧ 2 ≤ e.2 := by
    intro e he
    simp only [rowOK, Bool.and_eq_true] at h
    exact of_decide_eq_true (List.all_eq_true.mp h.1.1.2 e he)
  have hs : rowSupport 92945 rawEntry i = (es.map Prod.fst).toFinset := by
    ext c
    simp only [rowSupport, Finset.mem_filter, Finset.mem_range,
      List.mem_toFinset]
    constructor
    · rintro ⟨_, hne⟩
      by_contra hn
      exact hne (lookup_eq_zero_of_notMem hn)
    · intro hm
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      have hh := hp e he
      exact ⟨hh.1, lookup_ne_zero_of_mem hu he hh.2⟩
  rw [hs, List.toFinset_card_of_nodup hu, List.length_map]
  exact (length_decode_k28 _).symm

private theorem usedCount_eq_support_card {w : Nat → Mask}
    (hrow : ∀ i < 149155, rowOK 92945 131072 32 (FullData.rowCode i) = true)
    {i : Nat} (hi : i < 149155) :
    usedCount w i = if nonzero (w i) then (rowSupport 92945 rawEntry i).card else 0 := by
  by_cases hw : nonzero (w i) = true
  · simpa [usedCountWith, rawCount, hw] using fullRowCount_eq_card (hrow i hi)
  · simp [usedCountWith, hw]

private theorem ordered_below {start : Nat} {rs : List Nat}
    (h : ordered start rs = true) : ∀ i ∈ rs, start ≤ i := by
  induction rs generalizing start with
  | nil => simp
  | cons r rs ih =>
    simp only [ordered, Bool.and_eq_true, decide_eq_true_eq] at h
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h.1
    · have hh := ih h.2 i hi
      omega

private theorem ordered_nodup {start : Nat} {rs : List Nat}
    (h : ordered start rs = true) : rs.Nodup := by
  induction rs generalizing start with
  | nil => simp
  | cons r rs ih =>
    simp only [ordered, Bool.and_eq_true, decide_eq_true_eq] at h
    refine List.nodup_cons.mpr ⟨fun hr => ?_, ih h.2⟩
    have hb := ordered_below h.2 r hr
    omega

private theorem direct_valid {w : Nat → Mask} {c : Nat} {rs : List Nat} {sum : Mask}
    (hrow : ∀ i < 149155, rowOK 92945 131072 32 (FullData.rowCode i) = true)
    (h : checkSlotsWith FullData.rowCode w c 149155 0 rs (0, 0) = some sum) :
    colValid 149155 w (fun i => rawEntry i c) (rowsOf rs) = true ∧
      colSum w (fun i => rawEntry i c) (rowsOf rs) = sum := by
  have hd : directPiece w c 0 149155 rs sum rs.length := ⟨h, rfl⟩
  have hp := pieceOK_sound (directPiece_sound (used_rows_of_full hrow)
    (Nat.le_refl _) hd)
  exact ⟨hp.1, hp.2.1⟩

/-- The exact support certificate yields candidate support for every column.
The total is only the sparse used-row count; discarded rows have zero weight. -/
theorem support_eq_of_maskOKSupp {rowCode : Nat → Nat} (hcode : rowCode = FullData.rowCode)
    {w : Nat → Mask} {positions : Nat → List Nat}
    (hrow : ∀ i < 149155, PackedCSR.rowOK 92945 131072 32 (FullData.rowCode i) = true)
    (hsupp : FlatLead.scan (maskOKSupp rowCode w positions) 0 92945 = true)
    (htotal : sumRange (fun c => (positions c).length) 0 92945 =
      sumRange (usedCount w) 0 149155) (c : Fin 92945) :
    (rowsOf (positions c.val)).toFinset =
      colSupport 149155 w (fun i => rawEntry i c.val) := by
  let s : Nat → Mask := fun i => if nonzero (w i) then (0, 1) else (0, 0)
  have hvalid (j : Nat) (hj : j < 92945) :
      colValid 149155 s (fun i => rawEntry i j) (rowsOf (positions j)) = true := by
    have hc := FlatLead.scan_fin hsupp ⟨j, hj⟩
    unfold maskOKSupp at hc
    subst rowCode
    cases hcheck : checkSlotsWith FullData.rowCode
      (fun i => if nonzero (w i) then (0, 1) else (0, 0)) j 149155 0
      (positions j) (0, 0) with
    | none => simp [hcheck] at hc
    | some sum => exact (direct_valid hrow hcheck).1
  have hcount : sumRange (fun c => (rowsOf (positions c)).length) 0 92945 =
      sumRange (usedCount w) 0 149155 := by
    simpa only [rowsOf, List.length_map] using htotal
  rw [sumRange_zero, sumRange_zero] at hcount
  have hcards : (∑ i ∈ Finset.range 149155, usedCount w i) =
      ∑ i ∈ Finset.range 149155, if nonzero (w i) then
        (rowSupport 92945 rawEntry i).card else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    exact usedCount_eq_support_card hrow (Finset.mem_range.mp hi)
  rw [hcards] at hcount
  have hfull : (rowsOf (positions c.val)).toFinset =
      colSupport 149155 s (fun i => rawEntry i c.val) := by
    exact colSupport_eq_of_total hvalid (by
      simpa only [s, supportMask_nonzero (w := w)] using hcount) c
  simpa only [s, colSupport, supportMask_nonzero (w := w)] using hfull

/-- The same completeness checker also bounds and deduplicates each list. -/
theorem support_nodup_of_maskOKSupp {rowCode : Nat → Nat}
    (hcode : rowCode = FullData.rowCode) {w : Nat → Mask} {positions : Nat → List Nat}
    (hrow : ∀ i < 149155, PackedCSR.rowOK 92945 131072 32 (FullData.rowCode i) = true)
    (hsupp : FlatLead.scan (maskOKSupp rowCode w positions) 0 92945 = true)
    (c : Fin 92945) : (rowsOf (positions c.val)).Nodup := by
  have hc := FlatLead.scan_fin hsupp c
  unfold maskOKSupp at hc
  subst rowCode
  cases hcheck : checkSlotsWith FullData.rowCode
    (fun i => if nonzero (w i) then (0, 1) else (0, 0)) c.val 149155 0
    (positions c.val) (0, 0) with
  | none => simp [hcheck] at hc
  | some sum =>
    have hv := (direct_valid hrow hcheck).1
    simp only [colValid, Bool.and_eq_true] at hv
    exact ordered_nodup hv.1

/-- A checked zero sum, together with exact candidate support, computes the
complete integer dot product modulo four. -/
theorem raw_sum_eq_zero_of_support {rowCode : Nat → Nat}
    (hcode : rowCode = FullData.rowCode) {w : Nat → Mask}
    {positions : Nat → List Nat} {c : Nat}
    (hrow : ∀ i < 149155, PackedCSR.rowOK 92945 131072 32 (FullData.rowCode i) = true)
    (h : checkSlotsWith rowCode w c 149155 0 (positions c) (0, 0) = some (0, 0))
    (hfull : (rowsOf (positions c)).toFinset =
      colSupport 149155 w (fun i => rawEntry i c)) (t : Nat) :
    ∑ i : Fin 149155, (rawEntry i c : ZMod 4) * lane (w i.val) t = 0 := by
  subst rowCode
  obtain ⟨hv, hz⟩ := direct_valid hrow h
  rw [← colSum_eq_sum hv hfull t, hz, lane_zero]

/-- The candidate uses precisely the lanes checked by `checkSlotsWith`. -/
def rowWeights (w : Nat → Mask) (k : Nat) :
    Matrix (Fin 149155) (Fin k) (ZMod 2) :=
  fun i t => ZMod.cast (lane (w i.val) t.val)

abbrev Amod : Matrix (Fin 149155) (Fin 92638) (ZMod 2) :=
  FullData.A.map (Int.castRingHom (ZMod 2))

private theorem transpose_mul_zero {rowCode : Nat → Nat} (hcode : rowCode = FullData.rowCode)
    {w : Nat → Mask} {positions : Nat → List Nat} {k : Nat}
    (hrow : ∀ i < 149155, PackedCSR.rowOK 92945 131072 32 (FullData.rowCode i) = true)
    (hcols : ∀ c : Fin 92945,
      checkSlotsWith rowCode w c.val 149155 0 (positions c.val) (0, 0) = some (0, 0))
    (hsupp : ∀ c : Fin 92945, (rowsOf (positions c.val)).toFinset =
      colSupport 149155 w (fun i => rawEntry i c.val)) :
    Amod.transpose * rowWeights w k = 0 := by
  apply Matrix.ext
  intro c t
  rw [Matrix.mul_apply, Matrix.zero_apply]
  let φ : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide) (ZMod 2)
  change (∑ i : Fin 149155, (rawEntry i.val (FullData.keep c).val : ZMod 2) *
    φ (lane (w i.val) t.val)) = 0
  have hc := raw_sum_eq_zero_of_support hcode hrow (hcols (FullData.keep c))
    (hsupp (FullData.keep c)) t.val
  have hcast := congrArg φ hc
  simp only [map_zero, map_sum, map_mul] at hcast
  simpa only [φ, map_intCast] using hcast

/-- Direct-support version; individual callers may prove support by any exact
method, including per-column scans rather than a global support count. -/
theorem transpose_Amod_mul_rowWeights_eq_zero_of_support {rowCode : Nat → Nat}
    (hcode : rowCode = FullData.rowCode) {w : Nat → Mask} {positions : Nat → List Nat}
    {k : Nat}
    (hrow : ∀ i < 149155, PackedCSR.rowOK 92945 131072 32 (FullData.rowCode i) = true)
    (hcols : ∀ c : Fin 92945,
      checkSlotsWith rowCode w c.val 149155 0 (positions c.val) (0, 0) = some (0, 0))
    (hsupp : ∀ c : Fin 92945, (rowsOf (positions c.val)).toFinset =
      colSupport 149155 w (fun i => rawEntry i c.val)) :
    Amod.transpose * rowWeights w k = 0 := transpose_mul_zero hcode hrow hcols hsupp

/-- Complete compact count route. No full 149155 × 92638 product scan occurs. -/
theorem transpose_Amod_mul_rowWeights_eq_zero_of_maskOKSupp {rowCode : Nat → Nat}
    (hcode : rowCode = FullData.rowCode) {w : Nat → Mask} {positions : Nat → List Nat}
    {k : Nat}
    (hrow : ∀ i < 149155, PackedCSR.rowOK 92945 131072 32 (FullData.rowCode i) = true)
    (hcols : FlatLead.scan (fun c => decide (
      checkSlotsWith rowCode w c 149155 0 (positions c) (0, 0) = some (0, 0)))
      0 92945 = true)
    (hsupp : FlatLead.scan (maskOKSupp rowCode w positions) 0 92945 = true)
    (htotal : sumRange (fun c => (positions c).length) 0 92945 =
      sumRange (usedCount w) 0 149155) : Amod.transpose * rowWeights w k = 0 :=
  transpose_mul_zero hcode hrow (fun c => of_decide_eq_true (FlatLead.scan_fin hcols c))
    (support_eq_of_maskOKSupp hcode hrow hsupp htotal)

/-- An arbitrary candidate with the transposed row coordinates can be used
without repacking it as `Nat` masks. The equality is pointwise, so this is an
adaptor rather than an unproved equality with a dense matrix computation. -/
theorem Amod_transpose_mul_eq_zero_of_maskOKSupp {rowCode : Nat → Nat}
    (hcode : rowCode = FullData.rowCode) {w : Nat → Mask} {positions : Nat → List Nat}
    {k : Nat} {W : Matrix (Fin 149155) (Fin k) (ZMod 2)}
    (hW : ∀ i t, W i t = rowWeights w k i t)
    (hrow : ∀ i < 149155, PackedCSR.rowOK 92945 131072 32 (FullData.rowCode i) = true)
    (hcols : FlatLead.scan (fun c => decide (
      checkSlotsWith rowCode w c 149155 0 (positions c) (0, 0) = some (0, 0)))
      0 92945 = true)
    (hsupp : FlatLead.scan (maskOKSupp rowCode w positions) 0 92945 = true)
    (htotal : sumRange (fun c => (positions c).length) 0 92945 =
      sumRange (usedCount w) 0 149155) : Amod.transpose * W = 0 := by
  have hWE : W = rowWeights w k := Matrix.ext hW
  rw [hWE]
  exact transpose_Amod_mul_rowWeights_eq_zero_of_maskOKSupp hcode hrow hcols hsupp htotal

end Elkies28.K28CompactParity

#print sig Elkies28.K28CompactParity.support_eq_of_maskOKSupp
#print sig Elkies28.K28CompactParity.raw_sum_eq_zero_of_support
#print sig Elkies28.K28CompactParity.transpose_Amod_mul_rowWeights_eq_zero_of_support
#print sig Elkies28.K28CompactParity.transpose_Amod_mul_rowWeights_eq_zero_of_maskOKSupp
#print sig Elkies28.K28CompactParity.Amod_transpose_mul_eq_zero_of_maskOKSupp
#print axioms Elkies28.K28CompactParity.support_eq_of_maskOKSupp
#print axioms Elkies28.K28CompactParity.raw_sum_eq_zero_of_support
#print axioms Elkies28.K28CompactParity.transpose_Amod_mul_rowWeights_eq_zero_of_support
#print axioms Elkies28.K28CompactParity.transpose_Amod_mul_rowWeights_eq_zero_of_maskOKSupp
#print axioms Elkies28.K28CompactParity.Amod_transpose_mul_eq_zero_of_maskOKSupp
assert_axioms_only Elkies28.K28CompactParity.support_eq_of_maskOKSupp
  Elkies28.K28CompactParity.raw_sum_eq_zero_of_support
  Elkies28.K28CompactParity.transpose_Amod_mul_rowWeights_eq_zero_of_support
  Elkies28.K28CompactParity.transpose_Amod_mul_rowWeights_eq_zero_of_maskOKSupp
  Elkies28.K28CompactParity.Amod_transpose_mul_eq_zero_of_maskOKSupp
