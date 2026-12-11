import K28ModFourChecker
import FullData.Matrix

/-! Connect sparse certificate computation to the signed raw payload and to
its actual retained projection. Computational shards import only this file. -/

namespace Elkies28.K28ModFourInput

open K28ModFourChecker PackedCSR
open scoped BigOperators

def rawEntry (i c : Nat) : ℤ := lookup (decode 131072 32 (FullData.rowCode i)) c

def rawCount (i : Nat) : Nat := (FullData.rowCode i) % 131072

def usedRowOKWith (rowCode : Nat → Nat) (w : Nat → Mask) (i : Nat) : Bool :=
  if nonzero (w i) then rowOK 92945 131072 32 (rowCode i) else true

def usedCountWith (rowCode : Nat → Nat) (w : Nat → Mask) (i : Nat) : Nat :=
  if nonzero (w i) then rowCode i % 131072 else 0

abbrev usedRowOK := usedRowOKWith FullData.rowCode
abbrev usedCount := usedCountWith FullData.rowCode

private theorem list_decodeWords_length (base exp k code : Nat) :
    (decodeWords base exp k code).length = k := by
  induction k generalizing code with
  | zero => rfl
  | succ k ih => simp [decodeWords, ih]

private theorem lookup_ne_zero_of_mem {es : List Entry} {e : Entry}
    (hu : UniqueCols es) (he : e ∈ es) (hb : 2 ≤ e.2) : lookup es e.1 ≠ 0 := by
  rw [lookup_eq_signed_of_mem hu he, signed]
  have hd : 0 < e.2 / 2 := by omega
  split <;> omega

private theorem rawCount_eq_card {i : Nat}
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
    simp only [rowSupport, Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    constructor
    · rintro ⟨_, hne⟩
      by_contra hn
      exact hne (lookup_eq_zero_of_notMem hn)
    · intro hm
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      have hh := hp e he
      exact ⟨hh.1, lookup_ne_zero_of_mem hu he hh.2⟩
  rw [hs, List.toFinset_card_of_nodup hu, List.length_map]
  exact (list_decodeWords_length 131072 32 _ _).symm

private theorem usedCount_sound (w : Nat → Mask) {i : Nat} (h : usedRowOK w i = true) :
    usedCount w i = if nonzero (w i) then (rowSupport 92945 rawEntry i).card else 0 := by
  by_cases hw : nonzero (w i) = true
  · have hrow : rowOK 92945 131072 32 (FullData.rowCode i) = true := by
      simpa [usedRowOKWith, hw] using h
    simpa [usedCountWith, rawCount, hw] using rawCount_eq_card hrow
  · simp [usedCountWith, hw]

/-- The raw doubled selectors, packed with one residue lane for each list position. -/
def selectorMask (drops : List Nat) (c : Nat) : Mask :=
  let k := drops.idxOf c
  (0, if k < drops.length then 2 ^ k else 0)

/-- A lane of the raw selector is exactly twice the indicated coordinate. -/
theorem selectorMask_lane {drops : List Nat} (hdrops : drops.Nodup) (t : Fin drops.length) (c : Nat) :
    lane (selectorMask drops c) t.val = if c = drops[t.val] then 2 else 0 := by
  have hiff : drops.idxOf c = t.val ↔ c = drops[t.val] := by
    constructor
    · intro h
      have hlt : drops.idxOf c < drops.length := h ▸ t.isLt
      have he := List.getElem_idxOf hlt
      exact (by simpa only [h] using he.symm)
    · rintro rfl
      exact hdrops.idxOf_getElem t.val t.isLt
  by_cases h : drops.idxOf c < drops.length
  · simp [selectorMask, h, lane, Nat.testBit_two_pow, hiff]
  · have hn : c ≠ drops[t.val] := fun he => h ((hiff.mpr he).symm ▸ t.isLt)
    simp [selectorMask, h, hn]

abbrev columnOK (w : Nat → Mask) (rs : Nat → List Nat) (wanted : Nat → Mask) (c : Nat) : Bool :=
  colValid 149155 w (fun i => rawEntry i c) (rs c) &&
    decide (colSum w (fun i => rawEntry i c) (rs c) = wanted c)

/-- The checker binds every certificate contribution to the signed input,
and its completeness check accounts for omitted entries, not just nonzero hits. -/
theorem raw_modFour_product {w : Nat → Mask} {rs : Nat → List Nat} {wanted : Nat → Mask}
    (hrows : FlatLead.scan (usedRowOK w) 0 149155 = true)
    (hcols : FlatLead.scan (columnOK w rs wanted) 0 92945 = true)
    (htotal : sumRange (fun c => (rs c).length) 0 92945 = sumRange (usedCount w) 0 149155)
    (c : Fin 92945) (t : Nat) :
    (∑ i : Fin 149155, lane (w i.val) t * (rawEntry i.val c.val : ZMod 4)) = lane (wanted c.val) t := by
  have hcount := htotal
  rw [sumRange_zero, sumRange_zero] at hcount
  have hw : (∑ i ∈ Finset.range 149155, usedCount w i) =
      ∑ i ∈ Finset.range 149155, if nonzero (w i) then (rowSupport 92945 rawEntry i).card else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    exact usedCount_sound w (FlatLead.scan_fin hrows ⟨i, Finset.mem_range.mp hi⟩)
  rw [hw] at hcount
  have hall (j : Fin 92945) : colValid 149155 w (fun i => rawEntry i j.val) (rs j.val) = true ∧
      colSum w (fun i => rawEntry i j.val) (rs j.val) = wanted j.val := by
    simpa only [columnOK, Bool.and_eq_true, decide_eq_true_eq] using FlatLead.scan_fin hcols j
  have hc (j : Nat) (hj : j < 92945) : colValid 149155 w (fun i => rawEntry i j) (rs j) = true :=
    (hall ⟨j, hj⟩).1
  have he := (hall c).2
  have hr := colSum_eq_sum (hc _ c.isLt) (colSupport_eq_of_total hc hcount c) t
  rw [he] at hr
  simpa only [mul_comm] using hr.symm

def intLane (a : Mask) (t : Nat) : ℤ :=
  (if a.1.testBit t then 1 else 0) + 2 * (if a.2.testBit t then 1 else 0)

@[simp] theorem intLane_cast (a : Mask) (t : Nat) : (intLane a t : ZMod 4) = lane a t := by
  simp only [intLane, lane, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  split <;> split <;> rfl

def literalWeights (w : Nat → Mask) : Matrix (Fin 20) (Fin 149155) ℤ :=
  fun t i => intLane (w i.val) t.val

/-- A checked congruence on the raw columns specializes to `FullData.A`,
with precisely the repository's retained projection. -/
theorem packed_literal_modFour {w : Nat → Mask} {rs : Nat → List Nat} {wanted : Nat → Mask}
    (hrows : FlatLead.scan (usedRowOK w) 0 149155 = true)
    (hcols : FlatLead.scan (columnOK w rs wanted) 0 92945 = true)
    (htotal : sumRange (fun c => (rs c).length) 0 92945 = sumRange (usedCount w) 0 149155) :
    ((literalWeights w).map (Int.castRingHom (ZMod 4))) *
      (FullData.A.map (Int.castRingHom (ZMod 4))) =
    (fun t j => lane (wanted (FullData.keep j).val) t.val : Matrix (Fin 20) (Fin 92638) (ZMod 4)) := by
  apply Matrix.ext
  intro t j
  rw [Matrix.mul_apply]
  calc
    _ = ∑ i : Fin 149155, lane (w i.val) t.val *
        (rawEntry i.val (FullData.keep j).val : ZMod 4) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Matrix.map_apply, Int.coe_castRingHom, literalWeights, intLane_cast]
      rfl
    _ = _ := raw_modFour_product hrows hcols htotal (FullData.keep j) t.val

end Elkies28.K28ModFourInput

#print sig Elkies28.K28ModFourInput.packed_literal_modFour
#print axioms Elkies28.K28ModFourInput.packed_literal_modFour
assert_axioms_only Elkies28.K28ModFourInput.packed_literal_modFour
