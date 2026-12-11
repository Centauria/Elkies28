import K28ModFourInput
import K28PackedEntryAt

/-! Fast column checks, with proposed `(row, slot)` positions.  A slot is
checked by direct bit extraction from the literal signed payload. -/

namespace Elkies28.K28ModFourDirect

open K28ModFourChecker K28ModFourInput PackedCSR

abbrev rowOf (s : Nat) : Nat := s % 262144
abbrev slotOf (s : Nat) : Nat := s / 262144

def decodePositions (code : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => (code % 8388608) :: decodePositions (code >>> 23) k

def pagePositions (code : Nat) : Nat → List Nat
  | 0 => decodePositions (code >>> 23) (code % 8388608)
  | k + 1 => pagePositions (code >>> (23 * (1 + code % 8388608))) k

abbrev rowsOf (ss : List Nat) : List Nat := ss.map rowOf

/-- Arithmetic, order, row support and signed entry checks in one bounded fold. -/
def checkSlotsWith (rowCode : Nat → Nat) (weights : Nat → Mask) (c stop : Nat) :
    Nat → List Nat → Mask → Option Mask
  | _, [], a => some a
  | start, s :: ss, a =>
    let i := rowOf s
    let k := slotOf s
    let w := weights i
    let code := rowCode i
    let e := entryAt code k
    let val := signed e.2
    if decide (start ≤ i ∧ i < stop) && nonzero w &&
        decide (k < code % 131072 ∧ c = e.1 ∧ val ≠ 0) then
      checkSlotsWith rowCode weights c stop (i + 1) ss (addMask a (smulMask val w))
    else none

abbrev checkSlots := checkSlotsWith FullData.rowCode

private theorem checkSlots_sound {w : Nat → Mask} {c stop : Nat}
    (hused : ∀ i < stop, usedRowOK w i = true) {start : Nat} {ss : List Nat} {a sum : Mask}
    (h : checkSlots w c stop start ss a = some sum) :
    ordered start (rowsOf ss) = true ∧
      (rowsOf ss).all (fun i => decide (i < stop) && nonzero (w i) && decide (rawEntry i c ≠ 0)) = true ∧
      addMask a (colSum w (fun i => rawEntry i c) (rowsOf ss)) = sum := by
  induction ss generalizing start a with
  | nil =>
    simp only [checkSlots, checkSlotsWith, Option.some.injEq] at h
    subst sum
    rcases a with ⟨x,y⟩
    simp [rowsOf, ordered, colSum, addMask]
  | cons s ss ih =>
    simp only [checkSlots, checkSlotsWith] at h
    split at h
    next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hstart, hstop⟩, hw⟩, hk, heq, hnz⟩ := hc
      have hrow : rowOK 92945 131072 32 (FullData.rowCode (rowOf s)) = true := by
        simpa [usedRowOKWith, hw] using hused _ hstop
      have he : rawEntry (rowOf s) c = signed (entryAt (FullData.rowCode (rowOf s)) (slotOf s)).2 :=
        lookup_eq_signed_entryAt hrow hk heq
      obtain ⟨hord, hall, hsum⟩ := ih h
      simp only [rowsOf, List.map_cons, ordered, List.all_cons, Bool.and_eq_true, decide_eq_true_eq,
        addMask_colSum_cons, he]
      exact ⟨⟨hstart,hord⟩, ⟨⟨⟨hstop,hw⟩,hnz⟩,hall⟩, hsum⟩
    next => contradiction

/-- Check one bounded piece by using direct signed extraction. -/
abbrev directPieceWith (rowCode : Nat → Nat) (w : Nat → Mask)
    (c start stop : Nat) (ss : List Nat) (sum : Mask) (count : Nat) : Prop :=
  checkSlotsWith rowCode w c stop start ss (0, 0) = some sum ∧ ss.length = count

abbrev directPiece := directPieceWith FullData.rowCode

theorem directPiece_sound {w : Nat → Mask} {c start stop : Nat} {ss : List Nat} {sum : Mask} {count : Nat}
    (hrows : FlatLead.scan (usedRowOK w) 0 149155 = true) (hstop : stop ≤ 149155)
    (h : directPiece w c start stop ss sum count) :
    pieceOK start stop w (fun i => rawEntry i c) (rowsOf ss) sum count = true := by
  obtain ⟨ho, ha, hs⟩ := checkSlots_sound (fun i hi => FlatLead.scan_fin hrows ⟨i, hi.trans_le hstop⟩) h.1
  simp only [pieceOK, Bool.and_eq_true, decide_eq_true_eq, rowsOf, List.length_map]
  refine ⟨⟨⟨ho, ha⟩, ?_⟩, h.2⟩
  have hz (u : Mask) : addMask (0, 0) u = u := by rcases u with ⟨x,y⟩; simp [addMask]
  rwa [hz] at hs

abbrev directColumnOKWith (rowCode : Nat → Nat) (w : Nat → Mask)
    (positions : Nat → List Nat) (wanted : Nat → Mask) (c : Nat) : Bool :=
  decide (checkSlotsWith rowCode w c 149155 0 (positions c) (0, 0) = some (wanted c))

abbrev directColumnOK := directColumnOKWith FullData.rowCode

/-- Replace a bounded fast check by the invariant of the complete checker. -/
theorem directWindow_sound {w : Nat → Mask} {positions : Nat → List Nat} {wanted : Nat → Mask}
    {start width count : Nat} (hrows : FlatLead.scan (usedRowOK w) 0 149155 = true)
    (h : CheckedWindow (directColumnOK w positions wanted) (fun c => (positions c).length) start width count) :
    CheckedWindow (columnOK w (fun c => rowsOf (positions c)) wanted)
      (fun c => (rowsOf (positions c)).length) start width count := by
  have point (c : Nat) (hc : directColumnOK w positions wanted c = true) :
      columnOK w (fun c => rowsOf (positions c)) wanted c = true := by
    have hp := directPiece_sound hrows (Nat.le_refl 149155) ⟨of_decide_eq_true hc, rfl⟩
    obtain ⟨hv, hs, _⟩ := pieceOK_sound hp
    simp only [columnOK, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hv, hs⟩
  have aux (s k : Nat) (hs : FlatLead.scan (directColumnOK w positions wanted) s k = true) :
      FlatLead.scan (columnOK w (fun c => rowsOf (positions c)) wanted) s k = true := by
    induction k generalizing s with
    | zero => rfl
    | succ k ih =>
      simp only [FlatLead.scan, Bool.and_eq_true] at hs ⊢
      have hp := point _ hs.1
      simp only [columnOK, Bool.and_eq_true, decide_eq_true_eq] at hp
      exact ⟨⟨hp.1, decide_eq_true hp.2⟩, ih _ hs.2⟩
  exact ⟨aux _ _ h.1, by simpa only [rowsOf, List.length_map] using h.2⟩

theorem directPieceWith_sound {rowCode : Nat → Nat} (hcode : rowCode = FullData.rowCode)
    {w : Nat → Mask} {c start stop : Nat} {ss : List Nat} {sum : Mask} {count : Nat}
    (hrows : FlatLead.scan (usedRowOK w) 0 149155 = true) (hstop : stop ≤ 149155)
    (h : directPieceWith rowCode w c start stop ss sum count) :
    pieceOK start stop w (fun i => rawEntry i c) (rowsOf ss) sum count = true := by
  subst rowCode
  exact directPiece_sound hrows hstop h

theorem directWindowWith_sound {rowCode : Nat → Nat} (hcode : rowCode = FullData.rowCode)
    {w : Nat → Mask} {positions : Nat → List Nat} {wanted : Nat → Mask}
    {start width count : Nat} (hrows : FlatLead.scan (usedRowOK w) 0 149155 = true)
    (h : CheckedWindow (directColumnOKWith rowCode w positions wanted)
      (fun c => (positions c).length) start width count) :
    CheckedWindow (columnOK w (fun c => rowsOf (positions c)) wanted)
      (fun c => (rowsOf (positions c)).length) start width count := by
  subst rowCode
  exact directWindow_sound hrows h

end Elkies28.K28ModFourDirect

#print sig Elkies28.K28ModFourDirect.directPiece_sound
#print sig Elkies28.K28ModFourDirect.directWindow_sound
#print sig Elkies28.K28ModFourDirect.directPieceWith_sound
#print sig Elkies28.K28ModFourDirect.directWindowWith_sound
#print axioms Elkies28.K28ModFourDirect.directPiece_sound
#print axioms Elkies28.K28ModFourDirect.directWindow_sound
#print axioms Elkies28.K28ModFourDirect.directPieceWith_sound
#print axioms Elkies28.K28ModFourDirect.directWindowWith_sound
assert_axioms_only Elkies28.K28ModFourDirect.directPiece_sound
  Elkies28.K28ModFourDirect.directWindow_sound Elkies28.K28ModFourDirect.directPieceWith_sound
  Elkies28.K28ModFourDirect.directWindowWith_sound
