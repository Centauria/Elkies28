import PackedCSR
import RankCert2
import RankTransport

/-! Indexed, bounded-size Nat pages and a sparse original-row checker.
The chronological pivot map is allowed to select only some columns. The certificate
never claims that this additional restriction preserves rank. -/

namespace Elkies28.FlatLead

open PackedCSR

/-- A constant-width slot, least significant first, inside a small Nat literal. -/
def slot (page bits index : Nat) : Nat := (page >>> (bits * index)) % (1 <<< bits)

/-- The digit specification of a slot, using only exact natural arithmetic. -/
theorem slot_eq_digit (page bits index : Nat) :
    slot page bits index = (page / 2 ^ (bits * index)) % (2 ^ bits) := by
  unfold slot
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul]

/-- A chunk checker. Only a bounded number of tests are evaluated in one `decide`. -/
def scan (check : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | count + 1 => check start && scan check (start + 1) count

theorem scan_sound {check : Nat → Bool} {start count : Nat}
    (h : scan check start count = true) {i : Nat} (hl : start ≤ i) (hu : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    rw [scan, Bool.and_eq_true] at h
    by_cases heq : i = start
    · simpa [heq] using h.1
    · exact ih h.2 (by omega) (by omega)

theorem scan_join {check : Nat → Bool} {start left right : Nat}
    (hl : scan check start left = true) (hr : scan check (start + left) right = true) :
    scan check start (left + right) = true := by
  induction left generalizing start with
  | zero => simpa using hr
  | succ left ih =>
    have heq : left + 1 + right = (left + right) + 1 := by omega
    rw [scan, Bool.and_eq_true] at hl
    rw [heq, scan, Bool.and_eq_true]
    refine ⟨hl.1, ih hl.2 ?_⟩
    have hstart : start + 1 + left = start + (left + 1) := by omega
    simpa only [hstart] using hr

theorem scan_fin {check : Nat → Bool} {count : Nat}
    (h : scan check 0 count = true) (i : Fin count) : check i.val = true :=
  scan_sound h (Nat.zero_le _) (by simp)

/-- A row contains its pivot, and every nonzero column in it is at that priority or later.
Unselected columns may be assigned an out-of-range sentinel priority. -/
def leadOK (position pivot : Nat) (priority : Nat → Nat) (cols : List Nat) : Bool :=
  (cols.any (fun c => decide (c = pivot))) && cols.all (fun c => decide (position ≤ priority c))

theorem lead_mem {position pivot : Nat} {priority : Nat → Nat} {cols : List Nat}
    (h : leadOK position pivot priority cols = true) : pivot ∈ cols := by
  rw [leadOK, Bool.and_eq_true] at h
  obtain ⟨x, hx, he⟩ := List.any_eq_true.mp h.1
  simpa only [of_decide_eq_true he] using hx

theorem lead_priority {position pivot c : Nat} {priority : Nat → Nat} {cols : List Nat}
    (h : leadOK position pivot priority cols = true) (hc : c ∈ cols) : position ≤ priority c := by
  rw [leadOK, Bool.and_eq_true] at h
  exact of_decide_eq_true (List.all_eq_true.mp h.2 c hc)

/-- Check directly against the signed CSR word data; no external row-equality premise. -/
def signedOK (w colBase expBase position pivot code : Nat) (priority : Nat → Nat) : Bool :=
  rowOK w colBase expBase code &&
    leadOK position pivot priority (oddCols (decode colBase expBase code))

/-- Chronological distinct pivots in real signed payload rows imply the lower bound even
in the column restriction. This is not an assumption that the sparse format is honest. -/
theorem rank_restricted {m w s : Nat} (colBase expBase : Nat) (rowCode : Nat → Nat)
    (ρ : Fin s → Fin m) (pivot : Fin s → Fin w) (priority : Nat → Nat)
    (hinv : ∀ j, priority (pivot j).val = j.val)
    (hcheck : ∀ i, signedOK w colBase expBase i.val (pivot i).val (rowCode (ρ i).val) priority = true) :
    s ≤ ((project (m := m) colBase expBase rowCode pivot).map (Int.castRingHom (ZMod 2))).rank := by
  refine RankCert2.rank_ge_of_row_cert _ ρ id (fun _ _ h => h) ?_ ?_
  · intro i j hj
    have hc := hcheck i
    rw [signedOK, Bool.and_eq_true] at hc
    change ((project colBase expBase rowCode pivot).map (Int.castRingHom (ZMod 2))).row (ρ i) j = 0
    rw [project_parity_row colBase expBase rowCode pivot (ρ i) (rowOK_unique hc.1)]
    have hn : (pivot j).val ∉ oddCols (decode colBase expBase (rowCode (ρ i).val)) := by
      intro hm
      have h := lead_priority hc.2 hm
      rw [hinv j] at h
      exact (Nat.not_le_of_lt hj) h
    simp [hn]
  · intro i
    have hc := hcheck i
    rw [signedOK, Bool.and_eq_true] at hc
    change ((project colBase expBase rowCode pivot).map (Int.castRingHom (ZMod 2))).row (ρ i) i ≠ 0
    rw [project_parity_row colBase expBase rowCode pivot (ρ i) (rowOK_unique hc.1)]
    simp [lead_mem hc.2]

/-- Apply the same checker to the restriction of the actual reduced signed matrix. -/
theorem rank_projected {m w n s : Nat} (colBase expBase : Nat) (rowCode : Nat → Nat)
    (keep : Fin n → Fin w) (ρ : Fin s → Fin m) (pivot : Fin s → Fin n) (priority : Nat → Nat)
    (hinv : ∀ j, priority (keep (pivot j)).val = j.val)
    (hcheck : ∀ i,
      signedOK w colBase expBase i.val (keep (pivot i)).val (rowCode (ρ i).val) priority = true) :
    s ≤ ((project (m := m) colBase expBase rowCode keep).map (Int.castRingHom (ZMod 2))).rank := by
  apply Certificate.rank_lower_of_projected _ pivot
  exact rank_restricted colBase expBase rowCode ρ (keep ∘ pivot) priority hinv hcheck

#print axioms slot_eq_digit
#print axioms scan_sound
#print axioms scan_join
#print axioms scan_fin
#print axioms lead_mem
#print axioms lead_priority
#print axioms rank_restricted
#print axioms rank_projected

end Elkies28.FlatLead
