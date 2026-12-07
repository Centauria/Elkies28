import FullData.ExactInput

/-! A second, stronger audit of the packed signed CSR.  The accepted certificate
checks odd entries when constructing its mod-two matrix.  Here every nonzero
signed entry must belong to an admitted retained column.  The checker still
reads the packed words directly and never constructs a row-length list. -/

namespace Elkies28.K28RetainedColumns

open Elkies28.FlatLead Elkies28.PackedCSR

/-- Check admission of every packed entry, irrespective of the entry's parity. -/
def allAllowedWords (allowed : Nat → Bool) (colBase expBase : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | count + 1, code =>
    let base := wordBase colBase expBase
    let e := unpackWord colBase (code % base)
    allowed e.1 && allAllowedWords allowed colBase expBase count (code / base)

/-- Soundness of `allAllowedWords`: every decoded column is admitted. -/
theorem allAllowedWords_sound {allowed : Nat → Bool} {colBase expBase count code : Nat}
    (h : allAllowedWords allowed colBase expBase count code = true) :
    ∀ c ∈ (decodeWords colBase expBase count code).map Prod.fst, allowed c = true := by
  induction count generalizing code with
  | zero => simp [decodeWords]
  | succ count ih =>
    let base := wordBase colBase expBase
    let e := unpackWord colBase (code % base)
    let es := decodeWords colBase expBase count (code / base)
    change (allowed e.1 && allAllowedWords allowed colBase expBase count (code / base)) = true at h
    change ∀ c ∈ (e :: es).map Prod.fst, allowed c = true
    rw [Bool.and_eq_true] at h
    intro c hc
    simp only [List.map_cons, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact h.1
    · exact ih h.2 c hc

/-- Every signed entry in row `i` is in an admitted retained original column. -/
def rowAllAllowed (i : Nat) : Bool :=
  let code := FullData.rowCode i
  allAllowedWords FullData.ExactInput.allowed 131072 32
    (code % 131072) (code / 131072)

/-- The complete all-entry audit for all 149155 actual packed rows. -/
def allRowsCheck : Bool := scan rowAllAllowed 0 149155

/-- Consecutive retained original indices must be strictly increasing. -/
def keepStepCheck (j : Nat) : Bool := decide (FullData.keepCode j < FullData.keepCode (j + 1))

/-- The complete retained-order audit. -/
def keepOrderCheck : Bool := scan keepStepCheck 0 92637

end Elkies28.K28RetainedColumns

#print axioms Elkies28.K28RetainedColumns.allAllowedWords_sound
