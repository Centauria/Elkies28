import FullData.ExactLogic
import FullData.ExactDigits
import FullData.Matrix

namespace FullData.ExactInput

open Elkies28.PackedCSR

/-- The auxiliary mask is only an optimization and has no unproved relationship to `keep`. -/
def allowed (c : Nat) : Bool := decide (c < 92945) && decide (exactDropCode c = 0)

/-- For every admitted column, validate the actual inverse and actual keep digit once. -/
def roundTripCheck (c : Nat) : Bool :=
  if allowed c then decide (invCode c < 92638) && decide (keepCode (invCode c) = c) else true

/-- Visit every counted word, checking strict order and admission of odd columns. -/
def rowCheck (i : Nat) : Bool :=
  let code := rowCode i
  ExactLogic.checkWords allowed 131072 32 0 (code % 131072) (code / 131072)

/-- The table holds a row in the low 18 bits and the indexed word above those bits. -/
def hitRow (j : Nat) : Nat := exactHitCode j % 262144

def hitPos (j : Nat) : Nat := exactHitCode j / 262144

def hitCheck (j : Nat) : Bool :=
  decide (hitRow j < 149155) && ExactLogic.checkHit 131072 32 (rowCode (hitRow j)) (hitPos j) (keepCode j)

end FullData.ExactInput

namespace FullData

open Elkies28.FlatLead Elkies28.PackedCSR

/-- The complete optional exactness certificate: raw round trips, signed rows, and
    one first-odd witness for every kept column. -/
def full_check : Bool :=
  scan ExactInput.roundTripCheck 0 92945 &&
    scan ExactInput.rowCheck 0 149155 &&
    scan ExactInput.hitCheck 0 92638

/-- The Boolean certificate implies exactness of the actual signed projection.
    The auxiliary drop and hit tables are checked against the actual payload and
    projection; they are not semantic assumptions. -/
theorem full_check_sound (hcheck : full_check = true) (c : Fin 92945) :
    c ∈ Set.range keep ↔ ∃ i : Fin 149155,
      (raw 131072 32 rowCode).map (Int.castRingHom (ZMod 2)) i c ≠ 0 := by
  have hparts := Bool.and_eq_true_iff.mp hcheck
  have hfirst := Bool.and_eq_true_iff.mp hparts.1
  have hround : scan ExactInput.roundTripCheck 0 92945 = true := hfirst.1
  have hrows : scan ExactInput.rowCheck 0 149155 = true := hfirst.2
  have hhits : scan ExactInput.hitCheck 0 92638 = true := hparts.2
  have checked_round_trip (c : Nat) : ExactInput.allowed c = true →
      invCode c < 92638 ∧ keepCode (invCode c) = c := by
    intro ha
    have hc : c < 92945 := of_decide_eq_true (Bool.and_eq_true_iff.mp ha).1
    have h := Elkies28.FlatLead.scan_fin hround ⟨c, hc⟩
    simp only [ExactInput.roundTripCheck, ha, if_true, Bool.and_eq_true_iff] at h
    exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩
  have checked_row (i : Fin 149155) :
      UniqueCols (decode 131072 32 (rowCode i.val)) ∧
        (∀ c ∈ (decode 131072 32 (rowCode i.val)).map Prod.fst, 0 ≤ c) ∧
        (∀ c ∈ oddCols (decode 131072 32 (rowCode i.val)),
          ExactInput.allowed c = true) :=
    ExactLogic.checkWords_sound (Elkies28.FlatLead.scan_fin hrows i)
  have hitRow_lt (j : Fin 92638) : ExactInput.hitRow j.val < 149155 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Elkies28.FlatLead.scan_fin hhits j)).1
  have checked_hit (j : Fin 92638) :
      keepCode j.val ∈ oddCols
        (decode 131072 32 (rowCode (ExactInput.hitRow j.val))) := by
    have h := Bool.and_eq_true_iff.mp (Elkies28.FlatLead.scan_fin hhits j)
    exact ExactLogic.checkHit_sound h.2
  refine Elkies28.PackedCSR.exact_keep 131072 32 rowCode keep invCode
    (fun j => ⟨ExactInput.hitRow j.val, hitRow_lt j⟩)
    (fun i => (checked_row i).1) ?_ ?_ c
  · intro i
    apply ExactLogic.covers_of_allowed (checked_row i).2.2
    intro c ha
    obtain ⟨hinv, hkeep⟩ := checked_round_trip c ha
    exact ⟨hinv, hkeep⟩
  · intro j
    exact checked_hit j

#print axioms full_check_sound

end FullData
