import FullData.Matrix
import K28Audit.AxiomCheck

/-! The retained table is literally the identity on the small-route prefix. -/

namespace Elkies28.RouteE

open Elkies28.FlatLead

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

/-- Boolean form of the prefix identity, suitable for bounded kernel scans. -/
def keepSelf (i : ℕ) : Bool := decide (FullData.keepCode i = i)

/-- This scan covers every retained coordinate that can occur below the Route E
cutoff.  The literal packed table, rather than an inverse-table inference, is
used for the check. -/
private theorem keepSelf_checked : scan keepSelf 0 41782 = true := by
  decide +kernel

/-- Every retained code below 41782 is its own natural-number index. -/
theorem keepCode_eq_self_of_lt (i : ℕ) (hi : i < 41782) :
    FullData.keepCode i = i := by
  have h := scan_sound keepSelf_checked (Nat.zero_le i) (by simpa using hi)
  change decide (FullData.keepCode i = i) = true at h
  exact of_decide_eq_true h

/-- Lift a code equality to the bounded retained-table function. -/
theorem keep_eq_self {i : ℕ} (hi : i < 92638)
    (hself : FullData.keepCode i = i) :
    FullData.keep ⟨i, hi⟩ = ⟨i, by omega⟩ := by
  apply Fin.ext
  exact hself

#print sig keepCode_eq_self_of_lt
#print sig keep_eq_self
assert_axioms_only keepCode_eq_self_of_lt
assert_axioms_only keep_eq_self

end Elkies28.RouteE
