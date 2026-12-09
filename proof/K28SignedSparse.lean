import FullData.Matrix
import K28Audit.AxiomCheck

/-! Sparse export of the literal **signed** relation rows. The filter uses
both directions of the actual projection; even signed entries are not lost.
Reading each value via first-match lookup matches the matrix definition. -/

namespace Elkies28.K28SignedSparse

open Elkies28.PackedCSR

private def projectedEntry (es : List Entry) (e : Entry) : Option (Nat × ℤ) :=
  let j := FullData.invCode e.1
  let v := lookup es e.1
  if j < 92638 ∧ FullData.keepCode j = e.1 ∧ v ≠ 0 then some (j, v) else none

/-- Zero-based retained column indices and their literal signed coefficients. -/
def entries (i : Nat) : List (Nat × ℤ) :=
  let es := decode 131072 32 (FullData.rowCode i)
  es.filterMap (projectedEntry es)

/-- Lists exactly the nonzero entries of the signed row, including even ones.
In particular every exported index is in bounds. -/
theorem mem_entries_iff (i : Fin 149155) (j : Nat) (v : ℤ) :
    (j, v) ∈ entries i.val ↔ ∃ hj : j < 92638, FullData.A i ⟨j, hj⟩ = v ∧ v ≠ 0 := by
  let es := decode 131072 32 (FullData.rowCode i.val)
  change (j, v) ∈ es.filterMap (projectedEntry es) ↔ _
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, _, he⟩
    simp only [projectedEntry] at he
    split at he
    · rename_i h
      injection he with heq
      cases heq
      refine ⟨h.1, ?_, h.2.2⟩
      change lookup es (FullData.keepCode (FullData.invCode e.1)) = _
      rw [h.2.1]
    · contradiction
  · rintro ⟨hj, hv, hn⟩
    let k : Fin 92638 := ⟨j, hj⟩
    have hmem : (FullData.keep k).val ∈ es.map Prod.fst := by
      by_contra h
      apply hn
      rw [← hv]
      exact lookup_eq_zero_of_notMem h
    obtain ⟨e, he, hk⟩ := List.mem_map.mp hmem
    refine ⟨e, he, ?_⟩
    have hh : FullData.invCode e.1 = j := by
      rw [hk, FullData.inv_keep]
    have hc : FullData.keepCode j = e.1 := hk.symm
    have hval : lookup es (FullData.keep k).val = v := hv
    have hval' : lookup es e.1 = v := hk ▸ hval
    simp [projectedEntry, hh, hj, hc, hval', hn]

end Elkies28.K28SignedSparse

#print sig Elkies28.K28SignedSparse.entries
#print sig Elkies28.K28SignedSparse.mem_entries_iff
#print axioms Elkies28.K28SignedSparse.entries
#print axioms Elkies28.K28SignedSparse.mem_entries_iff
assert_axioms_only Elkies28.K28SignedSparse.entries Elkies28.K28SignedSparse.mem_entries_iff
