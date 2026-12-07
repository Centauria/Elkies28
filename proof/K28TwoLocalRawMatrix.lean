import K28TwoLocalScan

namespace Elkies28.K28TwoLocal
open Elkies28.PackedCSR

/-- The integer entry of a packed zero/one vector at an original column index. -/
def rawBit (bits col : Nat) : ℤ := cond (bits.testBit col) 1 0

private lemma foldl_dot_eq_sum (es : List Entry) (bits : Nat) (z : ℤ) :
    es.foldl (fun z e => z + signed e.2 * rawBit bits e.1) z =
      z + (es.map (fun e => signed e.2 * rawBit bits e.1)).sum := by
  induction es generalizing z with
  | nil => simp
  | cons e es ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      abel

lemma rawDot_eq_list_sum (code bits : Nat) :
    rawDot code bits = ((decode 131072 32 code).map
      (fun e : Entry => signed e.2 * rawBit bits e.1)).sum := by
  unfold rawDot
  exact (foldl_dot_eq_sum (decode 131072 32 code) bits 0).trans (by simp)

/-- Reindex a signed decoded-row dot product as a sum over all finitely many columns. -/
lemma rawDot_eq_fin_sum (w code bits : Nat)
    (hu : UniqueCols (decode 131072 32 code))
    (hcol : ∀ e ∈ decode 131072 32 code, e.1 < w) :
    rawDot code bits =
      ∑ j : Fin w, lookup (decode 131072 32 code) j.val * rawBit bits j.val := by
  let es := decode 131072 32 code
  let cols := es.map Prod.fst
  let term := fun c => lookup es c * rawBit bits c
  have he (e : Entry) (he : e ∈ es) :
      signed e.2 * rawBit bits e.1 = term e.1 := by
    unfold term
    rw [lookup_eq_signed_of_mem hu he]
  have hsum : (es.map (fun e => signed e.2 * rawBit bits e.1)).sum =
      (cols.map term).sum := by
    unfold cols
    rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left he)
  have hsubset : cols.toFinset ⊆ Finset.range w := by
    intro c hc
    rw [List.mem_toFinset] at hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    exact Finset.mem_range.mpr (hcol e he)
  have hout : ∀ c ∈ Finset.range w, c ∉ cols.toFinset → term c = 0 := by
    intro c _ hc
    unfold term
    rw [lookup_eq_zero_of_notMem]
    · simp
    · intro hm
      apply hc
      exact List.mem_toFinset.mpr hm
  change rawDot code bits = ∑ j : Fin w, term j.val
  calc
    rawDot code bits = (es.map (fun e => signed e.2 * rawBit bits e.1)).sum :=
      rawDot_eq_list_sum code bits
    _ = (cols.map term).sum := hsum
    _ = cols.toFinset.sum term := (List.sum_toFinset term hu).symm
    _ = (Finset.range w).sum term := Finset.sum_subset hsubset hout
    _ = ∑ j : Fin w, term j.val := (Fin.sum_univ_eq_sum_range term w).symm

/-- One binary vector as an actual function on the original column type. -/
def rawKernelEntry (t : Fin 20) (j : Fin 92945) : ℤ := rawBit (kernelBits t) j.val

lemma rawDot_eq_matrix_row_dot_of_rowOK (r : Fin 149155) (t : Fin 20)
    (hrow : PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r.val) = true) :
    rawDot (FullData.rowCode r.val) (kernelBits t) =
      ∑ j : Fin 92945,
        (PackedCSR.raw 131072 32 FullData.rowCode) r j * rawKernelEntry t j := by
  apply rawDot_eq_fin_sum 92945 (FullData.rowCode r.val) (kernelBits t)
    (PackedCSR.rowOK_unique hrow)
  · intro e he
    simp only [PackedCSR.rowOK, Bool.and_eq_true] at hrow
    exact (of_decide_eq_true (List.all_eq_true.mp hrow.1.1.2 e he)).1

#print sig rawDot_eq_fin_sum
#print sig rawDot_eq_matrix_row_dot_of_rowOK

end Elkies28.K28TwoLocal
