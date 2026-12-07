import K28TwoLocalJoin
import K28RowOKJoin
import K28TwoLocalRawOdd
import K28TwoLocalRawMatrix
import K28TwoLocalSupportJoin

namespace Elkies28.K28TwoLocal
open Elkies28.PackedCSR

/-- The packed binary vectors viewed on the actual 92638 retained coordinates. -/
def retainedKernelEntry (t : Fin 20) (j : Fin 92638) : ℤ :=
  rawKernelEntry t (FullData.keep j)

/-- A set bit outside the image of keep is impossible, so the corresponding entry vanishes. -/
lemma rawKernelEntry_eq_zero_of_not_mem_range (t : Fin 20) (c : Fin 92945)
    (hc : c ∉ Set.range FullData.keep) : rawKernelEntry t c = 0 := by
  by_cases hb : (kernelBits t).testBit c.val = true
  · exfalso
    apply hc
    have ha := allowed_of_kernelBit (c := c) (t := t) hb
    obtain ⟨j, hj⟩ := exists_keep_of_allowed c.isLt ha
    exact ⟨j, Fin.ext hj⟩
  · simp [rawKernelEntry, rawBit, hb]

/-- Reindex any matrix-row product with the packed vectors from raw to retained coordinates.
No assertion about dropped signed entries is needed: the binary entries themselves vanish outside keep. -/
lemma raw_row_dot_eq_retained (r : Fin 149155) (t : Fin 20) :
    (∑ c : Fin 92945,
      (PackedCSR.raw 131072 32 FullData.rowCode) r c * rawKernelEntry t c) =
    ∑ j : Fin 92638, FullData.A r j * retainedKernelEntry t j := by
  classical
  let f : Fin 92945 → ℤ := fun c =>
    (PackedCSR.raw 131072 32 FullData.rowCode) r c * rawKernelEntry t c
  let p : Fin 92945 → Prop := fun c => c ∈ Set.range FullData.keep
  have hout : ∀ c, ¬p c → f c = 0 := by
    intro c hc
    unfold f
    rw [rawKernelEntry_eq_zero_of_not_mem_range t c hc]
    simp
  have hsum : (∑ c, f c) = ∑ c, if p c then f c else 0 := by
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : p c <;> simp [hc, hout]
  rw [hsum, ← Finset.sum_filter]
  rw [Finset.sum_subtype (p := p) (Finset.univ.filter p) (by intro x; simp [p]) f]
  symm
  apply Fintype.sum_equiv (Equiv.ofInjective FullData.keep FullData.keep_injective)
  intro j
  rfl

/-- Exact signed/matrix form of the efficient packed raw dot product on actual FullData.A. -/
theorem rawDot_eq_fullData_row_dot (r : Fin 149155) (t : Fin 20) :
    rawDot (FullData.rowCode r.val) (kernelBits t) =
      ∑ j : Fin 92638, FullData.A r j * retainedKernelEntry t j := by
  rw [rawDot_eq_matrix_row_dot_of_rowOK r t (allRowOK r)]
  exact raw_row_dot_eq_retained r t

/-- Every actual retained signed CSR row times every one of the twenty vectors is even in Z. -/
theorem fullData_AN_entry_even (r : Fin 149155) (t : Fin 20) :
    Even (∑ j : Fin 92638, FullData.A r j * retainedKernelEntry t j) := by
  rw [← rawDot_eq_fullData_row_dot]
  exact even_rawDot_of_rawOdd_eq_false (allEven_rawOdd r t)

/-- The same product is twice its exact integer half as computed by rawHalfDot. -/
theorem fullData_AN_entry_eq_two_mul_half (r : Fin 149155) (t : Fin 20) :
    (∑ j : Fin 92638, FullData.A r j * retainedKernelEntry t j) =
      2 * rawHalfDot (FullData.rowCode r.val) (kernelBits t) := by
  rw [← rawDot_eq_fullData_row_dot]
  exact rawDot_eq_two_mul_rawHalfDot (allEven_rawOdd r t)

#print sig rawDot_eq_fullData_row_dot
#print sig fullData_AN_entry_even
#print sig fullData_AN_entry_eq_two_mul_half
#print sig minor_mul_inv_checked
#print axioms rawDot_eq_fullData_row_dot
#print axioms fullData_AN_entry_even
#print axioms fullData_AN_entry_eq_two_mul_half
#print axioms minor_mul_inv_checked

end Elkies28.K28TwoLocal
