import QuotientCircuit
import RowSparse

namespace Elkies28.GenericQuotient

open scoped BigOperators
open Elkies28.QuotientCircuit

theorem rows_zero_of_not_mem (n : ℕ) (l : List ℕ)
    (j : Fin n) (h : j.val ∉ l) : sparseRow n l j = 0 := by
  induction l with
  | nil => simp [sparseRow, columnVec]
  | cons a as ih =>
      have hne : j.val ≠ a := by intro e; apply h; simp [e]
      have hnot : j.val ∉ as := by intro hm; apply h; simp [hm]
      simp only [sparseRow, List.map_cons, List.sum_cons]
      change columnVec n a j + sparseRow n as j = 0
      rw [ih hnot, add_zero]
      by_cases ha : a < n
      · have hne' : j ≠ (⟨a, ha⟩ : Fin n) := by
          intro he
          apply hne
          exact congrArg Fin.val he
        simp [columnVec, ha, hne']
      · simp [columnVec, ha]

theorem oddCols_nodup {es : List PackedCSR.Entry} (hu : PackedCSR.UniqueCols es) :
    (PackedCSR.oddCols es).Nodup := by
  induction es with
  | nil => simp [PackedCSR.oddCols]
  | cons e es ih =>
      have hu' := List.nodup_cons.mp hu
      rw [PackedCSR.oddCols]
      split <;> rename_i he
      · rw [List.nodup_cons]
        refine ⟨?_, ih hu'.2⟩
        intro hc
        obtain ⟨f, hf, hfc, _⟩ := PackedCSR.mem_oddCols_iff.mp hc
        apply hu'.1
        exact List.mem_map.mpr ⟨f, hf, hfc⟩
      · exact ih hu'.2

theorem nodup_projectedCols {n w : Nat} {keep : Fin n → Fin w} {inv : Nat → Nat}
    {es : List PackedCSR.Entry} (hi : Function.Injective keep)
    (hu : PackedCSR.UniqueCols es)
    (hc : PackedCSR.covers keep inv es = true) :
    (PackedCSR.projectedCols inv es).Nodup := by
  rw [PackedCSR.projectedCols]
  apply List.Nodup.map_on
  · intro a ha b hb hab
    obtain ⟨ja, hja, hka⟩ := PackedCSR.exists_keep_of_covers hc ha
    obtain ⟨jb, hjb, hkb⟩ := PackedCSR.exists_keep_of_covers hc hb
    have hjab : ja = jb := Fin.ext (hja.trans (hab.trans hjb.symm))
    subst jb
    exact hka.symm.trans hkb
  · exact oddCols_nodup hu

theorem support_lt {n w : Nat} {keep : Fin n → Fin w} {inv : Nat → Nat}
    {es : List PackedCSR.Entry}
    (hc : PackedCSR.covers keep inv es = true) {c : Nat}
    (h : c ∈ PackedCSR.projectedCols inv es) : c < n := by
  rw [PackedCSR.projectedCols] at h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  obtain ⟨j, hj, _⟩ := PackedCSR.exists_keep_of_covers hc ha
  rw [← hj]
  exact j.isLt

/-- The exact reduced CSR row equals the GF(2) XOR row of its mapped support.
This does not need a pivot or a separately supplied sparse support. -/
theorem reduced_csr_row_eq_support {m n w colBase expBase : Nat}
    (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (rowCode : Nat → Nat) (keep : Fin n → Fin w) (inv : Nat → Nat)
    (hi : Function.Injective keep)
    (hdef : M = (PackedCSR.project (m := m) colBase expBase rowCode keep).map
      (Int.castRingHom (ZMod 2)))
    (i : Fin m)
    (hrow : PackedCSR.rowOK w colBase expBase (rowCode i.val) = true)
    (hc : PackedCSR.covers keep inv
      (PackedCSR.decode colBase expBase (rowCode i.val)) = true) :
    M.row i = sparseRow n (PackedCSR.projectedCols inv
      (PackedCSR.decode colBase expBase (rowCode i.val))) := by
  subst M
  exact row_eq_sparse_of_nodup _ i _
    (nodup_projectedCols hi (PackedCSR.rowOK_unique hrow) hc)
    (PackedCSR.project_sparse_row colBase expBase rowCode keep inv i hi
      (PackedCSR.rowOK_unique hrow) hc)

end Elkies28.GenericQuotient
