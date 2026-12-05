import QuotientCircuit
import PackedCSR

namespace Elkies28.QuotientCircuit
open scoped BigOperators

/-- A duplicate-free sparse support is exactly the Boolean indicator row. -/
theorem sparseRow_apply_of_nodup {n : Nat} (cols : List Nat) (h : cols.Nodup)
    (j : Fin n) :
    sparseRow n cols j = if j.val ∈ cols then 1 else 0 := by
  induction cols with
  | nil => simp [sparseRow]
  | cons c cs ih =>
    have hnod : cs.Nodup := (List.nodup_cons.mp h).2
    simp only [sparseRow, List.map_cons, List.sum_cons] at ih ⊢
    by_cases hjc : (j : Nat) = c
    · subst c
      have hnot : (j : Nat) ∉ cs := (List.nodup_cons.mp h).1
      simp [columnVec, hnot, ih hnod]
    · by_cases hcn : c < n
      · have hjc' : j ≠ (⟨c, hcn⟩ : Fin n) := by
          intro he
          apply hjc
          exact congrArg Fin.val he
        by_cases hj : (j : Nat) ∈ cs <;>
          simp [columnVec, hjc, hjc', hcn, hj, ih hnod]
      · by_cases hj : (j : Nat) ∈ cs <;>
          simp [columnVec, hjc, hcn, hj, ih hnod]

/-- Row equality for a duplicate-free sparse support. -/
theorem row_eq_sparse_of_nodup {m n : Nat} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (i : Fin m) (cols : List Nat) (h : cols.Nodup)
    (hm : M.row i = fun j => if j.val ∈ cols then 1 else 0) :
    M.row i = sparseRow n cols := by
  rw [hm]
  funext j
  exact (sparseRow_apply_of_nodup cols h j).symm

/-- Exact parity row of a packed integer projection, in sparse-row form. -/
theorem project_row_eq_sparse {m n w : Nat} (colBase expBase : Nat)
    (rowCode : Nat → Nat) (keep : Fin n → Fin w) (inv : Nat → Nat)
    (i : Fin m) (hi : Function.Injective keep)
    (hu : PackedCSR.UniqueCols (PackedCSR.decode colBase expBase (rowCode i.val)))
    (hc : PackedCSR.covers keep inv (PackedCSR.decode colBase expBase (rowCode i.val)) = true) :
    ((PackedCSR.project colBase expBase rowCode keep).map (Int.castRingHom (ZMod 2))).row i =
      sparseRow n (PackedCSR.projectedCols inv (PackedCSR.decode colBase expBase (rowCode i.val))) := by
  apply row_eq_sparse_of_nodup _ _ _ (PackedCSR.nodup_projectedCols hu hc)
  exact PackedCSR.project_sparse_row colBase expBase rowCode keep inv i hi hu hc

/-- Removing a known pivot from the tail does not change its sparse row. -/
theorem sparseRow_cons_filter_ne {n : Nat} (cols : List Nat) (p : Nat)
    (h : cols.Nodup) (hp : p ∈ cols) :
    sparseRow n (p :: cols.filter (fun c => c != p)) = sparseRow n cols := by
  have hf : (cols.filter (fun c => c != p)).Nodup := h.filter _
  have hnp : p ∉ cols.filter (fun c => c != p) := by
    simp [List.mem_filter]
  have hc : (p :: cols.filter (fun c => c != p)).Nodup :=
    List.nodup_cons.mpr ⟨hnp, hf⟩
  funext j
  rw [sparseRow_apply_of_nodup _ hc j, sparseRow_apply_of_nodup _ h j]
  by_cases hjp : (j : Nat) = p
  · simp [List.mem_cons, hjp, hp]
  · simp [List.mem_cons, List.mem_filter, hjp]

end Elkies28.QuotientCircuit

#print axioms Elkies28.QuotientCircuit.sparseRow_apply_of_nodup
#print axioms Elkies28.QuotientCircuit.row_eq_sparse_of_nodup
#print axioms Elkies28.QuotientCircuit.project_row_eq_sparse
#print axioms Elkies28.QuotientCircuit.sparseRow_cons_filter_ne
