import RankCert2

/-!
# Sparse literal row certificates

A list of literal `(leadingColumn, support)` pairs certifies a matrix-rank lower
bound. Only adjacent leading columns are compared by the `SortedLT` decider;
all column checks are linear in the stored support, not in the ambient width.
The matrix itself is a parameter: `hM` is the exact payload-binding interface.
-/
namespace Elkies28.SparseRowCert

open Elkies28.RankCert2

/-- A sparse support read as a characteristic vector over `GF(2)`. -/
def supportVec (n : ℕ) (l : List ℕ) : Fin n → ZMod 2 :=
  fun j => if j.val ∈ l then 1 else 0

/-- Soundness of a finite sparse row certificate with strictly increasing leads. -/
theorem rank_ge_of_sparse_rows {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (data : List (ℕ × List ℕ)) (ρ : Fin data.length → Fin m)
    (hM : ∀ i, M.row (ρ i) = supportVec n (data.get i).2)
    (hsorted : (data.map Prod.fst).SortedLT)
    (hmin : data.Forall (fun row => List.Forall (fun c => row.1 ≤ c) row.2))
    (hpivot : data.Forall (fun row => row.1 ∈ row.2))
    (hlt : data.Forall (fun row => row.1 < n)) :
    data.length ≤ M.rank := by
  have hlt_get : ∀ i : Fin data.length, (data.get i).1 < n :=
    fun i => List.forall_iff_forall_mem.mp hlt (data.get i) (List.get_mem data i)
  let π : Fin data.length → Fin n := fun i => ⟨(data.get i).1, hlt_get i⟩
  have hinj : Function.Injective π := by
    intro i j hij
    let i' : Fin (data.map Prod.fst).length := Fin.cast (by simp) i
    let j' : Fin (data.map Prod.fst).length := Fin.cast (by simp) j
    have hval : (data.get i).1 = (data.get j).1 := congrArg Fin.val hij
    have heq : (data.map Prod.fst).get i' = (data.map Prod.fst).get j' := by
      simpa [i', j'] using hval
    have heq' := hsorted.strictMono_get.injective heq
    apply Fin.ext
    exact congrArg (fun k : Fin (data.map Prod.fst).length => k.val) heq'
  refine rank_ge_of_row_cert M ρ π hinj ?_ ?_
  · intro i j hj
    change M.row (ρ i) j = 0
    rw [hM i]
    change j.val < (data.get i).1 at hj
    have hnot : j.val ∉ (data.get i).2 := by
      intro hc
      have hm := List.forall_iff_forall_mem.mp hmin (data.get i) (List.get_mem data i)
      have hle := List.forall_iff_forall_mem.mp hm j.val hc
      exact (Nat.not_lt_of_ge hle) hj
    unfold supportVec
    rw [if_neg hnot]
  · intro i
    change M.row (ρ i) (π i) ≠ 0
    rw [hM i]
    have hp := List.forall_iff_forall_mem.mp hpivot (data.get i) (List.get_mem data i)
    simp only [List.get_eq_getElem] at hp
    unfold supportVec
    change (if (data.get i).1 ∈ (data.get i).2 then (1 : ZMod 2) else 0) ≠ 0
    simp only [List.get_eq_getElem]
    rw [if_pos hp]
    simp

end Elkies28.SparseRowCert

#print axioms Elkies28.SparseRowCert.rank_ge_of_sparse_rows
