import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic

/-! Exact rank transport for column reordering and restriction of the signed data. -/

namespace Elkies28.Certificate

/-- Reindexing only the columns by a permutation does not change rank. Here `order` goes
from the new column index (the priority) to the original column index. -/
theorem rank_permute_columns {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (order : Fin n ≃ Fin n) : (M.submatrix id order).rank = M.rank :=
  Matrix.rank_submatrix M (Equiv.refl _) order

/-- Reduction modulo two commutes with the exact integer column projection. -/
theorem map_project_columns {m n k : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (keep : Fin k → Fin n) :
    (M.submatrix id keep).map (Int.castRingHom (ZMod 2)) =
      (M.map (Int.castRingHom (ZMod 2))).submatrix id keep := rfl

/-- A lower bound checked in permuted coordinates is one on the same unpermuted signed data. -/
theorem rank_lower_of_permuted {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (order : Fin n ≃ Fin n)
    (h : r ≤ ((M.submatrix id order).map (Int.castRingHom (ZMod 2))).rank) :
    r ≤ (M.map (Int.castRingHom (ZMod 2))).rank := by
  rw [map_project_columns, rank_permute_columns] at h
  exact h

/-- The rank of a column-restricted certificate also gives a lower bound on the original
matrix. Neither the projection nor the certificate claims that the restriction preserves
rank. -/
theorem rank_lower_of_projected {m n k r : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (keep : Fin k → Fin n)
    (h : r ≤ ((M.submatrix id keep).map (Int.castRingHom (ZMod 2))).rank) :
    r ≤ (M.map (Int.castRingHom (ZMod 2))).rank := by
  rw [map_project_columns] at h
  exact h.trans (Matrix.rank_submatrix_le _ id keep)

#print axioms rank_permute_columns
#print axioms map_project_columns
#print axioms rank_lower_of_permuted
#print axioms rank_lower_of_projected

end Elkies28.Certificate
