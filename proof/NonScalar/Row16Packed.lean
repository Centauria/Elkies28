import FullData.Matrix

/-!
# The signed nonzero entries of the packed CSR row 16

All indices in this file are zero-based retained-column indices.  The large
literal payload is consulted only by kernel reduction; no evaluator-backed
axiom is used.
-/

namespace K28NonScalar

open Elkies28.PackedCSR

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The sign-coded fields of the decoded original-CSR row 16.
A field `2*k` means `k`, and `2*k+1` means `-(k+1)`. -/
def row16Code : List Entry :=
  [(1, 21), (4, 2), (6, 7), (8, 5), (9, 3), (10, 5), (12, 5), (13, 3),
    (19, 2), (24, 2), (60, 2), (131, 2), (170, 2), (326, 2), (337, 2),
    (523, 2), (704, 2), (743, 2), (1614, 2), (4455, 2), (10860, 2),
    (16025, 2), (25010, 2)]

/-- The explicitly signed sparse retained row. -/
def row16Sparse : List (Fin 92638 × ℤ) :=
  [(1, -10), (4, 1), (6, -3), (8, -2), (9, -1), (10, -2), (12, -2),
    (13, -1), (19, 1), (24, 1), (60, 1), (131, 1), (170, 1), (326, 1),
    (337, 1), (523, 1), (704, 1), (743, 1), (1614, 1), (4455, 1),
    (10860, 1), (16025, 1), (25010, 1)]

/-- The actual packed literal at row 16 decodes to exactly the fields above. -/
theorem row16_decode :
    decode 131072 32 (FullData.rowCode 16) = row16Code := by
  decide +kernel

theorem row16Code_unique : UniqueCols row16Code := by
  decide +kernel

theorem row16Sparse_unique : (row16Sparse.map Prod.fst).Nodup := by
  decide +kernel

namespace Row16

/-- A sparse vector represented as a sum of single-coordinate vectors.  This
is definitionally the same construction as `K28NonScalar.sparseRow`, without
pulling the ideal-theoretic dependency chain into this literal certificate. -/
def sparseRow {n : ℕ} (xs : List (Fin n × ℤ)) : Fin n → ℤ :=
  (xs.map fun x => Pi.single x.1 x.2).sum

@[simp] theorem sparseRow_cons {n : ℕ} (x : Fin n × ℤ) (xs : List (Fin n × ℤ)) :
    sparseRow (x :: xs) = Pi.single x.1 x.2 + sparseRow xs := rfl

/-- Every code entry is covered by a retained column with the same integer
exponent.  The displayed entries all lie below the first discarded column,
so these are literal kernel checks of the projection map. -/
theorem exists_retained_of_row16Code {e : Entry} (he : e ∈ row16Code) :
    ∃ j : Fin 92638, (FullData.keep j).val = e.1 ∧
      (j, signed e.2) ∈ row16Sparse := by
  rcases e with ⟨c, f⟩
  refine ⟨⟨c % 92638, Nat.mod_lt _ (by decide)⟩, ?_⟩
  simp only [row16Code, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals decide +kernel

/-- Conversely, every displayed retained entry comes from a decoded code
entry.  This is also what excludes a discarded nonzero column. -/
theorem code_mem_at_keep_of_row16Sparse {j : Fin 92638}
    (hj : j ∈ row16Sparse.map Prod.fst) :
    (FullData.keep j).val ∈ row16Code.map Prod.fst := by
  simp only [row16Sparse, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  all_goals decide +kernel

@[simp] theorem sparseRow_apply_zero_of_notMem {n : ℕ}
    {xs : List (Fin n × ℤ)} {j : Fin n} (hj : j ∉ xs.map Prod.fst) :
    sparseRow xs j = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hj
    rw [sparseRow_cons, Pi.add_apply, ih hj.2]
    simp [hj.1]

@[simp] theorem sparseRow_apply_of_mem {n : ℕ} {xs : List (Fin n × ℤ)}
    (hu : (xs.map Prod.fst).Nodup) {e : Fin n × ℤ} (he : e ∈ xs) :
    sparseRow xs e.1 = e.2 := by
  induction xs with
  | nil => simp at he
  | cons a xs ih =>
    have ha : a.1 ∉ xs.map Prod.fst ∧ (xs.map Prod.fst).Nodup := List.nodup_cons.mp hu
    rcases List.mem_cons.mp he with rfl | he
    · rw [sparseRow_cons, Pi.add_apply, Pi.single_eq_same,
        sparseRow_apply_zero_of_notMem ha.1, add_zero]
    · rw [sparseRow_cons, Pi.add_apply, ih ha.2 he]
      have hne : a.1 ≠ e.1 := fun h =>
        ha.1 (List.mem_map.mpr ⟨e, he, h.symm⟩)
      simp [hne]

/-- The signed literal matrix row is exactly the displayed sparse vector. -/
theorem row16_A_eq_sparse : FullData.A.row 16 = sparseRow row16Sparse := by
  funext j
  change lookup (decode 131072 32 (FullData.rowCode 16)) (FullData.keep j).val =
    sparseRow row16Sparse j
  rw [row16_decode]
  by_cases hc : (FullData.keep j).val ∈ row16Code.map Prod.fst
  · obtain ⟨e, he, hcol⟩ := List.mem_map.mp hc
    obtain ⟨k, hkeep, hmem⟩ := exists_retained_of_row16Code he
    have hkj : k = j := FullData.keep_injective (Fin.ext (hkeep.trans hcol))
    subst k
    rw [← hcol, lookup_eq_signed_of_mem row16Code_unique he]
    exact (sparseRow_apply_of_mem row16Sparse_unique hmem).symm
  · rw [lookup_eq_zero_of_notMem hc, sparseRow_apply_zero_of_notMem]
    exact fun hj => hc (code_mem_at_keep_of_row16Sparse hj)

/-- Function-valued form for consumers using `FullData.A i` rather than
`FullData.A.row i`. -/
theorem row16_A : FullData.A 16 = sparseRow row16Sparse := row16_A_eq_sparse

#print axioms row16_decode
#print axioms row16_A_eq_sparse

end Row16
end K28NonScalar
