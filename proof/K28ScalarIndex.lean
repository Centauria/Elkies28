import K28ScalarCSR

/-! Canonical finite indices for the scalar certificate assembly. -/

namespace Elkies28.K28ScalarIndex

/-- Map a natural row label into the actual row index type. -/
def rowFin (n : ℕ) : Fin 149155 := ⟨n % 149155, Nat.mod_lt _ (by decide)⟩

@[simp] theorem rowFin_val (n : ℕ) : (rowFin n).val = n % 149155 := rfl

theorem rowFin_of_lt {n : ℕ} (h : n < 149155) : rowFin n = ⟨n, h⟩ := by
  apply Fin.ext
  simp [rowFin, Nat.mod_eq_of_lt h]

end Elkies28.K28ScalarIndex
