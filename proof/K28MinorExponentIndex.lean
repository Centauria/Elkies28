import K28SelectedRowLattice

/-! # Minor divisibility from an integral row relation

For selected rows `B`, a relation `c ᵥ* B = d • a` gives literal divisibility
after multiplying by `B.adjugate`: `d` divides `B.det * c k` for every `k`.
Thus `d ∣ B.det` follows when the coefficient vector is coprime to `d`, in
particular when one coefficient is a unit or the relation is primitive.
There is deliberately no assumption that `B.det ≠ 0`. -/

namespace Elkies28.K28MinorExponentIndex

open scoped Matrix BigOperators
open K28SelectedRowLattice

/-- Multiplying a row relation by the adjugate makes its denominator divide
the determinant times every coefficient.  This does not need nonzero
coefficients or a nonzero determinant. -/
theorem dvd_det_mul_coeff_of_vecMul_eq {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℤ) (a c : n → ℤ) (d : ℤ)
    (hrel : c ᵥ* B = d • a) (k : n) : d ∣ B.det * c k := by
  have h := congrArg (fun v : n → ℤ => v ᵥ* B.adjugate) hrel
  have h' : d • (a ᵥ* B.adjugate) = B.det • c := by
    simpa only [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul,
      Matrix.vecMul_one, Matrix.smul_vecMul] using h.symm
  refine ⟨(a ᵥ* B.adjugate) k, ?_⟩
  simpa [mul_comm] using (congrFun h' k).symm

/-- A coefficient coprime to the denominator cancels from the adjugate
identity, yielding `d ∣ B.det` even when `B.det = 0`. -/
theorem integer_dvd_det_of_vecMul_eq_of_coprime {n : Type*} [Fintype n]
    [DecidableEq n] (B : Matrix n n ℤ) (a c : n → ℤ) (d : ℤ)
    (hrel : c ᵥ* B = d • a) (k : n) (hcoprime : IsCoprime d (c k)) :
    d ∣ B.det := by
  exact hcoprime.dvd_of_dvd_mul_right (dvd_det_mul_coeff_of_vecMul_eq B a c d hrel k)

/-- Primitivity of the entire coefficient vector is sufficient: Bezout gives
`1` as a linear combination of its entries, and every entry times the
determinant is divisible by `d`. -/
theorem integer_dvd_det_of_vecMul_eq_of_gcd_eq_one {n : Type*} [Fintype n]
    [DecidableEq n] (B : Matrix n n ℤ) (a c : n → ℤ) (d : ℤ)
    (hrel : c ᵥ* B = d • a)
    (hprimitive : Finset.univ.gcd c = 1) : d ∣ B.det := by
  obtain ⟨g, hg⟩ := Finset.gcd_eq_sum_mul Finset.univ c
  rw [hprimitive, Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => mul_comm (c i) (g i))] at hg
  conv_rhs => rw [← one_mul B.det, hg]
  rw [Finset.sum_mul]
  apply Finset.dvd_sum
  intro i _
  simpa only [mul_assoc, mul_left_comm, mul_comm] using
    (dvd_det_mul_coeff_of_vecMul_eq B a c d hrel i).mul_left (g i)

/-- The K28 selected-row form, with the selected rows hidden in `selectedMatrix`.
The sum is the coefficient-encoded row-vector relation `c ᵥ* selectedMatrix s`. -/
theorem integer_dvd_selected_det_of_row_combination_of_coprime
    (s : Fin 92638 → Fin 149155) (r : Fin 149155)
    (d : ℤ) (c : Fin 92638 → ℤ)
    (hrel : (∑ i, c i • FullData.A (s i)) = d • FullData.A r)
    (k : Fin 92638) (hcoprime : IsCoprime d (c k)) :
    d ∣ (selectedMatrix s).det := by
  apply integer_dvd_det_of_vecMul_eq_of_coprime (selectedMatrix s)
    (FullData.A r) c d _ k hcoprime
  ext j
  simpa only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, selectedMatrix] using congrFun hrel j

/-- Primitive selected-row relation: the determinant is an integral multiple
of the relative denominator without any determinant-nonzero hypothesis. -/
theorem integer_dvd_selected_det_of_row_combination
    (s : Fin 92638 → Fin 149155) (r : Fin 149155)
    (d : ℤ) (c : Fin 92638 → ℤ)
    (hrel : (∑ i, c i • FullData.A (s i)) = d • FullData.A r)
    (hprimitive : Finset.univ.gcd c = 1) :
    d ∣ (selectedMatrix s).det := by
  apply integer_dvd_det_of_vecMul_eq_of_gcd_eq_one (selectedMatrix s)
    (FullData.A r) c d _ hprimitive
  ext j
  simpa only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, selectedMatrix] using congrFun hrel j

assert_axioms_only dvd_det_mul_coeff_of_vecMul_eq
  integer_dvd_det_of_vecMul_eq_of_coprime
  integer_dvd_det_of_vecMul_eq_of_gcd_eq_one
  integer_dvd_selected_det_of_row_combination_of_coprime
  integer_dvd_selected_det_of_row_combination

end Elkies28.K28MinorExponentIndex
