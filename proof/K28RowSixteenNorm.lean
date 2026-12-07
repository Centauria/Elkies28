import K28RowSixteen

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28RowSixteen

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28ScalarRelations

lemma subRoot_mul_basis_zero (a : ℚ) :
    ((a : K28Cubic.K) - AdjoinRoot.root K28Cubic.hQ) * cubicBasis 0 =
      a • cubicBasis 0 + (-1 : ℚ) • cubicBasis 1 := by
  simp [cubicBasis_apply, Algebra.smul_def]
  ring

lemma subRoot_mul_basis_one (a : ℚ) :
    ((a : K28Cubic.K) - AdjoinRoot.root K28Cubic.hQ) * cubicBasis 1 =
      a • cubicBasis 1 + (-1 : ℚ) • cubicBasis 2 := by
  simp [cubicBasis_apply, Algebra.smul_def]
  ring

lemma subRoot_mul_basis_two (a : ℚ) :
    ((a : K28Cubic.K) - AdjoinRoot.root K28Cubic.hQ) * cubicBasis 2 =
      (K28Cubic.cubC : ℚ) • cubicBasis 0 + (K28Cubic.cubA : ℚ) • cubicBasis 1 +
        a • cubicBasis 2 := by
  simp [cubicBasis_apply, Algebra.smul_def]
  linear_combination -root_cubic

lemma leftMulMatrix_subRoot (a : ℚ) :
    Algebra.leftMulMatrix cubicBasis
      ((a : K28Cubic.K) - AdjoinRoot.root K28Cubic.hQ) =
        !![a, 0, (K28Cubic.cubC : ℚ);
          -1, a, (K28Cubic.cubA : ℚ);
          0, -1, a] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Algebra.leftMulMatrix_eq_repr_mul, subRoot_mul_basis_zero,
      subRoot_mul_basis_one, subRoot_mul_basis_two]

theorem norm_subRoot_rat (a : ℚ) :
    Algebra.norm ℚ ((a : K28Cubic.K) - AdjoinRoot.root K28Cubic.hQ) =
      a ^ 3 + (K28Cubic.cubA : ℚ) * a + (K28Cubic.cubC : ℚ) := by
  rw [Algebra.norm_eq_matrix_det cubicBasis, leftMulMatrix_subRoot,
    Matrix.det_fin_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val', Matrix.of_apply]
  push_cast
  ring

/-- The exact absolute norm of the scaled nonscalar row-16 element. -/
def row16Norm : ℤ := row16Constant ^ 3 + K28Cubic.cubA * row16Constant + K28Cubic.cubC

theorem norm_row16 : Algebra.norm ℤ row16 = row16Norm := by
  rw [Algebra.norm_eq_iff ℤ (Sₘ := K28Cubic.K) (Rₘ := ℚ) le_rfl]
  change Algebra.norm ℚ
    ((row16Constant : K28Cubic.K) - AdjoinRoot.root K28Cubic.hQ) =
      ((row16Norm : ℤ) : ℚ)
  rw [show (row16Constant : K28Cubic.K) = ((row16Constant : ℚ) : K28Cubic.K) by norm_cast]
  rw [norm_subRoot_rat]
  norm_cast

lemma absNorm_prime9 : prime9.1.absNorm = 41 := by
  letI : prime9.1.LiesOver (Ideal.span {(41 : ℤ)}) := prime9.2.2
  have h := Ideal.pow_inertiaDeg (41 : ℕ) prime9.1
  rw [prime9_inertia, pow_one] at h
  exact h.symm

/-- The row-16 element is not in the square of `prime9`.  Together with
`row16_mem_prime9`, this proves exact order one, hence the literal coefficient
one at raw column `41 r21`. -/
theorem row16_not_mem_prime9_sq : row16 ∉ prime9.1 ^ 2 := by
  intro h
  have hd := Ideal.absNorm_dvd_norm_of_mem h
  rw [norm_row16] at hd
  have hn : ((41 ^ 2 : ℕ) : ℤ) ∣ row16Norm := by
    simpa only [map_pow, absNorm_prime9, Nat.cast_pow] using hd
  norm_num [row16Norm, row16Constant, K28Cubic.cubA, K28Cubic.cubC] at hn

/-- Exact ideal-divisibility form of order one at the prime for raw root 21. -/
theorem prime9_exact_order_row16 :
    prime9.1 ∣ Ideal.span {row16} ∧ ¬ prime9.1 ^ 2 ∣ Ideal.span {row16} := by
  simp only [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact ⟨row16_mem_prime9, row16_not_mem_prime9_sq⟩

#print axioms Elkies28.K28RowSixteen.norm_row16
#print axioms Elkies28.K28RowSixteen.absNorm_prime9
#print axioms Elkies28.K28RowSixteen.row16_not_mem_prime9_sq
#print axioms Elkies28.K28RowSixteen.prime9_exact_order_row16

end
end Elkies28.K28RowSixteen
