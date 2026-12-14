import K28RowSixteenNorm

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.RawArithmetic

noncomputable section

open Elkies28.K28RowSixteen Elkies28.K28PrimeThree

/-- Norm polynomial of the integral scaling `a*c1-b*k-b*theta`. -/
def rawLinearNorm (s b : ℤ) : ℤ :=
  s ^ 3 + K28Cubic.cubA * s * b ^ 2 + K28Cubic.cubC * b ^ 3

private abbrev t : K28Cubic.K := AdjoinRoot.root K28Cubic.hQ

private lemma mul_basis_zero (s b : ℚ) :
    ((s : K28Cubic.K) - (b : K28Cubic.K) * t) * cubicBasis 0 =
      s • cubicBasis 0 - b • cubicBasis 1 := by
  simp [cubicBasis_apply, Algebra.smul_def]

private lemma mul_basis_one (s b : ℚ) :
    ((s : K28Cubic.K) - (b : K28Cubic.K) * t) * cubicBasis 1 =
      s • cubicBasis 1 - b • cubicBasis 2 := by
  simp [cubicBasis_apply, Algebra.smul_def]
  ring

private lemma mul_basis_two (s b : ℚ) :
    ((s : K28Cubic.K) - (b : K28Cubic.K) * t) * cubicBasis 2 =
      (b * K28Cubic.cubC) • cubicBasis 0 + (b * K28Cubic.cubA) • cubicBasis 1 +
        s • cubicBasis 2 := by
  simp [cubicBasis_apply, Algebra.smul_def]
  linear_combination -(b : K28Cubic.K) * root_cubic

private lemma mul_matrix (s b : ℚ) :
    Algebra.leftMulMatrix cubicBasis ((s : K28Cubic.K) - (b : K28Cubic.K) * t) =
      !![s, 0, b * K28Cubic.cubC; -b, s, b * K28Cubic.cubA; 0, -b, s] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Algebra.leftMulMatrix_eq_repr_mul, mul_basis_zero, mul_basis_one, mul_basis_two]

/-- Exact integer norm of an arbitrary integral linear expression `s-b*theta`. -/
theorem norm_sub_mul (s b : ℤ) :
    Algebra.norm ℤ ((s : 𝓞 K28Cubic.K) - (b : 𝓞 K28Cubic.K) * theta) =
      rawLinearNorm s b := by
  rw [Algebra.norm_eq_iff ℤ (Sₘ := K28Cubic.K) (Rₘ := ℚ) le_rfl]
  change Algebra.norm ℚ (((s : 𝓞 K28Cubic.K) - (b : 𝓞 K28Cubic.K) * theta :
    𝓞 K28Cubic.K) : K28Cubic.K) = ((rawLinearNorm s b : ℤ) : ℚ)
  simp only [map_sub, map_mul, map_intCast, theta_coe]
  push_cast
  have hm := mul_matrix (s : ℚ) (b : ℚ)
  simp only [Rat.cast_intCast] at hm
  rw [Algebra.norm_eq_matrix_det cubicBasis, hm, Matrix.det_fin_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val', Matrix.of_apply, rawLinearNorm]
  push_cast
  ring

/-- Exact integer norm of the integral scaling of any raw relation element. -/
theorem norm_scaledRaw (a b : ℤ) :
    Algebra.norm ℤ (scaledRaw a b) = rawLinearNorm (a * K28Cubic.c1 - b * K28Cubic.k) b := by
  simpa only [scaledRaw] using norm_sub_mul (a * K28Cubic.c1 - b * K28Cubic.k) b

end
end Elkies28.NonScalar.RawArithmetic
