import K28KummerWitnessData
import K28PrimeThree

/-! Exact absolute norms of the integral relation factors. These are the
integers whose factorizations a global parity certificate has to account for,
including the contribution from the normalization by `c1`. -/

open Polynomial NumberField

namespace Elkies28.K28LinearFactorNorm

open K28PrimeThree K28KummerWitnessData

/-- The norm polynomial for `s - b * θ`, with integer coefficients. -/
def linearNorm (s b : ℤ) : ℤ :=
  s ^ 3 + K28Cubic.cubA * s * b ^ 2 + K28Cubic.cubC * b ^ 3

/-- The computable norm of the relation factor as stored in the witness lists. -/
def factorNorm (a : ℤ) (n : ℕ) : ℕ :=
  (linearNorm (a * K28Cubic.c1 - ((n : ℤ) + 1) * K28Cubic.k) ((n : ℤ) + 1)).natAbs

noncomputable section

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

/-- The formula is the determinant in the actual power basis of the K28 field. -/
theorem norm_sub_mul_theta (s b : ℤ) :
    Algebra.norm ℤ ((s : 𝓞 K28Cubic.K) - (b : 𝓞 K28Cubic.K) * theta) =
      linearNorm s b := by
  rw [Algebra.norm_eq_iff ℤ (Sₘ := K28Cubic.K) (Rₘ := ℚ) le_rfl]
  change Algebra.norm ℚ (((s : 𝓞 K28Cubic.K) - (b : 𝓞 K28Cubic.K) * theta :
    𝓞 K28Cubic.K) : K28Cubic.K) = ((linearNorm s b : ℤ) : ℚ)
  simp only [map_sub, map_mul, map_intCast, theta_coe]
  push_cast
  have hm := mul_matrix (s : ℚ) (b : ℚ)
  simp only [Rat.cast_intCast] at hm
  rw [Algebra.norm_eq_matrix_det cubicBasis, hm, Matrix.det_fin_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val', Matrix.of_apply, linearNorm]
  push_cast
  ring

/-- The stored factor and the literal integral linear expression are the same
in the maximal order, not merely in a surrogate polynomial ring. -/
theorem integralFactor_eq_sub_mul (a : ℤ) (n : ℕ) :
    integralFactor a n =
      ((a * K28Cubic.c1 - ((n : ℤ) + 1) * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K) -
        (((n : ℤ) + 1 : ℤ) : 𝓞 K28Cubic.K) * theta := by
  apply RingOfIntegers.ext
  rw [coe_integralFactor_value]
  change _ = (algebraMap (𝓞 K28Cubic.K) K28Cubic.K) _
  simp only [map_sub, map_mul, map_intCast]
  rfl

/-- Every prime divisor of this principal ideal is accounted for by its absolute
norm; this equality supplies the exact arithmetic side of such a check. -/
theorem absNorm_span_integralFactor (a : ℤ) (n : ℕ) :
    (Ideal.span ({integralFactor a n} : Set (𝓞 K28Cubic.K))).absNorm = factorNorm a n := by
  rw [Ideal.absNorm_span_singleton, integralFactor_eq_sub_mul, norm_sub_mul_theta]
  rfl

end

#print sig absNorm_span_integralFactor
#print axioms absNorm_span_integralFactor

end Elkies28.K28LinearFactorNorm
