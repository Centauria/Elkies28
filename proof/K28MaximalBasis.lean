import K28MaximalOrder

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module

set_option maxRecDepth 8000

namespace Elkies28.K28MaximalOrder

noncomputable section

open Elkies28.K28IndexCertificate

/-- The upper-triangular coordinate change from `1, alpha, alpha^2` to
`1, alpha, eta`. -/
noncomputable def basisChange : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 0, (etaD : ℚ) / (K28Cubic.c1 : ℚ);
    0, 1, -(etaK : ℚ) / (K28Cubic.c1 : ℚ);
    0, 0, 1 / (K28Cubic.c1 : ℚ)]

theorem basisChange_det : basisChange.det = 1 / (K28Cubic.c1 : ℚ) := by
  rw [basisChange, Matrix.det_fin_three]
  norm_num

theorem basisChange_isUnit : IsUnit basisChange.det := by
  rw [basisChange_det, isUnit_iff_ne_zero]
  norm_num [K28Cubic.c1]

/-- The explicit candidate integral basis of the genuine K28 field. -/
noncomputable def maximalBasis : Module.Basis (Fin 3) ℚ K28Cubic.K :=
  cubicBasis.map (basisChange.toLinearEquiv cubicBasis basisChange_isUnit)

theorem maximalBasis_zero : maximalBasis 0 = 1 := by
  change (Matrix.toLin cubicBasis cubicBasis basisChange) (cubicBasis 0) = 1
  rw [Matrix.toLin_self]
  simp [basisChange, Fin.sum_univ_three, cubicBasis_apply, Algebra.smul_def]

theorem maximalBasis_one : maximalBasis 1 = alpha := by
  change (Matrix.toLin cubicBasis cubicBasis basisChange) (cubicBasis 1) = alpha
  rw [Matrix.toLin_self]
  simp [basisChange, Fin.sum_univ_three, cubicBasis_apply, Algebra.smul_def]

theorem maximalBasis_two : maximalBasis 2 = eta := by
  change (Matrix.toLin cubicBasis cubicBasis basisChange) (cubicBasis 2) = eta
  rw [Matrix.toLin_self]
  simp [basisChange, Fin.sum_univ_three, cubicBasis_apply, eta, alpha, Algebra.smul_def]
  field_simp
  ring

theorem cubic_toMatrix_maximalBasis : cubicBasis.toMatrix maximalBasis = basisChange := by
  unfold Basis.toMatrix
  simp only [maximalBasis, Basis.map_apply]
  ext i j
  rw [Matrix.toLinearEquiv_apply]
  simpa only [LinearMap.toMatrix_apply] using congrFun (congrFun
    (LinearMap.toMatrix_toLin cubicBasis cubicBasis basisChange) i) j

theorem discr_cubicBasis :
    Algebra.discr ℚ cubicBasis = ((K28Cubic.c1 ^ 2 * K28Cubic.Dfield : ℤ) : ℚ) := by
  rw [cubicBasis, Basis.coe_reindex, Algebra.discr_reindex, discr_thetaRatPB,
    K28Cubic.discr_h]

/-- The candidate basis has exactly the externally named discriminant. -/
theorem discr_maximalBasis :
    Algebra.discr ℚ maximalBasis = (K28Cubic.Dfield : ℚ) := by
  calc
    Algebra.discr ℚ maximalBasis =
        (cubicBasis.toMatrix maximalBasis).det ^ 2 * Algebra.discr ℚ cubicBasis := by
      nth_rw 1 [← cubicBasis.toMatrix_map_vecMul maximalBasis]
      rw [Algebra.discr_of_matrix_vecMul]
    _ = (K28Cubic.Dfield : ℚ) := by
      rw [cubic_toMatrix_maximalBasis, basisChange_det, discr_cubicBasis]
      push_cast
      field_simp [show (K28Cubic.c1 : ℚ) ≠ 0 by norm_num [K28Cubic.c1]]
      <;> ring

end
end Elkies28.K28MaximalOrder

#print axioms Elkies28.K28MaximalOrder.maximalBasis_zero
#print axioms Elkies28.K28MaximalOrder.maximalBasis_one
#print axioms Elkies28.K28MaximalOrder.maximalBasis_two
#print axioms Elkies28.K28MaximalOrder.discr_maximalBasis
