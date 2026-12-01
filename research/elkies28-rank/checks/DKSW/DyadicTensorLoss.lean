import Mathlib

open scoped TensorProduct

namespace DKSW.SourceAnnihilation

/-- In characteristic three, every pure `R`-tensor vanishes as soon as `3` is a
unit in `R`. This is the general algebraic loss behind the explicit dyadic control. -/
theorem one_tmul_zmod_three_eq_zero {R : Type*} [CommRing R] [Algebra ℤ R]
    (h3 : IsUnit (3 : R)) (n : ZMod 3) :
    (1 : R) ⊗ₜ[ℤ] n = 0 := by
  apply (h3.smul_eq_zero).mp
  rw [show (3 : R) = ((3 : ℕ) : R) by norm_num, Nat.cast_smul_eq_nsmul]
  rw [← TensorProduct.tmul_smul]
  change (1 : R) ⊗ₜ[ℤ] ((3 : ℕ) • n) = 0
  rw [← Nat.cast_smul_eq_nsmul ℤ]
  have hn : ((3 : ℕ) : ℤ) • n = 0 := by
    norm_num [zsmul_eq_mul]
    exact Or.inl (by decide)
  rw [hn, TensorProduct.tmul_zero]

/-- `3` is a unit in the `2`-adic integers. -/
theorem isUnit_three_z2 : IsUnit (3 : ℤ_[2]) := by
  apply PadicInt.isUnit_iff.mpr
  change ‖((3 : ℕ) : ℤ_[2])‖ = 1
  exact PadicInt.norm_natCast_eq_one_iff.mpr (by norm_num)

/-- The scalar `2` does not kill the nonzero generator of `ZMod 3`. -/
theorem two_smul_one_zmod_three_ne_zero : (2 : ℤ) • (1 : ZMod 3) ≠ 0 := by
  change (2 : ZMod 3) ≠ 0
  decide

/-- The same zero tensor has a nonzero representative after quotienting `ZMod 3`
by the zero submodule: the obstruction applies to the quotient form of source annihilation,
not just to scalar actions on the original module. -/
theorem dyadic_tensor_kills_nonzero_quotient_scalar :
    (1 : ℤ_[2]) ⊗ₜ[ℤ]
        (Submodule.Quotient.mk ((2 : ℤ) • (1 : ZMod 3)) :
          ZMod 3 ⧸ (⊥ : Submodule ℤ (ZMod 3))) = 0 ∧
      (Submodule.Quotient.mk ((2 : ℤ) • (1 : ZMod 3)) :
          ZMod 3 ⧸ (⊥ : Submodule ℤ (ZMod 3))) ≠ 0 := by
  constructor
  · have h := congrArg
      (TensorProduct.map LinearMap.id (Submodule.mkQ (⊥ : Submodule ℤ (ZMod 3))))
      (one_tmul_zmod_three_eq_zero isUnit_three_z2 ((2 : ℤ) • (1 : ZMod 3)))
    simpa using h
  · simpa using two_smul_one_zmod_three_ne_zero

/-- Dyadic tensor vanishing does not reflect integral scalar nonvanishing:
`1 ⊗ (2 • 1) = 0` in `Z₂ ⊗[Z] ZMod 3`, although `2 • 1 ≠ 0`. -/
theorem dyadic_tensor_kills_nonzero_two_smul :
    (1 : ℤ_[2]) ⊗ₜ[ℤ] ((2 : ℤ) • (1 : ZMod 3)) = 0 ∧
      (2 : ℤ) • (1 : ZMod 3) ≠ 0 :=
  ⟨one_tmul_zmod_three_eq_zero isUnit_three_z2 _, two_smul_one_zmod_three_ne_zero⟩

#print axioms one_tmul_zmod_three_eq_zero
#print axioms isUnit_three_z2
#print axioms two_smul_one_zmod_three_ne_zero
#print axioms dyadic_tensor_kills_nonzero_quotient_scalar
#print axioms dyadic_tensor_kills_nonzero_two_smul

end DKSW.SourceAnnihilation
