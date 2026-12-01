import AwayTwoIntegralKernel
import DKSWQuotientLift

/-!
# Coefficient-level recovery from a dyadic minus-class tensor relation

This file retains the full coefficient ring `R`, the full class module `M / P`,
and its separate `(1+c)` correction quotient.  It proves that dyadic tensor
vanishing gives the accepted integral `(9)` and hence `(10)` after multiplying
`δ` by an integer not divisible by two.  No away-from-two assertion is made.
-/
noncomputable section

open scoped TensorProduct

namespace DKSW.SourceAnnihilation

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

section MinusClass

variable (c : R) (P : Submodule R M)

local instance classCorrectionSMul : SMul (DKSW.QuotientLift.MinusRing c)
    (DKSW.QuotientLift.MinusClass c P) :=
  (DKSW.QuotientLift.correction_torsionSet c).hasSMul

local instance classCorrectionModule : Module (DKSW.QuotientLift.MinusRing c)
    (DKSW.QuotientLift.MinusClass c P) :=
  (DKSW.QuotientLift.correction_torsionSet c).module

/-- Recover a genuine integral minus-class annihilator with odd scalar from
its dyadic tensor-zero counterpart. -/
theorem exists_not_two_dvd_minus_annihilation_of_one_tmul_eq_zero
    (δ : R) (x : M)
    (hδ : (1 : ℤ_[2]) ⊗ₜ[ℤ]
      ((Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal c) δ) •
        (Submodule.Quotient.mk
          (Submodule.Quotient.mk x : DKSW.QuotientLift.ClassModule P) :
            DKSW.QuotientLift.MinusClass c P)) = 0) :
    ∃ m : ℤ, ¬ (2 : ℤ) ∣ m ∧
      (Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal c) ((m : R) * δ)) •
        (Submodule.Quotient.mk
          (Submodule.Quotient.mk x : DKSW.QuotientLift.ClassModule P) :
            DKSW.QuotientLift.MinusClass c P) = 0 := by
  obtain ⟨m, hm, hzero⟩ := exists_not_two_dvd_zsmul_eq_zero_of_one_tmul_eq_zero hδ
  refine ⟨m, hm, ?_⟩
  simpa [map_mul, mul_smul, Int.cast_smul_eq_zsmul] using hzero

/-- The corresponding full-ring ideal relation, including the ray-principal
summand and the unquotiented `(1+c)` correction. -/
theorem exists_not_two_dvd_principal_correction_of_one_tmul_eq_zero
    (δ : R) (x : M)
    (hδ : (1 : ℤ_[2]) ⊗ₜ[ℤ]
      ((Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal c) δ) •
        (Submodule.Quotient.mk
          (Submodule.Quotient.mk x : DKSW.QuotientLift.ClassModule P) :
            DKSW.QuotientLift.MinusClass c P)) = 0) :
    ∃ m : ℤ, ¬ (2 : ℤ) ∣ m ∧ ∃ z : M, z ∈ P ∧ ∃ a : M,
      ((m : R) * δ) • x = z + (1 + c) • a := by
  obtain ⟨m, hm, h9⟩ :=
    exists_not_two_dvd_minus_annihilation_of_one_tmul_eq_zero c P δ x hδ
  obtain ⟨z, hz, a, h10⟩ :=
    DKSW.QuotientLift.exists_principal_correction_of_minus_annihilation
      c P ((m : R) * δ) x h9
  exact ⟨m, hm, z, hz, a, h10⟩

/-- If the complementary away-from-two argument supplies a power-of-two
relation on the same minus class, the scalar loss disappears completely. -/
theorem minus_annihilation_of_one_tmul_and_two_pow
    (δ : R) (x : M)
    (hδ : (1 : ℤ_[2]) ⊗ₜ[ℤ]
      ((Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal c) δ) •
        (Submodule.Quotient.mk
          (Submodule.Quotient.mk x : DKSW.QuotientLift.ClassModule P) :
            DKSW.QuotientLift.MinusClass c P)) = 0)
    (N : ℕ)
    (hN : ((2 : ℤ) ^ N) •
      ((Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal c) δ) •
        (Submodule.Quotient.mk
          (Submodule.Quotient.mk x : DKSW.QuotientLift.ClassModule P) :
            DKSW.QuotientLift.MinusClass c P)) = 0) :
    (Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal c) δ) •
      (Submodule.Quotient.mk
        (Submodule.Quotient.mk x : DKSW.QuotientLift.ClassModule P) :
          DKSW.QuotientLift.MinusClass c P) = 0 := by
  obtain ⟨m, hm, hmq⟩ := exists_not_two_dvd_zsmul_eq_zero_of_one_tmul_eq_zero hδ
  exact zsmul_eq_zero_of_not_two_dvd_of_two_pow_zsmul_eq_zero hm hmq N hN

/-- The unscaled full-ring correction under precisely the dyadic and
power-of-two inputs required to obtain integral `(9)`. -/
theorem exists_principal_correction_of_one_tmul_and_two_pow
    (δ : R) (x : M)
    (hδ : (1 : ℤ_[2]) ⊗ₜ[ℤ]
      ((Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal c) δ) •
        (Submodule.Quotient.mk
          (Submodule.Quotient.mk x : DKSW.QuotientLift.ClassModule P) :
            DKSW.QuotientLift.MinusClass c P)) = 0)
    (N : ℕ)
    (hN : ((2 : ℤ) ^ N) •
      ((Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal c) δ) •
        (Submodule.Quotient.mk
          (Submodule.Quotient.mk x : DKSW.QuotientLift.ClassModule P) :
            DKSW.QuotientLift.MinusClass c P)) = 0) :
    ∃ z : M, z ∈ P ∧ ∃ a : M, δ • x = z + (1 + c) • a := by
  exact DKSW.QuotientLift.exists_principal_correction_of_minus_annihilation
    c P δ x (minus_annihilation_of_one_tmul_and_two_pow c P δ x hδ N hN)

/-- Exact `(9)` follows when the dyadic and away-from-two scalar-extension
relations are both supplied on the same accepted minus class. -/
theorem minus_annihilation_of_dyadic_and_awayTwo_one_tmul_eq_zero
    (δ : R) (x : M)
    (h₂ : (1 : ℤ_[2]) ⊗ₜ[ℤ]
      ((Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal c) δ) •
        (Submodule.Quotient.mk
          (Submodule.Quotient.mk x : DKSW.QuotientLift.ClassModule P) :
            DKSW.QuotientLift.MinusClass c P)) = 0)
    (haw : (1 : Localization.Away (2 : ℤ)) ⊗ₜ[ℤ]
      ((Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal c) δ) •
        (Submodule.Quotient.mk
          (Submodule.Quotient.mk x : DKSW.QuotientLift.ClassModule P) :
            DKSW.QuotientLift.MinusClass c P)) = 0) :
    (Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal c) δ) •
      (Submodule.Quotient.mk
        (Submodule.Quotient.mk x : DKSW.QuotientLift.ClassModule P) :
          DKSW.QuotientLift.MinusClass c P) = 0 :=
  zsmul_zero_of_dyadic_and_awayTwo_one_tmul_eq_zero h₂ haw

/-- The corresponding unscaled integral `(10)` relation from the two exact
scalar-extension inputs. -/
theorem exists_principal_correction_of_dyadic_and_awayTwo_one_tmul_eq_zero
    (δ : R) (x : M)
    (h₂ : (1 : ℤ_[2]) ⊗ₜ[ℤ]
      ((Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal c) δ) •
        (Submodule.Quotient.mk
          (Submodule.Quotient.mk x : DKSW.QuotientLift.ClassModule P) :
            DKSW.QuotientLift.MinusClass c P)) = 0)
    (haw : (1 : Localization.Away (2 : ℤ)) ⊗ₜ[ℤ]
      ((Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal c) δ) •
        (Submodule.Quotient.mk
          (Submodule.Quotient.mk x : DKSW.QuotientLift.ClassModule P) :
            DKSW.QuotientLift.MinusClass c P)) = 0) :
    ∃ z : M, z ∈ P ∧ ∃ a : M, δ • x = z + (1 + c) • a := by
  exact DKSW.QuotientLift.exists_principal_correction_of_minus_annihilation
    c P δ x (minus_annihilation_of_dyadic_and_awayTwo_one_tmul_eq_zero c P δ x h₂ haw)

#print axioms exists_not_two_dvd_minus_annihilation_of_one_tmul_eq_zero
#print axioms exists_not_two_dvd_principal_correction_of_one_tmul_eq_zero
#print axioms minus_annihilation_of_one_tmul_and_two_pow
#print axioms exists_principal_correction_of_one_tmul_and_two_pow
#print axioms minus_annihilation_of_dyadic_and_awayTwo_one_tmul_eq_zero
#print axioms exists_principal_correction_of_dyadic_and_awayTwo_one_tmul_eq_zero

end MinusClass

end DKSW.SourceAnnihilation
