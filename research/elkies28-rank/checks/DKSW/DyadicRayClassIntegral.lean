import AwayTwoIntegralKernel
import RayClassObjectInterface

/-!
# Integral odd-multiple annihilation on the actual divisor ray classes

The tensor premise is on the unchanged `DKSW.RayClassObject.DivisorRayClass`.
The conclusion is not another tensor statement: an odd integral multiple of the
original divisor is the principal divisor of a source `smoothUnits` element.
-/
noncomputable section

open IsDedekindDomain NumberField
open New New.BrumerStark
open scoped TensorProduct

namespace DKSW.SourceAnnihilation

variable (H : Type*) [Field H] [NumberField H]
variable (T : Set (HeightOneSpectrum (𝓞 H)))

/-- Dyadic tensor annihilation of an actual ray class gives an odd integral
multiple represented by a smooth principal divisor.  All congruences and the
support condition at `T` are retained. -/
theorem exists_not_two_dvd_smooth_principal_of_one_tmul_eq_zero
    {d : divisorsOff H T}
    (hd : (1 : ℤ_[2]) ⊗ₜ[ℤ] (DKSW.RayClassObject.divisorClass H T d) = 0) :
    ∃ m : ℤ, ¬ (2 : ℤ) ∣ m ∧
      ∃ α : Additive (smoothUnits H T), divD H T α = m • d ∧
        (∀ w ∈ T, w.valuation H
          ((((Additive.toMul α : smoothUnits H T) : Hˣ) : H) - 1) < 1) ∧
        (∀ w ∈ T, ((m • d : divisorsOff H T) :
          HeightOneSpectrum (𝓞 H) →₀ ℤ) w = 0) := by
  obtain ⟨m, hm, hzero⟩ := exists_not_two_dvd_zsmul_eq_zero_of_one_tmul_eq_zero hd
  have hc : DKSW.RayClassObject.divisorClass H T (m • d) = 0 := by
    rw [map_zsmul]
    exact hzero
  obtain ⟨α, hα, hcongr, hT⟩ :=
    DKSW.RayClassObject.zero_class_smoothUnit_spec H T hc
  exact ⟨m, hm, α, hα, hcongr, hT⟩

/-- With an additional power-of-two relation on the same actual ray class,
the odd multiplier can be removed and the original divisor itself is smooth
principal. -/
theorem exists_smooth_principal_of_one_tmul_and_two_pow
    {d : divisorsOff H T}
    (hd : (1 : ℤ_[2]) ⊗ₜ[ℤ] (DKSW.RayClassObject.divisorClass H T d) = 0)
    (N : ℕ)
    (hN : ((2 : ℤ) ^ N) • (DKSW.RayClassObject.divisorClass H T d) = 0) :
    ∃ α : Additive (smoothUnits H T), divD H T α = d ∧
      (∀ w ∈ T, w.valuation H
        ((((Additive.toMul α : smoothUnits H T) : Hˣ) : H) - 1) < 1) ∧
      (∀ w ∈ T, (d : HeightOneSpectrum (𝓞 H) →₀ ℤ) w = 0) := by
  obtain ⟨m, hm, hmq⟩ := exists_not_two_dvd_zsmul_eq_zero_of_one_tmul_eq_zero hd
  have hc : DKSW.RayClassObject.divisorClass H T d = 0 :=
    zsmul_eq_zero_of_not_two_dvd_of_two_pow_zsmul_eq_zero hm hmq N hN
  exact DKSW.RayClassObject.zero_class_smoothUnit_spec H T hc

/-- Dyadic and away-from-two tensor relations jointly make the original
actual divisor into a smooth principal divisor, with no scalar multiplier. -/
theorem exists_smooth_principal_of_dyadic_and_awayTwo_one_tmul_eq_zero
    {d : divisorsOff H T}
    (h₂ : (1 : ℤ_[2]) ⊗ₜ[ℤ] (DKSW.RayClassObject.divisorClass H T d) = 0)
    (haw : (1 : Localization.Away (2 : ℤ)) ⊗ₜ[ℤ]
      (DKSW.RayClassObject.divisorClass H T d) = 0) :
    ∃ α : Additive (smoothUnits H T), divD H T α = d ∧
      (∀ w ∈ T, w.valuation H
        ((((Additive.toMul α : smoothUnits H T) : Hˣ) : H) - 1) < 1) ∧
      (∀ w ∈ T, (d : HeightOneSpectrum (𝓞 H) →₀ ℤ) w = 0) := by
  have hc : DKSW.RayClassObject.divisorClass H T d = 0 :=
    zsmul_zero_of_dyadic_and_awayTwo_one_tmul_eq_zero h₂ haw
  exact DKSW.RayClassObject.zero_class_smoothUnit_spec H T hc

#print axioms exists_not_two_dvd_smooth_principal_of_one_tmul_eq_zero
#print axioms exists_smooth_principal_of_one_tmul_and_two_pow
#print axioms exists_smooth_principal_of_dyadic_and_awayTwo_one_tmul_eq_zero

end DKSW.SourceAnnihilation
