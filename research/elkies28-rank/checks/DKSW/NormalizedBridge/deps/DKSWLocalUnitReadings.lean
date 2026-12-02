import Mathlib
import DKSWPrincipalDivisor
import New.Congruences.BrumerStark.SelmerModule

open IsDedekindDomain NumberField WithZero
open scoped nonZeroDivisors

namespace DKSW.LocalUnits

/-- A field quotient by its conjugate has norm one under a compatible complex embedding. -/
theorem norm_div_eq_one_of_map_star {H : Type*} [Field H]
    (c : H ≃+* H) (z : H) (φ : H →+* ℂ)
    (hφ : φ (c z) = star (φ z)) (hu : z / c z ≠ 0) :
    ‖φ (z / c z)‖ = 1 := by
  have hz : z ≠ 0 := by
    intro hz
    apply hu
    simp [hz]
  have hφz : φ z ≠ 0 := map_ne_zero_iff φ φ.injective |>.2 hz
  rw [map_div₀, norm_div, hφ, norm_star]
  exact div_self (norm_ne_zero_iff.mpr hφz)

/-- Unit-valued form, so nonvanishing follows from `u : Hˣ`. -/
theorem norm_coe_eq_one_of_coe_div {H : Type*} [Field H]
    (c : H ≃+* H) (z u : Hˣ) (φ : H →+* ℂ)
    (hu : (u : H) = (z : H) / c (z : H))
    (hφ : φ (c (z : H)) = star (φ (z : H))) :
    ‖φ (u : H)‖ = 1 := by
  rw [hu]
  exact norm_div_eq_one_of_map_star c (z : H) φ hφ
    (hu ▸ (u.ne_zero : (u : H) ≠ 0))

/-- The literal `∀ φ` archimedean conclusion for a unit `u = z / c z`.
Compatibility is required at every complex embedding; nothing about the
finite-place support or `T`-congruence is inferred. -/
theorem forall_norm_coe_eq_one_of_coe_div {H : Type*} [Field H]
    (c : H ≃+* H) (z u : Hˣ)
    (hu : (u : H) = (z : H) / c (z : H))
    (hφ : ∀ φ : H →+* ℂ, φ (c (z : H)) = star (φ (z : H))) :
    ∀ φ : H →+* ℂ, ‖φ (u : H)‖ = 1 :=
  fun φ => norm_coe_eq_one_of_coe_div c z u φ hu (hφ φ)

/-- The actual Brumer--Stark order is minus the logarithm of the finite-place valuation. -/
theorem ordAt_eq_neg_log_valuation {H : Type*} [Field H] [NumberField H]
    (w : HeightOneSpectrum (𝓞 H)) (x : Hˣ) :
    New.BrumerStark.ordAt H w (Additive.ofMul x) = -(w.valuation H (x : H)).log := by
  have hval : w.valuation H (x : H) =
      WithZero.exp (Multiplicative.toAdd (w.valuationOfNeZero (K := H) x)) := by
    rw [← w.valuationOfNeZero_eq x]
    exact congrArg WithZero.coe (ofAdd_toAdd (w.valuationOfNeZero (K := H) x)).symm
  change -Multiplicative.toAdd (w.valuationOfNeZero (K := H) x) = _
  rw [hval, WithZero.log_exp]

/-- An honest principal-factorization hypothesis gives the source `ordAt` coefficients. -/
theorem ordAt_eq_of_principal_eq {H : Type*} [Field H] [NumberField H]
    (d : HeightOneSpectrum (𝓞 H) →₀ ℤ) (u : Hˣ)
    (h11 : FractionalIdeal.spanSingleton (𝓞 H)⁰ (u : H) =
      d.prod (fun v n => (v.asIdeal : FractionalIdeal (𝓞 H)⁰ H) ^ n))
    (w : HeightOneSpectrum (𝓞 H)) :
    New.BrumerStark.ordAt H w (Additive.ofMul u) = d w := by
  rw [ordAt_eq_neg_log_valuation]
  exact DKSW.PrincipalDivisor.neg_log_valuation_eq_of_principal_eq
    d (u : H) u.ne_zero h11 w

/-- Termwise transport of the literal inverse-orbit character summand to an
integer divisor reading.  No analytic Euler-reading equality is assumed. -/
theorem sum_character_mul_neg_log_valuation_eq_sum_divisor
    {G H : Type*} [Field H] [NumberField H] [Fintype G]
    (χ : G → ℂ) (v : G → HeightOneSpectrum (𝓞 H))
    (d : HeightOneSpectrum (𝓞 H) →₀ ℤ) (u : Hˣ)
    (h11 : FractionalIdeal.spanSingleton (𝓞 H)⁰ (u : H) =
      d.prod (fun w n => (w.asIdeal : FractionalIdeal (𝓞 H)⁰ H) ^ n)) :
    (∑ g, χ g * (((-((v g).valuation H (u : H)).log : ℤ)) : ℂ)) =
      ∑ g, χ g * ((d (v g) : ℤ) : ℂ) := by
  apply Finset.sum_congr rfl
  intro g _
  rw [DKSW.PrincipalDivisor.neg_log_valuation_eq_of_principal_eq
    d (u : H) u.ne_zero h11 (v g)]

#print axioms norm_div_eq_one_of_map_star
#print axioms norm_coe_eq_one_of_coe_div
#print axioms forall_norm_coe_eq_one_of_coe_div
#print axioms ordAt_eq_neg_log_valuation
#print axioms ordAt_eq_of_principal_eq
#print axioms sum_character_mul_neg_log_valuation_eq_sum_divisor

end DKSW.LocalUnits
