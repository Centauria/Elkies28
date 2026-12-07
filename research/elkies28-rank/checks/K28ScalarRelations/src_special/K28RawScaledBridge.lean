import K28RawAssembly

/-!
# The fixed scaling correction between raw and integral raw valuations

`scaledRaw = c1 * rawElement`.  Consequently its integral principal valuations
are the raw signed valuations plus one fixed vector, namely the principal `c1`
valuations.  This file proves that identity; it does not supply the numerical
factorizations.
-/

open NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28RawScaledBridge

noncomputable section

open Elkies28.K28UniversalPrincipalRelations
open Elkies28.K28RawPrincipalRelations

variable {R : Type*} [CommRing R] {K : Type*} [Field K]
  [Algebra R K] [IsFractionRing R K] [IsDedekindDomain R]

/-- Principal fractional-ideal valuations are additive on products of field units. -/
theorem principalExponents_mul (x y : Kˣ) :
    principalExponents (R := R) (K := K) (x * y) =
      principalExponents (R := R) (K := K) x + principalExponents (R := R) (K := K) y := by
  ext v
  simp only [principalExponents_apply, Finsupp.coe_add, Pi.add_apply]
  change FractionalIdeal.count K v
      (FractionalIdeal.spanSingleton R⁰ (((x * y : Kˣ) : K))) = _
  rw [Units.val_mul, ← FractionalIdeal.spanSingleton_mul_spanSingleton]
  exact FractionalIdeal.count_mul K v
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero)
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr y.ne_zero)

/-- The genuine integral scale has exactly the raw exponents plus the fixed
principal-`c1` exponent vector. -/
theorem scaledRawExponents_eq_c1_add_raw (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    scaledRawExponents a b hab =
      principalExponents (R := 𝓞 K28Cubic.K) c1Unit + rawPrincipalExponents a b hab := by
  change principalExponents (scaledRawUnit a b hab) = _
  rw [scaledRawUnit, principalExponents_mul]
  rfl

/-- Conversely, literal raw exponents are obtained from the integral scale by
subtracting the single fixed `c1` vector. -/
theorem rawPrincipalExponents_eq_scaled_sub_c1 (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    rawPrincipalExponents a b hab =
      scaledRawExponents a b hab - principalExponents (R := 𝓞 K28Cubic.K) c1Unit := by
  rw [scaledRawExponents_eq_c1_add_raw]
  abel

#print sig Elkies28.K28RawScaledBridge.principalExponents_mul
#print sig Elkies28.K28RawScaledBridge.scaledRawExponents_eq_c1_add_raw
#print sig Elkies28.K28RawScaledBridge.rawPrincipalExponents_eq_scaled_sub_c1
#print axioms Elkies28.K28RawScaledBridge.principalExponents_mul
#print axioms Elkies28.K28RawScaledBridge.scaledRawExponents_eq_c1_add_raw
#print axioms Elkies28.K28RawScaledBridge.rawPrincipalExponents_eq_scaled_sub_c1

end
end Elkies28.K28RawScaledBridge
