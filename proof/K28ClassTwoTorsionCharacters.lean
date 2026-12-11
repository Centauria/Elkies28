import K28ClassTwoTorsionBridge
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Finite-field characters and square-class injectivity.

This is a generic connector, not a K28 unit-basis, prime-factorization,
embedding, or class-number theorem.  Its two substantive inputs remain explicit:
a cover of algebraic units modulo field squares, and separating finite-field
characters.  Unknown algebraic units are not silently discarded as squares.
-/

open NumberField IsDedekindDomain
open scoped nonZeroDivisors BigOperators

namespace Elkies28.K28ClassTwoTorsionCharacters

noncomputable section

variable {R : Type*} [CommRing R] {K : Type*} [Field K]
  [Algebra R K] [IsFractionRing R K] [IsDedekindDomain R]
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

open Elkies28.K28ClassTwoTorsionBridge

/-- The quadratic character after an actual field embedding. -/
noncomputable def embeddedCharacter (φ : K →+* F) (x : Kˣ) : ℤ :=
  quadraticChar F (φ (x : K))

/-- Multiplication with a known nonzero factor may be removed from this pair
of integer quadratic characters, even when it has value `-1`. -/
lemma eq_of_embeddedCharacter_mul_eq_mul_right {a b c : Kˣ} (φ : K →+* F)
    (h : embeddedCharacter φ (a * c) = embeddedCharacter φ (b * c)) :
    embeddedCharacter φ a = embeddedCharacter φ b := by
  simp only [embeddedCharacter, Units.val_mul, map_mul] at h ⊢
  have hc : quadraticChar F (φ (c : K)) ≠ 0 :=
    quadraticChar_eq_zero_iff.not.mpr ((map_ne_zero φ).mpr (Units.ne_zero c))
  rcases quadraticChar_dichotomy ((map_ne_zero φ).mpr (Units.ne_zero c)) with hc' | hc'
  · simpa [hc'] using h
  · simpa [hc'] using h

/-- A supplied family represents every algebraic-unit class modulo squares in
the ambient field.  The existential is a field square, not another unknown
algebraic unit.  This remains an explicit premise of the connector below. -/
def binaryUnitSquareCover {ι : Type*} [Fintype ι] (u : ι → Rˣ) : Prop :=
  ∀ v : Rˣ, ∃ e : ι → ZMod 2, ∃ z : Kˣ,
    fieldUnitOfAlgebraUnit (R := R) (K := K) v *
      fieldUnitOfAlgebraUnit (R := R) (K := K)
        (unitRepresentativeProduct (R := R) u (binaryExponent e)) = z ^ 2

/-- Separating a nontrivial binary product from every allowed unit class by a
genuine embedding into some `ZMod p`.  Prime and embedding data are part of
this proposition; they are not manufactured by this file. -/
def binaryModularSquareCharacterSeparation
    {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι → Kˣ) (u : κ → Rˣ) : Prop :=
  ∀ c : ι → ZMod 2, c ≠ 0 → ∀ e : κ → ZMod 2,
    ∃ p : ℕ, ∃ _ : Fact p.Prime, ∃ φ : K →+* ZMod p,
      quadraticChar (ZMod p) (φ (binaryElement x c : K)) ≠
        quadraticChar (ZMod p)
          (φ (fieldUnitOfAlgebraUnit (R := R) (K := K)
            (unitRepresentativeProduct (R := R) u (binaryExponent e)) : K))

/-- Unit classes modulo field squares and genuine finite-field separation imply
injectivity of the class homomorphism.  The square ideal equations `h` and the
two arithmetic inputs remain hypotheses, not constructed K28 certificates. -/
theorem injective_binaryClassHom_of_unit_cover_and_modular_characters
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (J : ι → (FractionalIdeal R⁰ K)ˣ) (x : ι → Kˣ)
    (h : ∀ i, FractionalIdeal.spanSingleton R⁰ (x i : K) =
      (J i : FractionalIdeal R⁰ K) ^ 2)
    (u : κ → Rˣ) (hunits : binaryUnitSquareCover (K := K) u)
    (hsep : binaryModularSquareCharacterSeparation (K := K) x u) :
    Function.Injective (binaryClassHom J x h) := by
  rw [injective_binaryClassHom_iff]
  intro c hc
  by_contra hc0
  obtain ⟨v, y, hy⟩ := hc
  unfold binaryUnitSquareCover at hunits
  obtain ⟨e, z, hz⟩ := hunits v
  let b : Kˣ := fieldUnitOfAlgebraUnit (R := R) (K := K)
    (unitRepresentativeProduct (R := R) u (binaryExponent e))
  obtain ⟨p, hp, φ, hd⟩ := hsep c hc0 e
  have hsqu : binaryElement x c * b = (z * y) ^ 2 := by
    calc
      binaryElement x c * b =
          fieldUnitOfAlgebraUnit (R := R) (K := K) v * b * y ^ 2 := by
            rw [hy]
            simp [mul_comm, mul_left_comm]
      _ = z ^ 2 * y ^ 2 := by rw [hz]
      _ = (z * y) ^ 2 := by rw [mul_pow]
  have hsquare : quadraticChar (ZMod p)
      (φ ((binaryElement x c * b : Kˣ) : K)) = 1 := by
    rw [hsqu, Units.val_pow_eq_pow_val, map_pow]
    exact quadraticChar_sq_one' ((map_ne_zero φ).mpr (Units.ne_zero (z * y)))
  have hbsquare : quadraticChar (ZMod p) (φ ((b * b : Kˣ) : K)) = 1 := by
    simpa only [Units.val_mul, map_mul, pow_two] using
      quadraticChar_sq_one' ((map_ne_zero φ).mpr (Units.ne_zero b))
  have heq : embeddedCharacter φ (binaryElement x c) = embeddedCharacter φ b :=
    eq_of_embeddedCharacter_mul_eq_mul_right φ (hsquare.trans hbsquare.symm)
  exact hd heq

end
end Elkies28.K28ClassTwoTorsionCharacters
