import K28ClassTwoTorsionBridge
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Local residue characters and square-class independence

Residue maps have the integer ring as their source, not the characteristic-zero
fraction field.  Field-unit representatives instead require a local
multiplicative character on a subgroup containing those representatives.
The square-class cover and the separating characters remain explicit hypotheses.
This file does not construct K28 ideals, local characters, unit covers, or class
numbers, and does not assume ordinary generation.
-/

open NumberField IsDedekindDomain
open scoped nonZeroDivisors BigOperators

namespace Elkies28.K28ClassTwoTorsionCharacters

noncomputable section

variable {R : Type*} [CommRing R] {K : Type*} [Field K]
  [Algebra R K] [IsFractionRing R K] [IsDedekindDomain R]
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

open Elkies28.K28ClassTwoTorsionBridge

/-- A ring-unit square in the fraction field has an integral square root. -/
lemma exists_algebraUnit_eq_of_fieldUnit_sq {a : Rˣ} {z : Kˣ}
    (h : fieldUnitOfAlgebraUnit (R := R) (K := K) a = z ^ 2) :
    ∃ b : Rˣ, fieldUnitOfAlgebraUnit (R := R) (K := K) b = z := by
  have hs : toPrincipalIdeal R K z ^ 2 = 1 := by
    calc
      toPrincipalIdeal R K z ^ 2 = toPrincipalIdeal R K (z ^ 2) := by rw [map_pow]
      _ = toPrincipalIdeal R K (fieldUnitOfAlgebraUnit (R := R) (K := K) a) := by rw [← h]
      _ = 1 := toPrincipalIdeal_fieldUnitOfAlgebraUnit a
  have hz : toPrincipalIdeal R K z = 1 := by
    apply FractionalIdeal.pow_left_injective (R := R) (K := K) (n := 2) (by norm_num)
    simpa using hs
  rw [toPrincipalIdeal_eq_iff] at hz
  obtain ⟨b, hb⟩ := (FractionalIdeal.spanSingleton_eq_one_iff (Units.ne_zero z)).mp hz
  refine ⟨b, Units.ext ?_⟩
  simpa using hb

/-- A unit-times-field-square equality can be reflected into integral units. -/
lemma exists_algebraUnit_mul_sq_of_fieldUnit_unitTimesFieldSquare {a : Rˣ}
    (h : unitTimesFieldSquare (R := R)
      (fieldUnitOfAlgebraUnit (R := R) (K := K) a)) :
    ∃ v z : Rˣ, a = v * z ^ 2 := by
  obtain ⟨v, y, hy⟩ := h
  have hroot : fieldUnitOfAlgebraUnit (R := R) (K := K) (a * v⁻¹) = y ^ 2 := by
    rw [map_mul, map_inv, hy]
    simp [mul_comm, mul_assoc]
  obtain ⟨z, hz⟩ := exists_algebraUnit_eq_of_fieldUnit_sq hroot
  refine ⟨v, ⟨z, ?_⟩⟩
  have hmap : fieldUnitOfAlgebraUnit (R := R) (K := K) a =
      fieldUnitOfAlgebraUnit (R := R) (K := K) (v * z ^ 2) := by
    rw [map_mul, map_pow, hz]
    exact hy
  apply Units.ext
  apply IsFractionRing.injective (R := R) (K := K)
  exact congrArg Units.val hmap

/-- The quadratic character after an integer-ring residue map. -/
noncomputable def embeddedCharacter (φ : R →+* F) (x : Rˣ) : ℤ :=
  quadraticChar F (φ (x : R))

lemma embeddedCharacter_unit_ne_zero (φ : R →+* F) (u : Rˣ) :
    φ (u : R) ≠ 0 := ((Units.isUnit u).map φ.toMonoidHom).ne_zero

/-- A value of either sign can be cancelled from a quadratic character. -/
lemma eq_of_embeddedCharacter_mul_eq_mul_right {a b c : Rˣ} (φ : R →+* F)
    (h : embeddedCharacter φ (a * c) = embeddedCharacter φ (b * c)) :
    embeddedCharacter φ a = embeddedCharacter φ b := by
  simp only [embeddedCharacter, Units.val_mul, map_mul] at h ⊢
  have hc := embeddedCharacter_unit_ne_zero φ c
  rcases quadraticChar_dichotomy hc with hc' | hc'
  · simpa [hc'] using h
  · simpa [hc'] using h

/-- A local multiplicative residue character on field units.

The carrier is the local valuation-zero group in an intended instantiation;
its two closure fields keep the subsequent square-class algebra faithful.
In particular, no ring hom from all of K to F is supposed to exist. -/
structure LocalResidueCharacter (F : Type*) [Field F] [Fintype F] [DecidableEq F] where
  carrier : Subgroup Kˣ
  integral_unit_mem : ∀ v : Rˣ, fieldUnitOfAlgebraUnit (R := R) (K := K) v ∈ carrier
  square_root_mem : ∀ z : Kˣ, z ^ 2 ∈ carrier → z ∈ carrier
  character : carrier →* Fˣ

namespace LocalResidueCharacter

/-- The quadratic character of a local residue unit. -/
noncomputable def eval (L : LocalResidueCharacter (R := R) (K := K) F)
    (a : L.carrier) : ℤ := quadraticChar F (L.character a : F)

lemma eval_ne_zero (L : LocalResidueCharacter (R := R) (K := K) F) (a : L.carrier) :
    L.eval a ≠ 0 := by
  rcases quadraticChar_dichotomy (Units.ne_zero (L.character a)) with h | h
  · norm_num [eval, h]
  · norm_num [eval, h]

lemma eval_mul (L : LocalResidueCharacter (R := R) (K := K) F) (a b : L.carrier) :
    L.eval (a * b) = L.eval a * L.eval b := by
  dsimp [eval]
  rw [map_mul, Units.val_mul]
  exact map_mul (quadraticChar F) (L.character a : F) (L.character b : F)

lemma eval_square (L : LocalResidueCharacter (R := R) (K := K) F) (a : L.carrier) :
    L.eval (a ^ 2) = 1 := by
  dsimp [eval]
  rw [map_pow, Units.val_pow_eq_pow_val]
  exact quadraticChar_sq_one' (Units.ne_zero _)

/-- Characters agree when one field unit differs from another by a square. -/
lemma eval_eq_of_eq_mul_square (L : LocalResidueCharacter (R := R) (K := K) F)
    (a b : L.carrier) (z : Kˣ) (hz : z ∈ L.carrier)
    (h : (a : Kˣ) = (b : Kˣ) * z ^ 2) :
    L.eval a = L.eval b := by
  have hab : a = b * (⟨z, hz⟩ : L.carrier) ^ 2 := by
    apply Subtype.ext
    exact h
  calc
    L.eval a = L.eval (b * (⟨z, hz⟩ : L.carrier) ^ 2) := congrArg L.eval hab
    _ = L.eval b * L.eval ((⟨z, hz⟩ : L.carrier) ^ 2) := L.eval_mul _ _
    _ = L.eval b := by rw [L.eval_square, mul_one]

end LocalResidueCharacter

/-- Supplied field-unit bases cover every algebraic unit modulo a field square. -/
def binaryUnitSquareCover {ι : Type*} [Fintype ι] (u : ι → Rˣ) : Prop :=
  ∀ v : Rˣ, ∃ e : ι → ZMod 2, ∃ z : Kˣ,
    fieldUnitOfAlgebraUnit (R := R) (K := K) v *
      fieldUnitOfAlgebraUnit (R := R) (K := K)
        (unitRepresentativeProduct u (binaryExponent e)) = z ^ 2

/-- Local residue characters separate all binary products of field-unit
representatives from all supplied algebraic-unit square classes. -/
def binaryModularSquareCharacterSeparation
    {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι → Kˣ) (u : κ → Rˣ) : Prop :=
  ∀ c : ι → ZMod 2, c ≠ 0 → ∀ e : κ → ZMod 2,
    ∃ p : ℕ, ∃ _ : Fact p.Prime, ∃ L : LocalResidueCharacter (R := R) (K := K) (ZMod p),
      ∃ hx : binaryElement x c ∈ L.carrier,
      ∃ hu : fieldUnitOfAlgebraUnit (R := R) (K := K)
          (unitRepresentativeProduct u (binaryExponent e)) ∈ L.carrier,
        L.eval ⟨binaryElement x c, hx⟩ ≠
          L.eval ⟨fieldUnitOfAlgebraUnit (R := R) (K := K)
            (unitRepresentativeProduct u (binaryExponent e)), hu⟩

lemma fieldUnit_unitRepresentativeProduct
    {ι : Type*} [Fintype ι] (x : ι → Rˣ) (e : ι → ℤ) :
    fieldUnitOfAlgebraUnit (R := R) (K := K) (unitRepresentativeProduct x e) =
      familyElement (fun i => fieldUnitOfAlgebraUnit (R := R) (K := K) (x i)) e := by
  simp [unitRepresentativeProduct, familyElement]

/-- Square ideals plus an algebraic-unit square-class cover and separating
local residue characters imply independent two-torsion classes. -/
theorem injective_binaryClassHom_of_unit_cover_and_modular_characters
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (J : ι → (FractionalIdeal R⁰ K)ˣ) (x : ι → Kˣ)
    (h : ∀ i, FractionalIdeal.spanSingleton R⁰ (x i : K) =
      (J i : FractionalIdeal R⁰ K) ^ 2)
    (u : κ → Rˣ) (hunits : binaryUnitSquareCover (R := R) (K := K) u)
    (hsep : binaryModularSquareCharacterSeparation (R := R) (K := K) x u) :
    Function.Injective (binaryClassHom J x h) := by
  classical
  rw [injective_binaryClassHom_iff]
  intro c hc
  by_contra hc0
  obtain ⟨v, y, hy⟩ := hc
  obtain ⟨e, z, hz⟩ := hunits v
  obtain ⟨p, hp, L, hx, hu, hne⟩ := hsep c hc0 e
  have hv := L.integral_unit_mem v
  have hy2 : y ^ 2 = binaryElement x c *
      (fieldUnitOfAlgebraUnit (R := R) (K := K) v)⁻¹ := by
    calc
      y ^ 2 = (fieldUnitOfAlgebraUnit (R := R) (K := K) v * y ^ 2) *
        (fieldUnitOfAlgebraUnit (R := R) (K := K) v)⁻¹ := by
        simp [mul_assoc, mul_comm, mul_left_comm]
      _ = binaryElement x c *
        (fieldUnitOfAlgebraUnit (R := R) (K := K) v)⁻¹ := by rw [← hy]
  have hy' : y ∈ L.carrier := by
    apply L.square_root_mem
    rw [hy2]
    exact L.carrier.mul_mem hx (L.carrier.inv_mem hv)
  have hz2 : z ^ 2 = fieldUnitOfAlgebraUnit (R := R) (K := K) v *
      fieldUnitOfAlgebraUnit (R := R) (K := K)
        (unitRepresentativeProduct u (binaryExponent e)) := hz.symm
  have hz' : z ∈ L.carrier := by
    apply L.square_root_mem
    rw [hz2]
    exact L.carrier.mul_mem hv hu
  let a := (⟨binaryElement x c, hx⟩ : L.carrier)
  let b := (⟨fieldUnitOfAlgebraUnit (R := R) (K := K) v, hv⟩ : L.carrier)
  let d := (⟨fieldUnitOfAlgebraUnit (R := R) (K := K)
    (unitRepresentativeProduct u (binaryExponent e)), hu⟩ : L.carrier)
  have haxy : L.eval a = L.eval b := by
    apply L.eval_eq_of_eq_mul_square a b y hy'
    exact hy
  have hbz : L.eval b * L.eval d = 1 := by
    calc
      L.eval b * L.eval d = L.eval (b * d) := (L.eval_mul _ _).symm
      _ = L.eval ((⟨z, hz'⟩ : L.carrier) ^ 2) := by
        congr 1
        apply Subtype.ext
        exact hz
      _ = 1 := L.eval_square _
  have hbd : L.eval b = L.eval d := by
    apply mul_right_cancel₀ (L.eval_ne_zero d)
    calc
      L.eval b * L.eval d = 1 := hbz
      _ = L.eval d * L.eval d := by
        symm
        calc
          L.eval d * L.eval d = L.eval (d * d) := (L.eval_mul d d).symm
          _ = L.eval (d ^ 2) := by rw [pow_two]
          _ = 1 := L.eval_square d
  exact hne (haxy.trans hbd)

end
end Elkies28.K28ClassTwoTorsionCharacters
