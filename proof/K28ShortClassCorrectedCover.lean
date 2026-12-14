import K28ActualTwoTorsionShort
import K28QuadraticIdealCorrection
import K28RealUnitSquareCover
import K28Audit.AxiomCheck

/-!
# Correcting an ordinary Kummer half-ideal by the 22 short ideals

The short families prove a two-rank lower bound; they are not known here to
cover every two-torsion ideal class.  The exact missing square-class cover is
therefore a predicate below, never an assumption discharged by rank data.

There is a useful distinction between two conclusions.  A decomposition
`[J] = [B_c] [Q]^2` makes `J / (B_c Q^2)` principal with no further input.
For the field-unit formula one must additionally know that the selected `Q^2`
is principal.  Without that witness, the half-ideal `J / B_c` still has class
`[Q]^2`, which need not be trivial.  The formulas below expose this input
explicitly rather than confusing the square quotient with the two-torsion
subgroup (already different for `ZMod 4`).

When that witness is supplied, the actual K28 radicand is a binary product of
the 22 `shortUnit` terms, times a binary product of `(-1, u₁, u₂)` from the
Dirichlet fundamental system, times a field square.  Here `a : Kˣ` is just a
nonzero field element; no positivity or integrality assertion is made.
-/

open New NumberField IsDedekindDomain UniqueFactorizationMonoid IntermediateField
open K28Cubic (K)
open scoped BigOperators nonZeroDivisors

namespace Elkies28.K28ShortClassCorrectedCover

noncomputable section

open Elkies28.K28ActualTwoTorsionShort
open Elkies28.K28ClassTwoTorsionBridge
open Elkies28.K28QuadraticIdealCorrection
open Elkies28.K28UnitSquareCover
open Elkies28.K28RealUnitSquareCover

/-- The prescribed K28 embedding into the absolute closure supplies the actual
embedded-number-field instance used by the ordinary Kummer fixed-field API. -/
local instance : Algebra K New.Ω := (New.Ω.fieldEmb K).toAlgebra

/-- The unproved global covering input, stated with explicit ideal carriers.
The binary class map has additive codomain; multiplicatively its value is
exactly `ClassGroup.mk K (binaryIdeal shortIdeal c)`. -/
def shortClassSquareCover : Prop :=
  ∀ J : (FractionalIdeal (𝓞 K)⁰ K)ˣ, (ClassGroup.mk K J) ^ 2 = 1 →
    ∃ c : Fin 22 → ZMod 2, ∃ Q : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
      ClassGroup.mk K J =
        ClassGroup.mk K (binaryIdeal shortIdeal c) * (ClassGroup.mk K Q) ^ 2

/-- The same short product under the existing additive `binaryClassHom`. -/
theorem ofMul_shortBinaryClass (c : Fin 22 → ZMod 2) :
    Additive.ofMul (ClassGroup.mk K (binaryIdeal shortIdeal c)) =
      (binaryClassHom shortIdeal shortUnit shortIdeal_sq c :
        Additive (ClassGroup (𝓞 K))) :=
  (coe_binaryClassHom_apply shortIdeal shortUnit shortIdeal_sq c).symm

/-- The corrected half-ideal attached to one square-cover decomposition. -/
noncomputable def shortCorrectedIdeal
    (J Q : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (c : Fin 22 → ZMod 2) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  J / (binaryIdeal shortIdeal c * Q ^ 2)

/-- A square-cover decomposition exactly kills the corrected ideal class. -/
theorem class_shortCorrectedIdeal
    (J Q : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (c : Fin 22 → ZMod 2)
    (hclass : ClassGroup.mk K J =
      ClassGroup.mk K (binaryIdeal shortIdeal c) * (ClassGroup.mk K Q) ^ 2) :
    ClassGroup.mk K (shortCorrectedIdeal J Q c) = 1 := by
  simp only [shortCorrectedIdeal, map_div, map_mul, map_pow, hclass]
  simp

/-- The corrected half-ideal has an actual field-unit generator. -/
theorem exists_toPrincipalIdeal_eq_shortCorrectedIdeal
    (J Q : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (c : Fin 22 → ZMod 2)
    (hclass : ClassGroup.mk K J =
      ClassGroup.mk K (binaryIdeal shortIdeal c) * (ClassGroup.mk K Q) ^ 2) :
    ∃ d : Kˣ, toPrincipalIdeal (𝓞 K) K d = shortCorrectedIdeal J Q c := by
  exact ClassGroup.mk_eq_one_iff_exists.mp (class_shortCorrectedIdeal J Q c hclass)

/-- Ordinary Kummer parity supplies a half-ideal to which the conditional
short-class correction applies.  This does not prove `shortClassSquareCover`. -/
theorem exists_shortCorrectedIdeal_principal_of_classCharacter
    (hcover : shortClassSquareCover)
    {κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ} (hκ2 : κ ^ (2 : ℕ) = 1)
    {α : K28Backward.classQuadraticH κ} {a : Kˣ}
    (hα : α ^ (2 : ℕ) = algebraMap K (K28Backward.classQuadraticH κ) a.val)
    (hαtop : K⟮α⟯ = ⊤) :
    ∃ (J Q : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (c : Fin 22 → ZMod 2) (d : Kˣ),
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K) =
          (J : FractionalIdeal (𝓞 K)⁰ K) ^ 2 ∧
      ClassGroup.mk K J =
          ClassGroup.mk K (binaryIdeal shortIdeal c) * (ClassGroup.mk K Q) ^ 2 ∧
      toPrincipalIdeal (𝓞 K) K d = shortCorrectedIdeal J Q c := by
  obtain ⟨J, haJ, hJ2⟩ := exists_twoTorsion_correction_of_classCharacter hκ2 hα hαtop
  obtain ⟨c, Q, hclass⟩ := hcover J hJ2
  obtain ⟨d, hd⟩ := exists_toPrincipalIdeal_eq_shortCorrectedIdeal J Q c hclass
  exact ⟨J, Q, c, d, haJ, hclass, hd⟩

/-- Principal ideals of the actual binary short-element products. -/
theorem toPrincipalIdeal_binaryShortElement (c : Fin 22 → ZMod 2) :
    toPrincipalIdeal (𝓞 K) K (binaryElement shortUnit c) =
      (binaryIdeal shortIdeal c) ^ 2 :=
  toPrincipalIdeal_familyElement shortIdeal shortUnit shortIdeal_sq (binaryExponent c)

/-- If the square-cover factor `Q²` is principal, dividing `a` by the short
binary product leaves an algebraic-unit times a field square.

This theorem is false if the `Q²` witness is omitted: principality of
`J / (B_c Q²)` alone does not make `J / B_c` principal. -/
theorem unitTimesFieldSquare_div_short_of_principal_sq
    {a : Kˣ} {J Q : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (ha : FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K) =
      (J : FractionalIdeal (𝓞 K)⁰ K) ^ 2)
    (c : Fin 22 → ZMod 2)
    (hclass : ClassGroup.mk K J =
      ClassGroup.mk K (binaryIdeal shortIdeal c) * (ClassGroup.mk K Q) ^ 2)
    (q : Kˣ) (hQ : toPrincipalIdeal (𝓞 K) K q = Q ^ 2) :
    unitTimesFieldSquare (R := 𝓞 K) (a / binaryElement shortUnit c) := by
  have hroot : toPrincipalIdeal (𝓞 K) K (a / binaryElement shortUnit c) =
      (J / binaryIdeal shortIdeal c) ^ 2 := by
    rw [map_div, toPrincipalIdeal_eq_sq_of_spanSingleton ha,
      toPrincipalIdeal_binaryShortElement]
    rw [div_pow]
  have hQ1 : (ClassGroup.mk K Q) ^ 2 = 1 := by
    rw [← map_pow, ← hQ, ClassGroup.mk_toPrincipalIdeal]
  have hprincipal : ClassGroup.mk K (J / binaryIdeal shortIdeal c) = 1 := by
    rw [map_div, hclass, hQ1]
    simp
  apply (class_eq_one_iff_unitTimesFieldSquare_of_spanSingleton_eq_sq
    (J / binaryIdeal shortIdeal c) (a / binaryElement shortUnit c)
      (toPrincipalIdeal_eq_iff.mp hroot)).mp
  exact hprincipal

/-- The short binary product, an actual ring unit, and a field square recover
the radicand under the explicit principal-square input. -/
theorem exists_short_ringUnit_mul_fieldSquare_of_principal_sq
    {a : Kˣ} {J Q : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (ha : FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K) =
      (J : FractionalIdeal (𝓞 K)⁰ K) ^ 2)
    (c : Fin 22 → ZMod 2)
    (hclass : ClassGroup.mk K J =
      ClassGroup.mk K (binaryIdeal shortIdeal c) * (ClassGroup.mk K Q) ^ 2)
    (q : Kˣ) (hQ : toPrincipalIdeal (𝓞 K) K q = Q ^ 2) :
    ∃ u : (𝓞 K)ˣ, ∃ y : Kˣ,
      a = binaryElement shortUnit c * fieldUnitOfAlgebraUnit u * y ^ 2 := by
  obtain ⟨u, y, hy⟩ :=
    unitTimesFieldSquare_div_short_of_principal_sq ha c hclass q hQ
  refine ⟨u, y, ?_⟩
  calc
    a = (a / binaryElement shortUnit c) * binaryElement shortUnit c := by simp
    _ = (fieldUnitOfAlgebraUnit u * y ^ 2) * binaryElement shortUnit c := by rw [hy]
    _ = binaryElement shortUnit c * fieldUnitOfAlgebraUnit u * y ^ 2 := by ac_rfl

/-- The actual K28 Dirichlet cover expands the ring-unit multiplier into the
three signed fundamental-system coordinates.  The sign coordinate is retained;
no positivity hypothesis is silently inserted. -/
theorem exists_short_dirichlet_formula_of_principal_sq
    {a : Kˣ} {J Q : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (ha : FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K) =
      (J : FractionalIdeal (𝓞 K)⁰ K) ^ 2)
    (c : Fin 22 → ZMod 2)
    (hclass : ClassGroup.mk K J =
      ClassGroup.mk K (binaryIdeal shortIdeal c) * (ClassGroup.mk K Q) ^ 2)
    (q : Kˣ) (hQ : toPrincipalIdeal (𝓞 K) K q = Q ^ 2) :
    ∃ e : Fin 3 → ZMod 2, ∃ w : Kˣ,
      a = binaryElement shortUnit c *
        fieldUnitOfAlgebraUnit
          (unitRepresentativeProduct
            (rankTwoSignedFundSystem K K28RealUnitSquareCover.K28_units_rank_eq_two)
            (binaryExponent e)) * w ^ 2 := by
  obtain ⟨u, y, hy⟩ := exists_short_ringUnit_mul_fieldSquare_of_principal_sq
    ha c hclass q hQ
  obtain ⟨e, z, hz⟩ := binaryUnitSquareCover_K28_rankTwoFundSystem u
  let U : Kˣ := fieldUnitOfAlgebraUnit
    (unitRepresentativeProduct
      (rankTwoSignedFundSystem K K28RealUnitSquareCover.K28_units_rank_eq_two)
      (binaryExponent e))
  have huz : fieldUnitOfAlgebraUnit u * U = z ^ 2 := hz
  have hu : fieldUnitOfAlgebraUnit u = z ^ 2 * U⁻¹ := by
    calc
      fieldUnitOfAlgebraUnit u = (fieldUnitOfAlgebraUnit u * U) * U⁻¹ := by simp
      _ = z ^ 2 * U⁻¹ := by rw [huz]
  refine ⟨e, y * z / U, ?_⟩
  change a = binaryElement shortUnit c * U * (y * z / U) ^ 2
  have hU : U * (U ^ 2)⁻¹ = U⁻¹ := by
    simp [pow_two, mul_inv_rev]
  have hrew : U * (y * z / U) ^ 2 = (y * z) ^ 2 * U⁻¹ := by
    calc
      U * (y * z / U) ^ 2 = (y * z) ^ 2 * (U * (U ^ 2)⁻¹) := by
        rw [div_pow, div_eq_mul_inv]
        ac_rfl
      _ = (y * z) ^ 2 * U⁻¹ := by rw [hU]
  rw [hy, hu]
  calc
    binaryElement shortUnit c * (z ^ 2 * U⁻¹) * y ^ 2 =
        binaryElement shortUnit c * ((y * z) ^ 2 * U⁻¹) := by
      simp only [pow_two]
      ac_rfl
    _ = binaryElement shortUnit c * U * (y * z / U) ^ 2 := by
      rw [mul_assoc (binaryElement shortUnit c) U ((y * z / U) ^ 2), hrew]

assert_axioms_only ofMul_shortBinaryClass
assert_axioms_only class_shortCorrectedIdeal
assert_axioms_only exists_toPrincipalIdeal_eq_shortCorrectedIdeal
assert_axioms_only exists_shortCorrectedIdeal_principal_of_classCharacter
assert_axioms_only toPrincipalIdeal_binaryShortElement
assert_axioms_only unitTimesFieldSquare_div_short_of_principal_sq
assert_axioms_only exists_short_ringUnit_mul_fieldSquare_of_principal_sq
assert_axioms_only exists_short_dirichlet_formula_of_principal_sq

#print sig exists_shortCorrectedIdeal_principal_of_classCharacter
#print sig exists_short_dirichlet_formula_of_principal_sq

end
end Elkies28.K28ShortClassCorrectedCover
