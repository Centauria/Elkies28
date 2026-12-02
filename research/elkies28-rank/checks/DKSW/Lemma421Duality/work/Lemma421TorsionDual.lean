import Lemma421Ext
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.GroupTheory.Torsion

/-!
# First Ext of a torsion abelian group and its rational-circle dual

The short exact sequence `0 → ℤ → ℚ → ℚ/ℤ → 0` identifies
`Ext¹(N,ℤ)` with `Hom(N,ℚ/ℤ)` whenever every element of `N` has finite
additive order.  The proof is the covariant connecting sequence, with
`Hom(N,ℚ)=0` and injectivity of `ℚ`; no finiteness assumption is needed.
-/

noncomputable section

namespace DKSW.Lemma421

open CategoryTheory
open CategoryTheory.Limits

/-- The rational model of `ℚ/ℤ`, also the target of `CharacterModule`. -/
abbrev RationalCircle := AddCircle (1 : ℚ)

/-- Inclusion of the integers in the rationals as an integer-linear map. -/
def intToRat : ℤ →ₗ[ℤ] ℚ :=
  (Int.castAddHom ℚ).toIntLinearMap

/-- Reduction of rationals modulo the integers. -/
def ratToCircle : ℚ →ₗ[ℤ] RationalCircle :=
  (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).toIntLinearMap

/-- Exactness of `ℤ → ℚ → ℚ/ℤ`. -/
theorem exact_intToRat_ratToCircle : Function.Exact intToRat ratToCircle := by
  intro q
  constructor
  · intro hq
    change (q : RationalCircle) = 0 at hq
    have hz : q ∈ AddSubgroup.zmultiples (1 : ℚ) :=
      (QuotientAddGroup.eq_zero_iff q).mp hq
    rw [AddSubgroup.mem_zmultiples_iff] at hz
    obtain ⟨n, hn⟩ := hz
    refine ⟨n, ?_⟩
    change (n : ℚ) = q
    simpa using hn
  · rintro ⟨n, rfl⟩
    change ((n : ℚ) : RationalCircle) = 0
    apply (QuotientAddGroup.eq_zero_iff ((n : ℚ))).mpr
    rw [AddSubgroup.mem_zmultiples_iff]
    exact ⟨n, by simp⟩

/-- The integer inclusion is injective. -/
theorem intToRat_injective : Function.Injective intToRat := by
  intro m n h
  exact Int.cast_injective h

/-- Reduction onto the rational circle is surjective. -/
theorem ratToCircle_surjective : Function.Surjective ratToCircle := by
  intro x
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk'_surjective
    (AddSubgroup.zmultiples (1 : ℚ)) x
  exact ⟨q, rfl⟩

/-- The presentation of `ℚ/ℤ` used for the connecting map. -/
abbrev rationalCircleShortComplex : ShortComplex (ModuleCat ℤ) :=
  ModuleCat.shortComplexOfCompEqZero intToRat ratToCircle (by
    apply LinearMap.ext
    intro n
    change ((n : ℚ) : RationalCircle) = 0
    apply (QuotientAddGroup.eq_zero_iff ((n : ℚ))).mpr
    rw [AddSubgroup.mem_zmultiples_iff]
    exact ⟨n, by simp⟩)

/-- `0 → ℤ → ℚ → ℚ/ℤ → 0` is short exact in the category of integer modules. -/
theorem rationalCircleShortExact : rationalCircleShortComplex.ShortExact :=
  ModuleCat.shortComplex_shortExact _ exact_intToRat_ratToCircle
    intToRat_injective ratToCircle_surjective

local instance rationalInjective : CategoryTheory.Injective (ModuleCat.of ℤ ℚ) :=
  (AddCommGrpCat.injective_as_module_iff ℚ).2 inferInstance

/-- A torsion abelian group has no nonzero rational-valued linear map. -/
theorem hom_rat_eq_zero_of_torsion {N : Type} [AddCommGroup N] [Module ℤ N]
    (hN : IsAddTorsion N) (f : N →ₗ[ℤ] ℚ) : f = 0 := by
  ext x
  obtain ⟨n, hnpos, hnx⟩ := (hN x).exists_nsmul_eq_zero
  have hfx : n • f x = 0 := by
    rw [← map_nsmul, hnx, map_zero]
  have hz : f x = 0 ∨ n = 0 := nsmul_eq_zero_iff.mp hfx
  exact hz.resolve_right (Nat.ne_of_gt hnpos)

/-- The covariant connecting map from rational-circle characters to first
Ext with integer coefficients. -/
def torsionDualConnectingAdd (N : Type) [AddCommGroup N] [Module ℤ N] :
    (N →ₗ[ℤ] RationalCircle) →+
      Abelian.Ext (ModuleCat.of ℤ N) (ModuleCat.of ℤ ℤ) 1 :=
  (rationalCircleShortExact.extClass.postcomp (ModuleCat.of ℤ N) (zero_add 1)).comp
    (Ext.zeroAddEquiv N RationalCircle).symm.toAddMonoidHom

/-- Injectivity of `ℚ` makes the connecting map surjective. -/
theorem torsionDualConnectingAdd_surjective (N : Type) [AddCommGroup N] [Module ℤ N] :
    Function.Surjective (torsionDualConnectingAdd N) := by
  intro x
  obtain ⟨χ, hχ⟩ := Abelian.Ext.covariant_sequence_exact₁ (ModuleCat.of ℤ N)
    rationalCircleShortExact x (Abelian.Ext.eq_zero_of_injective _) (zero_add 1)
  refine ⟨Ext.zeroAddEquiv N RationalCircle χ, ?_⟩
  change χ.comp rationalCircleShortExact.extClass (zero_add 1) = x at hχ
  change ((Ext.zeroAddEquiv N RationalCircle).symm
    (Ext.zeroAddEquiv N RationalCircle χ)).comp
      rationalCircleShortExact.extClass (zero_add 1) = x
  rwa [AddEquiv.symm_apply_apply]

/-- In the torsion case the connecting map is also injective. -/
theorem torsionDualConnectingAdd_injective {N : Type} [AddCommGroup N] [Module ℤ N]
    (hN : IsAddTorsion N) : Function.Injective (torsionDualConnectingAdd N) := by
  intro χ ψ h
  apply sub_eq_zero.mp
  obtain ⟨φ, hφ⟩ := Abelian.Ext.covariant_sequence_exact₃ (ModuleCat.of ℤ N)
    rationalCircleShortExact ((Ext.zeroAddEquiv N RationalCircle).symm (χ - ψ))
    (zero_add 1) (by
      have h0 : torsionDualConnectingAdd N (χ - ψ) = 0 := by
        rw [map_sub, h, sub_self]
      exact h0)
  have hφ0 : φ = 0 := by
    apply (Ext.zeroAddEquiv N ℚ).injective
    rw [map_zero]
    exact hom_rat_eq_zero_of_torsion hN (Ext.zeroAddEquiv N ℚ φ)
  subst φ
  apply (Ext.zeroAddEquiv N RationalCircle).symm.injective
  rw [map_zero]
  simpa using hφ.symm

/-- The connecting isomorphism for a torsion abelian group, in linear-map form. -/
def torsionCharacterExtAddEquiv {N : Type} [AddCommGroup N] [Module ℤ N]
    (hN : IsAddTorsion N) :
    (N →ₗ[ℤ] RationalCircle) ≃+
      Abelian.Ext (ModuleCat.of ℤ N) (ModuleCat.of ℤ ℤ) 1 :=
  AddEquiv.ofBijective (torsionDualConnectingAdd N)
    ⟨torsionDualConnectingAdd_injective hN, torsionDualConnectingAdd_surjective N⟩

/-- Integer-linear maps and additive homomorphisms to the rational circle are
canonically the same additive group. -/
def intLinearToCharacterAddEquiv (N : Type) [AddCommGroup N] [Module ℤ N] :
    (N →ₗ[ℤ] RationalCircle) ≃+ (N →+ RationalCircle) := by
  obtain rfl : (inferInstance : Module ℤ N) = @AddCommGroup.toIntModule N _ :=
    Subsingleton.elim _ _
  exact
    { toFun := fun f ↦ f.toAddMonoidHom
      invFun := fun f ↦ f.toIntLinearMap
      left_inv := fun f ↦ by ext x; rfl
      right_inv := fun f ↦ by ext x; rfl
      map_add' := fun f g ↦ by ext x; rfl }

/-- **First Ext of a torsion abelian group is its `ℚ/ℤ` character group.** -/
def torsionExtCharacterAddEquiv {N : Type} [AddCommGroup N] [Module ℤ N]
    (hN : IsAddTorsion N) :
    Abelian.Ext (ModuleCat.of ℤ N) (ModuleCat.of ℤ ℤ) 1 ≃+ (N →+ RationalCircle) :=
  (torsionCharacterExtAddEquiv hN).symm.trans (intLinearToCharacterAddEquiv N)

/-- The same identification as a `CharacterModule`, the standard Mathlib
spelling of the algebraic Pontryagin dual with values in `ℚ/ℤ`. -/
def torsionExtCharacterModuleAddEquiv {N : Type} [AddCommGroup N] [Module ℤ N]
    (hN : IsAddTorsion N) :
    Abelian.Ext (ModuleCat.of ℤ N) (ModuleCat.of ℤ ℤ) 1 ≃+ CharacterModule N :=
  torsionExtCharacterAddEquiv hN

end DKSW.Lemma421

end
