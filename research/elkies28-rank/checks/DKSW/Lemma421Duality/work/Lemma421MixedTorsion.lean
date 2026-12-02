import Lemma421TorsionDual
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Restriction of first Ext to the torsion submodule

For an abelian group `N` whose quotient by its torsion submodule is free,
restriction gives an isomorphism `Ext¹(N,ℤ) ≃ Ext¹(N_tors,ℤ)`.  This follows
from the contravariant long exact sequence and projectivity of the quotient.
For finitely generated `N`, freeness of the quotient is automatic.  Together
with `Lemma421TorsionDual`, this identifies `Ext¹(N,ℤ)` with the character
module of exactly the torsion submodule.
-/

noncomputable section

namespace DKSW.Lemma421

open CategoryTheory
open CategoryTheory.Limits

local instance mixedQuotientIntModule (B : Type) [AddCommGroup B] [Module ℤ B]
    (p : Submodule ℤ B) : Module ℤ (B ⧸ p) :=
  Submodule.Quotient.module p

local instance mixedSubtypeIntModule (B : Type) [AddCommGroup B] [Module ℤ B]
    (p : Submodule ℤ B) : Module ℤ p :=
  p.module

/-- The torsion-submodule presentation of an abelian group. -/
abbrev torsionShortComplex (N : Type) [AddCommGroup N] [Module ℤ N] :
    ShortComplex (ModuleCat ℤ) :=
  ModuleCat.shortComplexOfCompEqZero (Submodule.torsion ℤ N).subtype
    (Submodule.torsion ℤ N).mkQ
    (LinearMap.exact_subtype_mkQ (Submodule.torsion ℤ N)).linearMap_comp_eq_zero

/-- The torsion-submodule presentation is short exact. -/
theorem torsionShortExact (N : Type) [AddCommGroup N] [Module ℤ N] :
    (torsionShortComplex N).ShortExact :=
  ModuleCat.shortComplex_shortExact _
    (LinearMap.exact_subtype_mkQ (Submodule.torsion ℤ N))
    (Submodule.torsion ℤ N).injective_subtype
    (Submodule.torsion ℤ N).mkQ_surjective

/-- Precomposition with the torsion inclusion on first Ext. -/
def extRestrictionToTorsion (N : Type) [AddCommGroup N] [Module ℤ N] :
    Abelian.Ext (ModuleCat.of ℤ N) (ModuleCat.of ℤ ℤ) 1 →+
      Abelian.Ext (ModuleCat.of ℤ (Submodule.torsion ℤ N)) (ModuleCat.of ℤ ℤ) 1 :=
  (Abelian.Ext.mk₀ (ModuleCat.ofHom (Submodule.torsion ℤ N).subtype)).precomp
    (ModuleCat.of ℤ ℤ) (zero_add 1)

/-- Restriction is injective when the torsion-free quotient is projective. -/
theorem extRestrictionToTorsion_injective (N : Type) [AddCommGroup N] [Module ℤ N]
    [Module.Free ℤ (N ⧸ Submodule.torsion ℤ N)] :
    Function.Injective (extRestrictionToTorsion N) := by
  intro x y h
  change (Abelian.Ext.mk₀ (ModuleCat.ofHom (Submodule.torsion ℤ N).subtype)).comp
    x (zero_add 1) = (Abelian.Ext.mk₀
      (ModuleCat.ofHom (Submodule.torsion ℤ N).subtype)).comp y (zero_add 1) at h
  apply sub_eq_zero.mp
  obtain ⟨z, hz⟩ := Abelian.Ext.contravariant_sequence_exact₂ (torsionShortExact N)
    (ModuleCat.of ℤ ℤ) (x - y) (by
      have hh : extRestrictionToTorsion N x = extRestrictionToTorsion N y := h
      have h0 : extRestrictionToTorsion N (x - y) = 0 := by
        rw [map_sub, hh, sub_self]
      exact h0)
  have hz0 : z = 0 := Abelian.Ext.eq_zero_of_projective z
  subst z
  simpa using hz.symm

/-- Restriction is surjective when the torsion-free quotient is projective. -/
theorem extRestrictionToTorsion_surjective (N : Type) [AddCommGroup N] [Module ℤ N]
    [Module.Free ℤ (N ⧸ Submodule.torsion ℤ N)] :
    Function.Surjective (extRestrictionToTorsion N) := by
  intro x
  obtain ⟨y, hy⟩ := Abelian.Ext.contravariant_sequence_exact₁ (torsionShortExact N)
    (ModuleCat.of ℤ ℤ) x (show 1 + 1 = 2 by rfl)
    (Abelian.Ext.eq_zero_of_projective _)
  exact ⟨y, hy⟩

/-- First Ext restricts isomorphically to the torsion submodule whenever the
quotient by torsion is free. -/
def extTorsionRestrictionAddEquiv (N : Type) [AddCommGroup N] [Module ℤ N]
    [Module.Free ℤ (N ⧸ Submodule.torsion ℤ N)] :
    Abelian.Ext (ModuleCat.of ℤ N) (ModuleCat.of ℤ ℤ) 1 ≃+
      Abelian.Ext (ModuleCat.of ℤ (Submodule.torsion ℤ N)) (ModuleCat.of ℤ ℤ) 1 :=
  AddEquiv.ofBijective (extRestrictionToTorsion N)
    ⟨extRestrictionToTorsion_injective N, extRestrictionToTorsion_surjective N⟩

/-- The torsion submodule is torsion in the elementary additive-order sense. -/
theorem torsionSubmodule_isAddTorsion (N : Type) [AddCommGroup N] [Module ℤ N] :
    IsAddTorsion (Submodule.torsion ℤ N) := by
  apply isAddTorsion_iff_isTorsion_int.mpr
  rw [show (@AddCommGroup.toIntModule (Submodule.torsion ℤ N) _) =
    (Submodule.torsion ℤ N).module from Subsingleton.elim _ _]
  exact Submodule.torsion_isTorsion (R := ℤ) (M := N)

/-- For a finitely generated abelian group, first Ext is the character module
of its literal torsion submodule. -/
def finiteExtTorsionCharacterModuleAddEquiv (N : Type) [AddCommGroup N] [Module ℤ N]
    [Module.Finite ℤ N] :
    Abelian.Ext (ModuleCat.of ℤ N) (ModuleCat.of ℤ ℤ) 1 ≃+
      CharacterModule (Submodule.torsion ℤ N) :=
  (extTorsionRestrictionAddEquiv N).trans
    (torsionExtCharacterModuleAddEquiv (torsionSubmodule_isAddTorsion N))

/-- The torsion module over `ℤ` and the additive torsion subgroup are the same
subtype up to the canonical congruence. -/
def torsionSubmoduleAddEquiv (N : Type) [AddCommGroup N] [Module ℤ N] :
    (Submodule.torsion ℤ N) ≃+ (AddCommGroup.torsion N) := by
  obtain rfl : (inferInstance : Module ℤ N) = @AddCommGroup.toIntModule N _ :=
    Subsingleton.elim _ _
  exact AddEquiv.addSubgroupCongr Submodule.torsion_int

end DKSW.Lemma421

end
