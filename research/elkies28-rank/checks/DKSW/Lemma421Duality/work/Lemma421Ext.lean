import Lemma421Transpose
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.GroupTheory.Torsion

/-!
# The Ext and torsion-dual identifications in DKSW Lemma 4.21

This file identifies the literal transpose cokernel from `Lemma421Transpose`
with an actual derived-category `Ext` group, and then with the `Q/Z` dual in
the torsion case.  All the identifications use the connecting homomorphisms
of the same presentations; no replacement module is introduced.
-/

noncomputable section

namespace DKSW.Lemma421

open CategoryTheory
open CategoryTheory.Limits

/-- Use the same integer-module structure on quotients as R45's linear-map
quotients, rather than the generic additive-group fallback. -/
local instance quotientIntModule (B : Type) [AddCommGroup B] [Module ℤ B]
    (p : Submodule ℤ B) : Module ℤ (B ⧸ p) :=
  Submodule.Quotient.module p

namespace Ext

/-- Degree-zero `Ext` over the integers is the ordinary linear hom space. -/
def zeroAddEquiv (M N : Type) [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N] :
    Abelian.Ext (ModuleCat.of ℤ M) (ModuleCat.of ℤ N) 0 ≃+ (M →ₗ[ℤ] N) :=
  Abelian.Ext.addEquiv₀.trans ModuleCat.homAddEquiv


end Ext

/-- The free presentation `0 → Q → B → B/range k → 0`, before its
short-exactness proof. -/
abbrev presentationShortComplex {Q B : Type} [AddCommGroup Q] [AddCommGroup B]
    [Module ℤ Q] [Module ℤ B] (k : Q →ₗ[ℤ] B) : ShortComplex (ModuleCat ℤ) :=
  ModuleCat.shortComplexOfCompEqZero k (LinearMap.range k).mkQ
    k.exact_map_mkQ_range.linearMap_comp_eq_zero

/-- An injective differential gives a genuine short exact presentation of its
cokernel. -/
theorem presentationShortExact {Q B : Type} [AddCommGroup Q] [AddCommGroup B]
    [Module ℤ Q] [Module ℤ B] (k : Q →ₗ[ℤ] B) (hk : Function.Injective k) :
    (presentationShortComplex k).ShortExact :=
  ModuleCat.shortComplex_shortExact _ k.exact_map_mkQ_range hk
    (LinearMap.range k).mkQ_surjective

/-- The connecting map from integral functionals on `Q` to `Ext¹` of the
literal cokernel of `k`. -/
def presentationConnectingAdd {Q B : Type} [AddCommGroup Q] [AddCommGroup B]
    [Module ℤ Q] [Module ℤ B] (k : Q →ₗ[ℤ] B) (hk : Function.Injective k) :
    Module.Dual ℤ Q →+
      Abelian.Ext (ModuleCat.of ℤ (B ⧸ LinearMap.range k)) (ModuleCat.of ℤ ℤ) 1 :=
  (Abelian.Ext.δ (presentationShortExact k hk) 0 1 rfl).comp
    (Ext.zeroAddEquiv Q ℤ).symm.toAddMonoidHom

/-- Its kernel is precisely the image of restriction along `k`. -/
theorem presentationConnectingAdd_eq_zero_iff {Q B : Type}
    [AddCommGroup Q] [AddCommGroup B] [Module ℤ Q] [Module ℤ B]
    (k : Q →ₗ[ℤ] B) (hk : Function.Injective k) (χ : Module.Dual ℤ Q) :
    presentationConnectingAdd k hk χ = 0 ↔ χ ∈ LinearMap.range k.dualMap := by
  constructor
  · intro hχ
    obtain ⟨x₂, hx₂⟩ := Abelian.Ext.δ_exact₁ (presentationShortExact k hk)
      (ModuleCat.of ℤ ℤ) ((Ext.zeroAddEquiv Q ℤ).symm χ) rfl hχ
    obtain ⟨φ, rfl⟩ := Abelian.Ext.addEquiv₀.symm.surjective x₂
    have hc : ModuleCat.ofHom k ≫ φ = ModuleCat.ofHom χ := by
      calc
        ModuleCat.ofHom k ≫ φ = Abelian.Ext.addEquiv₀
            ((Abelian.Ext.mk₀ (ModuleCat.ofHom k)).comp
              (Abelian.Ext.addEquiv₀.symm φ) (zero_add 0)) := by
          change ModuleCat.ofHom k ≫ φ = Abelian.Ext.addEquiv₀
            ((Abelian.Ext.mk₀ (ModuleCat.ofHom k)).comp
              (Abelian.Ext.mk₀ φ) (zero_add 0))
          rw [Abelian.Ext.mk₀_comp_mk₀]
          exact (Abelian.Ext.addEquiv₀.apply_symm_apply _).symm
        _ = Abelian.Ext.addEquiv₀ ((Ext.zeroAddEquiv Q ℤ).symm χ) :=
          congrArg Abelian.Ext.addEquiv₀ hx₂
        _ = ModuleCat.ofHom χ :=
          Abelian.Ext.addEquiv₀.apply_symm_apply _
    refine ⟨φ.hom, ?_⟩
    exact ModuleCat.hom_ext_iff.mp hc
  · rintro ⟨φ, rfl⟩
    have hx : (Ext.zeroAddEquiv Q ℤ).symm (k.dualMap φ) =
        (Abelian.Ext.mk₀ (ModuleCat.ofHom k)).comp
          (Abelian.Ext.addEquiv₀.symm (ModuleCat.ofHom φ)) (zero_add 0) := by
      apply Abelian.Ext.addEquiv₀.injective
      simp [Ext.zeroAddEquiv]
      rfl
    change Abelian.Ext.δ (presentationShortExact k hk) 0 1 rfl
      ((Ext.zeroAddEquiv Q ℤ).symm (k.dualMap φ)) = 0
    rw [hx]
    rw [Abelian.Ext.δ_apply]
    rw [ShortComplex.ShortExact.extClass_comp_assoc, smul_zero]

/-- Freeness of the middle module makes the connecting map surjective. -/
theorem presentationConnectingAdd_surjective {Q B : Type}
    [AddCommGroup Q] [AddCommGroup B] [Module ℤ Q] [Module ℤ B]
    [Module.Free ℤ B] (k : Q →ₗ[ℤ] B) (hk : Function.Injective k) :
    Function.Surjective (presentationConnectingAdd k hk) := by
  intro x
  obtain ⟨χ, hχ⟩ := Abelian.Ext.δ_exact₃ (presentationShortExact k hk)
    (ModuleCat.of ℤ ℤ) x (Abelian.Ext.eq_zero_of_projective _) rfl
  refine ⟨Ext.zeroAddEquiv Q ℤ χ, ?_⟩
  change Abelian.Ext.δ (presentationShortExact k hk) 0 1 rfl
    ((Ext.zeroAddEquiv Q ℤ).symm (Ext.zeroAddEquiv Q ℤ χ)) = x
  rwa [AddEquiv.symm_apply_apply]

/-- The connecting map as an integer-linear map. -/
def presentationConnecting {Q B : Type} [AddCommGroup Q] [AddCommGroup B]
    [Module ℤ Q] [Module ℤ B] (k : Q →ₗ[ℤ] B) (hk : Function.Injective k) :
    Module.Dual ℤ Q →ₗ[ℤ]
      Abelian.Ext (ModuleCat.of ℤ (B ⧸ LinearMap.range k)) (ModuleCat.of ℤ ℤ) 1 :=
  (presentationConnectingAdd k hk).toIntLinearMap

/-- The induced map on R45's literal transpose cokernel. -/
def presentationConnectingOnCoker {Q B : Type} [AddCommGroup Q] [AddCommGroup B]
    [Module ℤ Q] [Module ℤ B] (k : Q →ₗ[ℤ] B) (hk : Function.Injective k) :
    transposeCoker k →ₗ[ℤ]
      Abelian.Ext (ModuleCat.of ℤ (B ⧸ LinearMap.range k)) (ModuleCat.of ℤ ℤ) 1 :=
  (LinearMap.range k.dualMap).liftQ (presentationConnecting k hk) (by
    intro χ hχ
    rw [LinearMap.mem_ker]
    exact (presentationConnectingAdd_eq_zero_iff k hk χ).2 hχ)

/-- The induced map descends injectively. -/
theorem presentationConnectingOnCoker_injective {Q B : Type}
    [AddCommGroup Q] [AddCommGroup B] [Module ℤ Q] [Module ℤ B]
    (k : Q →ₗ[ℤ] B) (hk : Function.Injective k) :
    Function.Injective (presentationConnectingOnCoker k hk) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro y
  refine QuotientAddGroup.induction_on y ?_
  intro χ hy
  apply (Submodule.Quotient.mk_eq_zero _).2
  apply (presentationConnectingAdd_eq_zero_iff k hk χ).1
  exact hy

/-- **The R45 transpose cokernel is the actual first Ext group of the same
presentation cokernel.** -/
def transposeCokerExtEquiv {Q B : Type} [AddCommGroup Q] [AddCommGroup B]
    [Module ℤ Q] [Module ℤ B] [Module.Free ℤ B]
    (k : Q →ₗ[ℤ] B) (hk : Function.Injective k) :
    transposeCoker k ≃ₗ[ℤ]
      Abelian.Ext (ModuleCat.of ℤ (B ⧸ LinearMap.range k)) (ModuleCat.of ℤ ℤ) 1 :=
  LinearEquiv.ofBijective (presentationConnectingOnCoker k hk)
    ⟨presentationConnectingOnCoker_injective k hk,
      fun x ↦ by
        obtain ⟨χ, hχ⟩ := presentationConnectingAdd_surjective k hk x
        exact ⟨(LinearMap.range k.dualMap).mkQ χ, hχ⟩⟩

end DKSW.Lemma421

end
