import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import K28Audit.AxiomCheck

/-!
# A finite linear-algebra core for evaluated characters

The arithmetic input is the existence of a coefficient vector in a certified
range `range N`. The small-prime rows kill the unique coefficients supplied by
injectivity of `N`. Nothing here assumes generation or an integral class-group
presentation. Keeping this general avoids replaying the number-field
normalizations while reducing submodules.
-/

open scoped Classical

namespace Elkies28.LocalizedEvaluationBoundCore

/-- Range and restriction constrain a finite linear space modulo the fibre of
its evaluation map. In the application `f = characterEvaluation`, the vectors
of `N` are the certified right-kernel representatives and `C` is the genuine
small-place restriction. -/
theorem range_finrank_add_restriction_finrank_le
    {F V W U T : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Finite V]
    [AddCommGroup W] [Module F W]
    [AddCommGroup U] [Module F U] [Finite U]
    [AddCommGroup T] [Module F T] [Finite T]
    (f : V →ₗ[F] W) (N : U →ₗ[F] W) (C : U →ₗ[F] T)
    (hN : Function.Injective N) (hfN : LinearMap.range f ≤ LinearMap.range N)
    (hC : ∀ (v : V) (u : U), f v = N u → C u = 0) :
    Module.finrank F (LinearMap.range f) + Module.finrank F (LinearMap.range C) ≤
      Module.finrank F (LinearMap.range N) := by
  let E : U ≃ₗ[F] LinearMap.range N := LinearEquiv.ofInjective N hN
  let g : LinearMap.range N →ₗ[F] T := C.comp E.symm.toLinearMap
  have hfk : Submodule.comap (LinearMap.range N).subtype (LinearMap.range f) ≤
      LinearMap.ker g := by
    intro y hy
    change y.1 ∈ LinearMap.range f at hy
    obtain ⟨v, hv⟩ := hy
    obtain ⟨u, hu0⟩ := hfN ⟨v, hv⟩
    have hu : f v = N u := hv.trans hu0.symm
    change g y = 0
    have heq : E.symm y = u := by
      apply hN
      calc
        N (E.symm y) = (E (E.symm y)).1 := rfl
        _ = f v := (congrArg Subtype.val (E.apply_symm_apply y)).trans hv.symm
        _ = N u := hu
    change C (E.symm y) = 0
    rw [heq]
    exact hC v u hu
  let j : LinearMap.range f →ₗ[F]
      Submodule.comap (LinearMap.range N).subtype (LinearMap.range f) :=
    { toFun := fun x => ⟨⟨x.1, hfN x.2⟩, x.2⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hdom : Module.finrank F (LinearMap.range f) ≤
      Module.finrank F (Submodule.comap (LinearMap.range N).subtype (LinearMap.range f)) := by
    apply LinearMap.finrank_le_finrank_of_injective (f := j)
    intro x y hxy
    apply SetCoe.ext
    exact congrArg (fun z : Submodule.comap (LinearMap.range N).subtype
      (LinearMap.range f) => z.1.1) hxy
  have hle : Module.finrank F (LinearMap.range f) ≤ Module.finrank F (LinearMap.ker g) :=
    hdom.trans (Submodule.finrank_mono hfk)
  have hr : Module.finrank F (LinearMap.range g) + Module.finrank F (LinearMap.ker g) =
      Module.finrank F (LinearMap.range N) :=
    LinearMap.finrank_range_add_finrank_ker g
  have hg : LinearMap.range g = LinearMap.range C := by
    apply le_antisymm
    · exact LinearMap.range_comp_le_range _ _
    · rintro _ ⟨u, rfl⟩
      refine ⟨E u, ?_⟩
      change C (E.symm (E u)) = C u
      rw [E.symm_apply_apply]
  rw [hg] at hr
  omega

/-- The concrete `20, 5` budget used for the localized K28 class group. All
arithmetic certificates are hypotheses; the kernel fibre is not claimed zero. -/
theorem finrank_le_fifteen_add_finrank_ker_of_restriction
    {F V W U T : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Finite V]
    [AddCommGroup W] [Module F W]
    [AddCommGroup U] [Module F U] [Finite U]
    [AddCommGroup T] [Module F T] [Finite T]
    (f : V →ₗ[F] W) (N : U →ₗ[F] W) (C : U →ₗ[F] T)
    (hN : Function.Injective N) (hfN : LinearMap.range f ≤ LinearMap.range N)
    (hC : ∀ (v : V) (u : U), f v = N u → C u = 0)
    (hNdim : Module.finrank F (LinearMap.range N) = 20)
    (hCdim : 5 ≤ Module.finrank F (LinearMap.range C)) :
    Module.finrank F V ≤ 15 + Module.finrank F (LinearMap.ker f) := by
  have h := range_finrank_add_restriction_finrank_le f N C hN hfN hC
  rw [hNdim] at h
  calc
    _ = Module.finrank F (LinearMap.range f) + Module.finrank F (LinearMap.ker f) :=
      (LinearMap.finrank_range_add_finrank_ker f).symm
    _ ≤ _ := by omega

end Elkies28.LocalizedEvaluationBoundCore

assert_axioms_only Elkies28.LocalizedEvaluationBoundCore.range_finrank_add_restriction_finrank_le
assert_axioms_only Elkies28.LocalizedEvaluationBoundCore.finrank_le_fifteen_add_finrank_ker_of_restriction
