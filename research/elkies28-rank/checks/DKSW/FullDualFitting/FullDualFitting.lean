import LayerAwayTwo
import Lib.General.Algebra.FittingIdealDual
import Lib.General.Groups.ProfiniteCharacters
import Mathlib.Data.ZMod.QuotientRing

/-!
# Full Pontryagin-dual Fitting members from square presentations

The transpose presentation theorem in `FittingIdealDual` uses characters with
values in `ZMod d`, whereas the away-from-two interface uses the actual full
`Q/Z` contragredient.  This file constructs the equivariant identification and
descends inversion to the minus group ring.
-/

noncomputable section

open scoped MonoidAlgebra TensorProduct

namespace DKSW.FullDualFitting

open New New.OddPart New.OddPart.RitterWeiss.Tate New.BrumerStark
open DKSW.AwayTwo

/-- Postcomposition of additive homomorphisms by an additive equivalence. -/
def addHomPostcompEquiv {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (e : B ≃+ C) : (A →+ B) ≃+ (A →+ C) where
  toFun f := e.toAddMonoidHom.comp f
  invFun f := e.symm.toAddMonoidHom.comp f
  left_inv f := by
    ext x
    exact e.symm_apply_apply (f x)
  right_inv f := by
    ext x
    exact e.apply_symm_apply (f x)
  map_add' f g := by
    ext x
    simp

/-- On an `n`-torsion group, `ZMod n`-valued and `Q/Z`-valued characters agree. -/
def zmodHomEquivQZ {N : Type*} [AddCommGroup N] (d : ℕ) [NeZero d]
    (h_ann : ∀ n : N, d • n = 0) : (N →+ ZMod d) ≃+ (N →+ QZ) := by
  let e : (N →+ ZMod d) ≃ (N →+ QZ) :=
    Equiv.ofBijective (fun f : N →+ ZMod d ↦ (QZ.ofZMod d).comp f)
      (QZ.bijective_ofZMod_comp h_ann)
  exact
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := fun f g ↦ by
        ext n
        simp [e] }

/-- Linear functionals into `Z/(d)` are the same as `ZMod d` characters. -/
def linearDualZModEquiv {N : Type*} [AddCommGroup N] (d : ℕ) :
    (N →ₗ[ℤ] (ℤ ⧸ Ideal.span {(d : ℤ)})) ≃+ (N →+ ZMod d) where
  toFun f := (Int.quotientSpanNatEquivZMod d).toAddEquiv.toAddMonoidHom.comp
    f.toAddMonoidHom
  invFun f := ((Int.quotientSpanNatEquivZMod d).symm.toAddEquiv.toAddMonoidHom.comp
    f).toIntLinearMap
  left_inv f := by
    ext n
    exact (Int.quotientSpanNatEquivZMod d).symm_apply_apply (f n)
  right_inv f := by
    ext n
    exact (Int.quotientSpanNatEquivZMod d).apply_symm_apply (f n)
  map_add' f g := by
    ext n
    simp

/-- On a `d`-torsion module, its linear `Z/(d)` dual is its ordinary
`Q/Z`-valued Pontryagin dual. -/
def linearDualQZEquiv {N : Type*} [AddCommGroup N] (d : ℕ) [NeZero d]
    (h_ann : ∀ n : N, d • n = 0) :
    (N →ₗ[ℤ] (ℤ ⧸ Ideal.span {(d : ℤ)})) ≃+ (N →+ QZ) :=
  (linearDualZModEquiv (N := N) d).trans (zmodHomEquivQZ d h_ann)

/-- The two formalizations of group-ring inversion agree. -/
theorem groupRingInv_eq_groupRingInvolution {G : Type} [CommGroup G]
    (x : ℤ[G]) :
    New.Selmer.groupRingInv ℤ G x = New.OddPart.groupRingInvolution ℤ G x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g a =>
    rw [New.Selmer.groupRingInv_single, New.OddPart.groupRingInvolution_single]

/-- The full finite-level dual as an additive equivalence with the literal
`Q/Z` contragredient. -/
def pontryaginDualAddEquivQZ {G N : Type} [CommGroup G] [AddCommGroup N]
    [Module ℤ[G] N] (d : ℕ) [NeZero d] (h_ann : ∀ n : N, d • n = 0) :
    New.Selmer.PontryaginDual ℤ G (d : ℤ) N ≃+
      (contragredient (D := G) (N := N)).asModule := by
  let e := linearDualQZEquiv (N := N) d h_ann
  exact
    { toFun := fun f ↦ e f.val.toLin
      invFun := fun f ↦ ⟨⟨e.symm f⟩⟩
      left_inv := fun f ↦ by
        apply New.Selmer.TwistModule.ext
        apply New.Selmer.CovariantDual.ext
        exact e.symm_apply_apply f.val.toLin
      right_inv := fun f ↦ e.apply_symm_apply f
      map_add' := fun f g ↦ map_add e f.val.toLin g.val.toLin }

@[simp] theorem pontryaginDualAddEquivQZ_apply {G N : Type} [CommGroup G]
    [AddCommGroup N] [Module ℤ[G] N] (d : ℕ) [NeZero d]
    (h_ann : ∀ n : N, d • n = 0)
    (f : New.Selmer.PontryaginDual ℤ G (d : ℤ) N) :
    pontryaginDualAddEquivQZ (G := G) (N := N) d h_ann f =
      linearDualQZEquiv d h_ann f.val.toLin := rfl

@[simp] theorem pontryaginDual_of_smul_toLin {G N : Type} [CommGroup G]
    [AddCommGroup N] [Module ℤ[G] N] (d : ℕ) [NeZero d]
    (f : New.Selmer.PontryaginDual ℤ G (d : ℤ) N) (g : G) :
    ((MonoidAlgebra.of ℤ G g) • f).val.toLin =
      f.val.toLin.comp (Algebra.lsmul ℤ ℤ N
        (New.Selmer.groupRingInv ℤ G (MonoidAlgebra.of ℤ G g))) := rfl

/-- Equivariance of the additive identification, proved separately to keep the
group-ring actions out of the later `LinearEquiv` elaboration. -/
theorem pontryaginDualAddEquivQZ_map_smul {G N : Type} [CommGroup G]
    [AddCommGroup N] [Module ℤ[G] N] (d : ℕ) [NeZero d]
    (h_ann : ∀ n : N, d • n = 0) (r : ℤ[G])
    (f : New.Selmer.PontryaginDual ℤ G (d : ℤ) N) :
    pontryaginDualAddEquivQZ (G := G) (N := N) d h_ann (r • f) =
      r • pontryaginDualAddEquivQZ (G := G) (N := N) d h_ann f := by
  induction r using MonoidAlgebra.induction_on with
  | of g =>
    rw [contragredient_basis_smul]
    apply AddMonoidHom.ext
    intro n
    change linearDualQZEquiv d h_ann
      ((MonoidAlgebra.of ℤ G g • f).val.toLin) n =
        (linearDualQZEquiv d h_ann f.val.toLin) ((MonoidAlgebra.of ℤ G g⁻¹) • n)
    rw [pontryaginDual_of_smul_toLin, New.Selmer.groupRingInv_of]
    rfl
  | add r s hr hs =>
    simp only [add_smul]
    exact (map_add (pontryaginDualAddEquivQZ (G := G) (N := N) d h_ann)
      (r • f) (s • f)).trans (congrArg₂ (· + ·) hr hs)
  | smul z r hr =>
    calc
      pontryaginDualAddEquivQZ (G := G) (N := N) d h_ann ((z • r) • f) =
        pontryaginDualAddEquivQZ (G := G) (N := N) d h_ann (z • (r • f)) :=
          congrArg _ (smul_assoc z r f)
      _ = z • pontryaginDualAddEquivQZ (G := G) (N := N) d h_ann (r • f) :=
        map_zsmul _ _ _
      _ = z • (r • pontryaginDualAddEquivQZ (G := G) (N := N) d h_ann f) :=
        congrArg (fun x ↦ z • x) hr
      _ = (z • r) • pontryaginDualAddEquivQZ (G := G) (N := N) d h_ann f :=
        (smul_assoc z r _).symm

/-- The same identification is group-ring linear: the twist in the transpose
presentation is exactly the inverse-precomposition action of `contragredient`. -/
def pontryaginDualEquivQZ {G N : Type} [CommGroup G] [AddCommGroup N]
    [Module ℤ[G] N] (d : ℕ) [NeZero d] (h_ann : ∀ n : N, d • n = 0) :
    New.Selmer.PontryaginDual ℤ G (d : ℤ) N ≃ₗ[ℤ[G]]
      (contragredient (D := G) (N := N)).asModule :=
  { pontryaginDualAddEquivQZ (G := G) (N := N) d h_ann with
    map_smul' := fun r f ↦ by
      change pontryaginDualAddEquivQZ (G := G) (N := N) d h_ann (r • f) =
        r • pontryaginDualAddEquivQZ (G := G) (N := N) d h_ann f
      exact pontryaginDualAddEquivQZ_map_smul (G := G) (N := N) d h_ann r f }

end DKSW.FullDualFitting
