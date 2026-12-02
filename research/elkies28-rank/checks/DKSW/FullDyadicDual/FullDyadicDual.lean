import RealPlaceFullRayTransport
import PrimaryKernel

/-!
# Unbounded full-dual dyadic annihilation

The normalized one-real, empty-finite-set covariant Fitting input is upgraded
from bounded primary characters to arbitrary anti-invariant `Q/Z`-characters.
The proof uses the actual finite Galois action, primary projection, and the CRT
complement. It is a dyadic full-dual annihilation theorem, not an Away(2) or
Fitting-ideal statement.
-/

noncomputable section

open NumberField
open scoped TensorProduct MonoidAlgebra NumberField.AdeleRing
  New.OddPart.RitterWeiss.Tate.DiscreteCoefficients

namespace DKSW.FullDyadicDual

open New New.OddPart New.OddPart.RitterWeiss New.OddPart.RitterWeiss.Tate
open New.OddPart.SelmerLayer ERH.LiteratureInputs DKSW.IdeleIdealTransport

section Layer

local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
variable (b : ℕ) (q : FinPlace (maximalRealSubfield E))

local notation "FB" => maximalRealSubfield E
local notation "HH" => layerField 2 E b
local notation "G" => HH ≃ₐ[FB] HH
local notation "T" => layerPlacesAbove 2 E b q
local notation "R" => Additive (New.IdeleRayClassGroup HH ∅ T)
local notation "w" => layerRealPlace (ℓ := 2) (E := E) b
local notation "cG" => layerAction (ℓ := 2) (E := E) b (1 : Gal(New.Ω / E)) true
local notation "cR" => AddEquiv.toAddMonoidHom (fullStar b q)
local notation "FD" => antiInvariantDual QZ cR

local instance : Algebra FB HH := layerBaseAlgebra b
local instance : IsGalois FB HH := isGalois_layer_over_real b
local instance : Fintype (archDecomposition FB w) :=
  Fintype.ofFinite _

/-- Projection to full ray classes intertwines complex conjugation. -/
theorem classProjection_fullStar (x : (galoisClassRep FB HH).asModule) :
    classProjection FB (rayIdeleSubgroup HH ∅ T)
      (integralAction _ (layerAction b (1 : Gal(New.Ω / E)) true) x) =
    fullStar b q (classProjection FB (rayIdeleSubgroup HH ∅ T) x) := by
  exact finiteRayProjection_equivariant (rayIdeleSubgroup HH ∅ T)
    (layerAction b (1 : Gal(New.Ω / E)) true) cR (fun _ ↦ rfl) x

/-- Every actual full-ray Galois twist commutes with complex conjugation. -/
theorem fullAutRayAction_commutes_star (s : G) (y : R) :
    fullAutRayAction b q s (fullStar b q y) =
      fullStar b q (fullAutRayAction b q s y) := by
  obtain ⟨x, rfl⟩ := classProjection_surjective (F := FB) (rayIdeleSubgroup HH ∅ T) y
  rw [← classProjection_fullAutRayAction, ← classProjection_fullStar,
    ← classProjection_fullAutRayAction, ← classProjection_fullStar]
  have hc := integralAction_commute (galoisClassRep FB HH).asModule
    (layerAction_commutes_star b (autLift b s) (autSign b s)) x
  rw [layerAction_autLift] at hc
  exact congrArg (classProjection FB (rayIdeleSubgroup HH ∅ T)) hc

/-- Precomposition by an actual layer automorphism on unbounded characters. -/
def fullDualTwist (s : G) (f : FD) : FD where
  val := f.val.comp (fullAutRayAction b q s).toAddMonoidHom
  property := by
    apply AddMonoidHom.ext
    intro y
    change f.val (fullAutRayAction b q s (fullStar b q y)) =
      -f.val (fullAutRayAction b q s y)
    rw [fullAutRayAction_commutes_star]
    exact DFunLike.congr_fun f.property _

/-- The finite-support group-ring word on the unbounded full Pontryagin dual. -/
def fullDualWord (θ : ℤ[G]) (f : FD) : FD :=
  θ.coeff.sum (fun s a ↦ a • fullDualTwist (b := b) (q := q) s f)

/-- Convert the primary component of an unbounded character to the literal
bounded dyadic ray-class dual used by the normalized transport theorem. -/
noncomputable def layerBoundedProjection {B t : ℕ} [NeZero (2 ^ B * t)]
    (ht : (2 ^ B).Coprime t) (hexp : ∀ a : R, (2 ^ B * t) • a = 0) (f : FD) :
    rayClassDualMinus 2 E ℤ_[2] b B ∅ T
      (empty_stable_twist b 1 true) (layerPlacesAbove_stable_twist b 1 true q) := by
  let x := postcompose cR (SelmerLayer.boundedCoeff 2 B).symm.toAddMonoidHom
    (primaryCharacter ht cR hexp f)
  refine ⟨x.val, ?_⟩
  intro y
  have hy := DFunLike.congr_fun x.property y
  change x.val ((starRayClassAut b (empty_stable_twist b 1 true)
    (layerPlacesAbove_stable_twist b 1 true q)).toAdditive y) = -x.val y
  change x.val (fullStar b q y) = -x.val y at hy
  exact hy

/-- Primary projection expands a full-dual group-ring word as the same finite
sum OF precomposed characters used by the bounded transport theorem. -/
theorem primaryCharacter_fullDualWord_apply {B t : ℕ} [NeZero (2 ^ B * t)]
    (ht : (2 ^ B).Coprime t) (hexp : ∀ a : R, (2 ^ B * t) • a = 0)
    (θ : ℤ[G]) (f : FD) (y : R) :
    (primaryCharacter ht cR hexp (fullDualWord (b := b) (q := q) θ f)).val y =
      θ.coeff.sum (fun s a ↦ a • (primaryCharacter ht cR hexp f).val
        (fullAutRayAction b q s y)) := by
  change (primaryCharacter ht cR hexp
    (θ.coeff.sum (fun s a ↦ a • fullDualTwist (b := b) (q := q) s f))).val y = _
  unfold Finsupp.sum
  simp only [map_sum, AddSubmonoidClass.coe_finsetSum,
    AddMonoidHom.finsetSum_apply, map_zsmul]
  apply Finset.sum_congr rfl
  intro s hs
  exact congrArg (θ.coeff s • ·) (primaryCharacter_precomp_apply ht cR hexp
    (fullAutRayAction b q s).toAddMonoidHom f (fullDualTwist (b := b) (q := q) s f) rfl y)

set_option maxHeartbeats 12000000

/-- **Unbounded full-dual dyadic annihilation.** The normalized covariant
member on the one-real, empty-finite-set cone annihilates every anti-invariant
`Q/Z`-character after scalar extension to `ℤ_2`. There is no depth bound in
this conclusion and no odd-prime guard. -/
theorem one_tmul_fullDualWord_eq_zero_of_mem_fitt
    (z : New.Z2 (galoisClassRep FB HH))
    (p : New.Z2 (localRep (F := FB) (Sum.inr w)))
    (h : CompatibleClasses p z
      (Tate.subgroupIncl (archDecomposition FB w))
      (placeIntertwiner (.inr w)))
    (θ : ℤ[G])
    (hfit :
      let N := AssembledModule z (fun _ : Unit => archDecomposition FB w)
        (fun _ : Unit => p) (fun _ : Unit => placeIntertwiner (F := FB) (.inr w))
        (fun _ : Unit => h) (rayResidualCoefficient w q)
      letI : CommGroup G := New.OddPart.SelmerLayer.ribetLayerCommGroup 2 E b
      let A := New.BrumerStark.minusGroupRing ℤ_[2] G cG
      letI : Algebra ℤ[G] A := New.OddPart.RitterWeiss.Tate.minusScalarAlgebra ℤ_[2] cG
      ∃ hf : Module.Finite A (A ⊗[ℤ[G]] N), haveI := hf
        algebraMap ℤ[G] A θ ∈ New.Selmer.fitt A (A ⊗[ℤ[G]] N))
    (f : FD) :
    (1 : ℤ_[2]) ⊗ₜ[ℤ] fullDualWord (b := b) (q := q) θ f = 0 := by
  obtain ⟨B, hB, t, ht, hcop, hn⟩ :=
    SelmerLayer.fullModulus (H := HH) (S' := T)
      (finite_layerPlacesAbove (ℓ := 2) (E := E) b q) Nat.prime_two 1
  letI : NeZero (2 ^ B * t) :=
    ⟨(Nat.mul_pos (pow_pos Nat.prime_two.pos B) ht).ne'⟩
  have hexp : ∀ a : R, (2 ^ B * t) • a = 0 := by
    intro a
    obtain ⟨d, rfl⟩ := SelmerLayer.divisorToRay_surjective a
    rw [← map_nsmul]
    exact SelmerLayer.divisorToRay_zero (hn d)
  apply one_tmul_eq_zero_of_primaryCharacter_eq_zero_two hB hcop cR hexp
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro y
  rw [primaryCharacter_fullDualWord_apply]
  let ψ := layerBoundedProjection b q hcop hexp f
  have hψ (s : G) :
      (SelmerLayer.boundedCoeff 2 B) (ψ.1 (fullAutRayAction b q s y)) =
        (primaryCharacter hcop cR hexp f).val (fullAutRayAction b q s y) := by
    change (SelmerLayer.boundedCoeff 2 B)
      ((SelmerLayer.boundedCoeff 2 B).symm
        ((primaryCharacter hcop cR hexp f).val (fullAutRayAction b q s y))) = _
    exact AddEquiv.apply_symm_apply _ _
  have hb := full_ray_boundedDual_sum_of_mem_fitt b q z p h θ hfit B ψ y
  have hbmap := congrArg (SelmerLayer.boundedCoeff 2 B) hb
  rw [map_zero] at hbmap
  unfold Finsupp.sum at hbmap ⊢
  simp only [map_sum, map_zsmul] at hbmap
  simp_rw [hψ] at hbmap
  exact hbmap

set_option maxHeartbeats 4000000

#print axioms classProjection_fullStar
#print axioms fullAutRayAction_commutes_star
#print axioms fullDualTwist
#print axioms fullDualWord
#print axioms layerBoundedProjection
#print axioms primaryCharacter_fullDualWord_apply
#print axioms one_tmul_fullDualWord_eq_zero_of_mem_fitt

end Layer
end DKSW.FullDyadicDual
