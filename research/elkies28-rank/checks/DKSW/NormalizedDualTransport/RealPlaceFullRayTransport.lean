import FullRayGroupRingPrincipal
import New.Congruences.FirstOrder.RitterWeissMinusCoefficients
import New.Congruences.FirstOrder.RibetLayerMinus
import New.Congruences.FirstOrder.LayerClassDuality
import New.Congruences.BrumerStark.DyadicIdelicAnnihilation

/-!
# One-real-place annihilation on the full ray group

`exists_real_place_ray_minus_injection` is already the source's Proposition 4.7
injection with empty finite splitting set.  This file uses its pure-tensor
formula to descend annihilation from its assembled cone to the full idelic ray
classes, and then specializes to the actual layer modulus.  It separates this
correct input from the existing `S_2`-localized layer fitting statement.
-/

noncomputable section

open NumberField
open scoped TensorProduct MonoidAlgebra NumberField.AdeleRing
  New.OddPart.RitterWeiss.Tate.DiscreteCoefficients

namespace DKSW.IdeleIdealTransport

open New New.OddPart New.OddPart.RitterWeiss New.OddPart.RitterWeiss.Tate

section GeneralRealPlace

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [IsTotallyComplex K] [IsGalois F K]

variable (w : InfinitePlace K)
local instance : Fintype (archDecomposition F w) := Fintype.ofFinite _

/-- Annihilation descends from the one-real-place assembled cone to full
idelic classes by the already-proved injective comparison map. -/
theorem idelic_annihilation_of_realPlace
    (q : FinPlace F) (c : K ≃ₐ[F] K)
    (hcsq : c * c = 1) (hcw : c • w = w)
    (z : New.Z2 (galoisClassRep F K))
    (p : New.Z2 (localRep (F := F) (Sum.inr w)))
    (h : CompatibleClasses p z (Tate.subgroupIncl (archDecomposition F w))
      (placeIntertwiner (.inr w)))
    (θ : ℤ[K ≃ₐ[F] K])
    (hθ : ∀ t : AssembledModule z (fun _ : Unit => archDecomposition F w)
        (fun _ : Unit => p) (fun _ : Unit => placeIntertwiner (F := F) (.inr w))
        (fun _ : Unit => h) (rayResidualCoefficient w q),
      (1 : ℤ_[2]) ⊗ₜ[ℤ]
        (Submodule.Quotient.mk (θ • t) :
          AssembledModule z (fun _ : Unit => archDecomposition F w)
            (fun _ : Unit => p) (fun _ : Unit => placeIntertwiner (F := F) (.inr w))
            (fun _ : Unit => h) (rayResidualCoefficient w q) ⧸
          normImage c (AssembledModule z (fun _ : Unit => archDecomposition F w)
            (fun _ : Unit => p) (fun _ : Unit => placeIntertwiner (F := F) (.inr w))
            (fun _ : Unit => h) (rayResidualCoefficient w q))) = 0)
    (x : (galoisClassRep F K).asModule) :
    (1 : ℤ_[2]) ⊗ₜ[ℤ]
      (Submodule.Quotient.mk
        ((finiteRayProjection K (rayUnits (K := K) q)).toAdditive
          ((galoisClassRep F K).asModuleEquiv (θ • x))) :
        Additive ((𝔸f K)ˣ ⧸ (principalIdele.range ⊔ rayUnits (K := K) q)) ⧸
          rayNorm (galoisClassRep F K) (rayUnits (K := K) q) c) = 0 := by
  obtain ⟨f, hf, hform⟩ := exists_real_place_ray_minus_injection w q c hcsq hcw z p h
  apply hf
  rw [map_zero, hform 1 (θ • x), Submodule.Quotient.mk_smul, map_smul]
  exact hθ _

#print axioms DKSW.IdeleIdealTransport.idelic_annihilation_of_realPlace

end GeneralRealPlace

section Layer

variable {ℓ : ℕ} [New.ThePrime ℓ]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
variable (b : ℕ) (q : FinPlace (maximalRealSubfield E))

local notation "FB" => maximalRealSubfield E
local notation "H" => layerField ℓ E b
local notation "G" => H ≃ₐ[FB] H
local notation "T" => layerPlacesAbove ℓ E b q
local notation "w" => layerRealPlace (ℓ := ℓ) (E := E) b
local notation "c" => layerAction (ℓ := ℓ) b (1 : Gal(New.Ω / E)) true

local instance : Algebra FB H := layerBaseAlgebra b
local instance : IsGalois FB H := isGalois_layer_over_real b
local instance : Fintype (archDecomposition FB w) := Fintype.ofFinite _

/-- On the cyclotomic layer, the one-real-place input yields exactly the
full-ray `rayNorm` premise consumed by the group-ring/divisor transport. -/
theorem layer_idelic_annihilation_of_realPlace
    (z : New.Z2 (galoisClassRep FB H))
    (p : New.Z2 (localRep (F := FB) (Sum.inr w)))
    (h : CompatibleClasses p z (Tate.subgroupIncl (archDecomposition FB w))
      (placeIntertwiner (.inr w)))
    (θ : ℤ[G])
    (hθ : ∀ t : AssembledModule z (fun _ : Unit => archDecomposition FB w)
        (fun _ : Unit => p) (fun _ : Unit => placeIntertwiner (F := FB) (.inr w))
        (fun _ : Unit => h) (rayResidualCoefficient w q),
      (1 : ℤ_[2]) ⊗ₜ[ℤ]
        (Submodule.Quotient.mk (θ • t) :
          AssembledModule z (fun _ : Unit => archDecomposition FB w)
            (fun _ : Unit => p) (fun _ : Unit => placeIntertwiner (F := FB) (.inr w))
            (fun _ : Unit => h) (rayResidualCoefficient w q) ⧸
          normImage c (AssembledModule z (fun _ : Unit => archDecomposition FB w)
            (fun _ : Unit => p) (fun _ : Unit => placeIntertwiner (F := FB) (.inr w))
            (fun _ : Unit => h) (rayResidualCoefficient w q))) = 0)
    (x : (galoisClassRep FB H).asModule) :
    (1 : ℤ_[2]) ⊗ₜ[ℤ]
      (Submodule.Quotient.mk
        ((finiteRayProjection H (rayIdeleSubgroup H ∅ T)).toAdditive
          ((galoisClassRep FB H).asModuleEquiv (θ • x))) :
        Additive (New.IdeleRayClassGroup H ∅ T) ⧸
          rayNorm (galoisClassRep FB H) (rayIdeleSubgroup H ∅ T) c) = 0 := by
  have hzero := idelic_annihilation_of_realPlace w q c (layerConj_sq b)
    (layerConj_fixes_place b) z p h θ hθ x
  unfold rayUnits at hzero
  rw [finiteSmoothing_layer (ℓ := ℓ) (E := E) b q] at hzero
  exact hzero

#print axioms DKSW.IdeleIdealTransport.layer_idelic_annihilation_of_realPlace

local notation "V" => rayIdeleSubgroup H ∅ T
local notation "R" => Additive (New.IdeleRayClassGroup H ∅ T)

/-- The full-ray action has an instance-independent expansion along the finite
support of the group-ring element. -/
theorem classProjection_support_smul (θ : ℤ[G])
    (x : (galoisClassRep FB H).asModule) :
    classProjection FB V (θ • x) =
      θ.coeff.sum (fun s a ↦ a • fullAutRayAction b q s (classProjection FB V x)) := by
  classical
  induction θ using MonoidAlgebra.induction_linear with
  | zero =>
      simp only [zero_smul, map_zero, MonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]
  | add θ₁ θ₂ h₁ h₂ =>
      rw [add_smul, map_add, h₁, h₂]
      simp only [MonoidAlgebra.coeff_add]
      symm
      refine Finsupp.sum_add_index' ?_ ?_
      · intro a
        exact zero_smul ℤ _
      · intro a m n
        exact add_smul m n _
  | single s n =>
      have hsingle : MonoidAlgebra.single s n • x =
          n • (MonoidAlgebra.single s (1 : ℤ) • x) := by
        rw [← smul_assoc, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsingle, map_zsmul]
      change n • classProjection FB V (integralAction _ s x) = _
      rw [classProjection_fullAutRayAction]
      simp

/-- Every minus character with values in an arbitrary `ℤ₂`-module annihilates
the full-ray word supplied by the one-real cone. -/
theorem full_ray_character_sum_of_realPlace
    (z : New.Z2 (galoisClassRep FB H))
    (p : New.Z2 (localRep (F := FB) (Sum.inr w)))
    (h : CompatibleClasses p z (Tate.subgroupIncl (archDecomposition FB w))
      (placeIntertwiner (.inr w)))
    (θ : ℤ[G])
    (hθ : ∀ t : AssembledModule z (fun _ : Unit => archDecomposition FB w)
        (fun _ : Unit => p) (fun _ : Unit => placeIntertwiner (F := FB) (.inr w))
        (fun _ : Unit => h) (rayResidualCoefficient w q),
      (1 : ℤ_[2]) ⊗ₜ[ℤ] (Submodule.Quotient.mk (θ • t) :
        AssembledModule z (fun _ : Unit => archDecomposition FB w)
          (fun _ : Unit => p) (fun _ : Unit => placeIntertwiner (F := FB) (.inr w))
          (fun _ : Unit => h) (rayResidualCoefficient w q) ⧸
        normImage c (AssembledModule z (fun _ : Unit => archDecomposition FB w)
          (fun _ : Unit => p) (fun _ : Unit => placeIntertwiner (F := FB) (.inr w))
          (fun _ : Unit => h) (rayResidualCoefficient w q))) = 0)
    {Z : Type*} [AddCommGroup Z] [Module ℤ_[2] Z] (ψ : R →+ Z)
    (hψ : ∀ y, ψ (fullStar b q y) = -ψ y) (y : R) :
    θ.coeff.sum (fun s a ↦ a • ψ (fullAutRayAction b q s y)) = 0 := by
  have hle : correction (fullStar b q) ≤ LinearMap.ker ψ.toIntLinearMap := by
    rintro _ ⟨y, rfl⟩
    change ψ (y + fullStar b q y) = 0
    rw [map_add, hψ, add_neg_cancel]
  let read := (correction (fullStar b q)).liftQ ψ.toIntLinearMap hle
  have hnorm : rayNorm (galoisClassRep FB H) V c = correction (fullStar b q) := by
    exact layer_rayNorm_eq_starRange (ℓ := ℓ) (E := E) b q ∅ (empty_stable_twist b 1 true)
  obtain ⟨x, rfl⟩ := classProjection_surjective (F := FB) V y
  have h0 := layer_idelic_annihilation_of_realPlace b q z p h θ hθ x
  rw [hnorm] at h0
  change (1 : ℤ_[2]) ⊗ₜ[ℤ]
    (Submodule.Quotient.mk (classProjection FB V (θ • x)) :
      R ⧸ correction (fullStar b q)) = 0 at h0
  rw [classProjection_support_smul] at h0
  have hz := apply_eq_zero_of_one_tmul_eq_zero read.toAddMonoidHom h0
  dsimp [read] at hz
  change ψ (θ.coeff.sum (fun s a ↦ a • fullAutRayAction b q s (classProjection FB V x))) = 0 at hz
  unfold Finsupp.sum at hz ⊢
  simpa only [map_sum, map_zsmul] using hz

/-- A normalized covariant Fitting member on the one-real-place, empty-finite-
set cone annihilates every bounded full-ray minus character. -/
theorem full_ray_boundedDual_sum_of_mem_fitt
    (z : New.Z2 (galoisClassRep FB H))
    (p : New.Z2 (localRep (F := FB) (Sum.inr w)))
    (h : CompatibleClasses p z (Tate.subgroupIncl (archDecomposition FB w))
      (placeIntertwiner (.inr w)))
    (θ : ℤ[G])
    (hfit :
      let N := AssembledModule z (fun _ : Unit => archDecomposition FB w)
        (fun _ : Unit => p) (fun _ : Unit => placeIntertwiner (F := FB) (.inr w))
        (fun _ : Unit => h) (rayResidualCoefficient w q)
      letI : CommGroup G := New.OddPart.SelmerLayer.ribetLayerCommGroup ℓ E b
      let A := New.BrumerStark.minusGroupRing ℤ_[2] G c
      letI : Algebra ℤ[G] A := New.OddPart.RitterWeiss.Tate.minusScalarAlgebra ℤ_[2] c
      ∃ hf : Module.Finite A (A ⊗[ℤ[G]] N), haveI := hf
        algebraMap ℤ[G] A θ ∈ New.Selmer.fitt A (A ⊗[ℤ[G]] N))
    (B : ℕ)
    (ψ : rayClassDualMinus ℓ E ℤ_[2] b B ∅ T
      (empty_stable_twist b 1 true) (layerPlacesAbove_stable_twist b 1 true q))
    (y : R) :
    θ.coeff.sum (fun s a ↦ a • ψ.1 (fullAutRayAction b q s y)) = 0 := by
  let N := AssembledModule z (fun _ : Unit => archDecomposition FB w)
    (fun _ : Unit => p) (fun _ : Unit => placeIntertwiner (F := FB) (.inr w))
    (fun _ : Unit => h) (rayResidualCoefficient w q)
  letI : CommGroup G := New.OddPart.SelmerLayer.ribetLayerCommGroup ℓ E b
  let A := New.BrumerStark.minusGroupRing ℤ_[2] G c
  letI : Algebra ℤ[G] A := New.OddPart.RitterWeiss.Tate.minusScalarAlgebra ℤ_[2] c
  obtain ⟨hf, hmem⟩ := hfit
  letI := hf
  have hθ : ∀ t : N, (1 : ℤ_[2]) ⊗ₜ[ℤ]
      (Submodule.Quotient.mk (θ • t) : N ⧸ normImage c N) = 0 :=
    minus_tmul_eq_zero_of_mem_fitt ℤ_[2] c N θ hmem
  exact full_ray_character_sum_of_realPlace b q z p h θ hθ ψ.1 ψ.property y

#print axioms DKSW.IdeleIdealTransport.classProjection_support_smul
#print axioms DKSW.IdeleIdealTransport.full_ray_character_sum_of_realPlace
#print axioms DKSW.IdeleIdealTransport.full_ray_boundedDual_sum_of_mem_fitt

end Layer
end DKSW.IdeleIdealTransport
