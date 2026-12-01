import FullRayGroupRingPrincipal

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

end Layer
end DKSW.IdeleIdealTransport
