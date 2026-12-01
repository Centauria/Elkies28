import FullRayPrincipalCorrection
import New.Congruences.FirstOrder.RitterWeissLayerGroup

/-!
# Source group-ring action on the full layer ray group

`dyadic_idelic_annihilation` acts by an element of `ℤ[G]` on the full Galois
class representation before projecting to ray classes.  This file expands that
action on `S = ∅`.  Every actual layer automorphism is replaced by its signed
native representative supplied by the proved theorem `exists_layerAction`.
The resulting finite sum is exactly the input of the full-ray divisor transport.
-/

noncomputable section

open NumberField
open scoped TensorProduct MonoidAlgebra

namespace DKSW.IdeleIdealTransport

open New New.OddPart New.OddPart.RitterWeiss.Tate

section Layer

variable {ℓ : ℕ} [New.ThePrime ℓ]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
variable (b : ℕ) (q : FinPlace (maximalRealSubfield E))

local notation "FB" => maximalRealSubfield E
local notation "H" => layerField ℓ E b
local notation "G" => H ≃ₐ[FB] H
local notation "T" => layerPlacesAbove ℓ E b q
local notation "V" => rayIdeleSubgroup H ∅ T
local notation "R" => Additive (New.IdeleRayClassGroup H ∅ T)

local instance : Algebra FB H := layerBaseAlgebra b
local instance : IsGalois FB H := isGalois_layer_over_real b
local instance : Fintype G := Fintype.ofFinite G

/-- A signed native lift of an actual automorphism of the layer. -/
def autLift (s : G) : Gal(New.Ω / E) := (exists_layerAction b s).choose

/-- The sign of the chosen native lift. -/
def autSign (s : G) : Bool := (exists_layerAction b s).choose_spec.choose

@[simp] theorem layerAction_autLift (s : G) :
    layerAction (ℓ := ℓ) b (autLift b s) (autSign b s) = s :=
  (exists_layerAction b s).choose_spec.choose_spec

/-- The full-ray action attached to an actual layer automorphism. -/
def fullAutRayAction (s : G) : R ≃+ R :=
  (twistRayClassAut b (autLift b s) (autSign b s)
    (empty_stable_twist b (autLift b s) (autSign b s))
    (layerPlacesAbove_stable_twist b (autLift b s) (autSign b s) q)).toAdditive

/-- Projection intertwines every actual automorphism, on the full ray group. -/
theorem classProjection_fullAutRayAction (s : G)
    (x : (galoisClassRep FB H).asModule) :
    classProjection FB V (integralAction _ s x) = fullAutRayAction b q s (classProjection FB V x) := by
  have h := finiteRayProjection_equivariant (F := FB) V
    (layerAction (ℓ := ℓ) b (autLift b s) (autSign b s))
    (fullAutRayAction b q s).toAddMonoidHom (fun _ ↦ rfl) x
  rw [layerAction_autLift] at h
  exact h

/-- Expansion of the genuine integral group-ring action after projection.
No new module structure on ray classes is introduced: this is an equality of
finite sums deduced from the source representation. -/
theorem classProjection_groupRing_smul (θ : ℤ[G])
    (x : (galoisClassRep FB H).asModule) :
    classProjection FB V (θ • x) =
      ∑ s : G, θ.coeff s • fullAutRayAction b q s (classProjection FB V x) := by
  classical
  induction θ using MonoidAlgebra.induction_linear with
  | zero =>
      simp only [zero_smul, MonoidAlgebra.coeff_zero, Finsupp.coe_zero,
        Pi.zero_apply, Finset.sum_const_zero]
      exact map_zero _
  | add θ₁ θ₂ h₁ h₂ =>
      rw [add_smul, map_add, h₁, h₂, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s hs
      simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul]
  | single s n =>
      have hsingle : MonoidAlgebra.single s n • x =
          n • (MonoidAlgebra.single s (1 : ℤ) • x) := by
        rw [← smul_assoc, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsingle, map_zsmul]
      change n • classProjection FB V (integralAction _ s x) = _
      rw [classProjection_fullAutRayAction]
      have hsum := Fintype.sum_eq_single (f := fun t : G =>
        (MonoidAlgebra.single s n).coeff t • fullAutRayAction b q t (classProjection FB V x)) s
        (fun t hts => by simp [Ne.symm hts])
      simpa [Finsupp.single_apply] using hsum.symm

/-- The correction quotient obtained by rewriting the source `rayNorm` on the
empty finite splitting set. -/
abbrev fullStar : R ≃+ R :=
  (starRayClassAut b (empty_stable_twist b 1 true)
    (layerPlacesAbove_stable_twist b 1 true q)).toAdditive

/-- Convert the literal `rayNorm` tensor premise used by
`dyadic_idelic_annihilation` to the finite-sum form on full idelic classes. -/
theorem full_idelic_sum_eq_zero_of_groupRing
    (θ : ℤ[G])
    (hθ : ∀ x : (galoisClassRep FB H).asModule,
      (1 : ℤ_[2]) ⊗ₜ[ℤ]
        (Submodule.Quotient.mk
          ((New.OddPart.RitterWeiss.finiteRayProjection H V).toAdditive
            ((galoisClassRep FB H).asModuleEquiv (θ • x))) :
          R ⧸ rayNorm (galoisClassRep FB H) V
            (layerAction (ℓ := ℓ) b (1 : Gal(New.Ω / E)) true)) = 0)
    (y : R) :
    (1 : ℤ_[2]) ⊗ₜ[ℤ]
      (Submodule.Quotient.mk
        (∑ s : G, θ.coeff s • fullAutRayAction b q s y) : R ⧸ correction (fullStar b q)) = 0 := by
  have hnorm : rayNorm (galoisClassRep FB H) V
      (layerAction (ℓ := ℓ) b (1 : Gal(New.Ω / E)) true) = correction (fullStar b q) := by
    exact layer_rayNorm_eq_starRange (ℓ := ℓ) (E := E) b q ∅ (empty_stable_twist b 1 true)
  obtain ⟨x, rfl⟩ := classProjection_surjective (F := FB) V y
  have h := hθ x
  rw [hnorm] at h
  change (1 : ℤ_[2]) ⊗ₜ[ℤ]
    (Submodule.Quotient.mk (classProjection FB V (θ • x)) :
      R ⧸ correction (fullStar b q)) = 0 at h
  rw [classProjection_groupRing_smul] at h
  exact h

/-- The same conversion with the native signed lifts displayed explicitly, so
it can be passed directly to the full-ray principal-correction theorem. -/
theorem full_idelic_twist_sum_eq_zero_of_groupRing
    (θ : ℤ[G]) (hθ : ∀ x : (galoisClassRep FB H).asModule,
      (1 : ℤ_[2]) ⊗ₜ[ℤ]
        (Submodule.Quotient.mk
          ((New.OddPart.RitterWeiss.finiteRayProjection H V).toAdditive
            ((galoisClassRep FB H).asModuleEquiv (θ • x))) :
          R ⧸ rayNorm (galoisClassRep FB H) V
            (layerAction (ℓ := ℓ) b (1 : Gal(New.Ω / E)) true)) = 0) :
    ∀ y : R,
      (1 : ℤ_[2]) ⊗ₜ[ℤ]
        (Submodule.Quotient.mk
          (∑ s : G, θ.coeff s • (twistRayClassAut b (autLift b s) (autSign b s)
            (empty_stable_twist b (autLift b s) (autSign b s))
            (layerPlacesAbove_stable_twist b (autLift b s) (autSign b s) q)).toAdditive y) :
          R ⧸ correction (fullStar b q)) = 0 := by
  intro y
  exact full_idelic_sum_eq_zero_of_groupRing b q θ hθ y

#print axioms DKSW.IdeleIdealTransport.layerAction_autLift
#print axioms DKSW.IdeleIdealTransport.classProjection_fullAutRayAction
#print axioms DKSW.IdeleIdealTransport.classProjection_groupRing_smul
#print axioms DKSW.IdeleIdealTransport.full_idelic_sum_eq_zero_of_groupRing
#print axioms DKSW.IdeleIdealTransport.full_idelic_twist_sum_eq_zero_of_groupRing

end Layer
end DKSW.IdeleIdealTransport
