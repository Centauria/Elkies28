import FullRayGroupRingTransport

/-!
# Source idelic group-ring annihilation to an actual divisor correction

This is the direct composition of the checked full-ray group-ring expansion,
idèle/divisor equivalence, and quotient-kernel extraction.  The hypothesis is
exactly the tensor-zero conclusion produced by
`New.OddPart.RitterWeiss.Tate.dyadic_idelic_annihilation` with `S = ∅`.
The missing Tate/Fitting proof of that hypothesis is not asserted here.
-/

noncomputable section

open NumberField
open scoped TensorProduct MonoidAlgebra

namespace DKSW.IdeleIdealTransport

open New New.OddPart New.OddPart.RitterWeiss.Tate New.BrumerStark

section Layer

variable {ℓ : ℕ} [New.ThePrime ℓ]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
variable (b : ℕ) (q : FinPlace (maximalRealSubfield E))

local notation "FB" => maximalRealSubfield E
local notation "H" => layerField ℓ E b
local notation "G" => H ≃ₐ[FB] H
local notation "T" => layerPlacesAbove ℓ E b q
local notation "V" => rayIdeleSubgroup H ∅ T
local notation "D" => divisorsOff H T

local instance : Algebra FB H := layerBaseAlgebra b
local instance : IsGalois FB H := isGalois_layer_over_real b
local instance : Fintype G := Fintype.ofFinite G

/-- From the source `ℤ[G]` idelic annihilation conclusion to a genuine scaled
DKSW (10)-shaped divisor identity.  The input is not a unit, a principal
witness, or an integral (9) hypothesis; it is the projected Tate-annihilation
statement itself. -/
theorem exists_not_two_dvd_smooth_principal_correction_of_groupRing
    (θ : ℤ[G])
    (hθ : ∀ x : (galoisClassRep FB H).asModule,
      (1 : ℤ_[2]) ⊗ₜ[ℤ]
        (Submodule.Quotient.mk
          ((New.OddPart.RitterWeiss.finiteRayProjection H V).toAdditive
            ((galoisClassRep FB H).asModuleEquiv (θ • x))) :
          Additive (New.IdeleRayClassGroup H ∅ T) ⧸
            rayNorm (galoisClassRep FB H) V
              (layerAction (ℓ := ℓ) b (1 : Gal(New.Ω / E)) true)) = 0)
    (d : D) :
    ∃ Dθ : D,
      QuotientAddGroup.mk Dθ =
        (∑ s : G, θ.coeff s •
          brumerStarkRayClassAut (twistAutLayerField b (autLift b s) (autSign b s))
            (layerPlacesAbove_stable_twist b (autLift b s) (autSign b s) q)
            (QuotientAddGroup.mk d)) ∧
      ∃ m : ℤ, ¬ (2 : ℤ) ∣ m ∧
      ∃ z : Additive (New.BrumerStark.smoothUnits H T), ∃ a ca : D,
        QuotientAddGroup.mk ca =
          brumerStarkRayClassAut (twistAutLayerField b 1 true)
            (layerPlacesAbove_stable_twist b 1 true q) (QuotientAddGroup.mk a) ∧
        m • Dθ = divD H T z + (a + ca) ∧
        (∀ w ∈ T, w.valuation H (((z.toMul : Hˣ) : H) - 1) < 1) := by
  exact exists_not_two_dvd_smooth_principal_correction_of_idelic b q
    (autLift b) (autSign b) (fun s => θ.coeff s)
    (full_idelic_twist_sum_eq_zero_of_groupRing b q θ hθ) d

#print axioms DKSW.IdeleIdealTransport.exists_not_two_dvd_smooth_principal_correction_of_groupRing

end Layer
end DKSW.IdeleIdealTransport
