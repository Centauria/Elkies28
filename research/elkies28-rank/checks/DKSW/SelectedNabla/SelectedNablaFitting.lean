import SelectedNablaPrelude
import New.Congruences.BrumerStark.RibetNablaFitting

/-!
# The selected dyadic Nabla/Ribet Fitting assembly

This file joins the generalized-Ribet surjection on a genuine module `N` to the
analytic length comparison on the *same* canonical `markedEmpty` Tate square.
No Fitting inclusion on that square is assumed.
-/

noncomputable section

open IsDedekindDomain NumberField Set Subgroup Units QuotientGroup
open scoped Classical Pointwise MonoidAlgebra TensorProduct
  New.OddPart.RitterWeiss.Tate.DiscreteCoefficients

namespace New.BrumerStark

open LinearMap TensorProduct New.OddPart.RitterWeiss New.OddPart.RitterWeiss.Tate
open scoped DiscreteCoefficients

section SelectedMarkedEmpty

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
attribute [local instance] layerRosterDyadicPrime layerRosterBaseAlgebra
variable (b : ℕ)
local notation "realBase" => maximalRealSubfield E
local notation "H" => New.OddPart.layerField 2 E b
local notation "GalH" => H ≃ₐ[realBase] H
local notation "conj" => layerAction (ℓ := 2) (E := E) b (1 : Gal(New.Ω / E)) true
local notation "dyadic" => dyadicPlaces (E := E) b
local notation "allArch" => (Finset.univ : Finset (InfinitePlace H))
local notation "i₀" => (Sum.inr (Subtype.mk (layerRealPlace (ℓ := 2) (E := E) b)
  (Finset.mem_univ _) : allArch) : dyadic ⊕ allArch)
private local instance instSelectedIsGalois : IsGalois realBase H :=
  isGalois_layer_over_real (ℓ := 2) (E := E) b
attribute [local instance] layerRosterCommGroup
attribute [local instance] layerRosterOldUpperAdd layerRosterOldUpperModule
attribute [local instance] layerRosterOldLowerAdd layerRosterOldLowerModule
local notation "A" => minusGroupRing ℤ_[2] GalH conj
private local instance instSelectedMinusAlg : Algebra ℤ[GalH] A := minusScalarAlgebra ℤ_[2] conj

omit [IsCMField E] in
private lemma selectedLayerEmptyFin_stable (g : GalH) (w : New.FinPlace H)
    (hw : w ∈ (∅ : Finset (New.FinPlace H))) :
    g • w ∈ (∅ : Finset (New.FinPlace H)) :=
  absurd hw (Finset.notMem_empty w)

local notation "markedEmpty(" q ")" =>
  markedFiniteSquare (F := realBase) (B := ∅) (D := dyadic) allArch i₀
    (New.OddPart.layerPlacesAbove 2 E b q)
    (selectedLayerEmptyFin_stable (E := E) b) (fun _ _ _ ↦ Finset.mem_univ _)
    (layerSmoothing_stable (E := E) b q) (Finset.empty_subset dyadic)

/-- Theorem 2.14's final same-module step on the literal dyadic marked-empty
square: a Ribet surjection to `N` and the Fitting bound on `N` imply the
analytic Fitting equality on the source square.  The input is a surjection,
not the desired source inclusion. -/
theorem dyadic_fitt_markedEmpty_eq_span_of_ribet_surjection
    (prime : New.FinPlace realBase)
    {η : Ideal (𝓞 realBase) →* ℤ}
    (hη : New.OddPart.IsRelSymbol 2 E η)
    (hηq : η prime.asIdeal ≠ 0)
    (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 realBase) ∈ prime.asIdeal →
      Module.finrank ℚ realBase + 1 < r)
    (θ_empty : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ)
    (hθ_eval :
      let U := layerPlusSubgroup 2 E b
      let c := layerPlusConj 2 E b
      let _ : Finite (Gal(New.Ω / realBase) ⧸ U.toSubgroup) :=
        U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
      let _ : Fintype (Gal(New.Ω / realBase) ⧸ U.toSubgroup) := Fintype.ofFinite _
      ∀ (ψ : (Gal(New.Ω / realBase) ⧸ U.toSubgroup) →* Multiplicative New.QZ), ψ c ≠ 1 →
        (∑ g : Gal(New.Ω / realBase) ⧸ U.toSubgroup,
          (New.qzToComplex (ψ g) : ℂ) * (θ_empty (layerPlusEmb 2 E b g) : ℂ)) =
        (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) prime.asIdeal * (prime.q : ℂ)) *
          New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)
    {N : Type} [AddCommGroup N] [Module A N] [Module.Finite A N]
    (β : (A ⊗[ℤ[GalH]] Nabla (markedEmpty(prime))) →ₗ[A] N)
    (hβ : Function.Surjective β)
    {n : ℕ} (φ : Fin n → A ⊗[ℤ[GalH]] Nabla (markedEmpty(prime)))
    (hφ : Submodule.span A (Set.range φ) = ⊤)
    (A_mat : Matrix (Fin n) (Fin n) A)
    (hA : New.Selmer.relations A φ = Submodule.span A (Set.range fun i : Fin n ↦ A_mat i))
    [Module.Finite A (A ⊗[ℤ[GalH]] Nabla (markedEmpty(prime)))]
    (hN : New.Selmer.fitt A N ≤
      Ideal.span {algebraMap ℤ[GalH] A (inverseClassTheta (E := E) b θ_empty)}) :
    New.Selmer.fitt A (A ⊗[ℤ[GalH]] Nabla (markedEmpty(prime))) =
      Ideal.span {algebraMap ℤ[GalH] A (inverseClassTheta (E := E) b θ_empty)} := by
  apply dyadic_fitt_markedEmpty_eq_span_of_le b prime hη hηq hchar θ_empty hθ_eval
    φ hφ A_mat hA
  exact (New.Selmer.fitt_le_of_surjective β hβ).trans hN

end SelectedMarkedEmpty
end New.BrumerStark

#print axioms New.BrumerStark.dyadic_fitt_markedEmpty_eq_span_of_ribet_surjection
