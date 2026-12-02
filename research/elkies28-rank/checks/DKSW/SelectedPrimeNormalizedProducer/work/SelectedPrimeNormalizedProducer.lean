import DyadicClassRepair
import ActualLayerIntegralNormalization
import NormalizedCoefficientIdealBridge

/-!
# Selected-prime unit from a normalized dyadic factor

The new step is the actual integral representative of the dyadic normalized
factor.  Dyadic and away-from-two annihilation on that representative produce
an actual selected-prime equation (10).  When the raw word is integrally odd,
the same representative also has the exact `layerWord` normalization consumed
by the accepted four-conclusion coefficient/unit bridge.
-/
noncomputable section
open scoped Classical BigOperators Pointwise MonoidAlgebra TensorProduct
open IsDedekindDomain NumberField WithZero
open New New.BrumerStark New.OddPart New.OddPart.SelmerLayer
open New.OddPart.RitterWeiss.Tate

namespace DKSW.IntegralLift.SelectedPrime

private local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
variable (b : ℕ)
local notation "F" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "GAL" => RibetLayerGroup 2 E b
local notation "c" => layerConjugation 2 E b
local notation "A" => minusGroupRing ℤ_[2] GAL c
local notation "labels" => (ZMod (2 ^ b))ˣ × ℤˣ
local notation "Q" => RibetLayerQuotient 2 E b

attribute [local instance] layerBaseAlgebra isGalois_layer_over_real ribetLayerCommGroup
local instance : Algebra ℤ[GAL] A := minusScalarAlgebra ℤ_[2] c
local instance : Finite Q :=
  (layerPlusSubgroup 2 E b).toSubgroup.quotient_finite_of_isOpen
    (layerPlusSubgroup 2 E b).isOpen'
local instance : Fintype Q := Fintype.ofFinite _
open DKSW.ThetaDivisor DKSW.IdealDivisorBridge

/-- From genuine dyadic normalization and joint scalar-extension annihilation
on its selected integral representative, construct the literal selected-prime
unit.  The input `hθodd` is explicit: quotient normalization alone cannot
imply the raw integral word identity. -/
theorem exists_unit_of_normalized_dyadic_and_awayTwo
    [New.HasUnitSubStar E]
    (q : FinPlace F) (P : FinPlace H)
    (hP : P ∉ layerPlacesAbove 2 E b q)
    (hsplit : ∀ g : Q, layerQuotientRestriction 2 E b g • P = P → g = 1)
    (θ : labels → ℤ)
    (hθodd : (1 + MonoidAlgebra.of ℤ GAL c) * inverseClassTheta (E := E) b θ = 0)
    (δ : A)
    (hδ : δ * (2 : A) ^ (Module.finrank ℚ F - 1) =
      algebraMap ℤ[GAL] A (inverseClassTheta (E := E) b θ))
    (h₂ : let ε := (normalizedIntegralLift (layerConj_sq b)
        (DKSW.IntegralLift.ActualLayer.layer_conj_ne_one b)
        (Module.finrank ℚ F - 1) (inverseClassTheta (E := E) b θ) δ hδ)
      let cR := MonoidAlgebra.of ℤ GAL c
      letI := DKSW.LayerAction.stablePrimes_layerPlacesAbove (E := E) b q
      letI := fractionalIdealGroupModule (G := GAL) (layerPlacesAbove 2 E b q)
      let P₀ := principalSubmoduleOfGroupAction (G := GAL) (layerPlacesAbove 2 E b q)
      letI := (DKSW.QuotientLift.correction_torsionSet
        (N := DKSW.QuotientLift.ClassModule P₀) cR).hasSMul
      letI := (DKSW.QuotientLift.correction_torsionSet
        (N := DKSW.QuotientLift.ClassModule P₀) cR).module
      (1 : ℤ_[2]) ⊗ₜ[ℤ]
        ((Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal cR) ε) •
          (Submodule.Quotient.mk (Submodule.Quotient.mk
            (DKSW.NormalizedBridge.selectedPrimeIdeal (E := E) b q P hP) :
            DKSW.QuotientLift.ClassModule P₀) :
            DKSW.QuotientLift.MinusClass cR P₀)) = 0)
    (haw : let ε := (normalizedIntegralLift (layerConj_sq b)
        (DKSW.IntegralLift.ActualLayer.layer_conj_ne_one b)
        (Module.finrank ℚ F - 1) (inverseClassTheta (E := E) b θ) δ hδ)
      let cR := MonoidAlgebra.of ℤ GAL c
      letI := DKSW.LayerAction.stablePrimes_layerPlacesAbove (E := E) b q
      letI := fractionalIdealGroupModule (G := GAL) (layerPlacesAbove 2 E b q)
      let P₀ := principalSubmoduleOfGroupAction (G := GAL) (layerPlacesAbove 2 E b q)
      letI := (DKSW.QuotientLift.correction_torsionSet
        (N := DKSW.QuotientLift.ClassModule P₀) cR).hasSMul
      letI := (DKSW.QuotientLift.correction_torsionSet
        (N := DKSW.QuotientLift.ClassModule P₀) cR).module
      (1 : Localization.Away (2 : ℤ)) ⊗ₜ[ℤ]
        ((Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal cR) ε) •
          (Submodule.Quotient.mk (Submodule.Quotient.mk
            (DKSW.NormalizedBridge.selectedPrimeIdeal (E := E) b q P hP) :
            DKSW.QuotientLift.ClassModule P₀) :
            DKSW.QuotientLift.MinusClass cR P₀)) = 0)
    {η : Ideal (𝓞 F) →* ℤ} (hη : IsRelSymbol 2 E η)
    {q₀ : labels}
    (hq₁ : (q₀.1 : ZMod (2 ^ b)) = (q.q : ZMod (2 ^ b)))
    (hq₂ : (q₀.2 : ℤ) = η q.asIdeal)
    {zvalues : labels → ℂ}
    (hz : ∀ t, IsDirichletValue (classCoeff 2 η b t) 0 (zvalues t))
    (hθ : ∀ t, (θ t : ℂ) = zvalues t - (q.q : ℂ) * zvalues (t * q₀⁻¹)) :
    ∃ u : Hˣ,
      (∀ w : FinPlace H, w.below F ≠ P.below F → w.valuation H (u : H) = 1) ∧
      (∀ φ : H →+* ℂ, ‖φ (u : H)‖ = 1) ∧
      (∀ χ : Q →* ℂˣ,
        (∑ g : Q, (χ g : ℂ) *
          (-(((layerQuotientRestriction 2 E b g⁻¹) • P).valuation H (u : H)).log : ℤ)) =
            layerEulerReading 2 E b q ((finite_natCast_mem (K := F) 2).toFinset)
              (rationalAngleCharacter χ)) ∧
      (∀ w : FinPlace H, w.below F = q → w.valuation H ((u : H) - 1) < 1) := by
  letI := DKSW.LayerAction.stablePrimes_layerPlacesAbove (E := E) b q
  letI := fractionalIdealGroupModule (G := GAL) (layerPlacesAbove 2 E b q)
  let P₀ := principalSubmoduleOfGroupAction (G := GAL) (layerPlacesAbove 2 E b q)
  have hn : 2 ≤ Module.finrank ℚ F := DKSW.SemanticAudit.two_le_finrank_maximalRealSubfield E
  obtain ⟨ε, z, hzmem, a, h10, hε, _⟩ :=
    exists_principal_correction_of_dyadic_normalization
      (layerConj_sq b) (DKSW.IntegralLift.ActualLayer.layer_conj_ne_one b)
      (Module.finrank ℚ F - 1) (inverseClassTheta (E := E) b θ) δ hδ
      P₀ (DKSW.NormalizedBridge.selectedPrimeIdeal (E := E) b q P hP) h₂ haw
  change z ∈ principalIdealDivisors H (layerPlacesAbove 2 E b q) at hzmem
  obtain ⟨z', hz'⟩ := (mem_principalIdealDivisors_iff H (layerPlacesAbove 2 E b q)).1 hzmem
  have h10' : ε • DKSW.NormalizedBridge.selectedPrimeIdeal (E := E) b q P hP =
      (principalIdealOff H (layerPlacesAbove 2 E b q) z' :
        fractionalIdealsOff (R := 𝓞 H) (K := H) (layerPlacesAbove 2 E b q)) +
      (1 + MonoidAlgebra.of ℤ GAL c) • a := by
    rw [hz']
    exact h10
  have hscaleI : ((1 - MonoidAlgebra.of ℤ GAL c) * ε) *
      (2 : MonoidAlgebra ℤ GAL) ^ (Module.finrank ℚ F - 2) =
        inverseClassTheta (E := E) b θ :=
    exact_integral_normalization_of_odd_of_map
      (layerConj_sq b) (DKSW.IntegralLift.ActualLayer.layer_conj_ne_one b)
      hn (inverseClassTheta (E := E) b θ) ε δ hθodd hδ hε
  have hscale : ((1 - MonoidAlgebra.of ℤ GAL c) * ε) *
      (2 : MonoidAlgebra ℤ GAL) ^ (Module.finrank ℚ F - 2) = layerWord (E := E) b θ := by
    rw [layerWord_eq_inverseClassTheta]
    exact hscaleI
  exact DKSW.NormalizedBridge.exists_unit_of_h10_integral_normalization
    (E := E) b q P hP hsplit ε a z' h10' θ hscale hη hq₁ hq₂ hz hθ

#print axioms exists_unit_of_normalized_dyadic_and_awayTwo

end DKSW.IntegralLift.SelectedPrime
