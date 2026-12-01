import QuotientCharacterSum
import EndpointFromPrincipalCorrection
import UnitDivisorSupport
import New.LiteratureInputs.DyadicUnitStatement

/-!
# Literal DKSW local conclusions from a genuine normalized ideal equation

This file completes only the quotient/analytic assembly.  Its remaining inputs
are an actual ideal equation (10), its group-ring divisor identity, the integral
normalized coefficient law, and the usual genuine Dirichlet/smoothing data.
No Fitting member, annihilation theorem, or endpoint unit is supplied here.
-/

noncomputable section
open scoped Classical BigOperators Pointwise MonoidAlgebra
open IsDedekindDomain NumberField WithZero
open New New.BrumerStark New.OddPart New.OddPart.SelmerLayer
open New.OddPart.RitterWeiss.Tate

namespace DKSW.LiteralAssembly

private local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
variable (b : ℕ)
local notation "F" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "Q" => RibetLayerQuotient 2 E b
local notation "GAL" => RibetLayerGroup 2 E b
local notation "c" => layerConjugation 2 E b
local notation "labels" => (ZMod (2 ^ b))ˣ × ℤˣ

attribute [local instance] layerBaseAlgebra isGalois_layer_over_real ribetLayerCommGroup

local instance : Finite Q :=
  (layerPlusSubgroup 2 E b).toSubgroup.quotient_finite_of_isOpen
    (layerPlusSubgroup 2 E b).isOpen'
local instance : Fintype Q := Fintype.ofFinite _

open DKSW.IdealDivisorBridge New.OddPart.DyadicWordNonvanishing

section HasUnitSubStar
variable [New.HasUnitSubStar E]

/-- Construct the literal endpoint unit at a fixed completely split prime from
an actual normalized ideal/divisor equation and its integral coefficient law.
The analytic `layerEulerReading` is derived, not added as a hypothesis. -/
theorem exists_unit_of_h10_normalized_coefficients
    (q : FinPlace F) (P : FinPlace H)
    (hsplit : ∀ g : Q, layerQuotientRestriction 2 E b g • P = P → g = 1)
    (δ : MonoidAlgebra ℤ GAL)
    (x a : fractionalIdealsOff (R := 𝓞 H) (K := H) (layerPlacesAbove 2 E b q))
    (z : New.BrumerStark.smoothUnits H (layerPlacesAbove 2 E b q))
    (h10 : letI := DKSW.LayerAction.stablePrimes_layerPlacesAbove (E := E) b q;
      letI := fractionalIdealGroupModule (G := GAL) (layerPlacesAbove 2 E b q);
      δ • x = (principalIdealOff H (layerPlacesAbove 2 E b q) z :
        fractionalIdealsOff (R := 𝓞 H) (K := H) (layerPlacesAbove 2 E b q)) +
      (1 + MonoidAlgebra.of ℤ GAL c) • a)
    (θ θ' : labels → ℤ)
    (hθdiv : letI := DKSW.LayerAction.stablePrimes_layerPlacesAbove (E := E) b q;
      letI := fractionalIdealGroupModule (G := GAL) (layerPlacesAbove 2 E b q);
      (idealDivisorOff H (layerPlacesAbove 2 E b q)
        (((1 - MonoidAlgebra.of ℤ GAL c) * δ) • x) : FinPlace H →₀ ℤ) =
        DKSW.ThetaDivisor.orbitWordDivisor (E := E) b θ' P)
    (hθ' : ∀ r, ((2 ^ (Module.finrank ℚ F - 2) : ℕ) : ℤ) * θ' r = θ r)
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
  let S : Finset (FinPlace F) := (finite_natCast_mem (K := F) 2).toFinset
  let N : ℕ := 2 ^ (Module.finrank ℚ F - 2)
  have hN : N ≠ 0 := pow_ne_zero _ (by decide)
  have hS (v : FinPlace F) : v ∈ S ↔ η v.asIdeal = 0 := by
    rw [Set.Finite.mem_toFinset]
    exact (hη.apply_eq_zero_iff_mem v).symm
  have hθ'N : ∀ r, (N : ℤ) * θ' r = θ r := hθ'
  let L : (GAL →* ℂˣ) → ℂ := fun χ ↦ layerEulerReading 2 E b q S
    (rationalAngleCharacter (χ.comp (layerQuotientRestriction 2 E b)))
  have hread : ∀ χ : GAL →* ℂˣ,
      (∑ s : GAL, (χ s : ℂ) *
        (θ' ((layerLabelEquiv (ℓ := 2) (E := E) b s).val) : ℂ)) =
          ((2 ^ (Module.finrank ℚ F - 2) : ℕ) : ℂ)⁻¹ * L χ := by
    intro χ
    exact refined_label_reading_of_raw b N hN hη S hS hq₁ hq₂ hz hθ θ' hθ'N χ
  have hsplitG : ∀ g : GAL, g • P = P → g = 1 := by
    intro g hg
    have hqg : layerQuotientRestriction 2 E b
        ((layerQuotientEquiv (E := E) b).symm g) • P = P := by
      rw [← layerQuotientEquiv_apply, MulEquiv.apply_symm_apply]
      exact hg
    have ht := hsplit _ hqg
    calc
      g = (layerQuotientEquiv (E := E) b) ((layerQuotientEquiv (E := E) b).symm g) := by
        rw [MulEquiv.apply_symm_apply]
      _ = (layerQuotientEquiv (E := E) b) 1 := congrArg (layerQuotientEquiv (E := E) b) ht
      _ = 1 := map_one _
  obtain ⟨u, hoff, hnorm, hchar, hT⟩ :=
    DKSW.Endpoint.exists_standard_unit_of_h10_word b q P hsplitG δ x a z h10 θ' hθdiv L hread
  refine ⟨u, hoff, hnorm, ?_, ?_⟩
  · intro χ
    let χG : GAL →* ℂˣ := χ.comp (layerQuotientEquiv (E := E) b).symm.toMonoidHom
    have hcomp : χG.comp (layerQuotientRestriction 2 E b) = χ := by
      apply MonoidHom.ext
      intro g
      simp only [χG, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        ← layerQuotientEquiv_apply, MulEquiv.symm_apply_apply]
    have hvalue : L χG = layerEulerReading 2 E b q
        ((finite_natCast_mem (K := F) 2).toFinset) (rationalAngleCharacter χ) := by
      change layerEulerReading 2 E b q S
        (rationalAngleCharacter (χG.comp (layerQuotientRestriction 2 E b))) = _
      rw [hcomp]
    have hcharχ := hchar χG
    calc
      (∑ g : Q, (χ g : ℂ) *
        (-(((layerQuotientRestriction 2 E b g⁻¹) • P).valuation H (u : H)).log : ℤ)) =
          ∑ s : GAL, (χG s : ℂ) *
            (-(((s⁻¹ : GAL) • P : FinPlace H).valuation H ((u : Hˣ) : H)).log : ℤ) := by
        refine Fintype.sum_equiv (layerQuotientEquiv (E := E) b).toEquiv _ _ (fun g ↦ ?_)
        simp [χG, ← layerQuotientEquiv_apply]
      _ = L χG := hcharχ
      _ = layerEulerReading 2 E b q ((finite_natCast_mem (K := F) 2).toFinset)
          (rationalAngleCharacter χ) := hvalue
  · intro w hw
    exact hT w ((mem_layerPlacesAbove_iff_below b q w).2 hw)

#print axioms DKSW.LiteralAssembly.exists_unit_of_h10_normalized_coefficients

end HasUnitSubStar
end DKSW.LiteralAssembly
