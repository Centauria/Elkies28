import New.LiteratureInputs.DyadicLValueDictionary
import New.Congruences.FirstOrder.DyadicWordNonvanishing

/-!
# The normalized finite-group character reading for the DKSW endpoint

The raw analytic dictionary is on `RibetLayerQuotient`.  This file reindexes
it to the actual automorphism group and supplies the `2^(n-2)` refined
reading, given the integral coefficient relation for the normalized word.
No unit or annihilation statement is assumed.
-/

noncomputable section
open scoped Classical BigOperators
open New New.BrumerStark NumberField New.OddPart New.OddPart.SelmerLayer
open New.OddPart.RitterWeiss.Tate

namespace DKSW.LiteralAssembly

private local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
variable (b : ℕ)
local notation "F" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "Q" => RibetLayerQuotient 2 E b
local notation "G" => RibetLayerGroup 2 E b
local notation "labels" => (ZMod (2 ^ b))ˣ × ℤˣ

private local instance : Algebra F H := layerBaseAlgebra b
private local instance : IsGalois F H := isGalois_layer_over_real (ℓ := 2) (E := E) b
private local instance : CommGroup G := ribetLayerCommGroup 2 E b
private local instance : Finite Q :=
  (layerPlusSubgroup 2 E b).toSubgroup.quotient_finite_of_isOpen
    (layerPlusSubgroup 2 E b).isOpen'
private local instance : Fintype Q := Fintype.ofFinite _

open New.OddPart.DyadicWordNonvanishing

/-- Divide the source forward coefficient sum by an integer, while reindexing
from the finite Galois group to the actual automorphism group. -/
theorem scaled_raw_character_sum (N : ℕ) (θ θ' : labels → ℤ)
    (hθ' : ∀ r, (N : ℤ) * θ' r = θ r) (χ : G →* ℂˣ) :
    (N : ℂ) * (∑ s : G, (χ s : ℂ) *
      (θ' ((layerLabelEquiv (ℓ := 2) (E := E) b s).val) : ℂ)) =
      ∑ t : Q, ((χ.comp (layerQuotientRestriction 2 E b)) t : ℂ) *
        (θ (layerPlusEmb 2 E b t) : ℂ) := by
  calc
    (N : ℂ) * (∑ s : G, (χ s : ℂ) *
        (θ' ((layerLabelEquiv (ℓ := 2) (E := E) b s).val) : ℂ)) =
        ∑ s : G, (χ s : ℂ) * (θ ((layerLabelEquiv (ℓ := 2) b s).val) : ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      calc
        (N : ℂ) * ((χ s : ℂ) *
            (θ' ((layerLabelEquiv (ℓ := 2) b s).val) : ℂ)) =
            (χ s : ℂ) * ((((N : ℤ) *
              θ' ((layerLabelEquiv (ℓ := 2) b s).val) : ℤ)) : ℂ) := by
                push_cast
                ring
        _ = (χ s : ℂ) * (θ ((layerLabelEquiv (ℓ := 2) b s).val) : ℂ) := by
              rw [hθ']
    _ = ∑ t : Q, ((χ.comp (layerQuotientRestriction 2 E b)) t : ℂ) *
        (θ (layerPlusEmb 2 E b t) : ℂ) := by
      symm
      refine Fintype.sum_equiv (layerQuotientEquiv (E := E) b).toEquiv _ _ (fun t ↦ ?_)
      change ((χ.comp (layerQuotientRestriction 2 E b)) t : ℂ) *
        (θ (layerPlusEmb 2 E b t) : ℂ) =
          (χ (layerQuotientRestriction 2 E b t) : ℂ) *
            (θ ((layerLabelEquiv (ℓ := 2) (E := E) b
              (layerQuotientRestriction 2 E b t)).val) : ℂ)
      rw [layerLabelEquiv_layerQuotientRestriction, MonoidHom.comp_apply]

/-- The exact refined reading expected by `RefinedUnitPower`.  The hypothesis
is the integral normalized coefficient divisor relation, not an assumed
analytic reading or a desired unit. -/
theorem refined_label_reading_of_raw (N : ℕ) (hN : N ≠ 0)
    {η : Ideal (𝓞 F) →* ℤ} (hη : IsRelSymbol 2 E η)
    (S : Finset (FinPlace F)) (hS : ∀ v : FinPlace F, v ∈ S ↔ η v.asIdeal = 0)
    {q : FinPlace F} {q₀ : labels}
    (hq₁ : (q₀.1 : ZMod (2 ^ b)) = (q.q : ZMod (2 ^ b)))
    (hq₂ : (q₀.2 : ℤ) = η q.asIdeal)
    {z : labels → ℂ} (hz : ∀ t, IsDirichletValue (classCoeff 2 η b t) 0 (z t))
    {θ : labels → ℤ} (hθ : ∀ t, (θ t : ℂ) = z t - (q.q : ℂ) * z (t * q₀⁻¹))
    (θ' : labels → ℤ) (hθ' : ∀ r, (N : ℤ) * θ' r = θ r)
    (χ : G →* ℂˣ) :
    (∑ s : G, (χ s : ℂ) *
      (θ' ((layerLabelEquiv (ℓ := 2) (E := E) b s).val) : ℂ)) =
        (N : ℂ)⁻¹ * layerEulerReading 2 E b q S
          (rationalAngleCharacter (χ.comp (layerQuotientRestriction 2 E b))) := by
  apply (eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.mpr hN)).2
  rw [scaled_raw_character_sum b N θ θ' hθ' χ]
  exact ERH.LiteratureInputs.dyadic_theta_all_complex_readings
    b hη S hS hq₁ hq₂ hz hθ (χ.comp (layerQuotientRestriction 2 E b))

#print axioms DKSW.LiteralAssembly.scaled_raw_character_sum
#print axioms DKSW.LiteralAssembly.refined_label_reading_of_raw

end DKSW.LiteralAssembly
