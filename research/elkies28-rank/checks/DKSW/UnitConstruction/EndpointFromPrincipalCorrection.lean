import RefinedUnitPower
import UnitFromPrincipalCorrection
import ThetaDivisorReading
import BaseCaseVacuity

/-!
# Endpoint assembly on the actual dyadic Galois group

This file composes three checked, independent components:

* a genuine ideal-level equation (10) produces `u = z / c z` and its
  equation-(11) principal divisor;
* the explicit inverse-class word computes all inverse-orbit character sums;
* the `2^(n-2)`-power passes from the refined reading to the unscaled reading.

The inputs are the ideal equation, its divisor comparison with the actual word,
and a coefficient/character comparison with an arbitrary target `L`.  No unit,
annihilation theorem, Fitting statement, or `DKSWDyadicUnits` hypothesis is
assumed.  The analytic identification of the coefficient sum with
`layerEulerReading` remains a separate input to the final specialization.
-/

noncomputable section
open scoped Classical BigOperators Pointwise MonoidAlgebra
open IsDedekindDomain NumberField WithZero
open New New.BrumerStark New.OddPart New.OddPart.SelmerLayer
open New.OddPart.RitterWeiss.Tate

namespace DKSW.Endpoint

private local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
variable (b : ℕ)
local notation "F" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "GAL" => RibetLayerGroup 2 E b
local notation "c" => layerConjugation 2 E b
local notation "labels" => (ZMod (2 ^ b))ˣ × ℤˣ

attribute [local instance] layerBaseAlgebra isGalois_layer_over_real ribetLayerCommGroup

/-- The actual real-base Galois action fixes the prime below a finite place.
This is used to prove off-orbit support rather than adding it as an endpoint
hypothesis. -/
theorem smul_below (P : FinPlace H) (s : GAL) : (s • P).below F = P.below F := by
  have hover : P.asIdeal.LiesOver (P.below F).asIdeal := ⟨rfl⟩
  have h : (s • P.asIdeal).LiesOver (P.below F).asIdeal := inferInstance
  exact IsDedekindDomain.HeightOneSpectrum.ext h.over.symm

/-- The explicit word divisor vanishes away from the base prime of `P`. -/
theorem orbitWordDivisor_eq_zero_of_below_ne
    (θ : labels → ℤ) (P w : FinPlace H) (hw : w.below F ≠ P.below F) :
    DKSW.ThetaDivisor.orbitWordDivisor (E := E) b θ P w = 0 := by
  unfold DKSW.ThetaDivisor.orbitWordDivisor
  change (Finsupp.applyAddHom w) (∑ s : GAL,
    θ (((layerLabelEquiv (ℓ := 2) (E := E) b s).val)⁻¹) •
      New.BrumerStark.divAct s (Finsupp.single P (1 : ℤ))) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro s _
  simp only [Finsupp.applyAddHom_apply, map_zsmul]
  rw [DKSW.ThetaDivisor.divAct_apply_native]
  have hne : s⁻¹ • w ≠ P := by
    intro heq
    have hw' : w = s • P := by
      calc
        w = s • (s⁻¹ • w) := (smul_inv_smul s w).symm
        _ = s • P := congrArg (s • ·) heq
    exact hw (hw' ▸ smul_below b P s)
  simp [hne]

open DKSW.IdealDivisorBridge

section HasUnitSubStar

variable [New.HasUnitSubStar E]

/-- Compose a genuine ideal (10), its refined word-divisor equation, and a
scaled coefficient-reading identity.  The output is an actual unit on the
layer with unscaled character readings and all local/congruence conditions.
The `n ≥ 2` hypothesis needed by DKSW's powering step is derived from the
literal `HasUnitSubStar E`, which excludes `F = Q`.  The theorem is stated on
the actual Galois group; quotient reindexing and analytic `layerEulerReading`
specialization remain for the literal endpoint file. -/
theorem exists_standard_unit_of_h10_word
    (q : FinPlace F) (P : FinPlace H)
    (hsplit : ∀ g : GAL, g • P = P → g = 1)
    (δ : MonoidAlgebra ℤ GAL)
    (x a : fractionalIdealsOff (R := 𝓞 H) (K := H) (layerPlacesAbove 2 E b q))
    (z : New.BrumerStark.smoothUnits H (layerPlacesAbove 2 E b q))
    (h10 : letI := DKSW.LayerAction.stablePrimes_layerPlacesAbove (E := E) b q;
      letI := fractionalIdealGroupModule (G := GAL) (layerPlacesAbove 2 E b q);
      δ • x = (principalIdealOff H (layerPlacesAbove 2 E b q) z :
        fractionalIdealsOff (R := 𝓞 H) (K := H) (layerPlacesAbove 2 E b q)) +
      (1 + MonoidAlgebra.of ℤ GAL c) • a)
    (θ : labels → ℤ)
    (hθdiv : letI := DKSW.LayerAction.stablePrimes_layerPlacesAbove (E := E) b q;
      letI := fractionalIdealGroupModule (G := GAL) (layerPlacesAbove 2 E b q);
      (idealDivisorOff H (layerPlacesAbove 2 E b q)
        (((1 - MonoidAlgebra.of ℤ GAL c) * δ) • x) : FinPlace H →₀ ℤ) =
        DKSW.ThetaDivisor.orbitWordDivisor (E := E) b θ P)
    (L : (GAL →* ℂˣ) → ℂ)
    (hθread : ∀ χ : GAL →* ℂˣ,
      (∑ s : GAL, (χ s : ℂ) *
        (θ ((layerLabelEquiv (ℓ := 2) (E := E) b s).val) : ℂ)) =
        ((2 ^ (Module.finrank ℚ F - 2) : ℕ) : ℂ)⁻¹ * L χ) :
    ∃ u : Hˣ,
      (∀ w : FinPlace H, w.below F ≠ P.below F → w.valuation H (u : H) = 1) ∧
      (∀ φ : H →+* ℂ, ‖φ (u : H)‖ = 1) ∧
      (∀ χ : GAL →* ℂˣ,
        (∑ g : GAL, (χ g : ℂ) *
          (-(((g⁻¹ • P : FinPlace H).valuation H (u : H)).log : ℤ) : ℂ)) = L χ) ∧
      (∀ w ∈ layerPlacesAbove 2 E b q, w.valuation H ((u : H) - 1) < 1) := by
  have hn : 2 ≤ Module.finrank ℚ F :=
    DKSW.SemanticAudit.two_le_finrank_maximalRealSubfield E
  letI := DKSW.LayerAction.stablePrimes_layerPlacesAbove (E := E) b q
  letI := fractionalIdealGroupModule (G := GAL) (layerPlacesAbove 2 E b q)
  obtain ⟨u, -, -, hval, hnorm, hT⟩ :=
    layer_exists_smoothUnit_of_principalCorrection b q δ x a z h10
  have hdiv : New.BrumerStark.divMap H (layerPlacesAbove 2 E b q) (Additive.ofMul u) =
      DKSW.ThetaDivisor.orbitWordDivisor (E := E) b θ P := by
    ext w
    rw [New.BrumerStark.divMap_apply, brumerStark_ordAt_eq_neg_log, hval]
    exact DFunLike.congr_fun hθdiv w
  have hoff : ∀ w : FinPlace H, w.below F ≠ P.below F →
      w.valuation H ((u : Hˣ) : H) = 1 := by
    intro w hw
    apply valuation_eq_one_of_principalCorrection_of_divisor_eq_zero
      (layerPlacesAbove 2 E b q) hval w
    rw [hθdiv]
    exact orbitWordDivisor_eq_zero_of_below_ne b θ P w hw
  have hword (χ : GAL →* ℂˣ) :
      (∑ g : GAL, (χ g : ℂ) *
        (-(((g⁻¹ • P : FinPlace H).valuation H ((u : Hˣ) : H)).log : ℤ) : ℂ)) =
        ∑ g : GAL, (χ g : ℂ) *
          (θ ((layerLabelEquiv (ℓ := 2) (E := E) b g).val) : ℂ) := by
    have hchars := DKSW.ThetaDivisor.sum_character_mul_neg_log_valuation_eq_word
      (E := E) b θ P hsplit u hdiv χ⁻¹
    calc
      (∑ g : GAL, (χ g : ℂ) *
        (-(((g⁻¹ • P : FinPlace H).valuation H ((u : Hˣ) : H)).log : ℤ) : ℂ)) =
          ∑ g : GAL, ((χ⁻¹ g : ℂˣ) : ℂ) *
            (-(((g • P : FinPlace H).valuation H ((u : Hˣ) : H)).log : ℤ) : ℂ) := by
              refine Fintype.sum_equiv (Equiv.inv GAL) _ _ (fun g ↦ ?_)
              simp only [Equiv.inv_apply, MonoidHom.inv_apply, map_inv, inv_inv]
      _ = ∑ g : GAL, ((χ⁻¹ g : ℂˣ) : ℂ) *
          (θ (((layerLabelEquiv (ℓ := 2) (E := E) b g).val)⁻¹) : ℂ) := hchars
      _ = ∑ g : GAL, (χ g : ℂ) *
          (θ ((layerLabelEquiv (ℓ := 2) (E := E) b g).val) : ℂ) := by
            refine Fintype.sum_equiv (Equiv.inv GAL) _ _ (fun g ↦ ?_)
            simp only [Equiv.inv_apply, MonoidHom.inv_apply, map_inv, inv_inv]
            rfl
  have hrefined : ∀ χ : GAL →* ℂˣ,
      (∑ g : GAL, (χ g : ℂ) *
        (-(((g⁻¹ • P : FinPlace H).valuation H ((u : Hˣ) : H)).log : ℤ) : ℂ)) =
        ((2 ^ (Module.finrank ℚ F - 2) : ℕ) : ℂ)⁻¹ * L χ := by
    intro χ
    exact (hword χ).trans (hθread χ)
  exact exists_layer_pow_unit_of_refined b hn q P L u hoff hnorm hrefined

end HasUnitSubStar

end DKSW.Endpoint

#print axioms DKSW.Endpoint.smul_below
#print axioms DKSW.Endpoint.orbitWordDivisor_eq_zero_of_below_ne
#print axioms DKSW.Endpoint.exists_standard_unit_of_h10_word
