import ThetaDivisorReading
import FractionalIdealAction
import DyadicLayerInstantiation
import QuotientCharacterSum
import EndpointFromPrincipalCorrection
import New.Congruences.FirstOrder.RelSymbolUnramified

noncomputable section
open scoped Classical BigOperators Pointwise MonoidAlgebra
open IsDedekindDomain NumberField WithZero
open New New.BrumerStark New.OddPart New.OddPart.SelmerLayer
open New.OddPart.RitterWeiss.Tate

namespace DKSW.NormalizedBridge

private local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
variable (b : ℕ)
local notation "F" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "GAL" => RibetLayerGroup 2 E b
local notation "labels" => (ZMod (2 ^ b))ˣ × ℤˣ
attribute [local instance] layerBaseAlgebra isGalois_layer_over_real ribetLayerCommGroup

open DKSW.ThetaDivisor

/-- Evaluate the genuine integral word at a group element. -/
lemma layerWord_coeff (θ : labels → ℤ) (t : GAL) :
    (layerWord (E := E) b θ).coeff t = θ (((layerLabelEquiv (ℓ := 2) (E := E) b t).val)⁻¹) := by
  classical
  simp [layerWord, MonoidAlgebra.coeff_sum, Finsupp.single_apply]

/-- Extend the coefficients of an integral group-ring element to the ambient
class-label type, setting unrealized labels to zero. -/
noncomputable def wordCoefficients (ε : MonoidAlgebra ℤ GAL) : labels → ℤ :=
  fun r ↦ ∑ s : GAL, if (layerLabelEquiv (ℓ := 2) (E := E) b s).val = r
    then ε.coeff s⁻¹ else 0

@[simp] lemma wordCoefficients_label (ε : MonoidAlgebra ℤ GAL) (t : GAL) :
    wordCoefficients (E := E) b ε ((layerLabelEquiv (ℓ := 2) (E := E) b t).val) =
      ε.coeff t⁻¹ := by
  classical
  unfold wordCoefficients
  rw [Finset.sum_eq_single t]
  · simp
  · intro s _ hst
    have hlabel : (layerLabelEquiv (ℓ := 2) (E := E) b s).val ≠
        (layerLabelEquiv (ℓ := 2) (E := E) b t).val := by
      intro h
      apply hst
      apply (layerLabelEquiv (ℓ := 2) (E := E) b).injective
      exact Subtype.ext h
    simp [hlabel]
  · simp

/-- Every integral group-ring element is the orbit word of its own extended
coefficient function. -/
theorem layerWord_wordCoefficients (ε : MonoidAlgebra ℤ GAL) :
    layerWord (E := E) b (wordCoefficients (E := E) b ε) = ε := by
  classical
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro t
  rw [layerWord_coeff]
  simpa using (wordCoefficients_label (E := E) b ε t⁻¹)

/-- Scalar normalization on the integral group ring yields precisely the
coefficient divisibility needed by character sums on realized layer labels.
No condition is imposed at unrealized labels. -/
theorem wordCoefficients_normalized {N : ℕ} (ε : MonoidAlgebra ℤ GAL)
    (θ : labels → ℤ) (hscale : (N : ℤ) • ε = layerWord (E := E) b θ) (t : GAL) :
    (N : ℤ) * wordCoefficients (E := E) b ε
        ((layerLabelEquiv (ℓ := 2) (E := E) b t).val) =
      θ ((layerLabelEquiv (ℓ := 2) (E := E) b t).val) := by
  have h := congrArg (fun W : MonoidAlgebra ℤ GAL ↦ W.coeff t⁻¹) hscale
  rw [MonoidAlgebra.coeff_smul_apply, layerWord_coeff] at h
  simpa [zsmul_eq_mul] using h

section IdealBridge

open DKSW.IdealDivisorBridge

/-- On an ideal whose signed divisor is the selected prime, the genuine
integral word action is exactly the previously defined orbit divisor. -/
theorem idealDivisorOff_layerWord_smul_of_single
    (q : FinPlace F) (P : FinPlace H)
    (x : fractionalIdealsOff (R := 𝓞 H) (K := H) (layerPlacesAbove 2 E b q))
    (hx : letI := DKSW.LayerAction.stablePrimes_layerPlacesAbove (E := E) b q;
      letI := fractionalIdealGroupModule (G := GAL) (layerPlacesAbove 2 E b q);
      (idealDivisorOff H (layerPlacesAbove 2 E b q) x : FinPlace H →₀ ℤ) =
        Finsupp.single P 1)
    (θ : labels → ℤ) :
    letI := DKSW.LayerAction.stablePrimes_layerPlacesAbove (E := E) b q;
    letI := fractionalIdealGroupModule (G := GAL) (layerPlacesAbove 2 E b q);
    (idealDivisorOff H (layerPlacesAbove 2 E b q)
      (layerWord (E := E) b θ • x) : FinPlace H →₀ ℤ) =
        orbitWordDivisor (E := E) b θ P := by
  letI := DKSW.LayerAction.stablePrimes_layerPlacesAbove (E := E) b q
  letI := fractionalIdealGroupModule (G := GAL) (layerPlacesAbove 2 E b q)
  classical
  simp only [layerWord, orbitWordDivisor, Finset.sum_smul, map_sum,
    AddSubmonoidClass.coe_finsetSum]
  change (∑ s : GAL, (idealDivisorOff H (layerPlacesAbove 2 E b q)
    (((θ (((layerLabelEquiv (ℓ := 2) (E := E) b s).val)⁻¹) •
      MonoidAlgebra.of ℤ GAL s) • x)) : FinPlace H →₀ ℤ)) = _
  apply Finset.sum_congr rfl
  intro s _
  rw [smul_assoc, map_zsmul, of_smul_fractionalIdeal,
    idealDivisorOff_fractionalIdealDivAct]
  change θ (((layerLabelEquiv (ℓ := 2) (E := E) b s).val)⁻¹) •
      New.BrumerStark.divAct s (idealDivisorOff H (layerPlacesAbove 2 E b q) x).1 = _
  rw [hx]

/-- Being above `q` is read on the direct real-base prime, using the same
scalar tower computation as the accepted endpoint support theorem. -/
lemma below_eq_of_mem_layerPlacesAbove (q : FinPlace F) (P : FinPlace H)
    (hP : P ∈ layerPlacesAbove 2 E b q) : P.below F = q := by
  change (P.below E).below F = q at hP
  have h : (P.below E).below F = P.below F := by
    apply HeightOneSpectrum.ext
    ext x
    rfl
  rw [h] at hP
  exact hP

lemma selectedPrime_notMem_layerPlacesAbove (q p : FinPlace F) (P : FinPlace H)
    (hPbelow : P.below F = p) (hpq : p ≠ q) :
    P ∉ layerPlacesAbove 2 E b q := by
  intro hP
  exact hpq (hPbelow ▸ below_eq_of_mem_layerPlacesAbove (E := E) b q P hP)

/-- The selected prime as an actual divisor away from the smoothing set. -/
noncomputable def selectedPrimeDivisor (q : FinPlace F) (P : FinPlace H)
    (hP : P ∉ layerPlacesAbove 2 E b q) :
    New.BrumerStark.divisorsOff H (layerPlacesAbove 2 E b q) :=
  ⟨Finsupp.single P 1, by
    intro w hw
    by_cases h : P = w
    · subst w
      exact (hP hw).elim
    · exact Finsupp.single_eq_of_ne (Ne.symm h)⟩

/-- The selected prime as a genuine nonzero fractional ideal coprime to the
smoothing set, obtained through the checked ideal/divisor equivalence. -/
noncomputable def selectedPrimeIdeal (q : FinPlace F) (P : FinPlace H)
    (hP : P ∉ layerPlacesAbove 2 E b q) :
    fractionalIdealsOff (R := 𝓞 H) (K := H) (layerPlacesAbove 2 E b q) :=
  (idealDivisorOffEquiv H (layerPlacesAbove 2 E b q)).symm
    (selectedPrimeDivisor (E := E) b q P hP)

@[simp] theorem idealDivisorOff_selectedPrimeIdeal (q : FinPlace F) (P : FinPlace H)
    (hP : P ∉ layerPlacesAbove 2 E b q) :
    (idealDivisorOff H (layerPlacesAbove 2 E b q)
      (selectedPrimeIdeal (E := E) b q P hP) : FinPlace H →₀ ℤ) =
        Finsupp.single P 1 := by
  have heq := (idealDivisorOffEquiv H (layerPlacesAbove 2 E b q)).apply_symm_apply
    (selectedPrimeDivisor (E := E) b q P hP)
  exact congrArg Subtype.val heq

/-- The normalized equation-(11) divisor premise is generated from the actual
integral element `(1-c)δ`, rather than assumed separately.  Its orbit
coefficients are extended by zero to unrealized ambient labels. -/
theorem idealDivisorOff_one_sub_conj_normalized_selectedPrime
    (q : FinPlace F) (P : FinPlace H)
    (hP : P ∉ layerPlacesAbove 2 E b q) (δ : MonoidAlgebra ℤ GAL) :
    letI := DKSW.LayerAction.stablePrimes_layerPlacesAbove (E := E) b q;
    letI := fractionalIdealGroupModule (G := GAL) (layerPlacesAbove 2 E b q);
    (idealDivisorOff H (layerPlacesAbove 2 E b q)
      (((1 - MonoidAlgebra.of ℤ GAL (layerConjugation 2 E b)) * δ) •
        selectedPrimeIdeal (E := E) b q P hP) : FinPlace H →₀ ℤ) =
      orbitWordDivisor (E := E) b
        (wordCoefficients (E := E) b
          ((1 - MonoidAlgebra.of ℤ GAL (layerConjugation 2 E b)) * δ)) P := by
  letI := DKSW.LayerAction.stablePrimes_layerPlacesAbove (E := E) b q
  letI := fractionalIdealGroupModule (G := GAL) (layerPlacesAbove 2 E b q)
  conv_lhs =>
    rw [← layerWord_wordCoefficients (E := E) b
      ((1 - MonoidAlgebra.of ℤ GAL (layerConjugation 2 E b)) * δ)]
  exact idealDivisorOff_layerWord_smul_of_single b q P
    (selectedPrimeIdeal (E := E) b q P hP)
    (idealDivisorOff_selectedPrimeIdeal (E := E) b q P hP) _

end IdealBridge

section AnalyticBridge

local notation "Q" => RibetLayerQuotient 2 E b
local instance : Finite Q :=
  (layerPlusSubgroup 2 E b).toSubgroup.quotient_finite_of_isOpen
    (layerPlusSubgroup 2 E b).isOpen'
local instance : Fintype Q := Fintype.ofFinite _

/-- The raw character sum, using only coefficient normalization on realized
layer labels.  Unrealized ambient labels play no role. -/
theorem scaled_raw_character_sum_of_integral_normalization {N : ℕ}
    (ε : MonoidAlgebra ℤ GAL) (θ : labels → ℤ)
    (hscale : (N : ℤ) • ε = layerWord (E := E) b θ) (χ : GAL →* ℂˣ) :
    (N : ℂ) * (∑ s : GAL, (χ s : ℂ) *
      (wordCoefficients (E := E) b ε
        ((layerLabelEquiv (ℓ := 2) (E := E) b s).val) : ℂ)) =
      ∑ t : Q, ((χ.comp (layerQuotientRestriction 2 E b)) t : ℂ) *
        (θ (layerPlusEmb 2 E b t) : ℂ) := by
  calc
    (N : ℂ) * (∑ s : GAL, (χ s : ℂ) *
        (wordCoefficients (E := E) b ε
          ((layerLabelEquiv (ℓ := 2) (E := E) b s).val) : ℂ)) =
        ∑ s : GAL, (χ s : ℂ) *
          (θ ((layerLabelEquiv (ℓ := 2) (E := E) b s).val) : ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      have hn := wordCoefficients_normalized (E := E) b ε θ hscale s
      calc
        (N : ℂ) * ((χ s : ℂ) * (wordCoefficients (E := E) b ε
            ((layerLabelEquiv (ℓ := 2) (E := E) b s).val) : ℂ)) =
            (χ s : ℂ) * ((((N : ℤ) * wordCoefficients (E := E) b ε
              ((layerLabelEquiv (ℓ := 2) (E := E) b s).val) : ℤ)) : ℂ) := by
                push_cast
                ring
        _ = (χ s : ℂ) * (θ ((layerLabelEquiv (ℓ := 2) (E := E) b s).val) : ℂ) := by
          rw [hn]
    _ = ∑ t : Q, ((χ.comp (layerQuotientRestriction 2 E b)) t : ℂ) *
        (θ (layerPlusEmb 2 E b t) : ℂ) := by
      simpa using DKSW.LiteralAssembly.scaled_raw_character_sum (E := E) b 1 θ θ
        (fun r ↦ by simp) χ

/-- The exact refined analytic reading generated by a genuine integral
normalization equation and the original Dirichlet data. -/
theorem refined_label_reading_of_integral_normalization {N : ℕ} (hN : N ≠ 0)
    {η : Ideal (𝓞 F) →* ℤ} (hη : IsRelSymbol 2 E η)
    (S : Finset (FinPlace F)) (hS : ∀ v : FinPlace F, v ∈ S ↔ η v.asIdeal = 0)
    {q : FinPlace F} {q₀ : labels}
    (hq₁ : (q₀.1 : ZMod (2 ^ b)) = (q.q : ZMod (2 ^ b)))
    (hq₂ : (q₀.2 : ℤ) = η q.asIdeal)
    {zvalues : labels → ℂ}
    (hz : ∀ t, IsDirichletValue (classCoeff 2 η b t) 0 (zvalues t))
    {θ : labels → ℤ}
    (hθ : ∀ t, (θ t : ℂ) = zvalues t - (q.q : ℂ) * zvalues (t * q₀⁻¹))
    (ε : MonoidAlgebra ℤ GAL) (hscale : (N : ℤ) • ε = layerWord (E := E) b θ)
    (χ : GAL →* ℂˣ) :
    (∑ s : GAL, (χ s : ℂ) * (wordCoefficients (E := E) b ε
      ((layerLabelEquiv (ℓ := 2) (E := E) b s).val) : ℂ)) =
        (N : ℂ)⁻¹ * layerEulerReading 2 E b q S
          (rationalAngleCharacter (χ.comp (layerQuotientRestriction 2 E b))) := by
  apply (eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.mpr hN)).2
  rw [scaled_raw_character_sum_of_integral_normalization (E := E) b ε θ hscale]
  exact ERH.LiteratureInputs.dyadic_theta_all_complex_readings
    b hη S hS hq₁ hq₂ hz hθ (χ.comp (layerQuotientRestriction 2 E b))

end AnalyticBridge

section LiteralAssembly

open DKSW.IdealDivisorBridge New.OddPart.DyadicWordNonvanishing

local notation "Q" => RibetLayerQuotient 2 E b
local notation "c" => layerConjugation 2 E b
local instance : Finite Q :=
  (layerPlusSubgroup 2 E b).toSubgroup.quotient_finite_of_isOpen
    (layerPlusSubgroup 2 E b).isOpen'
local instance : Fintype Q := Fintype.ofFinite _

variable [New.HasUnitSubStar E]

/-- The literal four local conclusions from the actual selected-prime ideal
equation (10), an integral normalization identity, and the original Dirichlet
inputs.  Neither the refined divisor identity nor a separate coefficient
function is assumed: both are constructed from `(1-c)δ`. -/
theorem exists_unit_of_h10_integral_normalization
    (q : FinPlace F) (P : FinPlace H)
    (hP : P ∉ layerPlacesAbove 2 E b q)
    (hsplit : ∀ g : Q, layerQuotientRestriction 2 E b g • P = P → g = 1)
    (δ : MonoidAlgebra ℤ GAL)
    (a : fractionalIdealsOff (R := 𝓞 H) (K := H) (layerPlacesAbove 2 E b q))
    (z : New.BrumerStark.smoothUnits H (layerPlacesAbove 2 E b q))
    (h10 : letI := DKSW.LayerAction.stablePrimes_layerPlacesAbove (E := E) b q;
      letI := fractionalIdealGroupModule (G := GAL) (layerPlacesAbove 2 E b q);
      δ • selectedPrimeIdeal (E := E) b q P hP =
        (principalIdealOff H (layerPlacesAbove 2 E b q) z :
          fractionalIdealsOff (R := 𝓞 H) (K := H) (layerPlacesAbove 2 E b q)) +
        (1 + MonoidAlgebra.of ℤ GAL c) • a)
    (θ : labels → ℤ)
    (hscale : ((1 - MonoidAlgebra.of ℤ GAL c) * δ) *
      (2 : MonoidAlgebra ℤ GAL) ^ (Module.finrank ℚ F - 2) = layerWord (E := E) b θ)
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
  let L : (GAL →* ℂˣ) → ℂ := fun χ ↦ layerEulerReading 2 E b q S
    (rationalAngleCharacter (χ.comp (layerQuotientRestriction 2 E b)))
  have hscaleZ : (N : ℤ) • ((1 - MonoidAlgebra.of ℤ GAL c) * δ) =
      layerWord (E := E) b θ := by
    calc
      (N : ℤ) • ((1 - MonoidAlgebra.of ℤ GAL c) * δ) =
          ((1 - MonoidAlgebra.of ℤ GAL c) * δ) *
            (2 : MonoidAlgebra ℤ GAL) ^ (Module.finrank ℚ F - 2) := by
        simp [N, zsmul_eq_mul, Nat.cast_pow, mul_comm]
      _ = layerWord (E := E) b θ := hscale
  have hsplitG : ∀ g : GAL, g • P = P → g = 1 := by
    intro g hg
    have hqg : layerQuotientRestriction 2 E b
        ((layerQuotientEquiv (E := E) b).symm g) • P = P := by
      rw [← layerQuotientEquiv_apply, MulEquiv.apply_symm_apply]
      exact hg
    have ht := hsplit _ hqg
    calc
      g = (layerQuotientEquiv (E := E) b)
        ((layerQuotientEquiv (E := E) b).symm g) := by
        rw [MulEquiv.apply_symm_apply]
      _ = (layerQuotientEquiv (E := E) b) 1 := congrArg (layerQuotientEquiv (E := E) b) ht
      _ = 1 := map_one _
  have hread : ∀ χ : GAL →* ℂˣ,
      (∑ s : GAL, (χ s : ℂ) *
        (wordCoefficients (E := E) b ((1 - MonoidAlgebra.of ℤ GAL c) * δ)
          ((layerLabelEquiv (ℓ := 2) (E := E) b s).val) : ℂ)) =
          (N : ℂ)⁻¹ * L χ := by
    intro χ
    exact refined_label_reading_of_integral_normalization (E := E) b hN hη S hS hq₁ hq₂
      hz hθ ((1 - MonoidAlgebra.of ℤ GAL c) * δ) hscaleZ χ
  obtain ⟨u, hoff, hnorm, hchar, hT⟩ :=
    DKSW.Endpoint.exists_standard_unit_of_h10_word b q P hsplitG δ
      (selectedPrimeIdeal (E := E) b q P hP) a z h10
      (wordCoefficients (E := E) b ((1 - MonoidAlgebra.of ℤ GAL c) * δ))
      (idealDivisorOff_one_sub_conj_normalized_selectedPrime (E := E) b q P hP δ)
      L hread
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
    apply hT w
    change (w.below E).below F = q
    have htower : (w.below E).below F = w.below F := by
      apply HeightOneSpectrum.ext
      ext x
      rfl
    rw [htower]
    exact hw

end LiteralAssembly

end DKSW.NormalizedBridge

#print axioms DKSW.NormalizedBridge.layerWord_wordCoefficients
#print axioms DKSW.NormalizedBridge.wordCoefficients_normalized
#print axioms DKSW.NormalizedBridge.idealDivisorOff_layerWord_smul_of_single
#print axioms DKSW.NormalizedBridge.idealDivisorOff_selectedPrimeIdeal
#print axioms DKSW.NormalizedBridge.idealDivisorOff_one_sub_conj_normalized_selectedPrime
#print axioms DKSW.NormalizedBridge.scaled_raw_character_sum_of_integral_normalization
#print axioms DKSW.NormalizedBridge.refined_label_reading_of_integral_normalization
#print axioms DKSW.NormalizedBridge.exists_unit_of_h10_integral_normalization
#print axioms DKSW.NormalizedBridge.layerWord_coeff
#print axioms DKSW.NormalizedBridge.wordCoefficients_label
#print axioms DKSW.NormalizedBridge.below_eq_of_mem_layerPlacesAbove
#print axioms DKSW.NormalizedBridge.selectedPrime_notMem_layerPlacesAbove
#print axioms DKSW.NormalizedBridge.selectedPrimeIdeal
