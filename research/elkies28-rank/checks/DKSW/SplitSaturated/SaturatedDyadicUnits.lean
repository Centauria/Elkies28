import SplitSignedCoefficients
import New.LiteratureInputs.DyadicUnitStatement
import New.LiteratureInputs.DyadicLValueDictionary

/-!
# Split and saturated cases of the literal dyadic unit statement

At a completely split depleted dyadic place, the proved analytic theorem
`DyadicSaturation.coefficients_eq_of_split` says that the smoothed coefficients
are constant on the whole finite layer group.  The trivial-character sum is
zero, so that constant is zero.  The all-character dictionary then makes every
Euler reading zero.  Thus the unit `1` proves the literal four-part statement,
without invoking a Fitting/annihilation input or a normalized class equation.

The saturation hypothesis `2 ^ b ∣ P.q₁ s` supplies such a split place by the
already checked `exists_split_dyadic_of_saturated`.
-/

noncomputable section
open scoped Classical BigOperators Pointwise
open New New.OddPart New.OddPart.SelmerLayer NumberField
open New.OddPart.DyadicSaturation New.OddPart.DyadicEvenVanishing

namespace DKSW.SplitSaturated

private local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
  (P : Parameters k) (s b : ℕ)
local notation "E" => P.E s
local notation "F" => maximalRealSubfield E
local notation "Q" => RibetLayerQuotient 2 E b
local notation "labels" => (ZMod (2 ^ b))ˣ × ℤˣ

private local instance : Finite Q :=
  (BrumerStark.layerPlusSubgroup 2 E b).toSubgroup.quotient_finite_of_isOpen
    (BrumerStark.layerPlusSubgroup 2 E b).isOpen'
private local instance : Fintype Q := Fintype.ofFinite _

/-- The stronger coefficient consequence of a completely split depleted place.
Constancy on the finite group and the zero trivial-character sum force every
coefficient at a group label to vanish. -/
theorem smoothedCoefficient_on_layer_eq_zero_of_split
    [HasUnitSubStar E]
    (v : FinPlace F) (hv : (2 : 𝓞 F) ∈ v.asIdeal)
    (hsplit : decompGroup Gal(Ω/F) (placeOver v) ≤
      (BrumerStark.layerPlusSubgroup 2 E b).toSubgroup)
    {η : Ideal (𝓞 F) →* ℤ} (hη : IsRelSymbol 2 E η)
    {q : FinPlace F} {q₀ : labels}
    (hq₁ : (q₀.1 : ZMod (2 ^ b)) = (q.q : ZMod (2 ^ b)))
    (hq₂ : (q₀.2 : ℤ) = η q.asIdeal)
    {z : labels → ℂ}
    (hz : ∀ t, IsDirichletValue (classCoeff 2 η b t) 0 (z t))
    {θ : labels → ℤ}
    (hθ : ∀ t, (θ t : ℂ) = z t - (q.q : ℂ) * z (t * q₀⁻¹))
    (g : Q) : θ (BrumerStark.layerPlusEmb 2 E b g) = 0 := by
  let S : Finset (FinPlace F) := (finite_natCast_mem (K := F) 2).toFinset
  have hS (w : FinPlace F) : w ∈ S ↔ η w.asIdeal = 0 := by
    rw [Set.Finite.mem_toFinset]
    exact (hη.apply_eq_zero_iff_mem w).symm
  have hconst (t : Q) : θ (BrumerStark.layerPlusEmb 2 E b t) =
      θ (BrumerStark.layerPlusEmb 2 E b 1) :=
    coefficients_eq_of_split P s b v hv hsplit hη hq₁ hq₂ hz hθ t 1
  have hsum := sum_theta_eq_zero hη b S hS hq₁ hq₂ hz hθ
  have hsum' : (Fintype.card Q : ℂ) *
      (θ (BrumerStark.layerPlusEmb 2 E b 1) : ℂ) = 0 := by
    calc
      (Fintype.card Q : ℂ) * (θ (BrumerStark.layerPlusEmb 2 E b 1) : ℂ) =
          ∑ _t : Q, (θ (BrumerStark.layerPlusEmb 2 E b 1) : ℂ) := by simp
      _ = ∑ t : Q, (θ (BrumerStark.layerPlusEmb 2 E b t) : ℂ) := by
        apply Finset.sum_congr rfl
        intro t _
        exact congrArg (fun n : ℤ ↦ (n : ℂ)) (hconst t).symm
      _ = 0 := hsum
  have honeC : (θ (BrumerStark.layerPlusEmb 2 E b 1) : ℂ) = 0 :=
    (mul_eq_zero.mp hsum').resolve_left
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hone : θ (BrumerStark.layerPlusEmb 2 E b 1) = 0 := by
    exact_mod_cast honeC
  rw [hconst g, hone]

/-- Every signed `layerClass` label is represented in the finite layer
quotient, with the complex-conjugation coset used for the negative sheet. -/
private theorem exists_layerPlusEmb_eq_layerClass (x : Gal(Ω/E)) (ε : Bool) :
    ∃ g : Q, BrumerStark.layerPlusEmb 2 E b g = layerClass 2 E b x ε := by
  cases ε
  · refine ⟨QuotientGroup.mk (New.Selmer.toGalPlus E x), ?_⟩
    simp [BrumerStark.layerPlusEmb_mk, BrumerStark.layerPlusHom_toGalPlus,
      layerClass]
  · refine ⟨QuotientGroup.mk (New.Selmer.toGalPlus E x) *
      BrumerStark.layerPlusConj 2 E b, ?_⟩
    simp [BrumerStark.layerPlusEmb_mk, BrumerStark.layerPlusHom_toGalPlus,
      BrumerStark.layerPlusHom_conjPlus, BrumerStark.layerPlusConj, layerClass]

/-- All smoothed coefficients, including labels outside the finite layer
group, vanish at a completely split depleted place. -/
theorem smoothedCoefficient_eq_zero_of_split
    [HasUnitSubStar E]
    (v : FinPlace F) (hv : (2 : 𝓞 F) ∈ v.asIdeal)
    (hsplit : decompGroup Gal(Ω/F) (placeOver v) ≤
      (BrumerStark.layerPlusSubgroup 2 E b).toSubgroup)
    {η : Ideal (𝓞 F) →* ℤ} (hη : IsRelSymbol 2 E η)
    {q : FinPlace F} {q₀ : labels}
    (hq₁ : (q₀.1 : ZMod (2 ^ b)) = (q.q : ZMod (2 ^ b)))
    (hq₂ : (q₀.2 : ℤ) = η q.asIdeal)
    {z : labels → ℂ}
    (hz : ∀ t, IsDirichletValue (classCoeff 2 η b t) 0 (z t))
    {θ : labels → ℤ}
    (hθ : ∀ t, (θ t : ℂ) = z t - (q.q : ℂ) * z (t * q₀⁻¹))
    (t : labels) : θ t = 0 := by
  by_cases ht : ∃ (x : Gal(Ω/E)) (ε : Bool), layerClass 2 E b x ε = t
  · obtain ⟨x, ε, rfl⟩ := ht
    obtain ⟨g, hg⟩ := exists_layerPlusEmb_eq_layerClass P s b x ε
    rw [← hg]
    exact smoothedCoefficient_on_layer_eq_zero_of_split P s b v hv hsplit
      hη hq₁ hq₂ hz hθ g
  · exact theta_eq_zero_of_not_exists_layerClass hη hq₁ hq₂ hz hθ t ht

#print axioms DKSW.SplitSaturated.smoothedCoefficient_on_layer_eq_zero_of_split
#print axioms DKSW.SplitSaturated.smoothedCoefficient_eq_zero_of_split

/-- Every literal Euler reading vanishes at a completely split depleted
prime.  All analytic values and the integral Stickelberger coefficients are
constructed from the existing global producers; none is assumed. -/
theorem layerEulerReading_eq_zero_of_split
    [HasUnitSubStar E]
    (v q : FinPlace F) (hv : (2 : 𝓞 F) ∈ v.asIdeal)
    (hsplit : decompGroup Gal(Ω/F) (placeOver v) ≤
      (BrumerStark.layerPlusSubgroup 2 E b).toSubgroup)
    (hq : (2 : 𝓞 F) ∉ q.asIdeal)
    (hqchar : ∀ r : ℕ, r.Prime → (r : 𝓞 F) ∈ q.asIdeal →
      Module.finrank ℚ F + 1 < r)
    (χ : Q →* ℂˣ) :
    layerEulerReading 2 E b q ((finite_natCast_mem (K := F) 2).toFinset)
      (rationalAngleCharacter χ) = 0 := by
  obtain ⟨η, hη⟩ := New.OddPart.exists_isRelSymbol E 2
  have hηq : η q.asIdeal ≠ 0 := fun hz ↦
    hq ((hη.apply_eq_zero_iff_mem q).mp hz)
  obtain ⟨q₀, hq₁, hq₂⟩ := hη.exists_class_of_ne_zero b q.ne_bot hηq
  choose z hz using fun t : labels ↦
    New.OddPart.exists_isDirichletValue_classCoeff hη b t 0
  obtain ⟨θ, hθ⟩ := New.OddPart.exists_stickelbergerInt hη hq₁ hq₂ hqchar hz
  let S : Finset (FinPlace F) := (finite_natCast_mem (K := F) 2).toFinset
  have hS (w : FinPlace F) : w ∈ S ↔ η w.asIdeal = 0 := by
    rw [Set.Finite.mem_toFinset]
    exact (hη.apply_eq_zero_iff_mem w).symm
  have hzero := smoothedCoefficient_on_layer_eq_zero_of_split P s b v hv hsplit
    hη hq₁ hq₂ hz hθ
  have hread := ERH.LiteratureInputs.dyadic_theta_all_complex_readings
    b hη S hS hq₁ hq₂ hz hθ χ
  calc
    layerEulerReading 2 E b q ((finite_natCast_mem (K := F) 2).toFinset)
        (rationalAngleCharacter χ) =
        ∑ g : Q, (χ g : ℂ) * (θ (BrumerStark.layerPlusEmb 2 E b g) : ℂ) :=
      hread.symm
    _ = 0 := by simp [hzero]

#print axioms DKSW.SplitSaturated.layerEulerReading_eq_zero_of_split

/-- Pointwise vanishing on a saturated physical layer, for arbitrary genuine
analytic/integral Stickelberger data. -/
theorem smoothedCoefficient_eq_zero_of_saturated
    [HasUnitSubStar E] (hd : 2 ^ b ∣ P.q₁ s)
    {η : Ideal (𝓞 F) →* ℤ} (hη : IsRelSymbol 2 E η)
    {q : FinPlace F} {q₀ : labels}
    (hq₁ : (q₀.1 : ZMod (2 ^ b)) = (q.q : ZMod (2 ^ b)))
    (hq₂ : (q₀.2 : ℤ) = η q.asIdeal)
    {z : labels → ℂ}
    (hz : ∀ t, IsDirichletValue (classCoeff 2 η b t) 0 (z t))
    {θ : labels → ℤ}
    (hθ : ∀ t, (θ t : ℂ) = z t - (q.q : ℂ) * z (t * q₀⁻¹))
    (t : labels) : θ t = 0 := by
  obtain ⟨v, hv, hsplit⟩ := exists_split_dyadic_of_saturated P s b hd
  exact smoothedCoefficient_eq_zero_of_split P s b v hv hsplit
    hη hq₁ hq₂ hz hθ t

#print axioms DKSW.SplitSaturated.smoothedCoefficient_eq_zero_of_saturated

/-- Saturation supplies the split dyadic place needed by the previous theorem. -/
theorem layerEulerReading_eq_zero_of_saturated
    [HasUnitSubStar E] (hd : 2 ^ b ∣ P.q₁ s)
    (q : FinPlace F) (hq : (2 : 𝓞 F) ∉ q.asIdeal)
    (hqchar : ∀ r : ℕ, r.Prime → (r : 𝓞 F) ∈ q.asIdeal →
      Module.finrank ℚ F + 1 < r)
    (χ : Q →* ℂˣ) :
    layerEulerReading 2 E b q ((finite_natCast_mem (K := F) 2).toFinset)
      (rationalAngleCharacter χ) = 0 := by
  obtain ⟨v, hv, hsplit⟩ := exists_split_dyadic_of_saturated P s b hd
  exact layerEulerReading_eq_zero_of_split P s b v q hv hsplit hq hqchar χ

#print axioms DKSW.SplitSaturated.layerEulerReading_eq_zero_of_saturated

/-- The complete literal DKSW unit statement when a depleted dyadic place
splits completely.  The witness is `1`; all four conclusions, including the
smoothing congruence and the prime-orbit character readings, are proved
directly. -/
theorem dkswDyadicUnits_of_split
    (v : FinPlace F) (hv : (2 : 𝓞 F) ∈ v.asIdeal)
    (hsplit : decompGroup Gal(Ω/F) (placeOver v) ≤
      (BrumerStark.layerPlusSubgroup 2 E b).toSubgroup) :
    ERHLiteratureInputs.DKSWDyadicUnits E b := by
  intro hE
  letI : HasUnitSubStar E := hE
  intro q hq hqchar p hp hpq P' hP hstab
  refine ⟨1, ?_, ?_, ?_, ?_⟩
  · intro w hw
    simp
  · intro φ
    simp
  · intro χ
    rw [layerEulerReading_eq_zero_of_split P s b v q hv hsplit hq hqchar χ]
    simp
  · intro w hw
    simp

#print axioms DKSW.SplitSaturated.dkswDyadicUnits_of_split

/-- The complete literal DKSW unit statement on every saturated physical
layer.  Saturation is used only to produce the split place in the previous
theorem; no remaining Fitting or annihilation premise is present. -/
theorem dkswDyadicUnits_of_saturated (hd : 2 ^ b ∣ P.q₁ s) :
    ERHLiteratureInputs.DKSWDyadicUnits E b := by
  obtain ⟨v, hv, hsplit⟩ := exists_split_dyadic_of_saturated P s b hd
  exact dkswDyadicUnits_of_split P s b v hv hsplit

#print axioms DKSW.SplitSaturated.dkswDyadicUnits_of_saturated

end DKSW.SplitSaturated
