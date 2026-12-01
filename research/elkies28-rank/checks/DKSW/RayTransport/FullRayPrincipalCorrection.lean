import IdeleIdealTransport
import AwayTwoIntegralKernel

/-!
# From full-ray dyadic annihilation to an actual principal correction

This file combines the full idelic/divisor transport with the exact kernel of
scalar extension to `ℤ₂`.  It produces actual divisors and a genuine
`New.BrumerStark.smoothUnits` generator.  The `(1+c)` term is represented by
`a + ca`, with the literal ray-class identity `[ca] = c [a]` retained.

The dyadic-only result necessarily has an odd scalar.  An unscaled equation is
proved only after an additional power-of-two relation on the same minus class.
No such away-from-two relation, Fitting input, or unit theorem is asserted.
-/

noncomputable section

open NumberField
open scoped TensorProduct

namespace DKSW.IdeleIdealTransport

section QuotientCorrection

variable {D : Type*} [AddCommGroup D] (P : AddSubgroup D)

/-- Kernel description of a minus class, with explicit representatives for the
class-level `(1+c)` correction. -/
theorem exists_principal_correction_of_minus_eq_zero (c : (D ⧸ P) ≃+ (D ⧸ P))
    {d : D}
    (hd : (Submodule.Quotient.mk (QuotientAddGroup.mk d) : (D ⧸ P) ⧸ correction c) = 0) :
    ∃ z : D, z ∈ P ∧ ∃ a ca : D,
      QuotientAddGroup.mk ca = c (QuotientAddGroup.mk a) ∧
      d = z + (a + ca) := by
  have hdP : QuotientAddGroup.mk d ∈ correction c :=
    (Submodule.Quotient.mk_eq_zero (correction c)).1 hd
  obtain ⟨A, hA⟩ := hdP
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective P A
  obtain ⟨ca, hca⟩ := QuotientAddGroup.mk'_surjective P (c (QuotientAddGroup.mk a))
  change QuotientAddGroup.mk a + c (QuotientAddGroup.mk a) = QuotientAddGroup.mk d at hA
  let z : D := d - (a + ca)
  have hz : z ∈ P := by
    apply (QuotientAddGroup.eq_zero_iff z).1
    dsimp [z]
    exact sub_eq_zero.mpr (hA.symm.trans
      (congrArg (fun x : D ⧸ P => QuotientAddGroup.mk a + x) hca.symm))
  refine ⟨z, hz, a, ca, hca, ?_⟩
  dsimp [z]
  abel

/-- The odd-multiple principal correction recovered from a dyadic tensor zero. -/
theorem exists_not_two_dvd_principal_correction_of_one_tmul_eq_zero
    (c : (D ⧸ P) ≃+ (D ⧸ P)) {d : D}
    (hd : (1 : ℤ_[2]) ⊗ₜ[ℤ]
      (Submodule.Quotient.mk (QuotientAddGroup.mk d) : (D ⧸ P) ⧸ correction c) = 0) :
    ∃ m : ℤ, ¬ (2 : ℤ) ∣ m ∧ ∃ z : D, z ∈ P ∧ ∃ a ca : D,
      QuotientAddGroup.mk ca = c (QuotientAddGroup.mk a) ∧
      m • d = z + (a + ca) := by
  obtain ⟨m, hmdvd, hzero⟩ :=
    DKSW.SourceAnnihilation.exists_not_two_dvd_zsmul_eq_zero_of_one_tmul_eq_zero hd
  have hmzero : (Submodule.Quotient.mk (QuotientAddGroup.mk (m • d)) :
      (D ⧸ P) ⧸ correction c) = 0 := by
    simpa only [QuotientAddGroup.mk_zsmul, Submodule.Quotient.mk_smul] using hzero
  obtain ⟨z, hz, a, ca, hca, heq⟩ := exists_principal_correction_of_minus_eq_zero P c hmzero
  exact ⟨m, hmdvd, z, hz, a, ca, hca, heq⟩

/-- With a power-of-two relation on the same minus class, the odd scalar is
removed and the original divisor has an actual principal correction. -/
theorem exists_principal_correction_of_one_tmul_and_two_pow
    (c : (D ⧸ P) ≃+ (D ⧸ P)) {d : D}
    (hd : (1 : ℤ_[2]) ⊗ₜ[ℤ]
      (Submodule.Quotient.mk (QuotientAddGroup.mk d) : (D ⧸ P) ⧸ correction c) = 0)
    (N : ℕ)
    (hN : ((2 : ℤ) ^ N) •
      (Submodule.Quotient.mk (QuotientAddGroup.mk d) : (D ⧸ P) ⧸ correction c) = 0) :
    ∃ z : D, z ∈ P ∧ ∃ a ca : D,
      QuotientAddGroup.mk ca = c (QuotientAddGroup.mk a) ∧
      d = z + (a + ca) := by
  obtain ⟨m, hm, hzero⟩ :=
    DKSW.SourceAnnihilation.exists_not_two_dvd_zsmul_eq_zero_of_one_tmul_eq_zero hd
  have hzero' := DKSW.SourceAnnihilation.zsmul_eq_zero_of_not_two_dvd_of_two_pow_zsmul_eq_zero
    hm hzero N hN
  exact exists_principal_correction_of_minus_eq_zero P c hzero'

#print axioms DKSW.IdeleIdealTransport.exists_principal_correction_of_minus_eq_zero
#print axioms DKSW.IdeleIdealTransport.exists_not_two_dvd_principal_correction_of_one_tmul_eq_zero
#print axioms DKSW.IdeleIdealTransport.exists_principal_correction_of_one_tmul_and_two_pow

end QuotientCorrection

section Layer

open New New.OddPart New.BrumerStark

variable {ℓ : ℕ} [New.ThePrime ℓ]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
variable (b : ℕ) (q : FinPlace (maximalRealSubfield E))

local notation "H" => layerField ℓ E b
local notation "T" => layerPlacesAbove ℓ E b q
local notation "R" => Additive (New.IdeleRayClassGroup H ∅ T)
local notation "D" => divisorsOff H T
local notation "C" => D ⧸ principalDivisors H T
local notation "starD" => brumerStarkRayClassAut (twistAutLayerField b 1 true)
  (layerPlacesAbove_stable_twist b 1 true q)

/-- **Actual scaled (10) from full idelic dyadic annihilation.**  The divisor
`D` represents the exact weighted sum of layer twists of `[d]`.  The generator
is in the original `New.BrumerStark.smoothUnits`; its congruences are included.
The remaining scalar is not divisible by two. -/
theorem exists_not_two_dvd_smooth_principal_correction_of_idelic
    {ι : Type*} [Fintype ι] (g : ι → Gal(New.Ω / E)) (ε : ι → Bool) (θ : ι → ℤ)
    (hθ : ∀ x : R,
      (1 : ℤ_[2]) ⊗ₜ[ℤ]
        (Submodule.Quotient.mk
          (∑ i, θ i • (twistRayClassAut b (g i) (ε i)
            (empty_stable_twist b (g i) (ε i))
            (layerPlacesAbove_stable_twist b (g i) (ε i) q)).toAdditive x) :
          R ⧸ correction (starRayClassAut b (empty_stable_twist b 1 true)
            (layerPlacesAbove_stable_twist b 1 true q)).toAdditive) = 0)
    (d : D) :
    ∃ Dθ : D,
      QuotientAddGroup.mk Dθ =
        (∑ i, θ i • brumerStarkRayClassAut (twistAutLayerField b (g i) (ε i))
          (layerPlacesAbove_stable_twist b (g i) (ε i) q) (QuotientAddGroup.mk d)) ∧
      ∃ m : ℤ, ¬ (2 : ℤ) ∣ m ∧
      ∃ z : Additive (New.BrumerStark.smoothUnits H T), ∃ a ca : D,
        QuotientAddGroup.mk ca = starD (QuotientAddGroup.mk a) ∧
        m • Dθ = divD H T z + (a + ca) ∧
        (∀ w ∈ T, w.valuation H ((((z.toMul : Hˣ) : H)) - 1) < 1) := by
  let Y : C := ∑ i, θ i • brumerStarkRayClassAut (twistAutLayerField b (g i) (ε i))
    (layerPlacesAbove_stable_twist b (g i) (ε i) q) (QuotientAddGroup.mk d)
  obtain ⟨Dθ, hDθ⟩ := QuotientAddGroup.mk'_surjective (principalDivisors H T) Y
  have hzero := divisor_dyadic_sum_eq_zero_of_idelic b q g ε θ hθ (QuotientAddGroup.mk d)
  change (1 : ℤ_[2]) ⊗ₜ[ℤ]
    (Submodule.Quotient.mk Y : C ⧸ correction starD) = 0 at hzero
  rw [← hDθ] at hzero
  obtain ⟨m, hm, z, hz, a, ca, hca, heq⟩ :=
    exists_not_two_dvd_principal_correction_of_one_tmul_eq_zero
      (principalDivisors H T) starD hzero
  obtain ⟨α, hα⟩ := hz
  refine ⟨Dθ, hDθ, m, hm, α, a, ca, hca, ?_, α.toMul.2⟩
  rw [hα]
  exact heq

/-- **Actual unscaled (10)** after the same full idelic dyadic input and a
power-of-two relation on the transported minus class of the same twist-sum
representative.  The latter is an explicit additional input, not a hidden
assumption of the file's general construction. -/
theorem exists_smooth_principal_correction_of_idelic_and_two_pow
    {ι : Type*} [Fintype ι] (g : ι → Gal(New.Ω / E)) (ε : ι → Bool) (θ : ι → ℤ)
    (hθ : ∀ x : R,
      (1 : ℤ_[2]) ⊗ₜ[ℤ]
        (Submodule.Quotient.mk
          (∑ i, θ i • (twistRayClassAut b (g i) (ε i)
            (empty_stable_twist b (g i) (ε i))
            (layerPlacesAbove_stable_twist b (g i) (ε i) q)).toAdditive x) :
          R ⧸ correction (starRayClassAut b (empty_stable_twist b 1 true)
            (layerPlacesAbove_stable_twist b 1 true q)).toAdditive) = 0)
    (d : D) (N : ℕ)
    (hN : ((2 : ℤ) ^ N) •
      (Submodule.Quotient.mk
        (∑ i, θ i • brumerStarkRayClassAut (twistAutLayerField b (g i) (ε i))
          (layerPlacesAbove_stable_twist b (g i) (ε i) q) (QuotientAddGroup.mk d)) :
        C ⧸ correction starD) = 0) :
    ∃ Dθ : D,
      QuotientAddGroup.mk Dθ =
        (∑ i, θ i • brumerStarkRayClassAut (twistAutLayerField b (g i) (ε i))
          (layerPlacesAbove_stable_twist b (g i) (ε i) q) (QuotientAddGroup.mk d)) ∧
      ∃ z : Additive (New.BrumerStark.smoothUnits H T), ∃ a ca : D,
        QuotientAddGroup.mk ca = starD (QuotientAddGroup.mk a) ∧
        Dθ = divD H T z + (a + ca) ∧
        (∀ w ∈ T, w.valuation H ((((z.toMul : Hˣ) : H)) - 1) < 1) := by
  let Y : C := ∑ i, θ i • brumerStarkRayClassAut (twistAutLayerField b (g i) (ε i))
    (layerPlacesAbove_stable_twist b (g i) (ε i) q) (QuotientAddGroup.mk d)
  obtain ⟨Dθ, hDθ⟩ := QuotientAddGroup.mk'_surjective (principalDivisors H T) Y
  have hzero := divisor_dyadic_sum_eq_zero_of_idelic b q g ε θ hθ (QuotientAddGroup.mk d)
  change (1 : ℤ_[2]) ⊗ₜ[ℤ]
    (Submodule.Quotient.mk Y : C ⧸ correction starD) = 0 at hzero
  change ((2 : ℤ) ^ N) • (Submodule.Quotient.mk Y : C ⧸ correction starD) = 0 at hN
  rw [← hDθ] at hzero hN
  obtain ⟨z, hz, a, ca, hca, heq⟩ := exists_principal_correction_of_one_tmul_and_two_pow
    (principalDivisors H T) starD hzero N hN
  obtain ⟨α, hα⟩ := hz
  refine ⟨Dθ, hDθ, α, a, ca, hca, ?_, α.toMul.2⟩
  rw [hα]
  exact heq

/-- The complementary away-from-two tensor relation is transported before its
power-of-two denominator is cleared.  Consequently the dyadic and away-from-two
inputs act on the same transported finite sum, not on two unrelated quotients. -/
theorem exists_smooth_principal_correction_of_idelic_and_awayTwo
    {ι : Type*} [Fintype ι] (g : ι → Gal(New.Ω / E)) (ε : ι → Bool) (θ : ι → ℤ)
    (hθ : ∀ x : R,
      (1 : ℤ_[2]) ⊗ₜ[ℤ]
        (Submodule.Quotient.mk
          (∑ i, θ i • (twistRayClassAut b (g i) (ε i)
            (empty_stable_twist b (g i) (ε i))
            (layerPlacesAbove_stable_twist b (g i) (ε i) q)).toAdditive x) :
          R ⧸ correction (starRayClassAut b (empty_stable_twist b 1 true)
            (layerPlacesAbove_stable_twist b 1 true q)).toAdditive) = 0)
    (haw : ∀ x : R,
      (1 : Localization.Away (2 : ℤ)) ⊗ₜ[ℤ]
        (Submodule.Quotient.mk
          (∑ i, θ i • (twistRayClassAut b (g i) (ε i)
            (empty_stable_twist b (g i) (ε i))
            (layerPlacesAbove_stable_twist b (g i) (ε i) q)).toAdditive x) :
          R ⧸ correction (starRayClassAut b (empty_stable_twist b 1 true)
            (layerPlacesAbove_stable_twist b 1 true q)).toAdditive) = 0)
    (d : D) :
    ∃ Dθ : D,
      QuotientAddGroup.mk Dθ =
        (∑ i, θ i • brumerStarkRayClassAut (twistAutLayerField b (g i) (ε i))
          (layerPlacesAbove_stable_twist b (g i) (ε i) q) (QuotientAddGroup.mk d)) ∧
      ∃ z : Additive (New.BrumerStark.smoothUnits H T), ∃ a ca : D,
        QuotientAddGroup.mk ca = starD (QuotientAddGroup.mk a) ∧
        Dθ = divD H T z + (a + ca) ∧
        (∀ w ∈ T, w.valuation H ((((z.toMul : Hˣ) : H)) - 1) < 1) := by
  let Y : C := ∑ i, θ i • brumerStarkRayClassAut (twistAutLayerField b (g i) (ε i))
    (layerPlacesAbove_stable_twist b (g i) (ε i) q) (QuotientAddGroup.mk d)
  have hawD := divisor_awayTwo_sum_eq_zero_of_idelic b q g ε θ haw (QuotientAddGroup.mk d)
  change (1 : Localization.Away (2 : ℤ)) ⊗ₜ[ℤ]
    (Submodule.Quotient.mk Y : C ⧸ correction starD) = 0 at hawD
  obtain ⟨N, hN⟩ :=
    DKSW.SourceAnnihilation.exists_two_pow_zsmul_eq_zero_of_one_tmul_eq_zero hawD
  change ((2 : ℤ) ^ N) • (Submodule.Quotient.mk Y : C ⧸ correction starD) = 0 at hN
  exact exists_smooth_principal_correction_of_idelic_and_two_pow b q g ε θ hθ d N hN

#print axioms DKSW.IdeleIdealTransport.exists_not_two_dvd_smooth_principal_correction_of_idelic
#print axioms DKSW.IdeleIdealTransport.exists_smooth_principal_correction_of_idelic_and_two_pow
#print axioms DKSW.IdeleIdealTransport.exists_smooth_principal_correction_of_idelic_and_awayTwo

end Layer
end DKSW.IdeleIdealTransport
