import DyadicIntegralLift
import ThetaDivisorReading

/-!
# Actual-layer integral normalization from the dyadic minus ring

This specializes the quotient-lift theorem to the literal Ritter--Weiss layer.
It turns the R25 dyadic normalization into the source-shaped integral equation
used by the selected-prime coefficient bridge, exactly when the original word
has integral odd symmetry.  In the absence of that symmetry, use the proved
`exists_integral_odd_normalized_rep` correction formula instead: no quotient
term is coerced into an integral coefficient identity.
-/

noncomputable section
open scoped Classical BigOperators Pointwise MonoidAlgebra
open NumberField New New.BrumerStark New.OddPart New.OddPart.SelmerLayer
open New.OddPart.RitterWeiss.Tate

namespace DKSW.IntegralLift.ActualLayer

private local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
variable (b : ℕ)
local notation "F" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "G" => RibetLayerGroup 2 E b
local notation "c" => layerConjugation 2 E b
local notation "A" => minusGroupRing ℤ_[2] G c
local notation "labels" => (ZMod (2 ^ b))ˣ × ℤˣ

attribute [local instance] layerBaseAlgebra isGalois_layer_over_real ribetLayerCommGroup
local instance : Algebra ℤ[G] A := minusScalarAlgebra ℤ_[2] c
open DKSW.ThetaDivisor

/-- Nontriviality of the actual layer conjugation, obtained from its native
sign character rather than from a quotient-nonvacuity assumption. -/
theorem layer_conj_ne_one : c ≠ 1 := by
  intro h
  have hs := layerSign_action 2 E b ℤ (1 : Gal(New.Ω / E)) true
  change (layerSign 2 E b ℤ c : ℤ) = -1 at hs
  rw [h] at hs
  norm_num [layerSign] at hs

/-- The R25 dyadic normalized factor has an actual integral representative.
Under integral odd symmetry of the raw word, its `(1-c)` normalization is the
exact `layerWord` equation consumed by the selected-prime bridge. -/
theorem exists_exact_layerWord_normalization_of_dyadic
    (hn : 2 ≤ Module.finrank ℚ F) (θ : labels → ℤ)
    (hθodd : (1 + MonoidAlgebra.of ℤ G c) * inverseClassTheta (E := E) b θ = 0)
    (δ : A)
    (hδ : δ * (2 : A) ^ (Module.finrank ℚ F - 1) =
      algebraMap ℤ[G] A (inverseClassTheta (E := E) b θ)) :
    ∃ ε : MonoidAlgebra ℤ G,
      minusGroupRingMap (Int.castRingHom ℤ_[2]) c
        (Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) ε) = δ ∧
      ((1 - MonoidAlgebra.of ℤ G c) * ε) *
        (2 : MonoidAlgebra ℤ G) ^ (Module.finrank ℚ F - 2) = layerWord (E := E) b θ := by
  obtain ⟨ε, hε, hnorm⟩ := exists_exact_integral_normalization_of_odd
    (layerConj_sq b) (layer_conj_ne_one b) hn
    (inverseClassTheta (E := E) b θ) δ hθodd hδ
  refine ⟨ε, hε, ?_⟩
  rw [layerWord_eq_inverseClassTheta]
  exact hnorm

/-- Without integral odd symmetry, the same R25 input still yields an actual
integral odd representative, together with the exact norm correction.  This
is the general quotient-to-integral boundary, not an asserted coefficient
identity with the unmodified raw word. -/
theorem exists_integral_odd_layerWord_representative
    (hn : 2 ≤ Module.finrank ℚ F) (θ : labels → ℤ) (δ : A)
    (hδ : δ * (2 : A) ^ (Module.finrank ℚ F - 1) =
      algebraMap ℤ[G] A (inverseClassTheta (E := E) b θ)) :
    ∃ ε ξ a : MonoidAlgebra ℤ G,
      minusGroupRingMap (Int.castRingHom ℤ_[2]) c
        (Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) ε) = δ ∧
      ξ = ((1 - MonoidAlgebra.of ℤ G c) * ε) *
        (2 : MonoidAlgebra ℤ G) ^ (Module.finrank ℚ F - 2) ∧
      ξ = inverseClassTheta (E := E) b θ +
        (1 + MonoidAlgebra.of ℤ G c) * a ∧
      (1 + MonoidAlgebra.of ℤ G c) * ξ = 0 := by
  exact exists_integral_odd_normalized_rep
    (layerConj_sq b) (layer_conj_ne_one b) hn
    (inverseClassTheta (E := E) b θ) δ hδ

#print axioms exists_exact_layerWord_normalization_of_dyadic
#print axioms exists_integral_odd_layerWord_representative

end DKSW.IntegralLift.ActualLayer
