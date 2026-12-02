import LayerWordParity
import ActualLayerIntegralNormalization

/-!
# Integral normalized representative from genuine dyadic and Dirichlet data

R25 produces a normalized factor in the dyadic-minus group ring.  Integral
saturation supplies an integral quotient representative, and the raw smoothed
Stickelberger word is anti-invariant by trivial-zero parity.  Combining these
facts gives the exact `ℤ[G]` normalization consumed by the selected-prime
coefficient bridge; no quotient/integral identification or extra parity
hypothesis remains.
-/

noncomputable section

open scoped Classical BigOperators Pointwise MonoidAlgebra
open NumberField New New.BrumerStark New.OddPart New.OddPart.SelmerLayer
open New.OddPart.RitterWeiss.Tate

namespace DKSW.Adversarial

private local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
variable (b : ℕ)

local notation "F" => maximalRealSubfield E
local notation "G" => RibetLayerGroup 2 E b
local notation "c" => layerConjugation 2 E b
local notation "A" => minusGroupRing ℤ_[2] G c
local notation "labels" => (ZMod (2 ^ b))ˣ × ℤˣ

attribute [local instance] layerBaseAlgebra isGalois_layer_over_real ribetLayerCommGroup
local instance : Algebra ℤ[G] A := minusScalarAlgebra ℤ_[2] c

open DKSW.ThetaDivisor

/-- From the actual R25 dyadic normalization and the original smoothed
Dirichlet data, produce an integral representative with the exact R30
normalization.  The analytic parity premise used by the integral-lift theorem
is proved here, not assumed. -/
theorem exists_exact_layerWord_normalization_of_dyadic_of_dirichlet
    (hn : 2 ≤ Module.finrank ℚ F)
    {η : Ideal (𝓞 F) →* ℤ} (hη : IsRelSymbol 2 E η)
    (S : Finset (FinPlace F)) (hS : ∀ v : FinPlace F, v ∈ S ↔ η v.asIdeal = 0)
    {q : FinPlace F} {q₀ : labels}
    (hq₁ : (q₀.1 : ZMod (2 ^ b)) = (q.q : ZMod (2 ^ b)))
    (hq₂ : (q₀.2 : ℤ) = η q.asIdeal)
    {zvalues : labels → ℂ}
    (hz : ∀ t, IsDirichletValue (classCoeff 2 η b t) 0 (zvalues t))
    (θ : labels → ℤ)
    (hθ : ∀ t, (θ t : ℂ) = zvalues t - (q.q : ℂ) * zvalues (t * q₀⁻¹))
    (δ : A)
    (hδ : δ * (2 : A) ^ (Module.finrank ℚ F - 1) =
      algebraMap ℤ[G] A (inverseClassTheta (E := E) b θ)) :
    ∃ ε : MonoidAlgebra ℤ G,
      minusGroupRingMap (Int.castRingHom ℤ_[2]) c
        (Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) ε) = δ ∧
      ((1 - MonoidAlgebra.of ℤ G c) * ε) *
        (2 : MonoidAlgebra ℤ G) ^ (Module.finrank ℚ F - 2) = layerWord (E := E) b θ := by
  have hodd : (1 + MonoidAlgebra.of ℤ G c) * inverseClassTheta (E := E) b θ = 0 :=
    one_add_conj_mul_inverseClassTheta_eq_zero b hη S hS hq₁ hq₂ hz hθ
  exact DKSW.IntegralLift.ActualLayer.exists_exact_layerWord_normalization_of_dyadic
    b hn θ hodd δ hδ

#print axioms DKSW.Adversarial.exists_exact_layerWord_normalization_of_dyadic_of_dirichlet

end DKSW.Adversarial
