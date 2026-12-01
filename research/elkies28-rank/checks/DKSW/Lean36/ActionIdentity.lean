import SmoothUnitQuotient

/-!
# The two native finite-place actions on automorphisms

`New.BrumerStark.primeAct` uses the ring-automorphism action on the ring of
integers. `GroundTheory.Global.SemiLocal` uses the pointwise ideal action.
For an algebra automorphism they agree after expanding `primeAct_asIdeal`.
We record both the `RingAut` and native `AlgEquiv` forms; the latter supplies
`StablePrimes` to the divisor action.
-/

noncomputable section

open IsDedekindDomain NumberField New New.BrumerStark
open scoped Pointwise

namespace DKSW.LayerAction

variable {F L : Type*} [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra F L] [MulAction (L ≃ₐ[F] L) (HeightOneSpectrum (𝓞 L))]

/- Compatibility of a chosen finite-place action with pointwise ideal action.
The source `GroundTheory.Global.SemiLocal` instance proves this by `rfl`. -/
variable (hsmul : ∀ (σ : L ≃ₐ[F] L) (w : HeightOneSpectrum (𝓞 L)),
  (σ • w).asIdeal = σ • w.asIdeal)

include hsmul

lemma primeAct_ringEquiv_eq_smul (σ : L ≃ₐ[F] L) (w : HeightOneSpectrum (𝓞 L)) :
    primeAct (G := RingAut L) σ.toRingEquiv w = σ • w := by
  apply HeightOneSpectrum.ext
  rw [primeAct_asIdeal, hsmul]
  rfl

lemma primeAct_ringEquiv_inv_eq_smul (σ : L ≃ₐ[F] L) (w : HeightOneSpectrum (𝓞 L)) :
    primeAct (G := RingAut L) (σ.toRingEquiv)⁻¹ w = σ⁻¹ • w := by
  apply HeightOneSpectrum.ext
  rw [primeAct_asIdeal, hsmul]
  rfl

lemma primeAct_algEquiv_eq_smul (σ : L ≃ₐ[F] L) (w : HeightOneSpectrum (𝓞 L)) :
    primeAct (G := L ≃ₐ[F] L) σ w = σ • w := by
  apply HeightOneSpectrum.ext
  rw [primeAct_asIdeal, hsmul]
  rfl

/-- Native stabilizer premise for the divisor/fractional-ideal actions,
obtained from the Galois action on finite places. -/
theorem stablePrimes_of_galois_smul (T : Set (HeightOneSpectrum (𝓞 L)))
    (h : ∀ (g : L ≃ₐ[F] L) (w : HeightOneSpectrum (𝓞 L)), w ∈ T → g • w ∈ T) :
    StablePrimes (L ≃ₐ[F] L) T where
  mem g w hw := by
    rw [primeAct_algEquiv_eq_smul hsmul]
    exact h g w hw

end DKSW.LayerAction

#print axioms DKSW.LayerAction.primeAct_ringEquiv_eq_smul
#print axioms DKSW.LayerAction.primeAct_ringEquiv_inv_eq_smul
#print axioms DKSW.LayerAction.primeAct_algEquiv_eq_smul
#print axioms DKSW.LayerAction.stablePrimes_of_galois_smul
