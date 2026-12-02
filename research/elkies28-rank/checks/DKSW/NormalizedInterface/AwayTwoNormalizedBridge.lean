import OrientationBridge
import SelectedPrimeAwayTwo
import EmptyFiniteNormalization

/-!
# The exact normalized Away(2) interface

An integral Fitting member on R55's raw Selmer representation is a genuinely
stronger input than the `p`-adic member produced from R49.  It base-changes to
the literal Away(2) premise.  We propagate the same normalized integral
representative through the full-ray projection and R52's selected-prime map.
-/

noncomputable section
set_option quotPrecheck false

open scoped Classical BigOperators Pointwise MonoidAlgebra TensorProduct
  NumberField.AdeleRing New.OddPart.RitterWeiss.Tate.DiscreteCoefficients
open IsDedekindDomain NumberField

namespace DKSW.OrientationBridge.AwayTwo

open New New.OddPart New.OddPart.SelmerLayer New.BrumerStark
open New.OddPart.RitterWeiss New.OddPart.RitterWeiss.Tate
open DKSW.FullRaySelmer DKSW.OneRealPlace
open DKSW.IdeleIdealTransport DKSW.IdealDivisorBridge

private local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
variable (b : ℕ) (q : FinPlace (maximalRealSubfield E))

local notation "FB" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "GAL" => RibetLayerGroup 2 E b
local notation "c" => layerConjugation 2 E b
local notation "Kaway" => Localization.Away (2 : ℤ)
local notation "Raway" => minusGroupRing Kaway GAL c
local notation "Raw" =>
  (DKSW.FullRaySelmer.selmerRepresentation (ℓ := 2) (E := E) (b := b) q).asModule
local notation "M" =>
  (DKSW.AwayTwo.Layer.fullRayClassRepresentation (ℓ := 2) (b := b) q).asModule
local notation "labels" => (ZMod (2 ^ b))ˣ × ℤˣ
local notation "w" => layerRealPlace (ℓ := 2) (E := E) b

attribute [local instance] layerBaseAlgebra ribetLayerCommGroup
local instance : Fintype GAL := Fintype.ofFinite GAL
local instance : StablePrimes GAL (layerPlacesAbove 2 E b q) :=
  DKSW.LayerAction.stablePrimes_layerPlacesAbove (E := E) b q
attribute [local instance] fractionalIdealGroupModule
local instance : Fintype (archDecomposition FB w) := Fintype.ofFinite _
local instance : Finite (RibetLayerQuotient 2 E b) :=
  (layerPlusSubgroup 2 E b).toSubgroup.quotient_finite_of_isOpen
    (layerPlusSubgroup 2 E b).isOpen'
local instance : Fintype (RibetLayerQuotient 2 E b) := Fintype.ofFinite _

local instance rawIntegral_moduleFinite : Module.Finite ℤ Raw :=
  selmer_moduleFinite_int q

local instance rawGroupRing_moduleFinite : Module.Finite ℤ[GAL] Raw :=
  Module.Finite.of_restrictScalars_finite ℤ ℤ[GAL] Raw

/-- **The exact additional integral input.**  Unlike the earlier `p`-adic
result, this membership base-changes to R55's literal normalized Away(2)
premise, with the same `θ` and the same involution. -/
theorem mem_fitt_awayTwo_rawSelmer_of_integral (θ : ℤ[GAL])
    (hθ : groupRingInvolution ℤ GAL θ ∈ New.Selmer.fitt ℤ[GAL] Raw) :
    letI : Algebra ℤ[GAL] Raway := minusScalarAlgebra Kaway c
    algebraMap ℤ[GAL] Raway (groupRingInvolution ℤ GAL θ) ∈
      New.Selmer.fitt Raway (Raway ⊗[ℤ[GAL]] Raw) := by
  letI : Algebra ℤ[GAL] Raway := minusScalarAlgebra Kaway c
  letI : Module.Finite Raway (Raway ⊗[ℤ[GAL]] Raw) := inferInstance
  rw [New.Selmer.fitt_baseChange]
  exact Ideal.mem_map_of_mem _ hθ

/-- The integral raw member gives R55's actual full-ray-dual/AwayTwo
consequence, not merely its raw-Selmer premise. -/
theorem one_tmul_fullRayClass_of_integral_rawSelmer (θ : ℤ[GAL])
    (hθ : groupRingInvolution ℤ GAL θ ∈ New.Selmer.fitt ℤ[GAL] Raw) (x : M) :
    (1 : Kaway) ⊗ₜ[ℤ] (Submodule.Quotient.mk (θ • x) : M ⧸ normImage c M) = 0 := by
  letI : Algebra ℤ[GAL] Raway := minusScalarAlgebra Kaway c
  exact one_tmul_fullRayClass_of_normalized_selmer q θ
    (mem_fitt_awayTwo_rawSelmer_of_integral b q θ hθ) x

/-- **Literal normalized selected-prime `haw`.**  The representative used in
`hδ`, in the integral raw-Selmer Fitting premise and in the selected ideal is
the same `normalizedIntegralLift k Θ δ hδ`. -/
theorem normalizedIntegralLift_one_tmul_awayTwo_of_integral_rawSelmer
    (P : FinPlace H) (hP : P ∉ layerPlacesAbove 2 E b q)
    (k : ℕ) (Θ : ℤ[GAL]) (δ : minusGroupRing ℤ_[2] GAL c)
    (hδ : δ * (2 : minusGroupRing ℤ_[2] GAL c) ^ k =
      minusGroupRingMap (Int.castRingHom ℤ_[2]) c
        (Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) Θ))
    (hraw :
      let ε := DKSW.IntegralLift.normalizedIntegralLift (layerConj_sq b)
        (DKSW.IntegralLift.ActualLayer.layer_conj_ne_one b) k Θ δ hδ
      groupRingInvolution ℤ GAL ε ∈ New.Selmer.fitt ℤ[GAL] Raw) :
    let ε := DKSW.IntegralLift.normalizedIntegralLift (layerConj_sq b)
      (DKSW.IntegralLift.ActualLayer.layer_conj_ne_one b) k Θ δ hδ
    let P₀ : Submodule (MonoidAlgebra ℤ GAL)
        (fractionalIdealsOff (R := 𝓞 H) (K := H) (layerPlacesAbove 2 E b q)) :=
      DKSW.IdealDivisorBridge.principalSubmoduleOfGroupAction (layerPlacesAbove 2 E b q)
    let cR := MonoidAlgebra.of ℤ GAL c
    letI := (DKSW.QuotientLift.correction_torsionSet
      (N := DKSW.QuotientLift.ClassModule P₀) cR).hasSMul
    letI := (DKSW.QuotientLift.correction_torsionSet
      (N := DKSW.QuotientLift.ClassModule P₀) cR).module
    (1 : Kaway) ⊗ₜ[ℤ]
      ((Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal cR) ε) •
        (Submodule.Quotient.mk (Submodule.Quotient.mk
          (DKSW.NormalizedBridge.selectedPrimeIdeal (E := E) b q P hP) :
          DKSW.QuotientLift.ClassModule P₀) :
          DKSW.QuotientLift.MinusClass cR P₀)) = 0 := by
  let ε := DKSW.IntegralLift.normalizedIntegralLift (layerConj_sq b)
    (DKSW.IntegralLift.ActualLayer.layer_conj_ne_one b) k Θ δ hδ
  apply DKSW.SelectedPrimeAwayTwo.selectedPrime_one_tmul_eq_zero_of_fullRayClass
    b q P hP ε
  intro x
  exact one_tmul_fullRayClass_of_integral_rawSelmer b q ε hraw x

attribute [local instance] isGalois_layer_over_real

local notation "A" => minusGroupRing ℤ_[2] GAL c
local instance : Algebra ℤ[GAL] A := minusScalarAlgebra ℤ_[2] c
local notation "T" => finiteSmoothing H q
local notation "fullMarked" => markedArchSquare (∅ : Finset (FinPlace H))
  (oneRealBase w) Finset.univ T
  (fun _ v hv ↦ False.elim (Finset.notMem_empty v hv))
  (fun _ _ _ ↦ Finset.mem_univ _) (finiteSmoothing_stable q)

/-- The exact finite normalization data produced by Step 5.  It contains no
Away(2) or raw-Selmer assertion. -/
structure OneRealNormalizedDatum (θ : labels → ℤ) where
  delta : A
  epsilon : MonoidAlgebra ℤ GAL
  normalization : delta * (2 : A) ^ (Module.finrank ℚ FB - 1) =
    algebraMap ℤ[GAL] A (inverseClassTheta (E := E) b θ)
  epsilon_map : minusGroupRingMap (Int.castRingHom ℤ_[2]) c
    (Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) epsilon) = delta
  layerWord_normalization :
    ((1 - MonoidAlgebra.of ℤ GAL c) * epsilon) *
      (2 : MonoidAlgebra ℤ GAL) ^ (Module.finrank ℚ FB - 2) =
        DKSW.ThetaDivisor.layerWord (E := E) b θ
  finite_fundamental : Module.Finite A (A ⊗[ℤ[GAL]] Nabla (oneRealFundamentalSquare w q))
  epsilon_mem_fitt : algebraMap ℤ[GAL] A epsilon ∈
    New.Selmer.fitt A (A ⊗[ℤ[GAL]] Nabla (oneRealFundamentalSquare w q))

/-- Package exactly the seven data fields returned by Step 5's empty-finite
normalization theorem.  Supplying that theorem upstream is the producer; this
constructor performs no second application or implicit full-marked unification. -/
noncomputable def oneRealNormalizedDatum_of_step5
    (θ : labels → ℤ) (δ : A) (ε : MonoidAlgebra ℤ GAL)
    (hδ : δ * (2 : A) ^ (Module.finrank ℚ FB - 1) =
      algebraMap ℤ[GAL] A (inverseClassTheta (E := E) b θ))
    (hε : minusGroupRingMap (Int.castRingHom ℤ_[2]) c
      (Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) ε) = δ)
    (hnorm : ((1 - MonoidAlgebra.of ℤ GAL c) * ε) *
      (2 : MonoidAlgebra ℤ GAL) ^ (Module.finrank ℚ FB - 2) =
        DKSW.ThetaDivisor.layerWord (E := E) b θ)
    (hfund : Module.Finite A (A ⊗[ℤ[GAL]] Nabla (oneRealFundamentalSquare w q)))
    (hmem : algebraMap ℤ[GAL] A ε ∈
      New.Selmer.fitt A (A ⊗[ℤ[GAL]] Nabla (oneRealFundamentalSquare w q))) :
    OneRealNormalizedDatum b q θ := by
  exact {
    delta := δ
    epsilon := ε
    normalization := hδ
    epsilon_map := hε
    layerWord_normalization := hnorm
    finite_fundamental := hfund
    epsilon_mem_fitt := hmem }

/-- Step 5's returned one-real member is the normalized representative used
by R47.  No additional `hfit` premise is needed. -/
theorem exists_normalized_fitt_of_oneRealNormalizedDatum
    (θ : labels → ℤ) (D : OneRealNormalizedDatum b q θ) :
    let ε := DKSW.IntegralLift.normalizedIntegralLift (layerConj_sq b)
      (DKSW.IntegralLift.ActualLayer.layer_conj_ne_one b)
      (Module.finrank ℚ FB - 1) (inverseClassTheta (E := E) b θ)
      D.delta D.normalization
    ∃ hf : Module.Finite A (A ⊗[ℤ[GAL]] Nabla (oneRealFundamentalSquare w q)),
      haveI := hf
      algebraMap ℤ[GAL] A ε ∈
        New.Selmer.fitt A (A ⊗[ℤ[GAL]] Nabla (oneRealFundamentalSquare w q)) := by
  let ε₀ := D.epsilon
  let ε := DKSW.IntegralLift.normalizedIntegralLift (layerConj_sq b)
    (DKSW.IntegralLift.ActualLayer.layer_conj_ne_one b)
    (Module.finrank ℚ FB - 1) (inverseClassTheta (E := E) b θ)
    D.delta D.normalization
  have hmk : Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) ε₀ =
      Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) ε := by
    apply DKSW.IntegralLift.minusGroupRingMap_intCast_injective
      (layerConj_sq b) (DKSW.IntegralLift.ActualLayer.layer_conj_ne_one b)
    simpa only [ε, ε₀, D.epsilon_map] using
      (DKSW.IntegralLift.normalizedIntegralLift_map (layerConj_sq b)
        (DKSW.IntegralLift.ActualLayer.layer_conj_ne_one b)
        (Module.finrank ℚ FB - 1) (inverseClassTheta (E := E) b θ)
        D.delta D.normalization).symm
  have hfundAlg : algebraMap ℤ[GAL] A ε₀ = algebraMap ℤ[GAL] A ε := by
    exact congrArg (minusGroupRingMap (Int.castRingHom ℤ_[2]) c) hmk
  refine ⟨D.finite_fundamental, ?_⟩
  rw [← hfundAlg]
  exact D.epsilon_mem_fitt

/-- The normalized Away(2) member for the same datum produced by Step 5. -/
theorem normalizedIntegralLift_one_tmul_awayTwo_of_oneRealNormalizedDatum
    (P : FinPlace H) (hP : P ∉ layerPlacesAbove 2 E b q)
    (θ : labels → ℤ) (D : OneRealNormalizedDatum b q θ)
    (hraw :
      let ε := DKSW.IntegralLift.normalizedIntegralLift (layerConj_sq b)
        (DKSW.IntegralLift.ActualLayer.layer_conj_ne_one b)
        (Module.finrank ℚ FB - 1) (inverseClassTheta (E := E) b θ)
        D.delta D.normalization
      groupRingInvolution ℤ GAL ε ∈ New.Selmer.fitt ℤ[GAL] Raw) :
    let ε := DKSW.IntegralLift.normalizedIntegralLift (layerConj_sq b)
      (DKSW.IntegralLift.ActualLayer.layer_conj_ne_one b)
      (Module.finrank ℚ FB - 1) (inverseClassTheta (E := E) b θ)
      D.delta D.normalization
    let P₀ := principalSubmoduleOfGroupAction (G := GAL) (layerPlacesAbove 2 E b q)
    let cR := MonoidAlgebra.of ℤ GAL c
    letI := (DKSW.QuotientLift.correction_torsionSet
      (N := DKSW.QuotientLift.ClassModule P₀) cR).hasSMul
    letI := (DKSW.QuotientLift.correction_torsionSet
      (N := DKSW.QuotientLift.ClassModule P₀) cR).module
    (1 : Kaway) ⊗ₜ[ℤ]
      ((Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal cR) ε) •
        (Submodule.Quotient.mk (Submodule.Quotient.mk
          (DKSW.NormalizedBridge.selectedPrimeIdeal (E := E) b q P hP) :
          DKSW.QuotientLift.ClassModule P₀) :
          DKSW.QuotientLift.MinusClass cR P₀)) = 0 := by
  exact normalizedIntegralLift_one_tmul_awayTwo_of_integral_rawSelmer
    b q P hP (Module.finrank ℚ FB - 1) (inverseClassTheta (E := E) b θ)
    D.delta D.normalization hraw

end DKSW.OrientationBridge.AwayTwo
