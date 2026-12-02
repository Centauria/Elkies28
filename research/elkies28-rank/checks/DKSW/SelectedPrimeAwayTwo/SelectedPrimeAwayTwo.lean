import LayerFullDualFitting
import SelectedPrimeDyadic

/-!
# Away-from-two selected-prime annihilation from the actual full ray class

R48 produces a full-dual Fitting member from a square-presented covariant
member, and then away-from-two annihilation on the genuine full ray class.
This file transports that conclusion to the selected fractional-ideal minus
class.  The power-of-two denominator is retained explicitly; no dyadic input
is used to clear it here.
-/

noncomputable section

set_option quotPrecheck false

open NumberField
open scoped Classical BigOperators Pointwise MonoidAlgebra TensorProduct
  NumberField.AdeleRing New.OddPart.RitterWeiss.Tate.DiscreteCoefficients
open IsDedekindDomain WithZero
open New New.BrumerStark New.OddPart New.OddPart.SelmerLayer
open New.OddPart.RitterWeiss New.OddPart.RitterWeiss.Tate

namespace DKSW.SelectedPrimeAwayTwo

open DKSW.IdeleIdealTransport DKSW.IdealDivisorBridge

section FullRayCorrection

variable {ℓ : ℕ} [New.ThePrime ℓ]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
variable (b : ℕ) (q : FinPlace (maximalRealSubfield E))

local notation "F" => maximalRealSubfield E
local notation "H" => layerField ℓ E b
local notation "G" => RibetLayerGroup ℓ E b
local notation "cG" => layerConjugation ℓ E b
local notation "T" => layerPlacesAbove ℓ E b q
local notation "D" => divisorsOff H T
local notation "C" => DKSW.AwayTwo.Layer.DKRayClass (ℓ := ℓ) (b := b) q
local notation "M" => (DKSW.AwayTwo.Layer.fullRayClassRepresentation
  (ℓ := ℓ) (b := b) q).asModule
local notation "starD" => brumerStarkRayClassAut (twistAutLayerField b 1 true)
  (layerPlacesAbove_stable_twist b 1 true q)

attribute [local instance] layerBaseAlgebra ribetLayerCommGroup
local instance : Fintype G := Fintype.ofFinite G

/-- Away-from-two annihilation on R48's literal full-ray module gives a
power-of-two smooth principal correction for the same signed group-ring sum. -/
theorem exists_two_pow_smooth_principal_correction_of_fullRayClass
    (θ : ℤ[G])
    (hθ : ∀ x : M,
      (1 : Localization.Away (2 : ℤ)) ⊗ₜ[ℤ]
        (Submodule.Quotient.mk (θ • x) : M ⧸ normImage cG M) = 0)
    (d : D) :
    ∃ Dθ : D,
      QuotientAddGroup.mk Dθ =
        (∑ s : G, θ.coeff s •
          brumerStarkRayClassAut
            (twistAutLayerField b (DKSW.AwayTwo.Layer.rayClassLift s)
              (DKSW.AwayTwo.Layer.rayClassSign s))
            (layerPlacesAbove_stable_twist b (DKSW.AwayTwo.Layer.rayClassLift s)
              (DKSW.AwayTwo.Layer.rayClassSign s) q)
            (QuotientAddGroup.mk d : C)) ∧
      ∃ N : ℕ, ∃ z : Additive (New.BrumerStark.smoothUnits H T), ∃ a ca : D,
        QuotientAddGroup.mk ca = starD (QuotientAddGroup.mk a) ∧
        ((2 : ℤ) ^ N) • Dθ = divD H T z + (a + ca) ∧
        (∀ w ∈ T, w.valuation H (((z.toMul : Hˣ) : H) - 1) < 1) := by
  let Y : C := ∑ s : G, θ.coeff s •
    brumerStarkRayClassAut
      (twistAutLayerField b (DKSW.AwayTwo.Layer.rayClassLift s)
        (DKSW.AwayTwo.Layer.rayClassSign s))
      (layerPlacesAbove_stable_twist b (DKSW.AwayTwo.Layer.rayClassLift s)
        (DKSW.AwayTwo.Layer.rayClassSign s) q)
      (QuotientAddGroup.mk d : C)
  obtain ⟨Dθ, hDθ⟩ := QuotientAddGroup.mk'_surjective (principalDivisors H T) Y
  let x : M := QuotientAddGroup.mk d
  obtain ⟨N, hN⟩ :=
    DKSW.SourceAnnihilation.exists_two_pow_zsmul_eq_zero_of_one_tmul_eq_zero (hθ x)
  have hmem : ((2 : ℤ) ^ N) • (θ • x) ∈ normImage cG M := by
    apply (Submodule.Quotient.mk_eq_zero (normImage cG M)).mp
    simpa only [Submodule.Quotient.mk_smul] using hN
  rw [DKSW.AwayTwo.Layer.fullRayClass_normImage_eq_starRange] at hmem
  have hraw : ((2 : ℤ) ^ N) •
      (Submodule.Quotient.mk Y : C ⧸ DKSW.IdeleIdealTransport.correction starD) = 0 := by
    change (Submodule.Quotient.mk (((2 : ℤ) ^ N) • Y) :
      C ⧸ DKSW.IdeleIdealTransport.correction starD) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change ((2 : ℤ) ^ N) •
      (DKSW.AwayTwo.Layer.fullRayClassRepresentation q).asModuleEquiv (θ • x) ∈
        DKSW.IdeleIdealTransport.correction starD at hmem
    rw [DKSW.AwayTwo.Layer.fullRayClass_smul_eq_sum] at hmem
    exact hmem
  have hzquot : (Submodule.Quotient.mk
      (QuotientAddGroup.mk (((2 : ℤ) ^ N) • Dθ)) :
      C ⧸ DKSW.IdeleIdealTransport.correction starD) = 0 := by
    calc
      (Submodule.Quotient.mk (QuotientAddGroup.mk (((2 : ℤ) ^ N) • Dθ)) :
          C ⧸ DKSW.IdeleIdealTransport.correction starD) =
          ((2 : ℤ) ^ N) • Submodule.Quotient.mk (QuotientAddGroup.mk Dθ : C) := by
            simp only [QuotientAddGroup.mk_zsmul, Submodule.Quotient.mk_smul]
      _ = ((2 : ℤ) ^ N) • Submodule.Quotient.mk Y :=
        congrArg (fun y : C => ((2 : ℤ) ^ N) •
          (Submodule.Quotient.mk y : C ⧸ DKSW.IdeleIdealTransport.correction starD)) hDθ
      _ = 0 := hraw
  obtain ⟨z, hz, a, ca, hca, heq⟩ :=
    DKSW.IdeleIdealTransport.exists_principal_correction_of_minus_eq_zero
      (principalDivisors H T) starD hzquot
  obtain ⟨α, hα⟩ := hz
  refine ⟨Dθ, hDθ, N, α, a, ca, hca, ?_, α.toMul.2⟩
  rw [hα]
  exact heq

end FullRayCorrection

section IdealClassAction

private local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
variable (b : ℕ) (q : FinPlace (maximalRealSubfield E))
local notation "FB" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "GAL" => RibetLayerGroup 2 E b
local notation "T" => layerPlacesAbove 2 E b q
local notation "M" => fractionalIdealsOff (R := 𝓞 H) (K := H) T
local notation "D" => divisorsOff H T
local notation "C" => D ⧸ principalDivisors H T
local notation "cG" => layerAction (ℓ := 2) (E := E) b (1 : Gal(New.Ω / E)) true

attribute [local instance] layerBaseAlgebra isGalois_layer_over_real ribetLayerCommGroup

local instance : StablePrimes GAL T :=
  DKSW.LayerAction.stablePrimes_layerPlacesAbove (E := E) b q
attribute [local instance] fractionalIdealGroupModule
local instance : Fintype GAL := Fintype.ofFinite GAL

/-- Pull a full-ray power-of-two correction back to the actual selected
fractional ideal.  The principal-ideal differences needed for both the
group-ring representative and complex conjugation are retained. -/
theorem exists_two_pow_selectedPrime_correction_of_fullRayClass
    (P : FinPlace H) (hP : P ∉ T) (θ : ℤ[GAL])
    (hθ : ∀ x : (DKSW.AwayTwo.Layer.fullRayClassRepresentation
      (ℓ := 2) (b := b) q).asModule,
      (1 : Localization.Away (2 : ℤ)) ⊗ₜ[ℤ]
        (Submodule.Quotient.mk (θ • x) :
          (DKSW.AwayTwo.Layer.fullRayClassRepresentation (ℓ := 2) (b := b) q).asModule ⧸
            normImage cG
              (DKSW.AwayTwo.Layer.fullRayClassRepresentation (ℓ := 2) (b := b) q).asModule) = 0) :
    let P₀ := principalSubmoduleOfGroupAction (G := GAL) T
    let cR := MonoidAlgebra.of ℤ GAL cG
    ∃ N : ℕ, ∃ z : M, z ∈ P₀ ∧ ∃ a : M,
      ((2 : ℤ) ^ N) • (θ • DKSW.NormalizedBridge.selectedPrimeIdeal (E := E) b q P hP) =
        z + (1 + cR) • a := by
  let P₀ := principalSubmoduleOfGroupAction (G := GAL) T
  let cR := MonoidAlgebra.of ℤ GAL cG
  let e : M ≃+ D := idealDivisorOffEquiv H T
  let d : D := DKSW.NormalizedBridge.selectedPrimeDivisor (E := E) b q P hP
  let x : M := DKSW.NormalizedBridge.selectedPrimeIdeal (E := E) b q P hP
  obtain ⟨Dθ, hDθ, N, z, a, ca, hca, heq, -⟩ :=
    exists_two_pow_smooth_principal_correction_of_fullRayClass b q θ hθ d
  have hDθ' : QuotientAddGroup.mk Dθ =
      (∑ s : GAL, θ.coeff s •
        brumerStarkRayClassAut (twistAutLayerField b (autLift b s) (autSign b s))
          (layerPlacesAbove_stable_twist b (autLift b s) (autSign b s) q)
          (QuotientAddGroup.mk d : C)) := by
    simpa only [DKSW.AwayTwo.Layer.rayClassLift, DKSW.AwayTwo.Layer.rayClassSign,
      DKSW.IdeleIdealTransport.autLift, DKSW.IdeleIdealTransport.autSign] using hDθ
  have heval (u : D) : idealDivisorOff H T (e.symm u) = u := e.apply_symm_apply u
  have heclass (u : D) : fractionalIdealClass H T (e.symm u) =
      QuotientAddGroup.mk u := congrArg QuotientAddGroup.mk (heval u)
  have hxclass : fractionalIdealClass H T x = QuotientAddGroup.mk d := heclass d
  have hIθclass : fractionalIdealClass H T (θ • x) = QuotientAddGroup.mk Dθ := by
    rw [DKSW.SelectedPrimeDyadic.fractionalIdealClass_groupRing_smul, hxclass]
    exact hDθ'.symm
  have hDθclass : fractionalIdealClass H T (e.symm Dθ) = QuotientAddGroup.mk Dθ :=
    heclass Dθ
  let p₀ : M := θ • x - e.symm Dθ
  have hp₀ : p₀ ∈ P₀ := by
    change θ • x - e.symm Dθ ∈ principalIdealDivisors H T
    exact (fractionalIdealClass_eq_iff_sub_mem H T).1
      (hIθclass.trans hDθclass.symm)
  have heqI := congrArg e.symm heq
  simp only [map_zsmul, map_add] at heqI
  have hzP : e.symm (divD H T z) ∈ P₀ := by
    change idealDivisorOff H T (e.symm (divD H T z)) ∈ principalDivisors H T
    rw [heval]
    exact ⟨z, rfl⟩
  have hcastar : fractionalIdealClass H T (cR • e.symm a) =
      brumerStarkRayClassAut (twistAutLayerField b (1 : Gal(New.Ω / E)) true)
        (layerPlacesAbove_stable_twist b 1 true q)
        (fractionalIdealClass H T (e.symm a)) := by
    exact DKSW.SelectedPrimeDyadic.fractionalIdealClass_conj b q (e.symm a)
  have hcaIclass : fractionalIdealClass H T (e.symm ca) =
      fractionalIdealClass H T (cR • e.symm a) := by
    calc
      fractionalIdealClass H T (e.symm ca) = QuotientAddGroup.mk ca := heclass ca
      _ = brumerStarkRayClassAut (twistAutLayerField b (1 : Gal(New.Ω / E)) true)
          (layerPlacesAbove_stable_twist b 1 true q) (QuotientAddGroup.mk a) := hca
      _ = brumerStarkRayClassAut (twistAutLayerField b (1 : Gal(New.Ω / E)) true)
          (layerPlacesAbove_stable_twist b 1 true q)
          (fractionalIdealClass H T (e.symm a)) := by rw [heclass]
      _ = fractionalIdealClass H T (cR • e.symm a) := hcastar.symm
  let pc : M := e.symm ca - cR • e.symm a
  have hpc : pc ∈ P₀ := by
    change e.symm ca - cR • e.symm a ∈ principalIdealDivisors H T
    exact (fractionalIdealClass_eq_iff_sub_mem H T).1 hcaIclass
  let z' : M := ((2 : ℤ) ^ N) • p₀ + e.symm (divD H T z) + pc
  have hz' : z' ∈ P₀ :=
    P₀.add_mem (P₀.add_mem (P₀.toAddSubgroup.zsmul_mem hp₀ ((2 : ℤ) ^ N)) hzP) hpc
  refine ⟨N, z', hz', e.symm a, ?_⟩
  have hθx : θ • x = e.symm Dθ + p₀ := by
    dsimp [p₀]
    abel
  have hcaeq : e.symm a + e.symm ca = (1 + cR) • e.symm a + pc := by
    dsimp [pc, cR]
    rw [add_smul, one_smul]
    abel
  dsimp [z']
  rw [hθx, smul_add, heqI, hcaeq]
  dsimp [cR]
  rw [add_smul, one_smul]
  abel

/-- **The literal R40 away-from-two hypothesis**, produced from annihilation
on R48's actual full-ray module.  The same `θ` and selected ideal occur in
the premise and conclusion. -/
theorem selectedPrime_one_tmul_eq_zero_of_fullRayClass
    (P : FinPlace H) (hP : P ∉ T) (θ : ℤ[GAL])
    (hθ : ∀ x : (DKSW.AwayTwo.Layer.fullRayClassRepresentation
      (ℓ := 2) (b := b) q).asModule,
      (1 : Localization.Away (2 : ℤ)) ⊗ₜ[ℤ]
        (Submodule.Quotient.mk (θ • x) :
          (DKSW.AwayTwo.Layer.fullRayClassRepresentation (ℓ := 2) (b := b) q).asModule ⧸
            normImage cG
              (DKSW.AwayTwo.Layer.fullRayClassRepresentation (ℓ := 2) (b := b) q).asModule) = 0) :
    let P₀ := principalSubmoduleOfGroupAction (G := GAL) T
    let cR := MonoidAlgebra.of ℤ GAL cG
    letI := (DKSW.QuotientLift.correction_torsionSet
      (N := DKSW.QuotientLift.ClassModule P₀) cR).hasSMul
    letI := (DKSW.QuotientLift.correction_torsionSet
      (N := DKSW.QuotientLift.ClassModule P₀) cR).module
    (1 : Localization.Away (2 : ℤ)) ⊗ₜ[ℤ]
      ((Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal cR) θ) •
        (Submodule.Quotient.mk (Submodule.Quotient.mk
          (DKSW.NormalizedBridge.selectedPrimeIdeal (E := E) b q P hP) :
          DKSW.QuotientLift.ClassModule P₀) :
          DKSW.QuotientLift.MinusClass cR P₀)) = 0 := by
  let P₀ := principalSubmoduleOfGroupAction (G := GAL) T
  let cR := MonoidAlgebra.of ℤ GAL cG
  letI := (DKSW.QuotientLift.correction_torsionSet
    (N := DKSW.QuotientLift.ClassModule P₀) cR).hasSMul
  letI := (DKSW.QuotientLift.correction_torsionSet
    (N := DKSW.QuotientLift.ClassModule P₀) cR).module
  let x : M := DKSW.NormalizedBridge.selectedPrimeIdeal (E := E) b q P hP
  let Q := DKSW.QuotientLift.MinusClass cR P₀
  let v : Q := (Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal cR) θ) •
    (Submodule.Quotient.mk (Submodule.Quotient.mk x :
      DKSW.QuotientLift.ClassModule P₀) : Q)
  obtain ⟨N, z, hz, a, heq⟩ :=
    exists_two_pow_selectedPrime_correction_of_fullRayClass b q P hP θ hθ
  have heq' : (((2 : ℤ) ^ N) • θ) • x = z + (1 + cR) • a := by
    dsimp [x, cR]
    simpa only [smul_assoc] using heq
  have hzero' : (Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal cR)
      (((2 : ℤ) ^ N) • θ)) •
      (Submodule.Quotient.mk (Submodule.Quotient.mk x :
        DKSW.QuotientLift.ClassModule P₀) : Q) = 0 :=
    DKSW.QuotientLift.minus_annihilation_of_principal_correction cR P₀
      (((2 : ℤ) ^ N) • θ) x z a hz heq'
  have hzero : ((2 : ℤ) ^ N) • v = 0 := by
    simpa only [v, map_zsmul, smul_assoc] using hzero'
  exact DKSW.AwayTwo.one_tmul_eq_zero_of_two_pow_zsmul_eq_zero hzero

local notation "K₂" => Localization.Away (2 : ℤ)
local notation "R₂" => minusGroupRing K₂ GAL cG
local notation "RM" => (DKSW.AwayTwo.Layer.fullRayClassRepresentation
  (ℓ := 2) (b := b) q).asModule
local notation "RV" => (@DKSW.AwayTwo.contragredient GAL RM _ _ _).asModule
local instance : Algebra ℤ[GAL] R₂ := minusScalarAlgebra K₂ cG

/-- R48's square-presented covariant Fitting member supplies the actual
selected-prime Away(2) relation.  No full-dual statement is substituted for
the selected class, and no R38 annihilation premise is used. -/
theorem selectedPrime_one_tmul_eq_zero_of_covariant_fitt_square
    (P : FinPlace H) (hP : P ∉ T)
    {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ[GAL])
    (e : RM ≃ₗ[ℤ[GAL]] ((ι → ℤ[GAL]) ⧸ LinearMap.range A.toLin'))
    [Module.Finite R₂ (R₂ ⊗[ℤ[GAL]] RM)]
    [Module.Finite R₂ (R₂ ⊗[ℤ[GAL]] RV)]
    (θ : ℤ[GAL])
    (hfit : algebraMap ℤ[GAL] R₂ θ ∈ New.Selmer.fitt R₂ (R₂ ⊗[ℤ[GAL]] RM)) :
    let P₀ := principalSubmoduleOfGroupAction (G := GAL) T
    let cR := MonoidAlgebra.of ℤ GAL cG
    letI := (DKSW.QuotientLift.correction_torsionSet
      (N := DKSW.QuotientLift.ClassModule P₀) cR).hasSMul
    letI := (DKSW.QuotientLift.correction_torsionSet
      (N := DKSW.QuotientLift.ClassModule P₀) cR).module
    (1 : K₂) ⊗ₜ[ℤ]
      ((Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal cR) θ) •
        (Submodule.Quotient.mk (Submodule.Quotient.mk
          (DKSW.NormalizedBridge.selectedPrimeIdeal (E := E) b q P hP) :
          DKSW.QuotientLift.ClassModule P₀) :
          DKSW.QuotientLift.MinusClass cR P₀)) = 0 := by
  apply selectedPrime_one_tmul_eq_zero_of_fullRayClass b q P hP θ
  intro x
  exact DKSW.FullDualFitting.Layer.one_tmul_fullRayClass_of_covariant_fitt_square
    q A e θ hfit x

/-- The normalized R40 representative is used unchanged in `hδ`, in the
square-presented full-ray Fitting premise, and in the selected-prime Away(2)
conclusion. -/
theorem normalizedIntegralLift_one_tmul_awayTwo_of_covariant_fitt_square
    (P : FinPlace H) (hP : P ∉ T)
    (k : ℕ) (Θ : ℤ[GAL]) (δ : minusGroupRing ℤ_[2] GAL cG)
    (hδ : δ * (2 : minusGroupRing ℤ_[2] GAL cG) ^ k =
      minusGroupRingMap (Int.castRingHom ℤ_[2]) cG
        (Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single cG (1 : ℤ) + 1}) Θ))
    {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ[GAL])
    (e : RM ≃ₗ[ℤ[GAL]] ((ι → ℤ[GAL]) ⧸ LinearMap.range A.toLin'))
    [Module.Finite R₂ (R₂ ⊗[ℤ[GAL]] RM)]
    [Module.Finite R₂ (R₂ ⊗[ℤ[GAL]] RV)]
    (hfit :
      let ε := DKSW.IntegralLift.normalizedIntegralLift (layerConj_sq b)
        (DKSW.IntegralLift.ActualLayer.layer_conj_ne_one b) k Θ δ hδ
      algebraMap ℤ[GAL] R₂ ε ∈ New.Selmer.fitt R₂ (R₂ ⊗[ℤ[GAL]] RM)) :
    let ε := DKSW.IntegralLift.normalizedIntegralLift (layerConj_sq b)
      (DKSW.IntegralLift.ActualLayer.layer_conj_ne_one b) k Θ δ hδ
    let P₀ := principalSubmoduleOfGroupAction (G := GAL) T
    let cR := MonoidAlgebra.of ℤ GAL cG
    letI := (DKSW.QuotientLift.correction_torsionSet
      (N := DKSW.QuotientLift.ClassModule P₀) cR).hasSMul
    letI := (DKSW.QuotientLift.correction_torsionSet
      (N := DKSW.QuotientLift.ClassModule P₀) cR).module
    (1 : K₂) ⊗ₜ[ℤ]
      ((Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal cR) ε) •
        (Submodule.Quotient.mk (Submodule.Quotient.mk
          (DKSW.NormalizedBridge.selectedPrimeIdeal (E := E) b q P hP) :
          DKSW.QuotientLift.ClassModule P₀) :
          DKSW.QuotientLift.MinusClass cR P₀)) = 0 := by
  exact selectedPrime_one_tmul_eq_zero_of_covariant_fitt_square b q P hP A e
    (DKSW.IntegralLift.normalizedIntegralLift (layerConj_sq b)
      (DKSW.IntegralLift.ActualLayer.layer_conj_ne_one b) k Θ δ hδ) hfit

end IdealClassAction


end DKSW.SelectedPrimeAwayTwo

#print axioms DKSW.SelectedPrimeAwayTwo.exists_two_pow_smooth_principal_correction_of_fullRayClass
#print axioms DKSW.SelectedPrimeAwayTwo.exists_two_pow_selectedPrime_correction_of_fullRayClass
#print axioms DKSW.SelectedPrimeAwayTwo.selectedPrime_one_tmul_eq_zero_of_fullRayClass
#print axioms DKSW.SelectedPrimeAwayTwo.selectedPrime_one_tmul_eq_zero_of_covariant_fitt_square
#print axioms DKSW.SelectedPrimeAwayTwo.normalizedIntegralLift_one_tmul_awayTwo_of_covariant_fitt_square
