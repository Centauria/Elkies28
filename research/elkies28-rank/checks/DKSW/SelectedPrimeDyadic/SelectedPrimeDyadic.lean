import DyadicClassRepair
import RealPlaceFullRayTransport
import NormalizedCoefficientIdealBridge
import SelectedPrimeNormalizedProducer

/-!
# Selected-prime dyadic annihilation from the one-real covariant member

This module connects the one-real, empty-finite-set covariant Fitting input to
R40's actual two-stage fractional-ideal minus class. It retains the full-ray
`S = ∅` modulus and the selected integral representative. No full-dual
Fitting or away-from-two assertion is made.
-/

noncomputable section

open scoped Classical BigOperators Pointwise MonoidAlgebra TensorProduct
  NumberField.AdeleRing New.OddPart.RitterWeiss.Tate.DiscreteCoefficients
open IsDedekindDomain NumberField WithZero
open New New.BrumerStark New.OddPart New.OddPart.SelmerLayer
open New.OddPart.RitterWeiss New.OddPart.RitterWeiss.Tate

namespace DKSW.SelectedPrimeDyadic

open DKSW.IdeleIdealTransport DKSW.IdealDivisorBridge

private local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
variable (b : ℕ) (q : FinPlace (maximalRealSubfield E))
local notation "FB" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "GAL" => RibetLayerGroup 2 E b
local notation "labels" => (ZMod (2 ^ b))ˣ × ℤˣ
local notation "T" => layerPlacesAbove 2 E b q
local notation "M" => fractionalIdealsOff (R := 𝓞 H) (K := H) T
local notation "D" => divisorsOff H T
local notation "C" => D ⧸ principalDivisors H T
local notation "w" => layerRealPlace (ℓ := 2) (E := E) b
local notation "cG" => layerAction (ℓ := 2) (E := E) b (1 : Gal(New.Ω / E)) true

attribute [local instance] layerBaseAlgebra isGalois_layer_over_real ribetLayerCommGroup
local instance : Fintype (archDecomposition FB w) := Fintype.ofFinite _

/-- The exact source idélic annihilation behind R32's character corollary,
recovered directly from its covariant Fitting premise. -/
theorem idelic_annihilation_of_mem_fitt
    (z : New.Z2 (galoisClassRep FB H))
    (p : New.Z2 (localRep (F := FB) (Sum.inr w)))
    (h : CompatibleClasses p z
      (Tate.subgroupIncl (archDecomposition FB w))
      (placeIntertwiner (.inr w)))
    (θ : ℤ[GAL])
    (hfit :
      let N := AssembledModule z (fun _ : Unit => archDecomposition FB w)
        (fun _ : Unit => p) (fun _ : Unit => placeIntertwiner (F := FB) (.inr w))
        (fun _ : Unit => h) (rayResidualCoefficient w q)
      letI : CommGroup GAL := ribetLayerCommGroup 2 E b
      let A := minusGroupRing ℤ_[2] GAL cG
      letI : Algebra ℤ[GAL] A := minusScalarAlgebra ℤ_[2] cG
      ∃ hf : Module.Finite A (A ⊗[ℤ[GAL]] N), haveI := hf
        algebraMap ℤ[GAL] A θ ∈ New.Selmer.fitt A (A ⊗[ℤ[GAL]] N)) :
    ∀ x : (galoisClassRep FB H).asModule,
      (1 : ℤ_[2]) ⊗ₜ[ℤ]
        (Submodule.Quotient.mk
          ((finiteRayProjection H (rayIdeleSubgroup H ∅ T)).toAdditive
            ((galoisClassRep FB H).asModuleEquiv (θ • x))) :
          Additive (New.IdeleRayClassGroup H ∅ T) ⧸
            rayNorm (galoisClassRep FB H) (rayIdeleSubgroup H ∅ T) cG) = 0 := by
  let N := AssembledModule z (fun _ : Unit => archDecomposition FB w)
    (fun _ : Unit => p) (fun _ : Unit => placeIntertwiner (F := FB) (.inr w))
    (fun _ : Unit => h) (rayResidualCoefficient w q)
  letI : CommGroup GAL := ribetLayerCommGroup 2 E b
  let A := minusGroupRing ℤ_[2] GAL cG
  letI : Algebra ℤ[GAL] A := minusScalarAlgebra ℤ_[2] cG
  obtain ⟨hf, hmem⟩ := hfit
  letI := hf
  have hθ : ∀ t : N, (1 : ℤ_[2]) ⊗ₜ[ℤ]
      (Submodule.Quotient.mk (θ • t) : N ⧸ normImage cG N) = 0 :=
    minus_tmul_eq_zero_of_mem_fitt ℤ_[2] cG N θ hmem
  exact layer_idelic_annihilation_of_realPlace b q z p h θ hθ

section IdealClassAction

local instance : StablePrimes GAL T :=
  DKSW.LayerAction.stablePrimes_layerPlacesAbove (E := E) b q
attribute [local instance] fractionalIdealGroupModule
local instance : Fintype GAL := Fintype.ofFinite GAL

/-- A group generator acts on the ideal ray class by the same signed native
divisor twist used in the full-ray transport. -/
theorem fractionalIdealClass_of_smul (s : GAL) (I : M) :
    fractionalIdealClass H T (MonoidAlgebra.of ℤ GAL s • I) =
      brumerStarkRayClassAut
        (twistAutLayerField b (autLift b s) (autSign b s))
        (layerPlacesAbove_stable_twist b (autLift b s) (autSign b s) q)
        (fractionalIdealClass H T I) := by
  rw [of_smul_fractionalIdeal]
  change QuotientAddGroup.mk (idealDivisorOff H T
    (fractionalIdealDivAct T s I)) = _
  rw [idealDivisorOff_fractionalIdealDivAct]
  set a := autLift b s
  set ε := autSign b s
  have hs : layerAction (ℓ := 2) (E := E) b a ε = s := by
    exact layerAction_autLift b s
  clear_value a ε
  subst s
  rfl

/-- Finite-support expansion of the genuine integral group-ring action on
fractional-ideal ray classes. -/
theorem fractionalIdealClass_groupRing_smul (θ : ℤ[GAL]) (I : M) :
    fractionalIdealClass H T (θ • I) =
      ∑ s : GAL, θ.coeff s •
        brumerStarkRayClassAut
          (twistAutLayerField b (autLift b s) (autSign b s))
          (layerPlacesAbove_stable_twist b (autLift b s) (autSign b s) q)
          (fractionalIdealClass H T I) := by
  classical
  induction θ using MonoidAlgebra.induction_linear with
  | zero =>
      simp only [zero_smul, map_zero, MonoidAlgebra.coeff_zero, Finsupp.coe_zero,
        Pi.zero_apply, Finset.sum_const_zero]
  | add θ₁ θ₂ h₁ h₂ =>
      rw [add_smul, map_add, h₁, h₂, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s hs
      simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul]
  | single s n =>
      have hsingle : MonoidAlgebra.single s n • I =
          n • (MonoidAlgebra.single s (1 : ℤ) • I) := by
        rw [← smul_assoc, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsingle, map_zsmul]
      change n • fractionalIdealClass H T
        (MonoidAlgebra.of ℤ GAL s • I) = _
      rw [fractionalIdealClass_of_smul]
      have hsum := Fintype.sum_eq_single (f := fun t : GAL =>
        (MonoidAlgebra.single s n).coeff t •
          brumerStarkRayClassAut
            (twistAutLayerField b (autLift b t) (autSign b t))
            (layerPlacesAbove_stable_twist b (autLift b t) (autSign b t) q)
            (fractionalIdealClass H T I)) s
        (fun t hts => by simp [MonoidAlgebra.coeff_single_apply, Ne.symm hts])
      simpa [MonoidAlgebra.coeff_single_apply] using hsum.symm

/-- The conjugation generator gives exactly the divisor-star correction. -/
theorem fractionalIdealClass_conj (I : M) :
    fractionalIdealClass H T (MonoidAlgebra.of ℤ GAL cG • I) =
      brumerStarkRayClassAut (twistAutLayerField b (1 : Gal(New.Ω / E)) true)
        (layerPlacesAbove_stable_twist b 1 true q)
        (fractionalIdealClass H T I) := by
  rw [fractionalIdealClass_of_smul]
  have hc : layerAction (ℓ := 2) (E := E) b
      (autLift b cG) (autSign b cG) = cG := layerAction_autLift b cG
  have hc' : twistAutLayerField b (autLift b cG) (autSign b cG) =
      twistAutLayerField b (1 : Gal(New.Ω / E)) true := by
    exact congrArg AlgEquiv.toRingEquiv hc
  simp only [hc']

/-- Pull back the full-ray selected-prime correction to genuine fractional
ideals. The odd scalar is retained; no away-from-two relation is supplied. -/
theorem exists_not_two_dvd_selectedPrime_correction_of_groupRing
    (P : FinPlace H) (hP : P ∉ T) (θ : ℤ[GAL])
    (hsrc : ∀ x : (galoisClassRep FB H).asModule,
      (1 : ℤ_[2]) ⊗ₜ[ℤ]
        (Submodule.Quotient.mk
          ((finiteRayProjection H (rayIdeleSubgroup H ∅ T)).toAdditive
            ((galoisClassRep FB H).asModuleEquiv (θ • x))) :
          Additive (New.IdeleRayClassGroup H ∅ T) ⧸
            rayNorm (galoisClassRep FB H) (rayIdeleSubgroup H ∅ T) cG) = 0) :
    let P₀ := principalSubmoduleOfGroupAction (G := GAL) T
    let cR := MonoidAlgebra.of ℤ GAL cG
    ∃ m : ℤ, ¬ (2 : ℤ) ∣ m ∧ ∃ z : M, z ∈ P₀ ∧ ∃ a : M,
      m • (θ • DKSW.NormalizedBridge.selectedPrimeIdeal (E := E) b q P hP) =
        z + (1 + cR) • a := by
  let P₀ := principalSubmoduleOfGroupAction (G := GAL) T
  let cR := MonoidAlgebra.of ℤ GAL cG
  let e : M ≃+ D := idealDivisorOffEquiv H T
  let d : D := DKSW.NormalizedBridge.selectedPrimeDivisor (E := E) b q P hP
  let x : M := DKSW.NormalizedBridge.selectedPrimeIdeal (E := E) b q P hP
  obtain ⟨Dθ, hDθ, m, hm, z, a, ca, hca, heq, -⟩ :=
    exists_not_two_dvd_smooth_principal_correction_of_groupRing b q θ hsrc d
  have heval (u : D) : idealDivisorOff H T (e.symm u) = u := e.apply_symm_apply u
  have heclass (u : D) : fractionalIdealClass H T (e.symm u) =
      QuotientAddGroup.mk u := congrArg QuotientAddGroup.mk (heval u)
  have hxclass : fractionalIdealClass H T x = QuotientAddGroup.mk d := heclass d
  have hIθclass : fractionalIdealClass H T (θ • x) = QuotientAddGroup.mk Dθ := by
    rw [fractionalIdealClass_groupRing_smul, hxclass]
    exact hDθ.symm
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
    exact fractionalIdealClass_conj b q (e.symm a)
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
  let z' : M := m • p₀ + e.symm (divD H T z) + pc
  have hz' : z' ∈ P₀ :=
    P₀.add_mem (P₀.add_mem (P₀.toAddSubgroup.zsmul_mem hp₀ m) hzP) hpc
  refine ⟨m, hm, z', hz', e.symm a, ?_⟩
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

/-- **The literal R40 dyadic hypothesis from the one-real covariant member.**
The target is R40's two-stage fractional-ideal minus class at the actual
selected prime, not an annihilation statement on a replacement dual. -/
theorem selectedPrime_one_tmul_eq_zero_of_mem_fitt
    (P : FinPlace H) (hP : P ∉ T)
    (z : New.Z2 (galoisClassRep FB H))
    (p : New.Z2 (localRep (F := FB) (Sum.inr w)))
    (h : CompatibleClasses p z
      (Tate.subgroupIncl (archDecomposition FB w))
      (placeIntertwiner (.inr w)))
    (θ : ℤ[GAL])
    (hfit :
    letI : Fintype GAL := AlgEquiv.fintype FB H
    let N := AssembledModule z (fun _ : Unit => archDecomposition FB w)
      (fun _ : Unit => p) (fun _ : Unit => placeIntertwiner (F := FB) (.inr w))
      (fun _ : Unit => h) (rayResidualCoefficient w q)
    letI : CommGroup GAL := ribetLayerCommGroup 2 E b
    let A := minusGroupRing ℤ_[2] GAL cG
    letI : Algebra ℤ[GAL] A := minusScalarAlgebra ℤ_[2] cG
    ∃ hf : Module.Finite A (A ⊗[ℤ[GAL]] N), haveI := hf
      algebraMap ℤ[GAL] A θ ∈ New.Selmer.fitt A (A ⊗[ℤ[GAL]] N)) :
    let P₀ := principalSubmoduleOfGroupAction (G := GAL) T
    let cR := MonoidAlgebra.of ℤ GAL cG
    letI := (DKSW.QuotientLift.correction_torsionSet
      (N := DKSW.QuotientLift.ClassModule P₀) cR).hasSMul
    letI := (DKSW.QuotientLift.correction_torsionSet
      (N := DKSW.QuotientLift.ClassModule P₀) cR).module
    (1 : ℤ_[2]) ⊗ₜ[ℤ]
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
  have hsrc : ∀ y : (galoisClassRep FB H).asModule,
      (1 : ℤ_[2]) ⊗ₜ[ℤ]
        (Submodule.Quotient.mk
          ((finiteRayProjection H (rayIdeleSubgroup H ∅ T)).toAdditive
            ((galoisClassRep FB H).asModuleEquiv (θ • y))) :
          Additive (New.IdeleRayClassGroup H ∅ T) ⧸
            rayNorm (galoisClassRep FB H) (rayIdeleSubgroup H ∅ T) cG) = 0 := by
    letI : Fintype GAL := AlgEquiv.fintype FB H
    let N := AssembledModule z (fun _ : Unit => archDecomposition FB w)
      (fun _ : Unit => p) (fun _ : Unit => placeIntertwiner (F := FB) (.inr w))
      (fun _ : Unit => h) (rayResidualCoefficient w q)
    letI : CommGroup GAL := ribetLayerCommGroup 2 E b
    let A := minusGroupRing ℤ_[2] GAL cG
    letI : Algebra ℤ[GAL] A := minusScalarAlgebra ℤ_[2] cG
    obtain ⟨hf, hmem⟩ := hfit
    letI := hf
    have hθ : ∀ t : N, (1 : ℤ_[2]) ⊗ₜ[ℤ]
        (Submodule.Quotient.mk (θ • t) : N ⧸ normImage cG N) = 0 :=
      minus_tmul_eq_zero_of_mem_fitt ℤ_[2] cG N θ hmem
    exact layer_idelic_annihilation_of_realPlace b q z p h θ (by simpa [N] using hθ)
  obtain ⟨m, hm, z', hz', a, heq⟩ :=
    exists_not_two_dvd_selectedPrime_correction_of_groupRing b q P hP θ hsrc
  have heq' : ((m : ℤ) • θ) • x = z' + (1 + cR) • a := by
    dsimp [x, cR]
    simpa only [smul_assoc] using heq
  have hmzero' : (Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal cR)
      ((m : ℤ) • θ)) •
      (Submodule.Quotient.mk (Submodule.Quotient.mk x :
        DKSW.QuotientLift.ClassModule P₀) : Q) = 0 :=
    DKSW.QuotientLift.minus_annihilation_of_principal_correction cR P₀
      ((m : ℤ) • θ) x z' a hz' heq'
  have hmzero : m • v = 0 := by
    simpa only [v, map_zsmul, smul_assoc] using hmzero'
  exact DKSW.SourceAnnihilation.one_tmul_eq_zero_of_not_two_dvd_zsmul_eq_zero hm hmzero

/-- The same dyadic relation on R40's fixed normalized integral
representative. The `hδ` datum and the representative occur identically in
the Fitting premise and in the selected-prime conclusion. -/
theorem normalizedIntegralLift_one_tmul_eq_zero_of_mem_fitt
    (P : FinPlace H) (hP : P ∉ T)
    (z : New.Z2 (galoisClassRep FB H))
    (p : New.Z2 (localRep (F := FB) (Sum.inr w)))
    (h : CompatibleClasses p z
      (Tate.subgroupIncl (archDecomposition FB w))
      (placeIntertwiner (.inr w)))
    (k : ℕ) (Θ : ℤ[GAL]) (δ : minusGroupRing ℤ_[2] GAL cG)
    (hδ : δ * (2 : minusGroupRing ℤ_[2] GAL cG) ^ k =
      minusGroupRingMap (Int.castRingHom ℤ_[2]) cG
        (Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single cG (1 : ℤ) + 1}) Θ))
    (hfit :
    let ε := DKSW.IntegralLift.normalizedIntegralLift (layerConj_sq b)
      (DKSW.IntegralLift.ActualLayer.layer_conj_ne_one b) k Θ δ hδ
    letI : Fintype GAL := AlgEquiv.fintype FB H
    let N := AssembledModule z (fun _ : Unit => archDecomposition FB w)
      (fun _ : Unit => p) (fun _ : Unit => placeIntertwiner (F := FB) (.inr w))
      (fun _ : Unit => h) (rayResidualCoefficient w q)
    letI : CommGroup GAL := ribetLayerCommGroup 2 E b
    let A := minusGroupRing ℤ_[2] GAL cG
    letI : Algebra ℤ[GAL] A := minusScalarAlgebra ℤ_[2] cG
    ∃ hf : Module.Finite A (A ⊗[ℤ[GAL]] N), haveI := hf
      algebraMap ℤ[GAL] A ε ∈ New.Selmer.fitt A (A ⊗[ℤ[GAL]] N)) :
    let ε := DKSW.IntegralLift.normalizedIntegralLift (layerConj_sq b)
      (DKSW.IntegralLift.ActualLayer.layer_conj_ne_one b) k Θ δ hδ
    let P₀ := principalSubmoduleOfGroupAction (G := GAL) T
    let cR := MonoidAlgebra.of ℤ GAL cG
    letI := (DKSW.QuotientLift.correction_torsionSet
      (N := DKSW.QuotientLift.ClassModule P₀) cR).hasSMul
    letI := (DKSW.QuotientLift.correction_torsionSet
      (N := DKSW.QuotientLift.ClassModule P₀) cR).module
    (1 : ℤ_[2]) ⊗ₜ[ℤ]
      ((Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal cR) ε) •
        (Submodule.Quotient.mk (Submodule.Quotient.mk
          (DKSW.NormalizedBridge.selectedPrimeIdeal (E := E) b q P hP) :
          DKSW.QuotientLift.ClassModule P₀) :
          DKSW.QuotientLift.MinusClass cR P₀)) = 0 := by
  exact selectedPrime_one_tmul_eq_zero_of_mem_fitt b q P hP z p h
    (DKSW.IntegralLift.normalizedIntegralLift (layerConj_sq b)
      (DKSW.IntegralLift.ActualLayer.layer_conj_ne_one b) k Θ δ hδ) hfit

end IdealClassAction

section UnitProducer

local instance : Finite (RibetLayerQuotient 2 E b) :=
  (layerPlusSubgroup 2 E b).toSubgroup.quotient_finite_of_isOpen
    (layerPlusSubgroup 2 E b).isOpen'
local instance : Fintype (RibetLayerQuotient 2 E b) := Fintype.ofFinite _

/-- R40's selected-prime unit with its dyadic hypothesis produced by the
one-real-place covariant Fitting member. The away-from-two relation, integral
normalization, odd word identity, splitting, and analytic data are unchanged. -/
theorem exists_unit_of_normalized_realPlace_fitt_and_awayTwo
    [New.HasUnitSubStar E]
    (P : FinPlace H) (hP : P ∉ T)
    (hsplit : ∀ g : RibetLayerQuotient 2 E b,
      layerQuotientRestriction 2 E b g • P = P → g = 1)
    (z : New.Z2 (galoisClassRep FB H))
    (p : New.Z2 (localRep (F := FB) (Sum.inr w)))
    (h : CompatibleClasses p z
      (Tate.subgroupIncl (archDecomposition FB w))
      (placeIntertwiner (.inr w)))
    (θ : labels → ℤ)
    (hθodd : (1 + MonoidAlgebra.of ℤ GAL cG) * inverseClassTheta (E := E) b θ = 0)
    (δ : minusGroupRing ℤ_[2] GAL cG)
    (hδ : δ * (2 : minusGroupRing ℤ_[2] GAL cG) ^
        (Module.finrank ℚ FB - 1) =
      minusGroupRingMap (Int.castRingHom ℤ_[2]) cG
        (Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single cG (1 : ℤ) + 1})
          (inverseClassTheta (E := E) b θ)))
    (hfit :
    let ε := DKSW.IntegralLift.normalizedIntegralLift (layerConj_sq b)
      (DKSW.IntegralLift.ActualLayer.layer_conj_ne_one b)
      (Module.finrank ℚ FB - 1) (inverseClassTheta (E := E) b θ) δ hδ
    letI : Fintype GAL := AlgEquiv.fintype FB H
    let N := AssembledModule z (fun _ : Unit => archDecomposition FB w)
      (fun _ : Unit => p) (fun _ : Unit => placeIntertwiner (F := FB) (.inr w))
      (fun _ : Unit => h) (rayResidualCoefficient w q)
    letI : CommGroup GAL := ribetLayerCommGroup 2 E b
    let A := minusGroupRing ℤ_[2] GAL cG
    letI : Algebra ℤ[GAL] A := minusScalarAlgebra ℤ_[2] cG
    ∃ hf : Module.Finite A (A ⊗[ℤ[GAL]] N), haveI := hf
      algebraMap ℤ[GAL] A ε ∈ New.Selmer.fitt A (A ⊗[ℤ[GAL]] N))
    (haw :
    let ε := DKSW.IntegralLift.normalizedIntegralLift (layerConj_sq b)
      (DKSW.IntegralLift.ActualLayer.layer_conj_ne_one b)
      (Module.finrank ℚ FB - 1) (inverseClassTheta (E := E) b θ) δ hδ
    let cR := MonoidAlgebra.of ℤ GAL cG
    letI := DKSW.LayerAction.stablePrimes_layerPlacesAbove (E := E) b q
    letI := fractionalIdealGroupModule (G := GAL) T
    let P₀ := principalSubmoduleOfGroupAction (G := GAL) T
    letI := (DKSW.QuotientLift.correction_torsionSet
      (N := DKSW.QuotientLift.ClassModule P₀) cR).hasSMul
    letI := (DKSW.QuotientLift.correction_torsionSet
      (N := DKSW.QuotientLift.ClassModule P₀) cR).module
    (1 : Localization.Away (2 : ℤ)) ⊗ₜ[ℤ]
      ((Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal cR) ε) •
        (Submodule.Quotient.mk (Submodule.Quotient.mk
          (DKSW.NormalizedBridge.selectedPrimeIdeal (E := E) b q P hP) :
          DKSW.QuotientLift.ClassModule P₀) :
          DKSW.QuotientLift.MinusClass cR P₀)) = 0)
    {η : Ideal (𝓞 FB) →* ℤ} (hη : IsRelSymbol 2 E η)
    {q₀ : labels}
    (hq₁ : (q₀.1 : ZMod (2 ^ b)) = (q.q : ZMod (2 ^ b)))
    (hq₂ : (q₀.2 : ℤ) = η q.asIdeal)
    {zvalues : labels → ℂ}
    (hz : ∀ t, IsDirichletValue (classCoeff 2 η b t) 0 (zvalues t))
    (hθ : ∀ t, (θ t : ℂ) = zvalues t - (q.q : ℂ) * zvalues (t * q₀⁻¹)) :
    ∃ u : Hˣ,
      (∀ v : FinPlace H, v.below FB ≠ P.below FB → v.valuation H (u : H) = 1) ∧
      (∀ φ : H →+* ℂ, ‖φ (u : H)‖ = 1) ∧
      (∀ χ : RibetLayerQuotient 2 E b →* ℂˣ,
        (∑ g : RibetLayerQuotient 2 E b, (χ g : ℂ) *
          (-(((layerQuotientRestriction 2 E b g⁻¹) • P).valuation H
            (u : H)).log : ℤ)) =
            layerEulerReading 2 E b q ((finite_natCast_mem (K := FB) 2).toFinset)
              (rationalAngleCharacter χ)) ∧
      (∀ v : FinPlace H, v.below FB = q → v.valuation H ((u : H) - 1) < 1) := by
  letI : Algebra ℤ[GAL] (minusGroupRing ℤ_[2] GAL cG) := minusScalarAlgebra ℤ_[2] cG
  have hδalg : δ * (2 : minusGroupRing ℤ_[2] GAL cG) ^
      (Module.finrank ℚ FB - 1) =
      algebraMap ℤ[GAL] (minusGroupRing ℤ_[2] GAL cG)
        (inverseClassTheta (E := E) b θ) := by
    exact hδ
  have h₂ := normalizedIntegralLift_one_tmul_eq_zero_of_mem_fitt
    (E := E) b q P hP z p h (Module.finrank ℚ FB - 1)
    (inverseClassTheta (E := E) b θ) δ hδ hfit
  exact DKSW.IntegralLift.SelectedPrime.exists_unit_of_normalized_dyadic_and_awayTwo
    (E := E) b q P hP hsplit θ hθodd δ hδalg h₂ haw hη hq₁ hq₂ hz hθ

end UnitProducer
end DKSW.SelectedPrimeDyadic

#print axioms DKSW.SelectedPrimeDyadic.idelic_annihilation_of_mem_fitt
#print axioms DKSW.SelectedPrimeDyadic.fractionalIdealClass_of_smul
#print axioms DKSW.SelectedPrimeDyadic.fractionalIdealClass_groupRing_smul
#print axioms DKSW.SelectedPrimeDyadic.fractionalIdealClass_conj
#print axioms DKSW.SelectedPrimeDyadic.exists_not_two_dvd_selectedPrime_correction_of_groupRing
#print axioms DKSW.SelectedPrimeDyadic.selectedPrime_one_tmul_eq_zero_of_mem_fitt
#print axioms DKSW.SelectedPrimeDyadic.normalizedIntegralLift_one_tmul_eq_zero_of_mem_fitt
#print axioms DKSW.SelectedPrimeDyadic.exists_unit_of_normalized_realPlace_fitt_and_awayTwo
