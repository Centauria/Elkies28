import CovariantSelmerFitting
import FullRaySelmer

/-!
# A raw-Selmer comparison for R49's covariant Fitting member

The comparison is a surjection from the cyclic presentation used by R49 onto
R55's raw layer-group Selmer base change.  It is constructed through the
actual norm quotient and R55's `selmerMinusEquiv`; no Ray-class module or
square presentation is introduced.
-/

noncomputable section
set_option quotPrecheck false

open NumberField Polynomial
open scoped MonoidAlgebra TensorProduct

namespace DKSW.OrientationBridge

open New New.OddPart New.OddPart.SelmerLayer New.BrumerStark
open New.OddPart.RitterWeiss.Tate
open DKSW.FullRaySelmer

variable {p b : ℕ} [ThePrime p] {E : Type} [Field E] [NumberField E]
  [IsCMField E] [Algebra E Ω]
attribute [local instance] layerBaseAlgebra ribetLayerCommGroup

local notation "F" => maximalRealSubfield E
local notation "H" => layerField p E b
local notation "G" => RibetLayerGroup p E b
local notation "c" => layerConjugation p E b
local notation "Cyc" => MonoidHom.range
  (cyclotomicCharMod (Γ := Gal(Ω / E)) Ω (p ^ b))
local notation "B" => MonoidAlgebra ℤ_[p] Cyc
local notation "Rminus" => minusGroupRing ℤ_[p] G c
local notation "S" => placesDividing H p
local notation "T[" q "]" => layerPlacesAbove p E b q
local notation "Raw[" q "]" =>
  (DKSW.FullRaySelmer.selmerRepresentation (ℓ := p) (E := E) (b := b) q).asModule
local notation "A[" q "]" => B ⊗[ℤ[G]] Raw[q]
local notation "Minus[" q "]" => Sel.Minus S T[q] (layerTwistAut b q 1 true)

local instance : Fintype G := Fintype.ofFinite G
local instance rawCoefficientAlgebra : Algebra ℤ[G] B :=
  (layerMinusSpecialization p E b).toAlgebra

/-- The elementary pure-tensor map, with the genuine raw representation action. -/
def rawOneTmul (q : FinPlace F) : Raw[q] →ₗ[ℤ[G]] A[q] :=
  TensorProduct.mk ℤ[G] B Raw[q] 1

/-- The norm relation is killed because its image in the cyclic minus ring is `1 - 1`. -/
theorem rawOneTmul_add_conj (q : FinPlace F) (x : Raw[q]) :
    rawOneTmul q (x + (MonoidAlgebra.of ℤ G c) • x) = 0 := by
  have hc : algebraMap ℤ[G] B (MonoidAlgebra.of ℤ G c) = -1 := by
    exact layerMinusSpecialization_conj (p := p) (E := E) (b := b)
  change (1 : B) ⊗ₜ[ℤ[G]] (x + (MonoidAlgebra.of ℤ G c) • x) = 0
  calc
    (1 : B) ⊗ₜ[ℤ[G]] (x + (MonoidAlgebra.of ℤ G c) • x) =
        (1 : B) ⊗ₜ[ℤ[G]] x + (1 : B) ⊗ₜ[ℤ[G]] ((MonoidAlgebra.of ℤ G c) • x) := by
      rw [TensorProduct.tmul_add]
    _ = (1 : B) ⊗ₜ[ℤ[G]] x +
        (algebraMap ℤ[G] B (MonoidAlgebra.of ℤ G c)) • ((1 : B) ⊗ₜ[ℤ[G]] x) := by
      rw [TensorProduct.tmul_smul, IsScalarTower.algebraMap_smul B]
    _ = ((1 : B) + algebraMap ℤ[G] B (MonoidAlgebra.of ℤ G c)) •
        ((1 : B) ⊗ₜ[ℤ[G]] x) := by rw [add_smul, one_smul]
    _ = 0 := by rw [hc]; simp

/-- The pure-tensor map descends through R55's actual integral norm quotient. -/
def rawMinusQuotientMap (q : FinPlace F) :
    (Raw[q] ⧸ normImage c Raw[q]) →ₗ[ℤ] A[q] :=
  (normImage c Raw[q]).liftQ ((rawOneTmul q).restrictScalars ℤ) (by
    rintro _ ⟨x, rfl⟩
    change (rawOneTmul q).restrictScalars ℤ (x + (MonoidAlgebra.of ℤ G c) • x) = 0
    exact rawOneTmul_add_conj q x)

/-- The map on the actual `Sel.Minus`, obtained only through R55's proved equivalence. -/
def rawMinusMap (q : FinPlace F) : Minus[q] →ₗ[ℤ] A[q] :=
  (rawMinusQuotientMap q).comp (selmerMinusEquiv q).symm.toLinearMap

@[simp] theorem rawMinusMap_mk (q : FinPlace F) (x : Raw[q]) :
    rawMinusMap q (selmerMinusEquiv q (Submodule.Quotient.mk x)) =
      (1 : B) ⊗ₜ[ℤ[G]] x := by
  simp only [rawMinusMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  rfl

/-- Representatives in the raw representation exhaust the actual minus quotient. -/
theorem selmerMinusEquiv_mk_surjective (q : FinPlace F) :
    Function.Surjective (fun x : Raw[q] ↦ selmerMinusEquiv q (Submodule.Quotient.mk x)) :=
  (selmerMinusEquiv q).surjective.comp (normImage c Raw[q]).mkQ_surjective

/-- Extend the descended map to the `p`-adic tensor appearing in `D.selmer`. -/
def selmerIntegralMap (D : LayerRibetDatum (p := p) (E := E) (b := b)) :
    D.selmer →ₗ[ℤ_[p]] A[D.q] :=
  (LinearMap.liftBaseChange ℤ_[p] (rawMinusMap D.q)).comp
    (Module.AEval'.of (tensorEnd ℤ_[p]
      (Sel.minusAct S T[D.q] (layerTwistAut b D.q 1 true)
        (layerTwistAut b D.q D.gal false) (layerTwistAut_mul_conj b D.q D.gal)))).symm.toLinearMap

@[simp] theorem selmerIntegralMap_of_tmul_mk
    (D : LayerRibetDatum (p := p) (E := E) (b := b)) (a : ℤ_[p]) (x : Raw[D.q]) :
    selmerIntegralMap D (Module.AEval'.of _ (a ⊗ₜ[ℤ]
      selmerMinusEquiv D.q (Submodule.Quotient.mk x))) =
        a • ((1 : B) ⊗ₜ[ℤ[G]] x) := by
  change a • rawMinusMap D.q (selmerMinusEquiv D.q (Submodule.Quotient.mk x)) = _
  rw [rawMinusMap_mk]

/-- The minus specialization of R49's generator is exactly its cyclotomic basis vector. -/
theorem specialization_generator (D : LayerRibetDatum (p := p) (E := E) (b := b)) :
    algebraMap ℤ[G] B (MonoidAlgebra.of ℤ G (layerAction b D.gal false)) =
      MonoidAlgebra.single D.generator (1 : ℤ_[p]) := by
  change layerMinusSpecialization p E b (MonoidAlgebra.of ℤ G (layerAction b D.gal false)) = _
  rw [LayerRibetDatum.layerMinusSpecialization_of, layerOverCM_action]
  have hsign : (((layerLabelEquiv b (layerAction b D.gal false)).val.2 : ℤˣ) : ℤ) = 1 := by
    rw [layerLabelEquiv_apply]
    rfl
  rw [hsign]
  rfl

/-- On the norm quotient, R55's generator theorem becomes precisely the tensor balance. -/
theorem rawMinusMap_generator (D : LayerRibetDatum (p := p) (E := E) (b := b))
    (x : Raw[D.q]) :
    rawMinusMap D.q (Sel.minusAct S T[D.q] (layerTwistAut b D.q 1 true)
      (layerTwistAut b D.q D.gal false) (layerTwistAut_mul_conj b D.q D.gal)
      (selmerMinusEquiv D.q (Submodule.Quotient.mk x))) =
        (MonoidAlgebra.single D.generator (1 : ℤ_[p])) •
          rawMinusMap D.q (selmerMinusEquiv D.q (Submodule.Quotient.mk x)) := by
  rw [← selmerMinusEquiv_generator D x]
  change (1 : B) ⊗ₜ[ℤ[G]] ((MonoidAlgebra.of ℤ G (layerAction b D.gal false)) • x) = _
  rw [rawMinusMap_mk, TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul B,
    specialization_generator D]

/-- The descended map intertwines the polynomial generator with the cyclotomic basis vector. -/
theorem selmerIntegralMap_X (D : LayerRibetDatum (p := p) (E := E) (b := b))
    (z : D.selmer) :
    selmerIntegralMap D ((X : ℤ_[p][X]) • z) =
      (MonoidAlgebra.single D.generator (1 : ℤ_[p])) • selmerIntegralMap D z := by
  obtain ⟨z, rfl⟩ := (Module.AEval'.of (tensorEnd ℤ_[p]
    (Sel.minusAct S T[D.q] (layerTwistAut b D.q 1 true)
      (layerTwistAut b D.q D.gal false) (layerTwistAut_mul_conj b D.q D.gal)))).surjective z
  induction z using TensorProduct.inductionOn with
  | add z w hz hw =>
      simp only [map_add, smul_add, hz, hw]
  | tmul a m =>
      obtain ⟨x, rfl⟩ := selmerMinusEquiv_mk_surjective D.q m
      rw [Module.AEval'.X_smul_of]
      change selmerIntegralMap D (Module.AEval'.of _ (a ⊗ₜ[ℤ]
        Sel.minusAct S T[D.q] (layerTwistAut b D.q 1 true)
          (layerTwistAut b D.q D.gal false) (layerTwistAut_mul_conj b D.q D.gal)
          (selmerMinusEquiv D.q (Submodule.Quotient.mk x)))) = _
      rw [← selmerMinusEquiv_generator D x, selmerIntegralMap_of_tmul_mk,
        selmerIntegralMap_of_tmul_mk, TensorProduct.tmul_smul,
        ← IsScalarTower.algebraMap_smul B (MonoidAlgebra.of ℤ G (layerAction b D.gal false))
          ((1 : B) ⊗ₜ[ℤ[G]] x), specialization_generator D, smul_comm]

/-- Powers of the generator act compatibly on both presentations. -/
theorem selmerIntegralMap_X_pow (D : LayerRibetDatum (p := p) (E := E) (b := b))
    (n : ℕ) (z : D.selmer) :
    selmerIntegralMap D ((X : ℤ_[p][X]) ^ n • z) =
      (MonoidAlgebra.single D.generator (1 : ℤ_[p])) ^ n • selmerIntegralMap D z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, pow_succ, mul_smul, mul_smul, ih, selmerIntegralMap_X]

/-- Make `selmerIntegralMap` polynomial-linear using the actual generator relation. -/
def selmerPolynomialIntegralMap (D : LayerRibetDatum (p := p) (E := E) (b := b)) :
    letI : Algebra ℤ_[p][X] B := (New.Selmer.evalGen ℤ_[p] D.generator).toAlgebra
    D.selmer →ₗ[ℤ_[p][X]] A[D.q] := by
  letI : Algebra ℤ_[p][X] B := (New.Selmer.evalGen ℤ_[p] D.generator).toAlgebra
  exact {
    toFun := selmerIntegralMap D
    map_add' := map_add (selmerIntegralMap D)
    map_smul' := fun f z ↦ by
      induction f using Polynomial.induction_on' with
      | add f g hf hg =>
          simp only [add_smul, map_add, hf, hg]
      | monomial n a =>
          rw [← C_mul_X_pow_eq_monomial, RingHom.id_apply, mul_smul, mul_smul,
            Module.AEval.C_smul, map_smul, selmerIntegralMap_X_pow]
          have hC (y : A[D.q]) : (C a : ℤ_[p][X]) • y = a • y := by
            change (New.Selmer.evalGen ℤ_[p] D.generator (C a)) • y = a • y
            rw [show New.Selmer.evalGen ℤ_[p] D.generator (C a) =
              algebraMap ℤ_[p] B a from aeval_C _ _]
            exact IsScalarTower.algebraMap_smul B a y
          have hX (y : A[D.q]) : ((X : ℤ_[p][X]) ^ n) • y =
              (MonoidAlgebra.single D.generator (1 : ℤ_[p])) ^ n • y := by
            change (New.Selmer.evalGen ℤ_[p] D.generator (X ^ n)) • y = _
            rw [New.Selmer.evalGen_X_pow]
            simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_pow]
          rw [hX, hC] }

/-- **The R49-to-raw comparison map.**  It is linear over the common cyclotomic
coefficient ring and both tensor products are the genuine arithmetic modules. -/
def covariantToRaw (D : LayerRibetDatum (p := p) (E := E) (b := b)) :
    letI : Algebra ℤ_[p][X] B := (New.Selmer.evalGen ℤ_[p] D.generator).toAlgebra
    (B ⊗[ℤ_[p][X]] D.selmer) →ₗ[B] A[D.q] := by
  letI : Algebra ℤ_[p][X] B := (New.Selmer.evalGen ℤ_[p] D.generator).toAlgebra
  exact LinearMap.liftBaseChange B (selmerPolynomialIntegralMap D)

@[simp] theorem covariantToRaw_tmul (D : LayerRibetDatum (p := p) (E := E) (b := b))
    (a : B) (z : D.selmer) :
    letI : Algebra ℤ_[p][X] B := (New.Selmer.evalGen ℤ_[p] D.generator).toAlgebra
    covariantToRaw D (a ⊗ₜ[ℤ_[p][X]] z) = a • selmerIntegralMap D z := by
  letI : Algebra ℤ_[p][X] B := (New.Selmer.evalGen ℤ_[p] D.generator).toAlgebra
  rfl

/-- Every raw pure tensor is the image of the corresponding minus-class pure tensor. -/
theorem covariantToRaw_surjective (D : LayerRibetDatum (p := p) (E := E) (b := b)) :
    letI : Algebra ℤ_[p][X] B := (New.Selmer.evalGen ℤ_[p] D.generator).toAlgebra
    Function.Surjective (covariantToRaw D) := by
  letI : Algebra ℤ_[p][X] B := (New.Selmer.evalGen ℤ_[p] D.generator).toAlgebra
  intro y
  induction y using TensorProduct.inductionOn with
  | add y z hy hz =>
      obtain ⟨u, hu⟩ := hy
      obtain ⟨v, hv⟩ := hz
      exact ⟨u + v, by rw [map_add, hu, hv]⟩
  | tmul a x =>
      refine ⟨a ⊗ₜ[ℤ_[p][X]] Module.AEval'.of _
        ((1 : ℤ_[p]) ⊗ₜ[ℤ] selmerMinusEquiv D.q (Submodule.Quotient.mk x)), ?_⟩
      rw [covariantToRaw_tmul, selmerIntegralMap_of_tmul_mk]
      simp only [one_smul]
      exact (TensorProduct.tmul_eq_smul_one_tmul a x).symm

local instance rawIntegral_moduleFinite (q : FinPlace F) : Module.Finite ℤ Raw[q] :=
  selmer_moduleFinite_int q

local instance rawGroupRing_moduleFinite (q : FinPlace F) : Module.Finite ℤ[G] Raw[q] :=
  Module.Finite.of_restrictScalars_finite ℤ ℤ[G] Raw[q]

local instance rawBaseChange_moduleFinite (q : FinPlace F) : Module.Finite B A[q] :=
  inferInstance

/-- The surjection gives the Fitting inclusion in the direction needed for R49. -/
theorem fitt_covariant_le_raw (D : LayerRibetDatum (p := p) (E := E) (b := b)) :
    letI : Algebra ℤ_[p][X] B := (New.Selmer.evalGen ℤ_[p] D.generator).toAlgebra
    New.Selmer.fitt B (B ⊗[ℤ_[p][X]] D.selmer) ≤ New.Selmer.fitt B A[D.q] := by
  letI : Algebra ℤ_[p][X] B := (New.Selmer.evalGen ℤ_[p] D.generator).toAlgebra
  letI : Module.Finite B (B ⊗[ℤ_[p][X]] D.selmer) := inferInstance
  exact New.Selmer.fitt_le_of_surjective (covariantToRaw D) (covariantToRaw_surjective D)

/-- **R49's genuine generalized-Ribet member on R55's raw layer Selmer module.**
The cone, tame cusp and stabilized ordinary-family inputs are unchanged. -/
theorem thetaSharp_mem_fitt_rawSelmer_of_classical
    (D : LayerRibetDatum (p := p) (E := E) (b := b)) (M : D.Presentation)
    (CA : D.ConeArithmetic M) (cusps : D.tameCusps M CA.embedding CA.rayLevel)
    (GI : ERH.DKRibet.StabilizedClassicalInput (maximalRealSubfield E) p) :
    D.thetaSharp ∈ New.Selmer.fitt B A[D.q] := by
  letI : Algebra ℤ_[p][X] B := (New.Selmer.evalGen ℤ_[p] D.generator).toAlgebra
  apply fitt_covariant_le_raw D
  exact D.thetaSharp_mem_fitt_groupRing_baseChange_of_classical M CA cusps GI

/-- In cyclotomic coordinates, R55's inverse-DK-class-word normalization is exactly
`thetaSharp`; this is not the `thetaSharp#` orientation of `inverseClassTheta`. -/
theorem specialization_inv_dkClassWord [HasUnitSubStar E]
    (D : LayerRibetDatum (p := p) (E := E) (b := b)) :
    algebraMap ℤ[G] B (groupRingInvolution ℤ G (ERH.LiteratureInputs.dkClassWord D)) =
      D.thetaSharp := by
  letI : Algebra ℤ[G] (minusGroupRing ℤ_[p] G c) := minusScalarAlgebra ℤ_[p] c
  change layerMinusSpecialization p E b
    (groupRingInvolution ℤ G (ERH.LiteratureInputs.dkClassWord D)) = D.thetaSharp
  rw [← LayerRibetDatum.minusEquiv_specialization]
  simpa only [D.eval_polynomial] using
    (ERH.LiteratureInputs.dkClassWord_full_depletion D).2

/-- The same raw-Selmer Fitting member with the exact `inv(dkClassWord)` spelling
used by R55.  No `inverseClassTheta` substitution occurs. -/
theorem inv_dkClassWord_mem_fitt_rawSelmer_of_classical [HasUnitSubStar E]
    (D : LayerRibetDatum (p := p) (E := E) (b := b)) (M : D.Presentation)
    (CA : D.ConeArithmetic M) (cusps : D.tameCusps M CA.embedding CA.rayLevel)
    (GI : ERH.DKRibet.StabilizedClassicalInput (maximalRealSubfield E) p) :
    algebraMap ℤ[G] B (groupRingInvolution ℤ G (ERH.LiteratureInputs.dkClassWord D)) ∈
      New.Selmer.fitt B A[D.q] := by
  rw [specialization_inv_dkClassWord D]
  exact thetaSharp_mem_fitt_rawSelmer_of_classical D M CA cusps GI

/-- Transport a Fitting member on the same tensor presentation through a ring
isomorphism compatible with the two scalar actions. -/
theorem mem_fitt_baseChange_ringEquiv {R A C N : Type}
    [CommRing R] [CommRing A] [CommRing C] [Algebra R A] [Algebra R C]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    [Module.Finite A (A ⊗[R] N)] [Module.Finite C (C ⊗[R] N)]
    (e : A ≃+* C) (he : ∀ r : R, e (algebraMap R A r) = algebraMap R C r)
    {x : A} (hx : x ∈ New.Selmer.fitt A (A ⊗[R] N)) :
    e x ∈ New.Selmer.fitt C (C ⊗[R] N) := by
  rw [New.Selmer.fitt_baseChange] at hx ⊢
  have hm := Ideal.mem_map_of_mem e.toRingHom hx
  rw [Ideal.map_map] at hm
  have hc : e.toRingHom.comp (algebraMap R A) = algebraMap R C := RingHom.ext he
  rwa [hc] at hm

/-- **R55's normalized word on the raw Selmer module, with the genuine
`p`-adic full-minus coefficients.**  This is the literal `Rminus` ring, not
merely its cyclotomic coordinate ring. -/
theorem inv_dkClassWord_mem_fitt_fullMinusRing_rawSelmer_of_classical [HasUnitSubStar E]
    (D : LayerRibetDatum (p := p) (E := E) (b := b)) (M : D.Presentation)
    (CA : D.ConeArithmetic M) (cusps : D.tameCusps M CA.embedding CA.rayLevel)
    (GI : ERH.DKRibet.StabilizedClassicalInput (maximalRealSubfield E) p) :
    letI : Algebra ℤ[G] Rminus := minusScalarAlgebra ℤ_[p] c
    algebraMap ℤ[G] Rminus (groupRingInvolution ℤ G (ERH.LiteratureInputs.dkClassWord D)) ∈
      New.Selmer.fitt Rminus (Rminus ⊗[ℤ[G]] Raw[D.q]) := by
  letI : Algebra ℤ[G] Rminus := minusScalarAlgebra ℤ_[p] c
  letI : Module.Finite Rminus (Rminus ⊗[ℤ[G]] Raw[D.q]) := inferInstance
  let e : B ≃+* Rminus :=
    (minusGroupRingLayerEquivCyc (ℓ := p) (E := E) ℤ_[p] b).symm.toRingEquiv
  have he : ∀ r : ℤ[G], e (algebraMap ℤ[G] B r) = algebraMap ℤ[G] Rminus r := by
    intro r
    change (minusGroupRingLayerEquivCyc (ℓ := p) (E := E) ℤ_[p] b).symm
      (layerMinusSpecialization p E b r) = _
    rw [← LayerRibetDatum.minusEquiv_specialization]
    exact (minusGroupRingLayerEquivCyc (ℓ := p) (E := E) ℤ_[p] b).symm_apply_apply _
  have ht := mem_fitt_baseChange_ringEquiv (N := Raw[D.q]) e he
    (inv_dkClassWord_mem_fitt_rawSelmer_of_classical D M CA cusps GI)
  rw [he] at ht
  exact ht

/-- **The dyadic coefficient obstruction.**  R55's scalar ring inverts two,
whereas `ℤ_[2]` does not.  Consequently there is no coefficient map at
`p = 2` that could turn the raw `p`-adic theorem above into R55's Away(2)
premise merely by changing rings. -/
theorem no_ringHom_awayTwo_to_padicInt_two :
    IsEmpty ((Localization.Away (2 : ℤ)) →+* ℤ_[2]) := by
  have hnon : ¬ IsUnit (2 : ℤ_[2]) := by
    apply PadicInt.not_isUnit_iff.mpr
    exact PadicInt.norm_natCast_lt_one_iff.mpr (by norm_num)
  have hu : IsUnit (2 : Localization.Away (2 : ℤ)) := by
    simpa only [map_pow, pow_one, map_ofNat] using
      (@IsLocalization.Away.algebraMap_pow_isUnit ℤ _ (Localization.Away (2 : ℤ)) _ _
        (2 : ℤ) _ 1)
  refine ⟨fun f ↦ hnon ?_⟩
  have huf := hu.map f
  simpa only [map_ofNat] using huf

end DKSW.OrientationBridge
