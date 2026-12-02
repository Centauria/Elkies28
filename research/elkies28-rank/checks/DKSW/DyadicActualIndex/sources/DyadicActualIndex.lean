import DyadicSupportedCone
import ClassicalAuxiliaryInput
import New.Congruences.FirstOrder.RitterWeissLayerFitting

/-!
# An actual dyadic Ritter--Weiss integral Ribet index

This file replaces the generic `ConeArithmetic` assumption, in the fully
nonvanishing dyadic-decomposition case, by the arithmetic integral-length
comparison on the actual local--global Ritter--Weiss square.  The ordinary
Hecke comparison and the cofinal cusp congruences remain explicit inputs in
the applications; they are not produced here.
-/

noncomputable section

namespace New.OddPart.SelmerLayer.LayerRibetDatum

open New NumberField New.BrumerStark New.OddPart.RitterWeiss LinearMap Matrix
open New.OddPart.RitterWeiss.Tate ERH.DKRibet _root_.Module
open scoped TensorProduct MonoidAlgebra DiscreteCoefficients

variable (b : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
  [Algebra E Ω] [HasUnitSubStar E]

local instance : ThePrime 2 := @ThePrime.mk 2 ⟨Nat.prime_two⟩
attribute [local instance] ribetLayerCommGroup layerBaseAlgebra layerRealAlgebra

local notation "base" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "G" => RibetLayerGroup 2 E b
local notation "c" => layerConjugation 2 E b
local notation "L" => MonoidHom.range (cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (2 ^ b))
local notation "S₀" => ℤ[G]
local notation "B" => ℤ_[2][L]
local notation "AA" => minusGroupRing ℤ_[2] G c
local notation "σ" => layerMinusSpecialization 2 E b
local notation "fixed" => cmFixedPlaces base (dyadicPlaces (E := E) b)
local notation "arch" => (Finset.univ : Finset (InfinitePlace H))
local notation "i₀" => (Sum.inr (Subtype.mk (layerRealPlace (ℓ := 2) (E := E) b)
  (Finset.mem_univ _) : arch) : fixed ⊕ arch)
local notation "orb" => orbitDecomposition (F := base) fixed arch i₀
local notation "emb" => orbitEmbedding (F := base) fixed arch i₀

private local instance : NeZero (2 ^ b) := ⟨pow_ne_zero b Nat.prime_two.ne_zero⟩
private local instance : Algebra S₀ AA := minusScalarAlgebra ℤ_[2] c

namespace DyadicActualIndex


variable (D : LayerRibetDatum (p := 2) (E := E) (b := b)) (M : D.Presentation)
  (z : New.Z2 (galoisClassRep (maximalRealSubfield E) (layerField 2 E b)))
  (r : ∀ j, New.Z2 (orbitLocalRep (F := maximalRealSubfield E)
    (cmFixedPlaces (maximalRealSubfield E) (dyadicPlaces (E := E) b))
    (Finset.univ : Finset (InfinitePlace (layerField 2 E b)))
    (Sum.inr ⟨layerRealPlace (ℓ := 2) (E := E) b, Finset.mem_univ _⟩) j))
  (hr : ∀ j, CompatibleClasses (r j) z
    (subgroupIncl ((orbitDecomposition (F := maximalRealSubfield E)
      (cmFixedPlaces (maximalRealSubfield E) (dyadicPlaces (E := E) b))
      (Finset.univ : Finset (InfinitePlace (layerField 2 E b)))
      (Sum.inr ⟨layerRealPlace (ℓ := 2) (E := E) b, Finset.mem_univ _⟩) j)))
    ((orbitEmbedding (F := maximalRealSubfield E)
      (cmFixedPlaces (maximalRealSubfield E) (dyadicPlaces (E := E) b))
      (Finset.univ : Finset (InfinitePlace (layerField 2 E b)))
      (Sum.inr ⟨layerRealPlace (ℓ := 2) (E := E) b, Finset.mem_univ _⟩) j)))

include b E D M z r hr

private abbrev lowerTermAt (j : exceptionalOrbits (F := base) fixed arch) :=
  (Rep.ind (orb j).subtype (Rep.of (Representation.leftRegular ℤ (orb j)))).ρ.asModule
private abbrev upperTermAt (j : exceptionalOrbits (F := base) fixed arch) :=
  (Rep.ind (orb j).subtype (Rep.of (action (r j)))).ρ.asModule
local instance : ∀ j, AddCommGroup (lowerTermAt (E := E) b j) := fun _ ↦ inferInstance
local instance : ∀ j, Module S₀ (lowerTermAt (E := E) b j) := fun _ ↦ inferInstance
local instance : ∀ j, AddCommGroup (upperTermAt (E := E) b r j) := fun _ ↦ inferInstance
local instance : ∀ j, Module S₀ (upperTermAt (E := E) b r j) := fun _ ↦ inferInstance

private abbrev residualSourceAt : Type :=
  (residualRep _ _ (nativeResidual_stable fixed (layerPlacesAbove 2 E b D.q)
    (cmFixedPlaces_stable _ (dyadicPlaces_stable (E := E) b))
    (layerSmoothing_stable (E := E) b D.q))
    (fun _ _ _ ↦ Finset.mem_univ _)).asModule
private abbrev upperProductAt : Type :=
  residualSourceAt (E := E) b D × (∀ j, upperTermAt (E := E) b r j)
private abbrev lowerProductAt : Type := ∀ j, lowerTermAt (E := E) b j

local instance : AddCommGroup (upperProductAt (E := E) b D r) := Prod.instAddCommGroup
local instance upperProductModule : Module S₀ (upperProductAt (E := E) b D r) := Prod.instModule
local instance : AddCommGroup (lowerProductAt (E := E) b) := Pi.addCommGroup
local instance lowerProductModule : Module S₀ (lowerProductAt (E := E) b) := Pi.module _ _ _

attribute [local instance 10000] upperProductModule lowerProductModule

local notation "u" => cmFixedResidualCoefficient (dyadicPlaces (E := E) b)
  (dyadicPlaces_stable (E := E) b) (layerPlacesAbove 2 E b D.q)
  (layerSmoothing_stable (E := E) b D.q)
local notation "sq" => localGlobalSquare z orb r emb hr u
local notation "J" => D.nonzeroOrbits M
local notation "RR" => orbitCharGroupRing ℤ_[2] L
  (fun i : J ↦ CyclicRoster.Coeff (Subtype.val i))
  (fun i ↦ CyclicRoster.reading D.cyclic (Subtype.val i))
local notation "π" => CyclicRoster.project D.cyclic J
local notation "eA" => minusGroupRingLayerEquivCyc (ℓ := 2) (E := E) ℤ_[2] b

/-- The supported character projection is obtained by extending the old
minus-ring coefficients along the new full-roster equivalence. -/
theorem extend_project_eq_of_decomp
    (hθ : M.theta = groupRingInvolution ℤ_[2] L D.thetaSharp)
    (hS2 : ∀ v ∈ placesDividing base 2,
      layerPlusConj 2 E b ∈
        (decompGroup Gal(Ω/base) (placeOver v)).map
          (QuotientGroup.mk' (layerPlusSubgroup 2 E b).toSubgroup)) :
    let e : AA ≃ₐ[ℤ_[2]] RR := (eA).trans (supportedOrderEquiv_of_decomp D M hθ hS2)
    e.toRingHom.comp (eA).symm.toRingHom = π := by
  dsimp only
  apply RingHom.ext
  intro x
  change supportedOrderEquiv_of_decomp D M hθ hS2 (eA ((eA).symm x)) = π x
  rw [(eA).apply_symm_apply]
  rfl

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 20000000

/-- Build an `IntegralRibetIndex` on the actual local--global dyadic square.
The class-number field is the genuine arithmetic comparison from
`LayerGroupRingIndex`; the square's two bases give the corresponding matrix
presentation on the old minus ring. -/
def ofSquare
    (hθ : M.theta = groupRingInvolution ℤ_[2] L D.thetaSharp)
    (hS2 : ∀ v ∈ placesDividing base 2,
      layerPlusConj 2 E b ∈
        (decompGroup Gal(Ω/base) (placeOver v)).map
          (QuotientGroup.mk' (layerPlusSubgroup 2 E b).toSubgroup))
    (hv : Function.Surjective (sq).v)
    (V : letI := (σ).toAlgebra; Basis (Fin M.size) B (B ⊗[S₀] ker (sq).v))
    (W : letI := (σ).toAlgebra; Basis (Fin M.size) B (B ⊗[S₀] ker (sq).b))
    (hmatrix : letI := (σ).toAlgebra
      M.matrix = (toMatrix V W ((kernelDifferential sq).baseChange B))ᵀ)
    (Lvl : D.RayLevel) (ι : PadicAlgCl 2 →+* ℂ)
    (readings : D.thetaReadings M ι Lvl) (hecke : D.heckeAt M Lvl ι) :
    IntegralRibetIndex base 2 M.matrix M.theta := by
  classical
  letI := (σ).toAlgebra
  let e : AA ≃ₐ[ℤ_[2]] RR := (eA).trans (supportedOrderEquiv_of_decomp D M hθ hS2)
  letI : Algebra B AA := (eA).symm.toRingHom.toAlgebra
  have hscalar : IsScalarTower S₀ B AA := by
    apply IsScalarTower.of_algebraMap_eq (R := S₀) (S := B) (A := AA)
    intro x
    symm
    change (eA).symm (σ x) = algebraMap S₀ AA x
    apply (eA).injective
    rw [(eA).apply_symm_apply, minusEquiv_specialization]
  letI := hscalar
  let VA : Basis (Fin M.size) AA (AA ⊗[S₀] ker (sq).v) := projectedBasis V
  let WA : Basis (Fin M.size) AA (AA ⊗[S₀] ker (sq).b) := projectedBasis W
  let Amat := toMatrix VA WA ((kernelDifferential sq).baseChange AA)
  let ePres : Nonempty ((AA ⊗[S₀] Nabla sq) ≃ₗ[AA]
    ((Fin M.size → AA) ⧸ LinearMap.range Amat.toLin')) :=
    ⟨(kernelMatrixCokernelEquiv sq hv VA WA).symm⟩
  have old : RibetIndexComparison Amat.det
      (algebraMap S₀ AA (inverseClassTheta (E := E) b D.coeff)) :=
    dyadic_ribetIndexComparison_of_layer_cone_of_classCoeff b D.q D.relative
      D.norm_frob D.sign_frob D.large hS2 D.value_at_zero D.smoothing z r hr Amat ePres
  have htheta : algebraMap S₀ AA (inverseClassTheta (E := E) b D.coeff) = (eA).symm M.theta := by
    apply (eA).injective
    rw [(eA).apply_symm_apply, hθ]
    unfold LayerRibetDatum.thetaSharp
    exact minusGroupRingLayerEquivCyc_inverseClassTheta_two (E := E) ℤ_[2] b D.coeff
  have hm : (eA).symm.toRingHom.mapMatrix M.matrix = Amat.transpose := by
    have hp := kernelMatrix_projected sq AA V W
    ext i j
    change (eA).symm (M.matrix i j) = Amat j i
    rw [hmatrix]
    rw [show Amat = (algebraMap B AA).mapMatrix
      (toMatrix V W ((kernelDifferential sq).baseChange B)) from hp]
    rfl
  have hdet : algebraMap B AA M.matrix.det = Amat.det := by
    rw [RingHom.map_det]
    change ((eA).symm.toRingHom.mapMatrix M.matrix).det = Amat.det
    rw [hm, det_transpose]
  have class_number : RibetIndexComparison
      (algebraMap B AA M.matrix.det) (algebraMap B AA M.theta) := by
    rw [hdet]
    change RibetIndexComparison Amat.det ((eA).symm M.theta)
    exact htheta ▸ old
  let extend := (CyclicRoster.extendSplit D.cyclic J).comp e.toRingHom
  have contractBase : (Ideal.span {e.toRingHom ((algebraMap B AA) M.theta)}).comap
      e.toRingHom ≤ Ideal.span {(algebraMap B AA) M.theta} := by
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hx
    obtain ⟨y, hy⟩ := hx
    obtain ⟨w, rfl⟩ := e.surjective y
    apply Ideal.mem_span_singleton.mpr
    refine ⟨w, e.injective ?_⟩
    rw [map_mul]
    exact hy
  have contract : (Ideal.span {extend ((algebraMap B AA) M.theta)}).comap extend ≤
      Ideal.span {(algebraMap B AA) M.theta} := by
    intro x hx
    apply contractBase
    rw [Ideal.mem_comap]
    exact CyclicRoster.contractSplit D.cyclic J (e.toRingHom ((algebraMap B AA) M.theta)) hx
  have extension : extend.comp (algebraMap B AA) =
      (CyclicRoster.extendSplit D.cyclic J).comp π := by
    dsimp [extend]
    rw [RingHom.comp_assoc]
    change (CyclicRoster.extendSplit D.cyclic J).comp
      (e.toRingHom.comp (eA).symm.toRingHom) =
      (CyclicRoster.extendSplit D.cyclic J).comp π
    exact congrArg (fun f => (CyclicRoster.extendSplit D.cyclic J).comp f)
      (extend_project_eq_of_decomp (E := E) b D M z r hr hθ hS2)
  refine IntegralRibetIndex.components (algebraMap B AA) (show B →+* PUnit from
      { toFun := fun _ ↦ PUnit.unit
        map_one' := rfl
        map_mul' := by intros; rfl
        map_zero' := rfl
        map_add' := by intros; rfl }) (eA).symm.surjective
    (fun x hx _ ↦ (eA).symm.injective hx) rfl rfl extend contract class_number ?_
  rw [extension]
  exact ComponentRibetTests.of_tame (layerTamePart (p := 2) (E := E) (b := b))
    (CyclicRoster.splitCharacter D.cyclic J)
    (sylowComplement_card_isUnit (Classical.choice
      (inferInstance : Nonempty (Sylow 2 L))))
    ((CyclicRoster.extendSplit D.cyclic J).comp π) M.matrix M.theta
    (fun t ↦ let _ : Fintype (D.fibre M t) := Fintype.ofFinite _
      CofinalRibetTest.of_twisted
      (AlgHom.toRingHom (Subalgebra.val (CyclicRoster.SplitCoeff ℤ_[2] (PadicAlgCl 2) D.generator)))
      Subtype.val_injective ι Lvl.ray (inverseLayerOverCM 2 E b)
      (inverseLayerOverCM_surjective 2 E b) (layerSign 2 E b _)
      (D.hilbertResidual M t)
      (fun j : D.fibre M t ↦ (CyclicRoster.splitCharacter D.cyclic J j.val)) _ _ _
      (D.cuspValues_of_readings M Lvl ι readings t) (hecke t))

#print axioms extend_project_eq_of_decomp
#print axioms ofSquare

end DyadicActualIndex
end New.OddPart.SelmerLayer.LayerRibetDatum
