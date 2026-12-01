import New.Congruences.FirstOrder.RitterWeissLayer

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open CategoryTheory LinearMap NumberField
open scoped MonoidAlgebra NumberField.AdeleRing TensorProduct

variable {D : Type} [Group D] {J : Type} (S : J → Subgroup D) {P : J → Type}
  [∀ j, AddCommGroup (P j)] {τ : ∀ j, Representation ℤ (S j) (P j)}
  {K : Type} [Field K] [NumberField K]
  {ρ : Representation ℤ D (Additive (IdeleClassGroup (𝓞 K) K))}
  (emb : ∀ j, (τ j).IntertwiningMap (ρ.comp (S j).subtype))
  (B : Finset (FinPlace K)) (A : Finset (InfinitePlace K)) (V : Subgroup (𝔸f K)ˣ)
  (hV : ∀ w ∈ B, (locIdele w).range ≤ V)
  (place : J → D → B ⊕ A) (cover : ∀ i, ∃ j g, place j g = i)
  (loc : ∀ j g, range ((ρ.asModuleEquiv.symm.toLinearMap ∘ₗ ρ g) ∘ₗ (emb j).toLinearMap) =
    classSubmodule ρ (exceptionalImage B A (place j g)))
  [Fintype D] [TopologicalSpace D] [Fintype J] [∀ j, Fintype (S j)]
  [TopologicalSpace (Additive (IdeleClassGroup (𝓞 K) K))]
  [DiscreteTopology (Additive (IdeleClassGroup (𝓞 K) K))]
  [∀ j, TopologicalSpace (P j)] [∀ j, DiscreteTopology (P j)]
  (F : New.Z2 ρ) (p : ∀ j, New.Z2 (τ j))
  (h : ∀ j, CompatibleClasses (p j) F (subgroupIncl (S j)) (emb j))

include hV cover loc in
/-- Explicit integral idélic map into the Ritter--Weiss minus cone. -/
def integralIdelicMinusClassMap
    (hA : ∀ w ∉ A, w.IsComplex)
    (r : Representation ℤ D (Additive (residualSource (residualUnits B V) A)))
    (hr : ∀ g x, (residualClassMap (residualUnits B V) A hA).toAdditive (r g x) =
      ρ g ((residualClassMap (residualUnits B V) A hA).toAdditive x)) (c : D) :
    let u := residualCoefficient ρ (residualUnits B V) A hA r hr
    (Additive ((𝔸f K)ˣ ⧸ (principalIdele.range ⊔ V)) ⧸ rayNorm ρ V c) →ₗ[ℤ]
      (AssembledModule F S p emb h u ⧸ normImage c (AssembledModule F S p emb h u)) := by
  let u := residualCoefficient ρ (residualUnits B V) A hA r hr
  have units := residualCoefficient_range ρ (residualUnits B V) A hA r hr
  exact (minusMap c (rayClassInjection F S p emb h u)).comp
    (coneClassRayMinusEquiv S emb u B A V hV place cover loc units c).symm.toLinearMap

include hV cover loc in
/-- Injectivity of the explicit integral map at a fixed place. -/
theorem integralIdelicMinusClassMap_injective
    (hA : ∀ w ∉ A, w.IsComplex)
    (r : Representation ℤ D (Additive (residualSource (residualUnits B V) A)))
    (hr : ∀ g x, (residualClassMap (residualUnits B V) A hA).toAdditive (r g x) =
      ρ g ((residualClassMap (residualUnits B V) A hA).toAdditive x))
    (c : D) (hc : c * c = 1) {j₀ : J} (hfix : c ∈ S j₀) :
    let u := residualCoefficient ρ (residualUnits B V) A hA r hr
    Function.Injective (integralIdelicMinusClassMap S emb B A V hV place cover loc F p h hA r hr c) := by
  let u := residualCoefficient ρ (residualUnits B V) A hA r hr
  have units := residualCoefficient_range ρ (residualUnits B V) A hA r hr
  let e := coneClassRayMinusEquiv S emb u B A V hV place cover loc units c
  let i := rayClassInjection F S p emb h u
  exact (minusMap_injective_of_place_sequence S c hc hfix i
    (rayClassInjection_injective F S p emb h u) _
    (degreeZeroProjection_surjective F S p emb h u)
    (rayClassInjection_exact F S p emb h u)).comp e.symm.injective

include hV cover loc in
/-- Value of the explicit integral map on a full idéle representative. -/
theorem integralIdelicMinusClassMap_mk
    (hA : ∀ w ∉ A, w.IsComplex)
    (r : Representation ℤ D (Additive (residualSource (residualUnits B V) A)))
    (hr : ∀ g x, (residualClassMap (residualUnits B V) A hA).toAdditive (r g x) =
      ρ g ((residualClassMap (residualUnits B V) A hA).toAdditive x))
    (c : D) (x : ρ.asModule) :
    let u := residualCoefficient ρ (residualUnits B V) A hA r hr
    integralIdelicMinusClassMap S emb B A V hV place cover loc F p h hA r hr c
      (Submodule.Quotient.mk ((finiteRayProjection K V).toAdditive (ρ.asModuleEquiv x))) =
      Submodule.Quotient.mk (rayClassInjection F S p emb h u (Submodule.Quotient.mk x)) := by
  let u := residualCoefficient ρ (residualUnits B V) A hA r hr
  have units := residualCoefficient_range ρ (residualUnits B V) A hA r hr
  let e := coneClassRayMinusEquiv S emb u B A V hV place cover loc units c
  let i := rayClassInjection F S p emb h u
  change (minusMap c i) (e.symm (e (Submodule.Quotient.mk
    (Submodule.Quotient.mk x)))) = _
  rw [e.symm_apply_apply]
  rfl

include hV cover loc in
/-- The integral form of the Ritter--Weiss minus-class injection.  Unlike its
base-changed formulation, this map acts on the actual quotient before any
tensoring.  Injectivity is the fixed-place theorem, not a flatness argument. -/
theorem exists_integral_idelic_minus_injection
    (hA : ∀ w ∉ A, w.IsComplex)
    (r : Representation ℤ D (Additive (residualSource (residualUnits B V) A)))
    (hr : ∀ g x, (residualClassMap (residualUnits B V) A hA).toAdditive (r g x) =
      ρ g ((residualClassMap (residualUnits B V) A hA).toAdditive x))
    (c : D) (hc : c * c = 1) {j₀ : J} (hfix : c ∈ S j₀) :
    let u := residualCoefficient ρ (residualUnits B V) A hA r hr
    ∃ f : (Additive ((𝔸f K)ˣ ⧸ (principalIdele.range ⊔ V)) ⧸ rayNorm ρ V c) →ₗ[ℤ]
        (AssembledModule F S p emb h u ⧸ normImage c (AssembledModule F S p emb h u)),
      Function.Injective f ∧ ∀ (x : ρ.asModule),
        f (Submodule.Quotient.mk ((finiteRayProjection K V).toAdditive
          (ρ.asModuleEquiv x))) =
        Submodule.Quotient.mk (rayClassInjection F S p emb h u (Submodule.Quotient.mk x)) := by
  let u := residualCoefficient ρ (residualUnits B V) A hA r hr
  have units := residualCoefficient_range ρ (residualUnits B V) A hA r hr
  let e := coneClassRayMinusEquiv S emb u B A V hV place cover loc units c
  let i := rayClassInjection F S p emb h u
  let f := (minusMap c i).comp e.symm.toLinearMap
  refine ⟨f, ?_, ?_⟩
  · exact (minusMap_injective_of_place_sequence S c hc hfix i
      (rayClassInjection_injective F S p emb h u) _
      (degreeZeroProjection_surjective F S p emb h u)
      (rayClassInjection_exact F S p emb h u)).comp e.symm.injective
  · intro x
    change (minusMap c i) (e.symm (e (Submodule.Quotient.mk
      (Submodule.Quotient.mk x)))) = _
    rw [e.symm_apply_apply]
    rfl

#print axioms New.OddPart.RitterWeiss.Tate.exists_integral_idelic_minus_injection

section RealPlace

open GroundTheory.Global.AdeleBaseChange
open scoped DiscreteCoefficients

variable {F₀ K : Type} [Field F₀] [Field K] [NumberField K] [Algebra F₀ K]
  [NumberField F₀] (w : InfinitePlace K) (q : FinPlace F₀)
  [IsTotallyComplex K] [IsGalois F₀ K]

private abbrev integralInfiniteSmooth (v : InfinitePlace K) (_ : v ∉ archFiber F₀ w) :=
  IsTotallyComplex.isComplex v

local instance : Fintype (archDecomposition F₀ w) := Fintype.ofFinite _

/-- Shared name for the one-real-place assembled module. -/
abbrev realPlaceAssembledModule
    (z : New.Z2 (galoisClassRep F₀ K))
    (p : New.Z2 (localRep (F := F₀) (Sum.inr w)))
    (h : CompatibleClasses p z (subgroupIncl (archDecomposition F₀ w))
      (placeIntertwiner (.inr w))) :=
  AssembledModule z (fun _ : Unit ↦ archDecomposition F₀ w) (fun _ : Unit ↦ p)
    (fun _ : Unit ↦ placeIntertwiner (F := F₀) (.inr w)) (fun _ : Unit ↦ h)
    (rayResidualCoefficient w q)

/-- Shared name for the global cycle, seen as a group-ring-linear map. -/
abbrev realPlaceGlobalCycle
    (z : New.Z2 (galoisClassRep F₀ K))
    (p : New.Z2 (localRep (F := F₀) (Sum.inr w)))
    (h : CompatibleClasses p z (subgroupIncl (archDecomposition F₀ w))
      (placeIntertwiner (.inr w))) :
    (galoisClassRep F₀ K).asModule →ₗ[ℤ[K ≃ₐ[F₀] K]]
      realPlaceAssembledModule w q z p h :=
  rayClassInjection z (fun _ : Unit ↦ archDecomposition F₀ w)
    (fun _ : Unit ↦ p) (fun _ : Unit ↦ placeIntertwiner (F := F₀) (.inr w))
    (fun _ : Unit ↦ h) (rayResidualCoefficient w q) ∘ₗ Submodule.mkQ _

/-- Explicit one-real-place integral map, without an existential choice. -/
def realPlaceRayIntegralMap
    (c : K ≃ₐ[F₀] K) (hcw : c • w = w)
    (z : New.Z2 (galoisClassRep F₀ K))
    (p : New.Z2 (localRep (F := F₀) (Sum.inr w)))
    (h : CompatibleClasses p z (subgroupIncl (archDecomposition F₀ w))
      (placeIntertwiner (.inr w))) :
    let V := rayUnits (K := K) q
    let ρ := galoisClassRep F₀ K
    let N := realPlaceAssembledModule w q z p h
    (Additive ((𝔸f K)ˣ ⧸ (principalIdele.range ⊔ V)) ⧸ rayNorm ρ V c) →ₗ[ℤ]
      (N ⧸ normImage c N) := by
  exact integralIdelicMinusClassMap (fun _ : Unit ↦ archDecomposition F₀ w)
    (fun _ ↦ placeIntertwiner (.inr w)) ∅ (archFiber F₀ w) (rayUnits (K := K) q)
    (fun v hv ↦ False.elim (Finset.notMem_empty v hv)) (archOrbit w)
    (archOrbit_cover w) (archOrbit_range w) z (fun _ ↦ p) (fun _ ↦ h)
    (integralInfiniteSmooth w) _ (residualClass_equivariant _ _ _ _ _) c

/-- The explicit one-real-place map is injective. -/
theorem realPlaceRayIntegralMap_injective
    (c : K ≃ₐ[F₀] K) (hcsq : c * c = 1) (hcw : c • w = w)
    (z : New.Z2 (galoisClassRep F₀ K))
    (p : New.Z2 (localRep (F := F₀) (Sum.inr w)))
    (h : CompatibleClasses p z (subgroupIncl (archDecomposition F₀ w))
      (placeIntertwiner (.inr w))) :
    Function.Injective (realPlaceRayIntegralMap w q c hcw z p h) := by
  apply integralIdelicMinusClassMap_injective (K := K) (ρ := galoisClassRep F₀ K)
    (fun _ : Unit ↦ archDecomposition F₀ w)
    (fun _ ↦ placeIntertwiner (.inr w)) ∅ (archFiber F₀ w) (rayUnits (K := K) q)
    (fun v hv ↦ False.elim (Finset.notMem_empty v hv)) (archOrbit w)
    (archOrbit_cover w) (archOrbit_range w) z (fun _ ↦ p) (fun _ ↦ h)
    (integralInfiniteSmooth w) _ (residualClass_equivariant _ _ _ _ _)
    c hcsq (j₀ := ())
  exact congrArg Sum.inr hcw

/-- Value of the explicit one-real-place map on a full idéle representative. -/
theorem realPlaceRayIntegralMap_mk
    (c : K ≃ₐ[F₀] K) (hcw : c • w = w)
    (z : New.Z2 (galoisClassRep F₀ K))
    (p : New.Z2 (localRep (F := F₀) (Sum.inr w)))
    (h : CompatibleClasses p z (subgroupIncl (archDecomposition F₀ w))
      (placeIntertwiner (.inr w))) (x : (galoisClassRep F₀ K).asModule) :
    realPlaceRayIntegralMap w q c hcw z p h
      (Submodule.Quotient.mk ((finiteRayProjection K (rayUnits (K := K) q)).toAdditive
        ((galoisClassRep F₀ K).asModuleEquiv x))) =
    Submodule.Quotient.mk (realPlaceGlobalCycle w q z p h x) := by
  exact integralIdelicMinusClassMap_mk (K := K) (ρ := galoisClassRep F₀ K)
    (fun _ : Unit ↦ archDecomposition F₀ w)
    (fun _ ↦ placeIntertwiner (.inr w)) ∅ (archFiber F₀ w) (rayUnits (K := K) q)
    (fun v hv ↦ False.elim (Finset.notMem_empty v hv)) (archOrbit w)
    (archOrbit_cover w) (archOrbit_range w) z (fun _ ↦ p) (fun _ ↦ h)
    (integralInfiniteSmooth w) _ (residualClass_equivariant _ _ _ _ _) c x

/-- Descend integral cone annihilation to the full ray-minus quotient using
one fixed real place.  This is the transport step independently of which
Stickelberger element supplied the annihilation. -/
theorem realPlaceRay_quotient_eq_zero_of_smul
    (c : K ≃ₐ[F₀] K) (hcsq : c * c = 1) (hcw : c • w = w)
    (z : New.Z2 (galoisClassRep F₀ K))
    (p : New.Z2 (localRep (F := F₀) (Sum.inr w)))
    (h : CompatibleClasses p z (subgroupIncl (archDecomposition F₀ w))
      (placeIntertwiner (.inr w)))
    (Θ : ℤ[K ≃ₐ[F₀] K])
    (hΘ : ∀ t : realPlaceAssembledModule w q z p h,
      (Submodule.Quotient.mk (Θ • t) :
        realPlaceAssembledModule w q z p h ⧸
          normImage c (realPlaceAssembledModule w q z p h)) = 0)
    (x : (galoisClassRep F₀ K).asModule) :
    (Submodule.Quotient.mk
      ((New.OddPart.RitterWeiss.finiteRayProjection K (rayUnits (K := K) q)).toAdditive
        ((galoisClassRep F₀ K).asModuleEquiv (Θ • x))) :
      Additive ((𝔸f K)ˣ ⧸ (principalIdele.range ⊔ rayUnits (K := K) q)) ⧸
        rayNorm (galoisClassRep F₀ K) (rayUnits (K := K) q) c) = 0 := by
  let J := realPlaceGlobalCycle w q z p h
  have hzero : (Submodule.Quotient.mk (J (Θ • x)) :
      realPlaceAssembledModule w q z p h ⧸
        normImage c (realPlaceAssembledModule w q z p h)) = 0 := by
    exact Eq.mpr (congrArg (fun y : realPlaceAssembledModule w q z p h ↦
      (Submodule.Quotient.mk y : realPlaceAssembledModule w q z p h ⧸
        normImage c (realPlaceAssembledModule w q z p h)) = 0) (J.map_smul Θ x)) (hΘ (J x))
  apply realPlaceRayIntegralMap_injective w q c hcsq hcw z p h
  let f := realPlaceRayIntegralMap w q c hcw z p h
  calc
    f (Submodule.Quotient.mk
      ((New.OddPart.RitterWeiss.finiteRayProjection K (rayUnits (K := K) q)).toAdditive
        ((galoisClassRep F₀ K).asModuleEquiv (Θ • x)))) =
        Submodule.Quotient.mk (J (Θ • x)) := by
      exact realPlaceRayIntegralMap_mk w q c hcw z p h (Θ • x)
    _ = 0 := hzero
    _ = f 0 := (map_zero f).symm

/-- One-real-place specialization of the integral injection.  The source and
cocycles are exactly those of `exists_real_place_ray_minus_injection`. -/
theorem exists_real_place_ray_minus_integral_injection
    (c : K ≃ₐ[F₀] K) (hcsq : c * c = 1) (hcw : c • w = w)
    (z : New.Z2 (galoisClassRep F₀ K))
    (p : New.Z2 (localRep (F := F₀) (Sum.inr w)))
    (h : CompatibleClasses p z (subgroupIncl (archDecomposition F₀ w))
      (placeIntertwiner (.inr w))) :
    let V := rayUnits (K := K) q
    let ρ := galoisClassRep F₀ K
    let S := fun _ : Unit ↦ archDecomposition F₀ w
    let ps := fun _ : Unit ↦ p
    let emb := fun _ : Unit ↦ placeIntertwiner (F := F₀) (.inr w)
    let compat := fun _ : Unit ↦ h
    let u := rayResidualCoefficient w q
    let N := AssembledModule z S ps emb compat u
    ∃ f : (Additive ((𝔸f K)ˣ ⧸ (principalIdele.range ⊔ V)) ⧸ rayNorm ρ V c) →ₗ[ℤ]
        (N ⧸ normImage c N),
      Function.Injective f ∧ ∀ (x : ρ.asModule),
        f (Submodule.Quotient.mk ((finiteRayProjection K V).toAdditive
          (ρ.asModuleEquiv x))) =
        Submodule.Quotient.mk (rayClassInjection z S ps emb compat u (Submodule.Quotient.mk x)) := by
  apply exists_integral_idelic_minus_injection (K := K) (ρ := galoisClassRep F₀ K)
    (fun _ : Unit ↦ archDecomposition F₀ w)
    (fun _ ↦ placeIntertwiner (.inr w)) ∅ (archFiber F₀ w) (rayUnits (K := K) q)
    (fun v hv ↦ False.elim (Finset.notMem_empty v hv)) (archOrbit w)
    (archOrbit_cover w) (archOrbit_range w) z (fun _ ↦ p) (fun _ ↦ h)
    (integralInfiniteSmooth w) _ (residualClass_equivariant _ _ _ _ _)
    c hcsq (j₀ := ())
  exact congrArg Sum.inr hcw

#print axioms New.OddPart.RitterWeiss.Tate.exists_real_place_ray_minus_integral_injection
#print axioms New.OddPart.RitterWeiss.Tate.integralIdelicMinusClassMap
#print axioms New.OddPart.RitterWeiss.Tate.integralIdelicMinusClassMap_injective
#print axioms New.OddPart.RitterWeiss.Tate.integralIdelicMinusClassMap_mk
#print axioms New.OddPart.RitterWeiss.Tate.realPlaceRayIntegralMap
#print axioms New.OddPart.RitterWeiss.Tate.realPlaceRayIntegralMap_injective
#print axioms New.OddPart.RitterWeiss.Tate.realPlaceRayIntegralMap_mk
#print axioms New.OddPart.RitterWeiss.Tate.realPlaceRay_quotient_eq_zero_of_smul

end RealPlace

end New.OddPart.RitterWeiss.Tate
