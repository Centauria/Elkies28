import New.Congruences.BrumerStark.NablaReindex
import New.Congruences.FirstOrder.RitterWeissRealPlace
import New.Congruences.FirstOrder.RitterWeissArchRoster

/-!
# Reindexing one-real Ritter--Weiss assembled modules
-/

noncomputable section

namespace DKSW.OneRealPlace

open CategoryTheory IsDedekindDomain NumberField LinearMap
open New New.OddPart New.OddPart.RitterWeiss New.OddPart.RitterWeiss.Tate
open scoped MonoidAlgebra TensorProduct NumberField.AdeleRing Pointwise
  New.OddPart.RitterWeiss.Tate.DiscreteCoefficients

private abbrev rwLocalV {D J : Type} [Group D] [Fintype D] [TopologicalSpace D]
    (S : J → Subgroup D) [∀ j, Fintype (S j)]
    {P : J → Type} [∀ j, AddCommGroup (P j)] [∀ j, TopologicalSpace (P j)]
    [∀ j, DiscreteTopology (P j)] {τ : ∀ j, Representation ℤ (S j) (P j)}
    (p : ∀ j, New.Z2 (τ j)) (j : J) :=
  (Rep.ind (S j).subtype (Rep.of (action (p j)))).ρ.asModule

private abbrev rwLocalB {D J : Type} [Group D] [Fintype D] [TopologicalSpace D]
    (S : J → Subgroup D) [∀ j, Fintype (S j)] (j : J) :=
  (Rep.ind (S j).subtype (Rep.of (Representation.leftRegular ℤ (S j)))).ρ.asModule

private local instance rwLocalVAdd {D J : Type} [Group D] [Fintype D] [TopologicalSpace D]
    (S : J → Subgroup D) [∀ j, Fintype (S j)]
    {P : J → Type} [∀ j, AddCommGroup (P j)] [∀ j, TopologicalSpace (P j)]
    [∀ j, DiscreteTopology (P j)] {τ : ∀ j, Representation ℤ (S j) (P j)}
    (p : ∀ j, New.Z2 (τ j)) (j : J) : AddCommGroup (rwLocalV S p j) := inferInstance

private local instance rwLocalVModule {D J : Type} [Group D] [Fintype D] [TopologicalSpace D]
    (S : J → Subgroup D) [∀ j, Fintype (S j)]
    {P : J → Type} [∀ j, AddCommGroup (P j)] [∀ j, TopologicalSpace (P j)]
    [∀ j, DiscreteTopology (P j)] {τ : ∀ j, Representation ℤ (S j) (P j)}
    (p : ∀ j, New.Z2 (τ j)) (j : J) : Module ℤ[D] (rwLocalV S p j) := inferInstance

private local instance rwLocalBAdd {D J : Type} [Group D] [Fintype D] [TopologicalSpace D]
    (S : J → Subgroup D) [∀ j, Fintype (S j)] (j : J) : AddCommGroup (rwLocalB S j) :=
  inferInstance

private local instance rwLocalBModule {D J : Type} [Group D] [Fintype D] [TopologicalSpace D]
    (S : J → Subgroup D) [∀ j, Fintype (S j)] (j : J) : Module ℤ[D] (rwLocalB S j) :=
  inferInstance

/-- Reindexing the local roster in a genuine assembled local-global square. -/
def localGlobalNablaReindexEquiv
    {D : Type} [Group D] [Fintype D] [TopologicalSpace D]
    {C : Type} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    {σ : Representation ℤ D C} (F : New.Z2 σ)
    {J J' : Type} [Fintype J] [Fintype J'] (e : J ≃ J')
    (S : J' → Subgroup D) [∀ j, Fintype (S j)]
    {P : J' → Type} [∀ j, AddCommGroup (P j)]
    [∀ j, TopologicalSpace (P j)] [∀ j, DiscreteTopology (P j)]
    {τ : ∀ j, Representation ℤ (S j) (P j)} (p : ∀ j, New.Z2 (τ j))
    (v : ∀ j, (τ j).IntertwiningMap (σ.comp (S j).subtype))
    (h : ∀ j, CompatibleClasses (p j) F (Tate.subgroupIncl (S j)) (v j))
    {U : Type} [AddCommGroup U] [Module ℤ[D] U] (u : U →ₗ[ℤ[D]] σ.asModule) :
    Nabla (localGlobalSquare F (fun j : J ↦ S (e j)) (fun j ↦ p (e j))
      (fun j ↦ v (e j)) (fun j ↦ h (e j)) u) ≃ₗ[ℤ[D]]
    Nabla (localGlobalSquare F S p v h u) := by
  unfold localGlobalSquare
  exact nablaReindexEquiv e (groupLinear (Rep.ofHom (differential F)))
    (fun j ↦ (inducedTateSquare (p j) F (Tate.subgroupIncl (S j)) (v j) (h j)).loc)
    (fun j ↦ (inducedTateSquare (p j) F (Tate.subgroupIncl (S j)) (v j) (h j)).v)
    (fun j ↦ (inducedTateSquare (p j) F (Tate.subgroupIncl (S j)) (v j) (h j)).b)
    (fun j ↦ (inducedTateSquare (p j) F (Tate.subgroupIncl (S j)) (v j) (h j)).comm)
    ((globalCoefficientEquiv F).toLinearMap ∘ₗ u)

section OneReal

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [IsGalois F K] [IsTotallyComplex K]

/-- The full-roster base point for a chosen real fibre. -/
def oneRealBase (w : InfinitePlace K) :
    (∅ : Finset (FinPlace K)) ⊕ (Finset.univ : Finset (InfinitePlace K)) :=
  .inr ⟨w, Finset.mem_univ w⟩

/-- The unique orbit in the empty-finite, one-real-fibre roster. -/
def oneRealOrbit (w : InfinitePlace K) :
    exceptionalOrbits (F := F) (∅ : Finset (FinPlace K)) (archFiber F w) :=
  orbitOf _ _ (.inr ⟨w, by simp [archFiber]⟩)

/-- Every place in one real fibre is in the distinguished Galois orbit. -/
theorem oneRealOrbit_unique (w : InfinitePlace K)
    (j : exceptionalOrbits (F := F) (∅ : Finset (FinPlace K)) (archFiber F w)) :
    j = oneRealOrbit w := by
  apply Subtype.ext
  obtain ⟨i, hi⟩ := j.property
  cases i with
  | inl v => exact False.elim (Finset.notMem_empty v.val v.property)
  | inr v =>
      rw [← hi]
      change (Quotient.mk (MulAction.orbitRel (K ≃ₐ[F] K) (RWPlace K))
        (Sum.inr v.val)) = Quotient.mk _ (Sum.inr w)
      apply Quotient.sound
      apply MulAction.orbitRel_apply.mpr
      have hv : w.comap (algebraMap F K) = v.val.comap (algebraMap F K) := by
        symm
        simpa [archFiber] using v.property
      obtain ⟨g, hg⟩ := InfinitePlace.exists_smul_eq_of_comap_eq (k := F) hv
      exact ⟨g, congrArg Sum.inr hg⟩

/-- The singleton reindexing of the one-real orbit roster. -/
def oneRealIndexEquiv (w : InfinitePlace K) : Unit ≃
    exceptionalOrbits (F := F) (∅ : Finset (FinPlace K)) (archFiber F w) where
  toFun _ := oneRealOrbit w
  invFun _ := ()
  left_inv _ := rfl
  right_inv j := (oneRealOrbit_unique w j).symm

/-- At the distinguished orbit, roster restriction picks exactly the original
real place, not a merely conjugate unproved local module. -/
theorem markedArchPlace_oneRealOrbit (w : InfinitePlace K) :
    markedArchPlace (∅ : Finset (FinPlace K)) (oneRealBase w) (archFiber F w)
      (oneRealOrbit w) = (Sum.inr w : RWPlace K) := by
  have he : includeArchOrbit (∅ : Finset (FinPlace K)) (Finset.subset_univ (archFiber F w))
      (oneRealOrbit w) = orbitOf _ _ (oneRealBase w) := by
    apply Subtype.ext
    rfl
  simp [markedArchPlace, orbitPlace, indexedPlace, he, oneRealBase]

local instance oneRealArchDecompositionFintype (w : InfinitePlace K) :
    Fintype (archDecomposition F w) := Fintype.ofFinite _

local instance oneRealStabilizerFintype (v : RWPlace K) :
    Fintype (MulAction.stabilizer (K ≃ₐ[F] K) v) := Fintype.ofFinite _

private abbrev oneRealFundamentalUpper (w : InfinitePlace K) (_ : Unit) :=
  (Rep.ind (archDecomposition F w).subtype
    (Rep.of (action (localFundamentalCocycle F (Sum.inr w : RWPlace K))))).ρ.asModule

private abbrev oneRealFundamentalLower (w : InfinitePlace K) (_ : Unit) :=
  (Rep.ind (archDecomposition F w).subtype
    (Rep.of (Representation.leftRegular ℤ (archDecomposition F w)))).ρ.asModule

private local instance oneRealFundamentalUpperAdd (w : InfinitePlace K) (j : Unit) :
    AddCommGroup (oneRealFundamentalUpper (F := F) w j) := inferInstance

private local instance oneRealFundamentalUpperModule (w : InfinitePlace K) (j : Unit) :
    Module ℤ[K ≃ₐ[F] K] (oneRealFundamentalUpper (F := F) w j) := inferInstance

private local instance oneRealFundamentalLowerAdd (w : InfinitePlace K) (j : Unit) :
    AddCommGroup (oneRealFundamentalLower (F := F) w j) := inferInstance

private local instance oneRealFundamentalLowerModule (w : InfinitePlace K) (j : Unit) :
    Module ℤ[K ≃ₐ[F] K] (oneRealFundamentalLower (F := F) w j) := inferInstance

private abbrev oneRealResidualModule (w : InfinitePlace K) (q : FinPlace F) :=
  (residualRep (residualUnits ∅ (rayUnits (K := K) q)) (archFiber F w)
    (by
      simpa only [rayUnits, Finset.coe_empty] using
        (nativeResidual_stable (∅ : Finset (FinPlace K)) (finiteSmoothing K q)
          (fun _ v hv ↦ False.elim (Finset.notMem_empty v hv)) (finiteSmoothing_stable q)))
    (archFiber_stable w)).asModule

private local instance oneRealCanonicalProductAdd (w : InfinitePlace K) (q : FinPlace F) :
    AddCommGroup (oneRealResidualModule w q ×
      (∀ j : Unit, oneRealFundamentalUpper (F := F) w j)) := inferInstance

private local instance oneRealCanonicalProductModule (w : InfinitePlace K) (q : FinPlace F) :
    Module ℤ[K ≃ₐ[F] K] (oneRealResidualModule w q ×
      (∀ j : Unit, oneRealFundamentalUpper (F := F) w j)) := inferInstance

private abbrev oneRealNativeResidualModule (w : InfinitePlace K) (q : FinPlace F) :=
  (residualRep (residualUnits ∅
    (rayIdeleSubgroup K (↑(∅ : Finset (FinPlace K))) (finiteSmoothing K q)))
    (archFiber F w)
    (nativeResidual_stable (∅ : Finset (FinPlace K)) (finiteSmoothing K q)
      (fun _ v hv ↦ False.elim (Finset.notMem_empty v hv)) (finiteSmoothing_stable q))
    (archFiber_stable w)).asModule

private local instance oneRealNativeProductAdd (w : InfinitePlace K) (q : FinPlace F) :
    AddCommGroup (oneRealNativeResidualModule w q ×
      (∀ j : Unit, oneRealFundamentalUpper (F := F) w j)) := inferInstance

private local instance oneRealNativeProductModule (w : InfinitePlace K) (q : FinPlace F) :
    Module ℤ[K ≃ₐ[F] K] (oneRealNativeResidualModule w q ×
      (∀ j : Unit, oneRealFundamentalUpper (F := F) w j)) := inferInstance

/-- The canonical global and local fundamental classes on the literal
`Unit`-indexed one-real square. -/
abbrev oneRealFundamentalSquare (w : InfinitePlace K) (q : FinPlace F) :=
  localGlobalSquare (globalFundamentalCocycle F K)
    (fun _ : Unit ↦ archDecomposition F w)
    (fun _ : Unit ↦ localFundamentalCocycle F (Sum.inr w : RWPlace K))
    (fun _ : Unit ↦ placeIntertwiner (F := F) (Sum.inr w : RWPlace K))
    (fun _ : Unit ↦ compatible_localFundamentalCocycle_globalFundamentalCocycle F
      (Sum.inr w : RWPlace K))
    (rayResidualCoefficient w q)

/-- The same actual local Tate complex with the native localized residual
coefficient, before replacing it by R32's ray coefficient. -/
abbrev oneRealNativeSquare (w : InfinitePlace K) (q : FinPlace F) :=
  localGlobalSquare (globalFundamentalCocycle F K)
    (fun _ : Unit ↦ archDecomposition F w)
    (fun _ : Unit ↦ localFundamentalCocycle F (Sum.inr w : RWPlace K))
    (fun _ : Unit ↦ placeIntertwiner (F := F) (Sum.inr w : RWPlace K))
    (fun _ : Unit ↦ compatible_localFundamentalCocycle_globalFundamentalCocycle F
      (Sum.inr w : RWPlace K))
    (localizedResidualCoefficient (∅ : Finset (FinPlace K)) (archFiber F w)
      (finiteSmoothing K q)
      (fun _ v hv ↦ False.elim (Finset.notMem_empty v hv))
      (archFiber_stable w) (finiteSmoothing_stable q)
      (fun v _ ↦ IsTotallyComplex.isComplex v))

/-- Native localized and ray coefficients have the same range, computed on
exactly the same ray classes. -/
theorem range_localizedResidualCoefficient_ray (w : InfinitePlace K) (q : FinPlace F) :
    LinearMap.range (localizedResidualCoefficient (∅ : Finset (FinPlace K))
      (archFiber F w) (finiteSmoothing K q)
      (fun _ v hv ↦ False.elim (Finset.notMem_empty v hv))
      (archFiber_stable w) (finiteSmoothing_stable q)
      (fun v _ ↦ IsTotallyComplex.isComplex v)) =
      LinearMap.range (rayResidualCoefficient w q) := by
  apply Submodule.restrictScalars_injective ℤ
  rw [residualCoefficient_range, residualCoefficient_range]
  have hW : rayIdeleSubgroup K (↑(∅ : Finset (FinPlace K))) (finiteSmoothing K q) =
      rayUnits (K := K) q := by
    simp only [rayUnits, Finset.coe_empty]
  rw [hW]

/-- Exact residual replacement on R32's actual local fundamental data.
This uses equality of residual images, not an asserted equivalence of modules
with merely isomorphic presentation matrices. -/
def oneRealResidualNablaEquiv (w : InfinitePlace K) (q : FinPlace F) :
    Nabla (oneRealNativeSquare w q) ≃ₗ[ℤ[K ≃ₐ[F] K]]
      Nabla (oneRealFundamentalSquare w q) :=
  assembledEquivOfResidualRange (globalFundamentalCocycle F K)
    (fun _ : Unit ↦ archDecomposition F w)
    (fun _ : Unit ↦ localFundamentalCocycle F (Sum.inr w : RWPlace K))
    (fun _ : Unit ↦ placeIntertwiner (F := F) (Sum.inr w : RWPlace K))
    (fun _ : Unit ↦ compatible_localFundamentalCocycle_globalFundamentalCocycle F
      (Sum.inr w : RWPlace K))
    (localizedResidualCoefficient (∅ : Finset (FinPlace K)) (archFiber F w)
      (finiteSmoothing K q)
      (fun _ v hv ↦ False.elim (Finset.notMem_empty v hv))
      (archFiber_stable w) (finiteSmoothing_stable q)
      (fun v _ ↦ IsTotallyComplex.isComplex v))
    (rayResidualCoefficient w q) (range_localizedResidualCoefficient_ray w q)

section Fitting

/-- Fitting ideals are unchanged by the exact native-to-ray residual
replacement on the same arithmetic local data. -/
theorem fitt_oneRealNative_eq_fitt_oneRealFundamental
    (hcomm : ∀ x y : K ≃ₐ[F] K, x * y = y * x)
    (w : InfinitePlace K) (q : FinPlace F) :
    letI : CommGroup (K ≃ₐ[F] K) :=
      { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm }
    ∀ [Module.Finite ℤ[K ≃ₐ[F] K] (Nabla (oneRealNativeSquare w q))]
      [Module.Finite ℤ[K ≃ₐ[F] K] (Nabla (oneRealFundamentalSquare w q))],
      New.Selmer.fitt ℤ[K ≃ₐ[F] K] (Nabla (oneRealNativeSquare w q)) =
        New.Selmer.fitt ℤ[K ≃ₐ[F] K] (Nabla (oneRealFundamentalSquare w q)) := by
  intro _ _
  let : CommGroup (K ≃ₐ[F] K) :=
    { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm }
  exact New.Selmer.fitt_eq_of_linearEquiv (oneRealResidualNablaEquiv w q)

/-- The same Fitting equality after arbitrary commutative coefficient
extension, using the checked `New.Selmer.fitt_baseChange` on both sides. -/
theorem fitt_baseChange_oneRealNative_eq_fitt_oneRealFundamental
    (hcomm : ∀ x y : K ≃ₐ[F] K, x * y = y * x)
    (w : InfinitePlace K) (q : FinPlace F) :
    letI : CommGroup (K ≃ₐ[F] K) :=
      { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm }
    ∀ {R' : Type} [CommRing R'] [Algebra ℤ[K ≃ₐ[F] K] R']
      [Module.Finite ℤ[K ≃ₐ[F] K] (Nabla (oneRealNativeSquare w q))]
      [Module.Finite ℤ[K ≃ₐ[F] K] (Nabla (oneRealFundamentalSquare w q))]
      [Module.Finite R' (R' ⊗[ℤ[K ≃ₐ[F] K]] Nabla (oneRealNativeSquare w q))]
      [Module.Finite R' (R' ⊗[ℤ[K ≃ₐ[F] K]] Nabla (oneRealFundamentalSquare w q))],
      New.Selmer.fitt R' (R' ⊗[ℤ[K ≃ₐ[F] K]] Nabla (oneRealNativeSquare w q)) =
        New.Selmer.fitt R' (R' ⊗[ℤ[K ≃ₐ[F] K]] Nabla (oneRealFundamentalSquare w q)) := by
  intro R' _ _ _ _ _ _
  let : CommGroup (K ≃ₐ[F] K) :=
    { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm }
  rw [New.Selmer.fitt_baseChange, New.Selmer.fitt_baseChange,
    fitt_oneRealNative_eq_fitt_oneRealFundamental hcomm]

end Fitting

#print axioms DKSW.OneRealPlace.localGlobalNablaReindexEquiv
#print axioms DKSW.OneRealPlace.oneRealOrbit_unique
#print axioms DKSW.OneRealPlace.oneRealIndexEquiv
#print axioms DKSW.OneRealPlace.markedArchPlace_oneRealOrbit
#print axioms DKSW.OneRealPlace.range_localizedResidualCoefficient_ray
#print axioms DKSW.OneRealPlace.oneRealResidualNablaEquiv
#print axioms DKSW.OneRealPlace.fitt_oneRealNative_eq_fitt_oneRealFundamental
#print axioms DKSW.OneRealPlace.fitt_baseChange_oneRealNative_eq_fitt_oneRealFundamental

end OneReal

end DKSW.OneRealPlace
