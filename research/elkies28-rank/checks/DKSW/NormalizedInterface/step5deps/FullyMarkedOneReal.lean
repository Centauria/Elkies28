import PlaceTransport

/-! # Exact canonical reindexing of the empty-finite one-real cone -/

noncomputable section

namespace DKSW.OneRealPlace

open CategoryTheory IsDedekindDomain NumberField LinearMap
open New New.OddPart New.OddPart.RitterWeiss New.OddPart.RitterWeiss.Tate
open scoped MonoidAlgebra TensorProduct NumberField.AdeleRing Pointwise
  New.OddPart.RitterWeiss.Tate.DiscreteCoefficients

section CanonicalOneReal

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [IsGalois F K] [IsTotallyComplex K]

private local instance canonicalStabilizerFintype (v : RWPlace K) :
    Fintype (MulAction.stabilizer (K ≃ₐ[F] K) v) := Fintype.ofFinite _

private abbrev canonicalUpper {J : Type} (W : J → RWPlace K) (j : J) :=
  (Rep.ind (MulAction.stabilizer (K ≃ₐ[F] K) (W j)).subtype
    (Rep.of (action (localFundamentalCocycle F (W j))))).ρ.asModule

private abbrev canonicalLower {J : Type} (W : J → RWPlace K) (j : J) :=
  (Rep.ind (MulAction.stabilizer (K ≃ₐ[F] K) (W j)).subtype
    (Rep.of (Representation.leftRegular ℤ
      (MulAction.stabilizer (K ≃ₐ[F] K) (W j))))).ρ.asModule

private local instance canonicalUpperAdd {J : Type} (W : J → RWPlace K) (j : J) :
    AddCommGroup (canonicalUpper (F := F) W j) := inferInstance
private local instance canonicalUpperModule {J : Type} (W : J → RWPlace K) (j : J) :
    Module ℤ[K ≃ₐ[F] K] (canonicalUpper (F := F) W j) := inferInstance
private local instance canonicalLowerAdd {J : Type} (W : J → RWPlace K) (j : J) :
    AddCommGroup (canonicalLower (F := F) W j) := inferInstance
private local instance canonicalLowerModule {J : Type} (W : J → RWPlace K) (j : J) :
    Module ℤ[K ≃ₐ[F] K] (canonicalLower (F := F) W j) := inferInstance

/-- The one-real marked-roster cone is literally reindexed to the genuine
unit-indexed local-global square, before R54's residual replacement. -/
def oneRealMarkedNablaEquiv (w : InfinitePlace K) (q : FinPlace F) :
    Nabla (markedArchSquare (∅ : Finset (FinPlace K)) (oneRealBase w) (archFiber F w)
      (finiteSmoothing K q) (fun _ v hv ↦ False.elim (Finset.notMem_empty v hv))
      (archFiber_stable w) (finiteSmoothing_stable q)) ≃ₗ[ℤ[K ≃ₐ[F] K]]
      Nabla (oneRealNativeSquare w q) := by
  let W : exceptionalOrbits (F := F) (∅ : Finset (FinPlace K)) (archFiber F w) → RWPlace K :=
    fun j ↦ markedArchPlace (F := F) (∅ : Finset (FinPlace K)) (oneRealBase w) (archFiber F w) j
  have hW : ∀ j, W j = (Sum.inr w : RWPlace K) := by
    intro j
    change markedArchPlace (F := F) (∅ : Finset (FinPlace K)) (oneRealBase w) (archFiber F w) j = _
    rw [oneRealOrbit_unique w j]
    exact markedArchPlace_oneRealOrbit w
  let ePlace := localGlobalNablaPlaceEquiv W (fun _ ↦ (Sum.inr w : RWPlace K)) hW
    (localizedResidualCoefficient (∅ : Finset (FinPlace K)) (archFiber F w)
      (finiteSmoothing K q) (fun _ v hv ↦ False.elim (Finset.notMem_empty v hv))
      (archFiber_stable w) (finiteSmoothing_stable q)
      (fun v _ ↦ IsTotallyComplex.isComplex v))
  let eRoster := localGlobalNablaReindexEquiv (globalFundamentalCocycle F K)
    (oneRealIndexEquiv w)
    (fun _ : exceptionalOrbits (F := F) (∅ : Finset (FinPlace K)) (archFiber F w) ↦
      archDecomposition F w)
    (fun _ : exceptionalOrbits (F := F) (∅ : Finset (FinPlace K)) (archFiber F w) ↦
      localFundamentalCocycle F (Sum.inr w : RWPlace K))
    (fun _ : exceptionalOrbits (F := F) (∅ : Finset (FinPlace K)) (archFiber F w) ↦
      placeIntertwiner (F := F) (Sum.inr w : RWPlace K))
    (fun _ : exceptionalOrbits (F := F) (∅ : Finset (FinPlace K)) (archFiber F w) ↦
      compatible_localFundamentalCocycle_globalFundamentalCocycle F (Sum.inr w : RWPlace K))
    (localizedResidualCoefficient (∅ : Finset (FinPlace K)) (archFiber F w)
      (finiteSmoothing K q) (fun _ v hv ↦ False.elim (Finset.notMem_empty v hv))
      (archFiber_stable w) (finiteSmoothing_stable q)
      (fun v _ ↦ IsTotallyComplex.isComplex v))
  exact ePlace.trans eRoster.symm

/-- From the actual marked one-real roster to R32's exact fundamental-cocycle
square: first reindex/transport the local places, then apply R54's residual
replacement on the same arithmetic units. -/
def oneRealMarkedFundamentalNablaEquiv (w : InfinitePlace K) (q : FinPlace F) :
    Nabla (markedArchSquare (∅ : Finset (FinPlace K)) (oneRealBase w) (archFiber F w)
      (finiteSmoothing K q) (fun _ v hv ↦ False.elim (Finset.notMem_empty v hv))
      (archFiber_stable w) (finiteSmoothing_stable q)) ≃ₗ[ℤ[K ≃ₐ[F] K]]
      Nabla (oneRealFundamentalSquare w q) :=
  (oneRealMarkedNablaEquiv w q).trans (oneRealResidualNablaEquiv w q)

/-- Fitting ideals on the genuine final R32 module, after arbitrary
commutative coefficient extension. -/
theorem fitt_baseChange_markedOneReal_eq_oneRealFundamental
    (hcomm : ∀ x y : K ≃ₐ[F] K, x * y = y * x)
    (w : InfinitePlace K) (q : FinPlace F) :
    letI : CommGroup (K ≃ₐ[F] K) :=
      { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm }
    ∀ {R' : Type} [CommRing R'] [Algebra ℤ[K ≃ₐ[F] K] R']
      [Module.Finite ℤ[K ≃ₐ[F] K] (Nabla (markedArchSquare (∅ : Finset (FinPlace K))
        (oneRealBase w) (archFiber F w) (finiteSmoothing K q)
        (fun _ v hv ↦ False.elim (Finset.notMem_empty v hv))
        (archFiber_stable w) (finiteSmoothing_stable q)))]
      [Module.Finite ℤ[K ≃ₐ[F] K] (Nabla (oneRealFundamentalSquare w q))]
      [Module.Finite R' (R' ⊗[ℤ[K ≃ₐ[F] K]] Nabla (markedArchSquare
        (∅ : Finset (FinPlace K)) (oneRealBase w) (archFiber F w) (finiteSmoothing K q)
        (fun _ v hv ↦ False.elim (Finset.notMem_empty v hv))
        (archFiber_stable w) (finiteSmoothing_stable q)))]
      [Module.Finite R' (R' ⊗[ℤ[K ≃ₐ[F] K]] Nabla (oneRealFundamentalSquare w q))],
      New.Selmer.fitt R' (R' ⊗[ℤ[K ≃ₐ[F] K]] Nabla (markedArchSquare
        (∅ : Finset (FinPlace K)) (oneRealBase w) (archFiber F w) (finiteSmoothing K q)
        (fun _ v hv ↦ False.elim (Finset.notMem_empty v hv))
        (archFiber_stable w) (finiteSmoothing_stable q))) =
        New.Selmer.fitt R' (R' ⊗[ℤ[K ≃ₐ[F] K]] Nabla (oneRealFundamentalSquare w q)) := by
  intro R' _ _ _ _ _ _
  let : CommGroup (K ≃ₐ[F] K) :=
    { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm }
  rw [New.Selmer.fitt_baseChange, New.Selmer.fitt_baseChange,
    New.Selmer.fitt_eq_of_linearEquiv (oneRealMarkedFundamentalNablaEquiv w q)]

end CanonicalOneReal

#print axioms DKSW.OneRealPlace.fitt_markedArchSquare_archUnion_of_initialOrbit
#print axioms DKSW.OneRealPlace.fitt_emptyFinite_markedArchSquare_univ
#print axioms DKSW.OneRealPlace.oneRealMarkedNablaEquiv
#print axioms DKSW.OneRealPlace.oneRealMarkedFundamentalNablaEquiv
#print axioms DKSW.OneRealPlace.fitt_baseChange_markedOneReal_eq_oneRealFundamental

end DKSW.OneRealPlace
