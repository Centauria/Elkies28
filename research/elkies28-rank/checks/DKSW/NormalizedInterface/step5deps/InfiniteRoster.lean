import OneRealPlaceReindex
import New.Congruences.FirstOrder.RitterWeissArchJoinLayer
import New.Congruences.FirstOrder.RitterWeissFiniteJoin

/-!
# The full infinite roster with no finite places marked

The archimedean induction needs a marked orbit at every intermediate stage,
not specifically a finite one. Carrying an initial orbit through the
induction removes the unnecessary finite-place hypothesis. With the empty
finite set and one initial real fibre this reaches the actual one-real
Ritter--Weiss module, rather than merely the one-fibre cone which still has
finite places marked.
-/

noncomputable section

namespace DKSW.OneRealPlace

open CategoryTheory IsDedekindDomain NumberField LinearMap
open New New.OddPart New.OddPart.RitterWeiss New.OddPart.RitterWeiss.Tate
open scoped MonoidAlgebra TensorProduct NumberField.AdeleRing Pointwise
  New.OddPart.RitterWeiss.Tate.DiscreteCoefficients

section InfiniteRoster

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] [IsGalois F K] [IsTotallyComplex K]

variable (B : Finset (FinPlace K))
  (base : B ⊕ (Finset.univ : Finset (InfinitePlace K))) (T : Set (FinPlace K))
  (hB : ∀ (g : K ≃ₐ[F] K) v, v ∈ B → g • v ∈ B)
  (hT : ∀ (g : K ≃ₐ[F] K) v, v ∈ T → g • v ∈ T)

private local instance markedStabilizerFintype (v : RWPlace K) :
    Fintype (MulAction.stabilizer (K ≃ₐ[F] K) v) := Fintype.ofFinite _

private abbrev markedUpper (A : Finset (InfinitePlace K))
    (j : exceptionalOrbits (F := F) B A) :=
  let w := markedArchPlace B base A j
  (Rep.ind (MulAction.stabilizer (K ≃ₐ[F] K) w).subtype
    (Rep.of (action (localFundamentalCocycle F w)))).ρ.asModule

private abbrev markedLower (A : Finset (InfinitePlace K))
    (j : exceptionalOrbits (F := F) B A) :=
  let w := markedArchPlace B base A j
  (Rep.ind (MulAction.stabilizer (K ≃ₐ[F] K) w).subtype
    (Rep.of (Representation.leftRegular ℤ (MulAction.stabilizer (K ≃ₐ[F] K) w)))).ρ.asModule

private local instance markedUpperAdd (A : Finset (InfinitePlace K))
    (j : exceptionalOrbits (F := F) B A) : AddCommGroup (markedUpper B base A j) := inferInstance
private local instance markedUpperModule (A : Finset (InfinitePlace K))
    (j : exceptionalOrbits (F := F) B A) : Module ℤ[K ≃ₐ[F] K] (markedUpper B base A j) :=
  inferInstance
private local instance markedLowerAdd (A : Finset (InfinitePlace K))
    (j : exceptionalOrbits (F := F) B A) : AddCommGroup (markedLower B base A j) := inferInstance
private local instance markedLowerModule (A : Finset (InfinitePlace K))
    (j : exceptionalOrbits (F := F) B A) : Module ℤ[K ≃ₐ[F] K] (markedLower B base A j) :=
  inferInstance

/-- The archimedean Fitting-product induction carries any initially marked
orbit. Unlike `fitt_markedArchSquare_archUnion`, no finite place is needed:
the included image of the initial orbit is available at every later stage. -/
theorem fitt_markedArchSquare_archUnion_of_initialOrbit
    (hcomm : ∀ x y : K ≃ₐ[F] K, x * y = y * x) (c : K ≃ₐ[F] K)
    (hc : ∀ w : InfinitePlace K,
      MulAction.stabilizer (K ≃ₐ[F] K) (Sum.inr w : RWPlace K) = Subgroup.zpowers c)
    (vs : List (InfinitePlace K)) :
    ∀ (A : Finset (InfinitePlace K))
      (hA : ∀ (g : K ≃ₐ[F] K) v, v ∈ A → g • v ∈ A),
      FibersDisjoint F A vs →
      (j : exceptionalOrbits (F := F) B A) →
      Module.Finite ℤ (Nabla (markedArchSquare B base (archUnion F A vs) T hB
        (archUnion_stable vs A hA) hT)) →
      letI : CommGroup (K ≃ₐ[F] K) :=
        { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm }
      ∀ [Module.Finite ℤ[K ≃ₐ[F] K] (Nabla (markedArchSquare B base A T hB hA hT))]
        [Module.Finite ℤ[K ≃ₐ[F] K] (Nabla (markedArchSquare B base (archUnion F A vs) T hB
          (archUnion_stable vs A hA) hT))],
        New.Selmer.fitt ℤ[K ≃ₐ[F] K] (Nabla (markedArchSquare B base (archUnion F A vs) T hB
            (archUnion_stable vs A hA) hT)) =
          New.Selmer.fitt ℤ[K ≃ₐ[F] K] (Nabla (markedArchSquare B base A T hB hA hT)) *
            Ideal.span {MonoidAlgebra.of ℤ (K ≃ₐ[F] K) c - 1} ^ vs.length := by
  induction vs with
  | nil =>
      intro A hA _ _ _ i₁ i₂
      let : CommGroup (K ≃ₐ[F] K) :=
        { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm }
      refine Eq.trans ?_ (congrArg (fun J ↦ New.Selmer.fitt ℤ[K ≃ₐ[F] K]
        (Nabla (markedArchSquare B base A T hB hA hT)) * J)
        (pow_zero (Ideal.span {MonoidAlgebra.of ℤ (K ≃ₐ[F] K) c - 1})).symm)
      exact (mul_one _).symm
  | cons v vs ih =>
      intro A hA hd j hfin i₁ i₂
      let : CommGroup (K ≃ₐ[F] K) :=
        { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm }
      have hfinA' : Module.Finite ℤ (Nabla (markedArchSquare B base (A ∪ archFiber F v) T hB
          (archFiber_union_stable A hA v) hT)) :=
        finite_markedArchSquare_of_archUnion B base T hB hT hcomm vs (A ∪ archFiber F v)
          (archFiber_union_stable A hA v) hd.2 hfin
      have i' : Module.Finite ℤ[K ≃ₐ[F] K] (Nabla (markedArchSquare B base (A ∪ archFiber F v) T
          hB (archFiber_union_stable A hA v) hT)) :=
        Module.Finite.of_restrictScalars_finite ℤ _ _
      obtain ⟨t, ht⟩ := exists_smul_eq_markedArchPlace_moved (F := F) B base A v
      have hc' : MulAction.stabilizer (K ≃ₐ[F] K)
          (markedArchPlace (F := F) B base (A ∪ archFiber F v) (movedArchOrbit B A v)) =
            Subgroup.zpowers c := by
        rw [← ht]
        exact hc (t • v)
      have h1 := @fitt_markedArchSquare_union_archFiber F K _ _ _ _ _ _ _ B base A T hB hA hT v
        hd.1 hcomm c hc' j i₁ i'
      let j' : exceptionalOrbits (F := F) B (A ∪ archFiber F v) :=
        includeArchOrbit B Finset.subset_union_left j
      have h2 := @ih (A ∪ archFiber F v) (archFiber_union_stable A hA v) hd.2 j' hfin i' i₂
      rw [List.length_cons, pow_succ', ← mul_assoc, ← h1]
      exact h2

/-- From all infinite places to one real fibre, with the finite roster empty.
The distinguished real orbit replaces the finite marked orbit required by the
older all-real induction. -/
theorem fitt_emptyFinite_markedArchSquare_univ
    (w : InfinitePlace K)
    (base : (∅ : Finset (FinPlace K)) ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (T : Set (FinPlace K))
    (hT : ∀ (g : K ≃ₐ[F] K) v, v ∈ T → g • v ∈ T)
    (hcomm : ∀ x y : K ≃ₐ[F] K, x * y = y * x) (c : K ≃ₐ[F] K)
    (hc : ∀ v : InfinitePlace K,
      MulAction.stabilizer (K ≃ₐ[F] K) (Sum.inr v : RWPlace K) = Subgroup.zpowers c)
    (hfin : Module.Finite ℤ (Nabla (markedArchSquare (∅ : Finset (FinPlace K)) base
      Finset.univ T (fun _ v hv ↦ False.elim (Finset.notMem_empty v hv))
      (fun _ _ _ ↦ Finset.mem_univ _) hT))) :
    letI : CommGroup (K ≃ₐ[F] K) :=
      { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm }
    ∀ [Module.Finite ℤ[K ≃ₐ[F] K] (Nabla (markedArchSquare (∅ : Finset (FinPlace K)) base
        (archFiber F w) T (fun _ v hv ↦ False.elim (Finset.notMem_empty v hv))
        (archFiber_stable w) hT))]
      [Module.Finite ℤ[K ≃ₐ[F] K] (Nabla (markedArchSquare (∅ : Finset (FinPlace K)) base
        Finset.univ T (fun _ v hv ↦ False.elim (Finset.notMem_empty v hv))
        (fun _ _ _ ↦ Finset.mem_univ _) hT))],
      New.Selmer.fitt ℤ[K ≃ₐ[F] K] (Nabla (markedArchSquare (∅ : Finset (FinPlace K)) base
        Finset.univ T (fun _ v hv ↦ False.elim (Finset.notMem_empty v hv))
        (fun _ _ _ ↦ Finset.mem_univ _) hT)) =
        New.Selmer.fitt ℤ[K ≃ₐ[F] K] (Nabla (markedArchSquare (∅ : Finset (FinPlace K)) base
          (archFiber F w) T (fun _ v hv ↦ False.elim (Finset.notMem_empty v hv))
          (archFiber_stable w) hT)) *
          Ideal.span {MonoidAlgebra.of ℤ (K ≃ₐ[F] K) c - 1} ^
            (Fintype.card (InfinitePlace F) - 1) := by
  intro i₁ i₂
  let : CommGroup (K ≃ₐ[F] K) :=
    { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm }
  have hA : ∀ v ∈ archFiber F w, archFiber F v ⊆ archFiber F w := by
    intro v hv
    exact archFiber_subset_of_mem hv
  obtain ⟨vs, hd, hu⟩ := exists_fiber_list (F := F) _ (archFiber F w) rfl hA
  have hfinTop : Module.Finite ℤ (Nabla (markedArchSquare (∅ : Finset (FinPlace K)) base
      (archUnion F (archFiber F w) vs) T (fun _ v hv ↦ False.elim (Finset.notMem_empty v hv))
      (archUnion_stable vs (archFiber F w) (archFiber_stable w)) hT)) :=
    finite_markedArchSquare_congr (∅ : Finset (FinPlace K)) base T
      (fun _ v hv ↦ False.elim (Finset.notMem_empty v hv)) hT hu.symm
      (fun _ _ _ ↦ Finset.mem_univ _)
      (archUnion_stable vs (archFiber F w) (archFiber_stable w)) hfin
  have hd0 : FibersDisjoint F (∅ : Finset (InfinitePlace K)) (w :: vs) := by
    refine ⟨Finset.disjoint_empty_left _, ?_⟩
    simpa only [Finset.empty_union] using hd
  have hu0 : archUnion F (∅ : Finset (InfinitePlace K)) (w :: vs) = Finset.univ := by
    simpa only [archUnion, Finset.empty_union] using hu
  have hlen := length_eq_card_of_archUnion_eq_univ (F := F) (w :: vs) hd0 hu0
  have hlen' : vs.length = Fintype.card (InfinitePlace F) - 1 := by
    simp only [List.length_cons] at hlen
    omega
  letI : Module.Finite ℤ[K ≃ₐ[F] K]
      (Nabla (markedArchSquare (∅ : Finset (FinPlace K)) base
        (archUnion F (archFiber F w) vs) T (fun _ v hv ↦ False.elim (Finset.notMem_empty v hv))
        (archUnion_stable vs (archFiber F w) (archFiber_stable w)) hT)) :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  have key := fitt_markedArchSquare_archUnion_of_initialOrbit
    (∅ : Finset (FinPlace K)) base T (fun _ v hv ↦ False.elim (Finset.notMem_empty v hv)) hT
    hcomm c hc vs (archFiber F w) (archFiber_stable w) hd (oneRealOrbit w) hfinTop
  have htop : New.Selmer.fitt ℤ[K ≃ₐ[F] K]
      (Nabla (markedArchSquare (∅ : Finset (FinPlace K)) base Finset.univ T
        (fun _ v hv ↦ False.elim (Finset.notMem_empty v hv)) (fun _ _ _ ↦ Finset.mem_univ _) hT)) =
      New.Selmer.fitt ℤ[K ≃ₐ[F] K]
      (Nabla (markedArchSquare (∅ : Finset (FinPlace K)) base (archUnion F (archFiber F w) vs) T
        (fun _ v hv ↦ False.elim (Finset.notMem_empty v hv))
        (archUnion_stable vs (archFiber F w) (archFiber_stable w)) hT)) :=
    fitt_markedArchSquare_congr (∅ : Finset (FinPlace K)) base T
      (fun _ v hv ↦ False.elim (Finset.notMem_empty v hv)) hT hcomm hu.symm
      (fun _ _ _ ↦ Finset.mem_univ _)
      (archUnion_stable vs (archFiber F w) (archFiber_stable w))
  rw [htop, key, hlen']

end InfiniteRoster

#print axioms DKSW.OneRealPlace.fitt_markedArchSquare_archUnion_of_initialOrbit
#print axioms DKSW.OneRealPlace.fitt_emptyFinite_markedArchSquare_univ

end DKSW.OneRealPlace
