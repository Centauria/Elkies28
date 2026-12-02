import New.Congruences.BrumerStark.LayerGroupRingIndex

/-! Definitional typeclass instances for the induced local terms of the
canonical marked Tate squares.  The corresponding instances in
`LayerGroupRingIndex` are private to that implementation file. -/

noncomputable section

open IsDedekindDomain NumberField Set Subgroup Units QuotientGroup
open scoped Classical Pointwise MonoidAlgebra TensorProduct
  New.OddPart.RitterWeiss.Tate.DiscreteCoefficients

namespace New.BrumerStark

open LinearMap TensorProduct New.OddPart.RitterWeiss New.OddPart.RitterWeiss.Tate
open scoped DiscreteCoefficients

abbrev selectedLgrUpper {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {B D : Finset (New.FinPlace K)}
    (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :=
  let w := markedFinitePlace (F := F) A base h j
  (Rep.ind (MulAction.stabilizer (K ≃ₐ[F] K) w).subtype
    (Rep.of (action (localFundamentalCocycle F w)))).ρ.asModule

abbrev selectedLgrLower {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {B D : Finset (New.FinPlace K)}
    (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :=
  let w := markedFinitePlace (F := F) A base h j
  (Rep.ind (MulAction.stabilizer (K ≃ₐ[F] K) w).subtype
    (Rep.of (Representation.leftRegular ℤ (MulAction.stabilizer (K ≃ₐ[F] K) w)))).ρ.asModule

instance selectedLgrUpperAdd {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {B D : Finset (New.FinPlace K)}
    (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :
    AddCommGroup (selectedLgrUpper (F := F) A base h j) := inferInstance

instance selectedLgrUpperModule {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {B D : Finset (New.FinPlace K)}
    (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :
    Module ℤ[K ≃ₐ[F] K] (selectedLgrUpper (F := F) A base h j) := inferInstance

instance selectedLgrLowerAdd {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {B D : Finset (New.FinPlace K)}
    (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :
    AddCommGroup (selectedLgrLower (F := F) A base h j) := inferInstance

instance selectedLgrLowerModule {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {B D : Finset (New.FinPlace K)}
    (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :
    Module ℤ[K ≃ₐ[F] K] (selectedLgrLower (F := F) A base h j) := inferInstance

abbrev selectedLgrArchUpper {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] (B : Finset (New.FinPlace K))
    (base : B ⊕ (Finset.univ : Finset (InfinitePlace K))) (A : Finset (InfinitePlace K))
    (j : exceptionalOrbits (F := F) B A) :=
  let w := markedArchPlace (F := F) B base A j
  (Rep.ind (MulAction.stabilizer (K ≃ₐ[F] K) w).subtype
    (Rep.of (action (localFundamentalCocycle F w)))).ρ.asModule

abbrev selectedLgrArchLower {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] (B : Finset (New.FinPlace K))
    (base : B ⊕ (Finset.univ : Finset (InfinitePlace K))) (A : Finset (InfinitePlace K))
    (j : exceptionalOrbits (F := F) B A) :=
  let w := markedArchPlace (F := F) B base A j
  (Rep.ind (MulAction.stabilizer (K ≃ₐ[F] K) w).subtype
    (Rep.of (Representation.leftRegular ℤ (MulAction.stabilizer (K ≃ₐ[F] K) w)))).ρ.asModule

instance selectedLgrArchUpperAdd {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] (B : Finset (New.FinPlace K))
    (base : B ⊕ (Finset.univ : Finset (InfinitePlace K))) (A : Finset (InfinitePlace K))
    (j : exceptionalOrbits (F := F) B A) :
    AddCommGroup (selectedLgrArchUpper (F := F) B base A j) := inferInstance

instance selectedLgrArchUpperModule {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] (B : Finset (New.FinPlace K))
    (base : B ⊕ (Finset.univ : Finset (InfinitePlace K))) (A : Finset (InfinitePlace K))
    (j : exceptionalOrbits (F := F) B A) :
    Module ℤ[K ≃ₐ[F] K] (selectedLgrArchUpper (F := F) B base A j) := inferInstance

instance selectedLgrArchLowerAdd {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] (B : Finset (New.FinPlace K))
    (base : B ⊕ (Finset.univ : Finset (InfinitePlace K))) (A : Finset (InfinitePlace K))
    (j : exceptionalOrbits (F := F) B A) :
    AddCommGroup (selectedLgrArchLower (F := F) B base A j) := inferInstance

instance selectedLgrArchLowerModule {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] (B : Finset (New.FinPlace K))
    (base : B ⊕ (Finset.univ : Finset (InfinitePlace K))) (A : Finset (InfinitePlace K))
    (j : exceptionalOrbits (F := F) B A) :
    Module ℤ[K ≃ₐ[F] K] (selectedLgrArchLower (F := F) B base A j) := inferInstance

end New.BrumerStark
