import InfiniteRoster

noncomputable section

namespace DKSW.OneRealPlace

open CategoryTheory IsDedekindDomain NumberField LinearMap
open New New.OddPart New.OddPart.RitterWeiss New.OddPart.RitterWeiss.Tate
open scoped MonoidAlgebra TensorProduct NumberField.AdeleRing Pointwise
  New.OddPart.RitterWeiss.Tate.DiscreteCoefficients

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [IsGalois F K] [IsTotallyComplex K]

/-- Induced upper local module, with its decomposition-group enumeration made
explicit in the type. -/
abbrev placeUpper (v : RWPlace K) [Fintype (MulAction.stabilizer (K ≃ₐ[F] K) v)] :=
  (Rep.ind (MulAction.stabilizer (K ≃ₐ[F] K) v).subtype
    (Rep.of (action (localFundamentalCocycle F v)))).ρ.asModule

/-- Induced lower local module, similarly with explicit finite enumeration. -/
abbrev placeLower (v : RWPlace K) [Fintype (MulAction.stabilizer (K ≃ₐ[F] K) v)] :=
  (Rep.ind (MulAction.stabilizer (K ≃ₐ[F] K) v).subtype
    (Rep.of (Representation.leftRegular ℤ (MulAction.stabilizer (K ≃ₐ[F] K) v)))).ρ.asModule

instance placeUpperAdd (v : RWPlace K)
    [Fintype (MulAction.stabilizer (K ≃ₐ[F] K) v)] : AddCommGroup (placeUpper (F := F) v) :=
  inferInstance
instance placeUpperModule (v : RWPlace K)
    [Fintype (MulAction.stabilizer (K ≃ₐ[F] K) v)] :
    Module ℤ[K ≃ₐ[F] K] (placeUpper (F := F) v) := inferInstance
instance placeLowerAdd (v : RWPlace K)
    [Fintype (MulAction.stabilizer (K ≃ₐ[F] K) v)] : AddCommGroup (placeLower (F := F) v) :=
  inferInstance
instance placeLowerModule (v : RWPlace K)
    [Fintype (MulAction.stabilizer (K ≃ₐ[F] K) v)] :
    Module ℤ[K ≃ₐ[F] K] (placeLower (F := F) v) := inferInstance

/-- The upper induced local module transported along equality of the place and
of the two finite enumerations. -/
def placeUpperLinearEquiv {v₀ v₁ : RWPlace K}
    [i₀ : Fintype (MulAction.stabilizer (K ≃ₐ[F] K) v₀)]
    [i₁ : Fintype (MulAction.stabilizer (K ≃ₐ[F] K) v₁)] (h : v₀ = v₁) :
    placeUpper (F := F) v₀ ≃ₗ[ℤ[K ≃ₐ[F] K]] placeUpper (F := F) v₁ := by
  subst v₁
  have hi : i₀ = i₁ := Subsingleton.elim _ _
  subst i₁
  exact LinearEquiv.refl _ _

/-- The same transport on lower induced local modules. -/
def placeLowerLinearEquiv {v₀ v₁ : RWPlace K}
    [i₀ : Fintype (MulAction.stabilizer (K ≃ₐ[F] K) v₀)]
    [i₁ : Fintype (MulAction.stabilizer (K ≃ₐ[F] K) v₁)] (h : v₀ = v₁) :
    placeLower (F := F) v₀ ≃ₗ[ℤ[K ≃ₐ[F] K]] placeLower (F := F) v₁ := by
  subst v₁
  have hi : i₀ = i₁ := Subsingleton.elim _ _
  subst i₁
  exact LinearEquiv.refl _ _

/-- The componentwise place transports commute with the local differential. -/
theorem placeLowerLinearEquiv_loc {v₀ v₁ : RWPlace K}
    [i₀ : Fintype (MulAction.stabilizer (K ≃ₐ[F] K) v₀)]
    [i₁ : Fintype (MulAction.stabilizer (K ≃ₐ[F] K) v₁)] (h : v₀ = v₁)
    (x : placeUpper (F := F) v₀) :
    placeLowerLinearEquiv h
      ((inducedTateSquare (localFundamentalCocycle F v₀) (globalFundamentalCocycle F K)
        (Tate.subgroupIncl (MulAction.stabilizer (K ≃ₐ[F] K) v₀))
        (placeIntertwiner (F := F) v₀)
        (compatible_localFundamentalCocycle_globalFundamentalCocycle F v₀)).loc x) =
      (inducedTateSquare (localFundamentalCocycle F v₁) (globalFundamentalCocycle F K)
        (Tate.subgroupIncl (MulAction.stabilizer (K ≃ₐ[F] K) v₁))
        (placeIntertwiner (F := F) v₁)
        (compatible_localFundamentalCocycle_globalFundamentalCocycle F v₁)).loc
        (placeUpperLinearEquiv h x) := by
  subst v₁
  have hi : i₀ = i₁ := Subsingleton.elim _ _
  subst i₁
  rfl

/-- The upper transport commutes with the local-to-global coefficient map. -/
theorem placeUpperLinearEquiv_v {v₀ v₁ : RWPlace K}
    [i₀ : Fintype (MulAction.stabilizer (K ≃ₐ[F] K) v₀)]
    [i₁ : Fintype (MulAction.stabilizer (K ≃ₐ[F] K) v₁)] (h : v₀ = v₁)
    (x : placeUpper (F := F) v₀) :
    (inducedTateSquare (localFundamentalCocycle F v₁) (globalFundamentalCocycle F K)
        (Tate.subgroupIncl (MulAction.stabilizer (K ≃ₐ[F] K) v₁))
        (placeIntertwiner (F := F) v₁)
        (compatible_localFundamentalCocycle_globalFundamentalCocycle F v₁)).v
        (placeUpperLinearEquiv h x) =
      (inducedTateSquare (localFundamentalCocycle F v₀) (globalFundamentalCocycle F K)
        (Tate.subgroupIncl (MulAction.stabilizer (K ≃ₐ[F] K) v₀))
        (placeIntertwiner (F := F) v₀)
        (compatible_localFundamentalCocycle_globalFundamentalCocycle F v₀)).v x := by
  subst v₁
  have hi : i₀ = i₁ := Subsingleton.elim _ _
  subst i₁
  rfl

/-- The lower transport commutes with the local-to-global comparison. -/
theorem placeLowerLinearEquiv_b {v₀ v₁ : RWPlace K}
    [i₀ : Fintype (MulAction.stabilizer (K ≃ₐ[F] K) v₀)]
    [i₁ : Fintype (MulAction.stabilizer (K ≃ₐ[F] K) v₁)] (h : v₀ = v₁)
    (x : placeLower (F := F) v₀) :
    (inducedTateSquare (localFundamentalCocycle F v₁) (globalFundamentalCocycle F K)
        (Tate.subgroupIncl (MulAction.stabilizer (K ≃ₐ[F] K) v₁))
        (placeIntertwiner (F := F) v₁)
        (compatible_localFundamentalCocycle_globalFundamentalCocycle F v₁)).b
        (placeLowerLinearEquiv h x) =
      (inducedTateSquare (localFundamentalCocycle F v₀) (globalFundamentalCocycle F K)
        (Tate.subgroupIncl (MulAction.stabilizer (K ≃ₐ[F] K) v₀))
        (placeIntertwiner (F := F) v₀)
        (compatible_localFundamentalCocycle_globalFundamentalCocycle F v₀)).b x := by
  subst v₁
  have hi : i₀ = i₁ := Subsingleton.elim _ _
  subst i₁
  rfl

/-- Pointwise equal local places give a genuine group-ring-linear equivalence
of assembled local-global cones. The proof constructs the local Tate-square
map componentwise, so dependent finite-enumeration instances are transported
locally rather than rewritten across the whole module type. -/
def localGlobalNablaPlaceEquiv {J : Type} [Fintype J]
    (W₀ W₁ : J → RWPlace K)
    [∀ j, Fintype (MulAction.stabilizer (K ≃ₐ[F] K) (W₀ j))]
    [∀ j, Fintype (MulAction.stabilizer (K ≃ₐ[F] K) (W₁ j))]
    (hW : ∀ j, W₀ j = W₁ j)
    {U : Type} [AddCommGroup U] [Module ℤ[K ≃ₐ[F] K] U]
    (u : U →ₗ[ℤ[K ≃ₐ[F] K]] (galoisClassRep F K).asModule) :
    Nabla (localGlobalSquare (globalFundamentalCocycle F K)
      (fun j ↦ MulAction.stabilizer (K ≃ₐ[F] K) (W₀ j))
      (fun j ↦ localFundamentalCocycle F (W₀ j))
      (fun j ↦ placeIntertwiner (F := F) (W₀ j))
      (fun j ↦ compatible_localFundamentalCocycle_globalFundamentalCocycle F (W₀ j)) u) ≃ₗ[ℤ[K ≃ₐ[F] K]]
    Nabla (localGlobalSquare (globalFundamentalCocycle F K)
      (fun j ↦ MulAction.stabilizer (K ≃ₐ[F] K) (W₁ j))
      (fun j ↦ localFundamentalCocycle F (W₁ j))
      (fun j ↦ placeIntertwiner (F := F) (W₁ j))
      (fun j ↦ compatible_localFundamentalCocycle_globalFundamentalCocycle F (W₁ j)) u) := by
  let Q₀ := fun j ↦ inducedTateSquare (localFundamentalCocycle F (W₀ j))
    (globalFundamentalCocycle F K) (Tate.subgroupIncl (MulAction.stabilizer (K ≃ₐ[F] K) (W₀ j)))
    (placeIntertwiner (F := F) (W₀ j))
    (compatible_localFundamentalCocycle_globalFundamentalCocycle F (W₀ j))
  let Q₁ := fun j ↦ inducedTateSquare (localFundamentalCocycle F (W₁ j))
    (globalFundamentalCocycle F K) (Tate.subgroupIncl (MulAction.stabilizer (K ≃ₐ[F] K) (W₁ j)))
    (placeIntertwiner (F := F) (W₁ j))
    (compatible_localFundamentalCocycle_globalFundamentalCocycle F (W₁ j))
  let eU : ((j : J) → placeUpper (F := F) (W₀ j)) ≃ₗ[ℤ[K ≃ₐ[F] K]]
      ((j : J) → placeUpper (F := F) (W₁ j)) :=
    LinearEquiv.piCongrRight fun j ↦ placeUpperLinearEquiv (hW j)
  let eL : ((j : J) → placeLower (F := F) (W₀ j)) ≃ₗ[ℤ[K ≃ₐ[F] K]]
      ((j : J) → placeLower (F := F) (W₁ j)) :=
    LinearEquiv.piCongrRight fun j ↦ placeLowerLinearEquiv (hW j)
  let P₀ := localGlobalSquare (globalFundamentalCocycle F K)
    (fun j ↦ MulAction.stabilizer (K ≃ₐ[F] K) (W₀ j))
    (fun j ↦ localFundamentalCocycle F (W₀ j))
    (fun j ↦ placeIntertwiner (F := F) (W₀ j))
    (fun j ↦ compatible_localFundamentalCocycle_globalFundamentalCocycle F (W₀ j)) u
  let P₁ := localGlobalSquare (globalFundamentalCocycle F K)
    (fun j ↦ MulAction.stabilizer (K ≃ₐ[F] K) (W₁ j))
    (fun j ↦ localFundamentalCocycle F (W₁ j))
    (fun j ↦ placeIntertwiner (F := F) (W₁ j))
    (fun j ↦ compatible_localFundamentalCocycle_globalFundamentalCocycle F (W₁ j)) u
  let f : LocalMap P₀ P₁ := {
    i₀ := LinearMap.id.prodMap (eU).toLinearMap
    i₁ := (eL).toLinearMap
    glob_eq _ := rfl
    loc_comm x := by
      funext j
      exact (placeLowerLinearEquiv_loc (hW j) (x.2 j)).symm
    v_comm x := by
      change (globalCoefficientEquiv (globalFundamentalCocycle F K)).toLinearMap (u x.1) +
          sumLocal (fun j ↦ (Q₁ j).v) (fun j ↦ placeUpperLinearEquiv (hW j) (x.2 j)) =
        (globalCoefficientEquiv (globalFundamentalCocycle F K)).toLinearMap (u x.1) +
          sumLocal (fun j ↦ (Q₀ j).v) x.2
      congr 1
      rw [sumLocal_apply, sumLocal_apply]
      exact Finset.sum_congr rfl fun j _ ↦ placeUpperLinearEquiv_v (hW j) (x.2 j)
    b_comm y := by
      change sumLocal (fun j ↦ (Q₁ j).b) (fun j ↦ placeLowerLinearEquiv (hW j) (y j)) =
        sumLocal (fun j ↦ (Q₀ j).b) y
      rw [sumLocal_apply, sumLocal_apply]
      exact Finset.sum_congr rfl fun j _ ↦ placeLowerLinearEquiv_b (hW j) (y j) }
  exact nablaEquivOfBijective f
    (fun x ↦ ⟨(x.1, (eU).symm x.2), Prod.ext rfl ((eU).apply_symm_apply x.2)⟩)
    (eL).bijective

#print axioms DKSW.OneRealPlace.localGlobalNablaPlaceEquiv
#print axioms DKSW.OneRealPlace.placeUpperLinearEquiv
#print axioms DKSW.OneRealPlace.placeLowerLinearEquiv
#print axioms DKSW.OneRealPlace.placeLowerLinearEquiv_loc
#print axioms DKSW.OneRealPlace.placeUpperLinearEquiv_v
#print axioms DKSW.OneRealPlace.placeLowerLinearEquiv_b

end DKSW.OneRealPlace
