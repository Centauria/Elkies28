import SelmerOrbitDeletion
import New.Congruences.FirstOrder.RitterWeissMinusCoefficients
import Lib.General.Algebra.FittingIdealTensor

/-!
# Dyadic-minus base change of Euler-factor deletion

The finite-place deletion identity for Selmer modules is transported to the
actual dyadic-minus coefficient ring by Fitting-ideal base change. No
flatness, covariant-cone injectivity, or base-changed short exact sequence is
used. The contragredient factor `σ - 1` is also rewritten, exactly, in the
covariant inverse-Frobenius normalization `1 - σ⁻¹`.
-/

noncomputable section

namespace DKSW.SelmerDeletion

open scoped MonoidAlgebra TensorProduct
open CategoryTheory IsDedekindDomain NumberField New.BrumerStark
open New.OddPart.RitterWeiss.Tate

/-- In any commutative receiver, the contragredient and inverse-Frobenius
Euler factors generate the same ideal. The two explicit multipliers are the
images of `σ` and `σ⁻¹`; no cancellation is involved. -/
theorem span_sub_one_eq_span_one_sub_inv
    {G R' : Type} [CommGroup G] [CommRing R'] [Algebra ℤ[G] R'] (σ : G) :
    Ideal.span {algebraMap ℤ[G] R' (MonoidAlgebra.of ℤ G σ - 1)} =
      Ideal.span {1 - algebraMap ℤ[G] R' (MonoidAlgebra.of ℤ G σ⁻¹)} := by
  let x : R' := algebraMap ℤ[G] R' (MonoidAlgebra.of ℤ G σ)
  let y : R' := algebraMap ℤ[G] R' (MonoidAlgebra.of ℤ G σ⁻¹)
  have hxy : x * y = 1 := by
    dsimp [x, y]
    rw [← map_mul]
    simp [MonoidAlgebra.of_apply, ← MonoidAlgebra.one_def]
  have hx : x - 1 = x * (1 - y) := by
    rw [mul_sub, mul_one, hxy]
  have hy : 1 - y = y * (x - 1) := by
    rw [mul_sub, mul_one, mul_comm y x, hxy]
  rw [map_sub, map_one]
  change Ideal.span {x - 1} = Ideal.span {1 - y}
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem, hx]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rw [Ideal.span_singleton_le_iff_mem, hy]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

/-- The actual one-orbit Selmer Euler-factor identity after extension to any
commutative coefficient algebra, in particular to the dyadic-minus ring. -/
theorem fitt_baseChange_largeSel_eq_smallSel_mul_sub_one
    {H G R' : Type} [Field H] [NumberField H] [CommGroup G] [Fintype G]
    [MulSemiringAction G H] [CommRing R'] [Algebra ℤ[G] R']
    {S₀ S T : Set (HeightOneSpectrum (𝓞 H))} [StablePrimes G S₀] [StablePrimes G S]
    [StablePrimes G T] (h : S₀ ⊆ S) (v : ↥(S \ (S₀ ∪ T))) (σ : G)
    (hv : ∀ w : ↥(S \ (S₀ ∪ T)), ∃ g : G, g • v = w)
    (hstab : MulAction.stabilizer G v = Subgroup.zpowers σ)
    (hTfin : T.Finite)
    [Module.Finite ℤ[G] (selRep (H := H) (G := G) S T).asModule]
    [Module.Finite ℤ[G] (selRep (H := H) (G := G) S₀ T).asModule]
    [Module.Finite R' (R' ⊗[ℤ[G]] (selRep (H := H) (G := G) S T).asModule)]
    [Module.Finite R' (R' ⊗[ℤ[G]] (selRep (H := H) (G := G) S₀ T).asModule)]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (φ : ι → (selRep (H := H) (G := G) S₀ T).asModule)
    (hφ : Submodule.span ℤ[G] (Set.range φ) = ⊤) (A : Matrix ι ι ℤ[G])
    (hA : New.Selmer.relations ℤ[G] φ = Submodule.span ℤ[G] (Set.range fun j : ι ↦ A j)) :
    New.Selmer.fitt R' (R' ⊗[ℤ[G]] (selRep (H := H) (G := G) S T).asModule) =
      New.Selmer.fitt R' (R' ⊗[ℤ[G]] (selRep (H := H) (G := G) S₀ T).asModule) *
        Ideal.span {algebraMap ℤ[G] R' (MonoidAlgebra.of ℤ G σ - 1)} := by
  rw [New.Selmer.fitt_baseChange, New.Selmer.fitt_baseChange,
    fitt_largeSel_eq_smallSel_mul_sub_one h v σ hv hstab hTfin φ hφ A hA,
    Ideal.map_mul, Ideal.map_span, Set.image_singleton]

/-- The same actual Selmer identity with the inverse-Frobenius/sign convention
used on the covariant side. -/
theorem fitt_baseChange_largeSel_eq_smallSel_mul_one_sub_inv
    {H G R' : Type} [Field H] [NumberField H] [CommGroup G] [Fintype G]
    [MulSemiringAction G H] [CommRing R'] [Algebra ℤ[G] R']
    {S₀ S T : Set (HeightOneSpectrum (𝓞 H))} [StablePrimes G S₀] [StablePrimes G S]
    [StablePrimes G T] (h : S₀ ⊆ S) (v : ↥(S \ (S₀ ∪ T))) (σ : G)
    (hv : ∀ w : ↥(S \ (S₀ ∪ T)), ∃ g : G, g • v = w)
    (hstab : MulAction.stabilizer G v = Subgroup.zpowers σ)
    (hTfin : T.Finite)
    [Module.Finite ℤ[G] (selRep (H := H) (G := G) S T).asModule]
    [Module.Finite ℤ[G] (selRep (H := H) (G := G) S₀ T).asModule]
    [Module.Finite R' (R' ⊗[ℤ[G]] (selRep (H := H) (G := G) S T).asModule)]
    [Module.Finite R' (R' ⊗[ℤ[G]] (selRep (H := H) (G := G) S₀ T).asModule)]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (φ : ι → (selRep (H := H) (G := G) S₀ T).asModule)
    (hφ : Submodule.span ℤ[G] (Set.range φ) = ⊤) (A : Matrix ι ι ℤ[G])
    (hA : New.Selmer.relations ℤ[G] φ = Submodule.span ℤ[G] (Set.range fun j : ι ↦ A j)) :
    New.Selmer.fitt R' (R' ⊗[ℤ[G]] (selRep (H := H) (G := G) S T).asModule) =
      New.Selmer.fitt R' (R' ⊗[ℤ[G]] (selRep (H := H) (G := G) S₀ T).asModule) *
        Ideal.span {1 - algebraMap ℤ[G] R' (MonoidAlgebra.of ℤ G σ⁻¹)} := by
  rw [fitt_baseChange_largeSel_eq_smallSel_mul_sub_one h v σ hv hstab hTfin φ hφ A hA,
    span_sub_one_eq_span_one_sub_inv]

/-- Delete one orbit from a member already given after coefficient extension.
The member need not be the image of an integral Fitting member. -/
theorem exists_mem_fitt_baseChange_smallSel_of_mem_fitt_largeSel
    {H G R' : Type} [Field H] [NumberField H] [CommGroup G] [Fintype G]
    [MulSemiringAction G H] [CommRing R'] [Algebra ℤ[G] R']
    {S₀ S T : Set (HeightOneSpectrum (𝓞 H))} [StablePrimes G S₀] [StablePrimes G S]
    [StablePrimes G T] (h : S₀ ⊆ S) (v : ↥(S \ (S₀ ∪ T))) (σ : G)
    (hv : ∀ w : ↥(S \ (S₀ ∪ T)), ∃ g : G, g • v = w)
    (hstab : MulAction.stabilizer G v = Subgroup.zpowers σ)
    (hTfin : T.Finite)
    [Module.Finite ℤ[G] (selRep (H := H) (G := G) S T).asModule]
    [Module.Finite ℤ[G] (selRep (H := H) (G := G) S₀ T).asModule]
    [Module.Finite R' (R' ⊗[ℤ[G]] (selRep (H := H) (G := G) S T).asModule)]
    [Module.Finite R' (R' ⊗[ℤ[G]] (selRep (H := H) (G := G) S₀ T).asModule)]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (φ : ι → (selRep (H := H) (G := G) S₀ T).asModule)
    (hφ : Submodule.span ℤ[G] (Set.range φ) = ⊤) (A : Matrix ι ι ℤ[G])
    (hA : New.Selmer.relations ℤ[G] φ = Submodule.span ℤ[G] (Set.range fun j : ι ↦ A j))
    (θ : R')
    (hθ : θ ∈ New.Selmer.fitt R'
      (R' ⊗[ℤ[G]] (selRep (H := H) (G := G) S T).asModule)) :
    ∃ δ : R', δ ∈ New.Selmer.fitt R'
      (R' ⊗[ℤ[G]] (selRep (H := H) (G := G) S₀ T).asModule) ∧
      δ * (1 - algebraMap ℤ[G] R' (MonoidAlgebra.of ℤ G σ⁻¹)) = θ := by
  rw [fitt_baseChange_largeSel_eq_smallSel_mul_one_sub_inv
    h v σ hv hstab hTfin φ hφ A hA] at hθ
  exact Ideal.mem_mul_span_singleton.mp hθ

/-- Literal dyadic-minus specialization. The large member is precisely an
`algebraMap`-image of an integral word, as in the normalized R32 interface. -/
theorem exists_mem_fitt_dyadicMinus_smallSel_of_algebraMap_mem_fitt_largeSel
    {H G : Type} [Field H] [NumberField H] [CommGroup G] [Fintype G]
    [MulSemiringAction G H] (c : G)
    {S₀ S T : Set (HeightOneSpectrum (𝓞 H))} [StablePrimes G S₀] [StablePrimes G S]
    [StablePrimes G T] (h : S₀ ⊆ S) (v : ↥(S \ (S₀ ∪ T))) (σ : G)
    (hv : ∀ w : ↥(S \ (S₀ ∪ T)), ∃ g : G, g • v = w)
    (hstab : MulAction.stabilizer G v = Subgroup.zpowers σ)
    (hTfin : T.Finite)
    [Module.Finite ℤ[G] (selRep (H := H) (G := G) S T).asModule]
    [Module.Finite ℤ[G] (selRep (H := H) (G := G) S₀ T).asModule]
    [let A' := minusGroupRing ℤ_[2] G c
     letI : Algebra ℤ[G] A' := minusScalarAlgebra ℤ_[2] c
     Module.Finite A' (A' ⊗[ℤ[G]] (selRep (H := H) (G := G) S T).asModule)]
    [let A' := minusGroupRing ℤ_[2] G c
     letI : Algebra ℤ[G] A' := minusScalarAlgebra ℤ_[2] c
     Module.Finite A' (A' ⊗[ℤ[G]] (selRep (H := H) (G := G) S₀ T).asModule)]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (φ : ι → (selRep (H := H) (G := G) S₀ T).asModule)
    (hφ : Submodule.span ℤ[G] (Set.range φ) = ⊤) (A : Matrix ι ι ℤ[G])
    (hA : New.Selmer.relations ℤ[G] φ = Submodule.span ℤ[G] (Set.range fun j : ι ↦ A j))
    (θ : ℤ[G])
    (hθ : let A' := minusGroupRing ℤ_[2] G c
      letI : Algebra ℤ[G] A' := minusScalarAlgebra ℤ_[2] c
      algebraMap ℤ[G] A' θ ∈ New.Selmer.fitt A'
        (A' ⊗[ℤ[G]] (selRep (H := H) (G := G) S T).asModule)) :
    ∃ δ : minusGroupRing ℤ_[2] G c,
      letI : Algebra ℤ[G] (minusGroupRing ℤ_[2] G c) := minusScalarAlgebra ℤ_[2] c
      δ ∈ New.Selmer.fitt (minusGroupRing ℤ_[2] G c)
        ((minusGroupRing ℤ_[2] G c) ⊗[ℤ[G]]
          (selRep (H := H) (G := G) S₀ T).asModule) ∧
      δ * (1 - algebraMap ℤ[G] (minusGroupRing ℤ_[2] G c)
        (MonoidAlgebra.of ℤ G σ⁻¹)) = algebraMap ℤ[G]
          (minusGroupRing ℤ_[2] G c) θ := by
  let A' := minusGroupRing ℤ_[2] G c
  letI : Algebra ℤ[G] A' := minusScalarAlgebra ℤ_[2] c
  exact exists_mem_fitt_baseChange_smallSel_of_mem_fitt_largeSel
    (R' := A') h v σ hv hstab hTfin φ hφ A hA (algebraMap ℤ[G] A' θ) hθ

#print axioms DKSW.SelmerDeletion.span_sub_one_eq_span_one_sub_inv
#print axioms DKSW.SelmerDeletion.fitt_baseChange_largeSel_eq_smallSel_mul_sub_one
#print axioms DKSW.SelmerDeletion.fitt_baseChange_largeSel_eq_smallSel_mul_one_sub_inv
#print axioms DKSW.SelmerDeletion.exists_mem_fitt_baseChange_smallSel_of_mem_fitt_largeSel
#print axioms DKSW.SelmerDeletion.exists_mem_fitt_dyadicMinus_smallSel_of_algebraMap_mem_fitt_largeSel

end DKSW.SelmerDeletion
