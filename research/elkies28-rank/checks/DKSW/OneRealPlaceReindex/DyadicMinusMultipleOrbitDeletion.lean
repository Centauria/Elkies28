import SelmerMultipleOrbitDeletion
import DyadicMinusSelmerDeletion

/-!
# Finite multiple-orbit Selmer deletion after coefficient extension

R41 is transported to an arbitrary commutative coefficient algebra by the
actual `New.Selmer.fitt_baseChange`.  The separate product induction converts
all Euler factors simultaneously to R43's inverse-Frobenius convention.
No short exact sequence is tensored and no cancellation is used.
-/

noncomputable section

namespace DKSW.SelmerDeletion

open scoped MonoidAlgebra TensorProduct BigOperators
open CategoryTheory IsDedekindDomain NumberField New.BrumerStark
open New.OddPart.RitterWeiss.Tate

/-- The inverse-Frobenius/sign conversion holds for the whole Euler product,
not merely one factor and not merely after equality of augmentation values. -/
theorem span_prod_sub_one_eq_span_prod_one_sub_inv
    {G R' : Type} [CommGroup G] [CommRing R'] [Algebra ℤ[G] R']
    (n : ℕ) (σ : Fin n → G) :
    Ideal.span {∏ k : Fin n, algebraMap ℤ[G] R' (MonoidAlgebra.of ℤ G (σ k) - 1)} =
      Ideal.span {∏ k : Fin n,
        (1 - algebraMap ℤ[G] R' (MonoidAlgebra.of ℤ G (σ k)⁻¹))} := by
  let x : Fin n → R' := fun k ↦
    algebraMap ℤ[G] R' (MonoidAlgebra.of ℤ G (σ k) - 1)
  let y : Fin n → R' := fun k ↦
    1 - algebraMap ℤ[G] R' (MonoidAlgebra.of ℤ G (σ k)⁻¹)
  change Ideal.span {∏ k : Fin n, x k} = Ideal.span {∏ k : Fin n, y k}
  induction n with
  | zero => simp only [Fin.prod_univ_zero]
  | succ n ih =>
      have hrec : Ideal.span {∏ k : Fin n, x k.succ} =
          Ideal.span {∏ k : Fin n, y k.succ} := ih (fun k : Fin n ↦ σ k.succ)
      have hzero : Ideal.span {x 0} = Ideal.span {y 0} := by
        exact span_sub_one_eq_span_one_sub_inv (R' := R') (σ 0)
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      calc
        Ideal.span {x 0 * ∏ k : Fin n, x k.succ} =
            Ideal.span {x 0} * Ideal.span {∏ k : Fin n, x k.succ} := by
              rw [Ideal.span_singleton_mul_span_singleton]
        _ = Ideal.span {y 0} * Ideal.span {∏ k : Fin n, y k.succ} := by
              rw [hzero, hrec]
        _ = Ideal.span {y 0 * ∏ k : Fin n, y k.succ} := by
              rw [Ideal.span_singleton_mul_span_singleton]

/-- R41's actual finite-chain Selmer Fitting identity after extending all
modules to a common commutative coefficient algebra `R'`. -/
theorem fitt_baseChange_initialSel_eq_terminalSel_mul_span_inverseEulerProd
    {H G R' : Type} [Field H] [NumberField H] [CommGroup G] [Fintype G]
    [MulSemiringAction G H] [CommRing R'] [Algebra ℤ[G] R']
    (n : ℕ) (S : ℕ → Set (HeightOneSpectrum (𝓞 H)))
    [hS : ∀ k, StablePrimes G (S k)]
    (T : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G T]
    (hsub : ∀ k : Fin n, S ((k : ℕ) + 1) ⊆ S (k : ℕ))
    (v : (k : Fin n) → ↥(S (k : ℕ) \ (S ((k : ℕ) + 1) ∪ T))) (σ : Fin n → G)
    (hv : ∀ (k : Fin n) (w : ↥(S (k : ℕ) \ (S ((k : ℕ) + 1) ∪ T))),
      ∃ g : G, g • v k = w)
    (hstab : ∀ k : Fin n, MulAction.stabilizer G (v k) = Subgroup.zpowers (σ k))
    (hTfin : T.Finite)
    [hfin : ∀ k, Module.Finite ℤ[G] (selRep (H := H) (G := G) (S k) T).asModule]
    [hbfin : ∀ k, Module.Finite R'
      (R' ⊗[ℤ[G]] (selRep (H := H) (G := G) (S k) T).asModule)]
    (ι : Fin n → Type) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (φ : (k : Fin n) → ι k →
      (selRep (H := H) (G := G) (S ((k : ℕ) + 1)) T).asModule)
    (hφ : ∀ k : Fin n, Submodule.span ℤ[G] (Set.range (φ k)) = ⊤)
    (A : (k : Fin n) → Matrix (ι k) (ι k) ℤ[G])
    (hA : ∀ k : Fin n, New.Selmer.relations ℤ[G] (φ k) =
      Submodule.span ℤ[G] (Set.range fun j : ι k ↦ A k j)) :
    New.Selmer.fitt R'
      (R' ⊗[ℤ[G]] (selRep (H := H) (G := G) (S 0) T).asModule) =
      New.Selmer.fitt R'
        (R' ⊗[ℤ[G]] (selRep (H := H) (G := G) (S n) T).asModule) *
        Ideal.span {∏ k : Fin n,
          (1 - algebraMap ℤ[G] R' (MonoidAlgebra.of ℤ G (σ k)⁻¹))} := by
  have hfin' := fitt_initialSel_eq_terminalSel_mul_span_prod
    (H := H) (G := G) n S T hsub v σ hv hstab hTfin ι φ hφ A hA
  have hmap : algebraMap ℤ[G] R'
      (∏ k : Fin n, (MonoidAlgebra.of ℤ G (σ k) - 1)) =
      ∏ k : Fin n, algebraMap ℤ[G] R' (MonoidAlgebra.of ℤ G (σ k) - 1) := by
    exact map_prod (algebraMap ℤ[G] R') _ _
  rw [New.Selmer.fitt_baseChange (R := ℤ[G]) (R' := R'),
    New.Selmer.fitt_baseChange (R := ℤ[G]) (R' := R'), hfin',
    Ideal.map_mul, Ideal.map_span, Set.image_singleton, hmap,
    span_prod_sub_one_eq_span_prod_one_sub_inv]

/-- Delete the finite chain from a member already defined after coefficient
extension.  This is the multiple-orbit strengthening of R43: `θ : R'` is not
required to lift to an integral Fitting member. -/
theorem exists_mem_fitt_baseChange_terminalSel_of_mem_fitt_initialSel
    {H G R' : Type} [Field H] [NumberField H] [CommGroup G] [Fintype G]
    [MulSemiringAction G H] [CommRing R'] [Algebra ℤ[G] R']
    (n : ℕ) (S : ℕ → Set (HeightOneSpectrum (𝓞 H)))
    [hS : ∀ k, StablePrimes G (S k)]
    (T : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G T]
    (hsub : ∀ k : Fin n, S ((k : ℕ) + 1) ⊆ S (k : ℕ))
    (v : (k : Fin n) → ↥(S (k : ℕ) \ (S ((k : ℕ) + 1) ∪ T))) (σ : Fin n → G)
    (hv : ∀ (k : Fin n) (w : ↥(S (k : ℕ) \ (S ((k : ℕ) + 1) ∪ T))),
      ∃ g : G, g • v k = w)
    (hstab : ∀ k : Fin n, MulAction.stabilizer G (v k) = Subgroup.zpowers (σ k))
    (hTfin : T.Finite)
    [hfin : ∀ k, Module.Finite ℤ[G] (selRep (H := H) (G := G) (S k) T).asModule]
    [hbfin : ∀ k, Module.Finite R'
      (R' ⊗[ℤ[G]] (selRep (H := H) (G := G) (S k) T).asModule)]
    (ι : Fin n → Type) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (φ : (k : Fin n) → ι k →
      (selRep (H := H) (G := G) (S ((k : ℕ) + 1)) T).asModule)
    (hφ : ∀ k : Fin n, Submodule.span ℤ[G] (Set.range (φ k)) = ⊤)
    (A : (k : Fin n) → Matrix (ι k) (ι k) ℤ[G])
    (hA : ∀ k : Fin n, New.Selmer.relations ℤ[G] (φ k) =
      Submodule.span ℤ[G] (Set.range fun j : ι k ↦ A k j))
    (θ : R')
    (hθ : θ ∈ New.Selmer.fitt R'
      (R' ⊗[ℤ[G]] (selRep (H := H) (G := G) (S 0) T).asModule)) :
    ∃ δ : R', δ ∈ New.Selmer.fitt R'
      (R' ⊗[ℤ[G]] (selRep (H := H) (G := G) (S n) T).asModule) ∧
      δ * (∏ k : Fin n,
        (1 - algebraMap ℤ[G] R' (MonoidAlgebra.of ℤ G (σ k)⁻¹))) = θ := by
  have hmul := fitt_baseChange_initialSel_eq_terminalSel_mul_span_inverseEulerProd
    (H := H) (G := G) (R' := R') n S T hsub v σ hv hstab hTfin ι φ hφ A hA
  rw [hmul] at hθ
  exact Ideal.mem_mul_span_singleton.mp hθ

/-- Literal dyadic-minus specialization of the finite-chain producer. -/
theorem exists_mem_fitt_dyadicMinus_terminalSel_of_algebraMap_mem_fitt_initialSel
    {H G : Type} [Field H] [NumberField H] [CommGroup G] [Fintype G]
    [MulSemiringAction G H] (c : G)
    (n : ℕ) (S : ℕ → Set (HeightOneSpectrum (𝓞 H)))
    [hS : ∀ k, StablePrimes G (S k)]
    (T : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G T]
    (hsub : ∀ k : Fin n, S ((k : ℕ) + 1) ⊆ S (k : ℕ))
    (v : (k : Fin n) → ↥(S (k : ℕ) \ (S ((k : ℕ) + 1) ∪ T))) (σ : Fin n → G)
    (hv : ∀ (k : Fin n) (w : ↥(S (k : ℕ) \ (S ((k : ℕ) + 1) ∪ T))),
      ∃ g : G, g • v k = w)
    (hstab : ∀ k : Fin n, MulAction.stabilizer G (v k) = Subgroup.zpowers (σ k))
    (hTfin : T.Finite)
    [hfin : ∀ k, Module.Finite ℤ[G] (selRep (H := H) (G := G) (S k) T).asModule]
    (ι : Fin n → Type) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (φ : (k : Fin n) → ι k →
      (selRep (H := H) (G := G) (S ((k : ℕ) + 1)) T).asModule)
    (hφ : ∀ k : Fin n, Submodule.span ℤ[G] (Set.range (φ k)) = ⊤)
    (A : (k : Fin n) → Matrix (ι k) (ι k) ℤ[G])
    (hA : ∀ k : Fin n, New.Selmer.relations ℤ[G] (φ k) =
      Submodule.span ℤ[G] (Set.range fun j : ι k ↦ A k j))
    [hbfin : ∀ k, let A' := minusGroupRing ℤ_[2] G c
      letI : Algebra ℤ[G] A' := minusScalarAlgebra ℤ_[2] c
      Module.Finite A'
        (A' ⊗[ℤ[G]] (selRep (H := H) (G := G) (S k) T).asModule)]
    (θ : ℤ[G])
    (hθ : let A' := minusGroupRing ℤ_[2] G c
      letI : Algebra ℤ[G] A' := minusScalarAlgebra ℤ_[2] c
      algebraMap ℤ[G] A' θ ∈ New.Selmer.fitt A'
        (A' ⊗[ℤ[G]] (selRep (H := H) (G := G) (S 0) T).asModule)) :
    ∃ δ : minusGroupRing ℤ_[2] G c,
      letI : Algebra ℤ[G] (minusGroupRing ℤ_[2] G c) := minusScalarAlgebra ℤ_[2] c
      δ ∈ New.Selmer.fitt (minusGroupRing ℤ_[2] G c)
        ((minusGroupRing ℤ_[2] G c) ⊗[ℤ[G]]
          (selRep (H := H) (G := G) (S n) T).asModule) ∧
      δ * (∏ k : Fin n, (1 - algebraMap ℤ[G] (minusGroupRing ℤ_[2] G c)
        (MonoidAlgebra.of ℤ G (σ k)⁻¹))) = algebraMap ℤ[G]
          (minusGroupRing ℤ_[2] G c) θ := by
  let A' := minusGroupRing ℤ_[2] G c
  letI : Algebra ℤ[G] A' := minusScalarAlgebra ℤ_[2] c
  exact exists_mem_fitt_baseChange_terminalSel_of_mem_fitt_initialSel
    (R' := A') n S T hsub v σ hv hstab hTfin ι φ hφ A hA
      (algebraMap ℤ[G] A' θ) hθ

#print axioms DKSW.SelmerDeletion.span_prod_sub_one_eq_span_prod_one_sub_inv
#print axioms DKSW.SelmerDeletion.fitt_baseChange_initialSel_eq_terminalSel_mul_span_inverseEulerProd
#print axioms DKSW.SelmerDeletion.exists_mem_fitt_baseChange_terminalSel_of_mem_fitt_initialSel
#print axioms DKSW.SelmerDeletion.exists_mem_fitt_dyadicMinus_terminalSel_of_algebraMap_mem_fitt_initialSel

end DKSW.SelmerDeletion
