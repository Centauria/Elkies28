import FullDualFitting

/-!
# Involution on the minus ring and the full-dual Fitting transfer
-/

noncomputable section

open scoped MonoidAlgebra TensorProduct

namespace DKSW.FullDualFitting

open New New.OddPart New.OddPart.RitterWeiss.Tate New.BrumerStark
open DKSW.AwayTwo

/-- The relation defining the minus group ring. -/
abbrev minusRelationIdeal (O G : Type) [CommRing O] [CommGroup G] (c : G) :
    Ideal O[G] := Ideal.span {MonoidAlgebra.single c (1 : O) + 1}

/-- Inversion descends to the minus quotient because complex conjugation has
order dividing two. -/
def minusGroupRingInvolution (O G : Type) [CommRing O] [CommGroup G]
    (c : G) (hc : c * c = 1) :
    minusGroupRing O G c ≃+* minusGroupRing O G c := by
  have hcinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  have hI : minusRelationIdeal O G c =
      (minusRelationIdeal O G c).map
        (New.OddPart.groupRingInvolution O G).toRingEquiv.toRingHom := by
    rw [minusRelationIdeal, Ideal.map_span, Set.image_singleton]
    congr 1
    simp [New.OddPart.groupRingInvolution_single, hcinv]
  exact Ideal.quotientEquiv _ _
    (New.OddPart.groupRingInvolution O G).toRingEquiv hI

@[simp] theorem minusGroupRingInvolution_mk (O G : Type) [CommRing O]
    [CommGroup G] (c : G) (hc : c * c = 1) (x : O[G]) :
    minusGroupRingInvolution O G c hc (Ideal.Quotient.mk (minusRelationIdeal O G c) x) =
      Ideal.Quotient.mk (minusRelationIdeal O G c)
        (New.OddPart.groupRingInvolution O G x) := rfl

/-- The descended inversion agrees with inversion before the integral scalar
map. -/
theorem minusGroupRingInvolution_algebraMap (O G : Type) [CommRing O]
    [CommGroup G] (c : G) (hc : c * c = 1) (x : ℤ[G]) :
    letI : Algebra ℤ[G] (minusGroupRing O G c) := minusScalarAlgebra O c
    minusGroupRingInvolution O G c hc (algebraMap ℤ[G] (minusGroupRing O G c) x) =
      algebraMap ℤ[G] (minusGroupRing O G c)
        (New.OddPart.groupRingInvolution ℤ G x) := by
  letI : Algebra ℤ[G] (minusGroupRing O G c) := minusScalarAlgebra O c
  have scalarMap_single (g : G) (a : ℤ) :
      algebraMap ℤ[G] (minusGroupRing O G c) (MonoidAlgebra.single g a) =
        Ideal.Quotient.mk (minusRelationIdeal O G c)
          (MonoidAlgebra.single g (algebraMap ℤ O a)) := by
    change Ideal.Quotient.mk (minusRelationIdeal O G c)
      ((MonoidAlgebra.mapAlgHom G (Algebra.ofId ℤ O)) (MonoidAlgebra.single g a)) = _
    simp
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g a =>
    rw [New.OddPart.groupRingInvolution_single, scalarMap_single,
      scalarMap_single, minusGroupRingInvolution_mk]
    simp [New.OddPart.groupRingInvolution_single]

/-- Fitting ideal of the actual full `Q/Z` contragredient, from a genuine
square presentation of the original module. -/
theorem fitt_contragredient_eq_map_involution {G N : Type} [CommGroup G]
    [Fintype G] [DecidableEq G] [AddCommGroup N] [Module ℤ[G] N]
    [Module.Finite ℤ[G] N]
    [Module.Finite ℤ[G] (contragredient (D := G) (N := N)).asModule] (d : ℕ) [NeZero d]
    (h_ann : ∀ n : N, d • n = 0)
    {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ[G])
    (e : N ≃ₗ[ℤ[G]] ((ι → ℤ[G]) ⧸ LinearMap.range A.toLin')) :
    New.Selmer.fitt ℤ[G] (contragredient (D := G) (N := N)).asModule =
      (New.Selmer.fitt ℤ[G] N).map
        (New.OddPart.groupRingInvolution ℤ G).toRingEquiv.toRingHom := by
  have hz_ann : ∀ n : N, (d : ℤ) • n = 0 := by
    intro n
    simpa using h_ann n
  letI : Module.Finite ℤ[G] (New.Selmer.PontryaginDual ℤ G (d : ℤ) N) :=
    New.Selmer.moduleFinite_pontryaginDual (G := G) (d := (d : ℤ))
      (Int.natCast_ne_zero.mpr (NeZero.ne d)) A e hz_ann
  calc
    New.Selmer.fitt ℤ[G] (contragredient (D := G) (N := N)).asModule =
        New.Selmer.fitt ℤ[G] (New.Selmer.PontryaginDual ℤ G (d : ℤ) N) :=
      (New.Selmer.fitt_eq_of_linearEquiv (pontryaginDualEquivQZ (G := G) (N := N)
        d h_ann)).symm
    _ = (New.Selmer.fitt ℤ[G] N).map
        (New.Selmer.groupRingInv ℤ G).toRingHom :=
      New.Selmer.fitt_pontryaginDual_eq (G := G)
        (Int.natCast_ne_zero.mpr (NeZero.ne d)) A e hz_ann
    _ = (New.Selmer.fitt ℤ[G] N).map
        (New.OddPart.groupRingInvolution ℤ G).toRingEquiv.toRingHom := by
      apply congrArg (fun k : ℤ[G] →+* ℤ[G] ↦ (New.Selmer.fitt ℤ[G] N).map k)
      apply RingHom.ext
      intro x
      exact groupRingInv_eq_groupRingInvolution (G := G) x

/-- Transfer a covariant Fitting member through any scalar-ring inversion
compatible with integral group-ring inversion. -/
theorem mem_fitt_contragredient_involution_of_mem_fitt_of_square
    {G N : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup N] [Module ℤ[G] N] [Module.Finite ℤ[G] N]
    [Module.Finite ℤ[G] (contragredient (D := G) (N := N)).asModule]
    (d : ℕ) [NeZero d] (h_ann : ∀ n : N, d • n = 0)
    {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ[G])
    (e : N ≃ₗ[ℤ[G]] ((ι → ℤ[G]) ⧸ LinearMap.range A.toLin'))
    (R : Type) [CommRing R] [Algebra ℤ[G] R]
    [Module.Finite R (R ⊗[ℤ[G]] N)]
    [Module.Finite R (R ⊗[ℤ[G]] (contragredient (D := G) (N := N)).asModule)]
    (σ : R ≃+* R)
    (hσ : ∀ x : ℤ[G], σ (algebraMap ℤ[G] R x) =
      algebraMap ℤ[G] R (New.OddPart.groupRingInvolution ℤ G x))
    (θ : ℤ[G])
    (hθ : algebraMap ℤ[G] R θ ∈ New.Selmer.fitt R (R ⊗[ℤ[G]] N)) :
    algebraMap ℤ[G] R (New.OddPart.groupRingInvolution ℤ G θ) ∈
      New.Selmer.fitt R
        (R ⊗[ℤ[G]] (contragredient (D := G) (N := N)).asModule) := by
  rw [New.Selmer.fitt_baseChange] at hθ ⊢
  rw [fitt_contragredient_eq_map_involution (G := G) (N := N) d h_ann A e,
    Ideal.map_map]
  have hmem := Ideal.mem_map_of_mem σ.toRingHom hθ
  rw [Ideal.map_map] at hmem
  change σ ((algebraMap ℤ[G] R) θ) ∈
    Ideal.map (σ.toRingHom.comp (algebraMap ℤ[G] R)) (New.Selmer.fitt ℤ[G] N) at hmem
  rw [hσ θ] at hmem
  have hc : σ.toRingHom.comp (algebraMap ℤ[G] R) =
      (algebraMap ℤ[G] R).comp
        (New.OddPart.groupRingInvolution ℤ G).toRingEquiv.toRingHom :=
    RingHom.ext hσ
  rwa [hc] at hmem

/-- The exact away-from-two full-dual Fitting member obtained from a genuine
square-presented covariant member. -/
theorem mem_fitt_minus_contragredient_involution_of_mem_fitt_minus_of_square
    {G N : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup N] [Module ℤ[G] N] [Module.Finite ℤ[G] N]
    [Module.Finite ℤ[G] (contragredient (D := G) (N := N)).asModule]
    (d : ℕ) [NeZero d] (h_ann : ∀ n : N, d • n = 0)
    {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ[G])
    (e : N ≃ₗ[ℤ[G]] ((ι → ℤ[G]) ⧸ LinearMap.range A.toLin'))
    (O : Type) [CommRing O] (c : G) (hc : c * c = 1) (θ : ℤ[G]) :
    letI : Algebra ℤ[G] (minusGroupRing O G c) := minusScalarAlgebra O c
    ∀ [Module.Finite (minusGroupRing O G c) ((minusGroupRing O G c) ⊗[ℤ[G]] N)]
      [Module.Finite (minusGroupRing O G c)
        ((minusGroupRing O G c) ⊗[ℤ[G]]
          (contragredient (D := G) (N := N)).asModule)],
      algebraMap ℤ[G] (minusGroupRing O G c) θ ∈
        New.Selmer.fitt (minusGroupRing O G c) ((minusGroupRing O G c) ⊗[ℤ[G]] N) →
      algebraMap ℤ[G] (minusGroupRing O G c)
          (New.OddPart.groupRingInvolution ℤ G θ) ∈
        New.Selmer.fitt (minusGroupRing O G c)
          ((minusGroupRing O G c) ⊗[ℤ[G]]
            (contragredient (D := G) (N := N)).asModule) := by
  letI : Algebra ℤ[G] (minusGroupRing O G c) := minusScalarAlgebra O c
  intro _ _ hθ
  exact mem_fitt_contragredient_involution_of_mem_fitt_of_square
    (G := G) (N := N) d h_ann A e (minusGroupRing O G c)
    (minusGroupRingInvolution O G c hc)
    (minusGroupRingInvolution_algebraMap O G c hc) θ hθ

end DKSW.FullDualFitting
