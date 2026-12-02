import DyadicIntegralLift
import DyadicMinusIntegral

/-!
# Integral class repair for dyadic normalized elements

A constructive choice of integral representative is fixed once and used for
both scalar-extension annihilation inputs.  The conclusion returns that same
representative, its exact quotient normalization, and the unquotiented
principal-correction equation. -/
noncomputable section
open scoped Classical BigOperators MonoidAlgebra TensorProduct
open New.BrumerStark New.OddPart.RitterWeiss.Tate

namespace DKSW.IntegralLift

/-- The integral representative selected from the proved saturation theorem. -/
noncomputable def normalizedIntegralLift
    {G : Type*} [CommGroup G] [Finite G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) (k : ℕ)
    (Θ : MonoidAlgebra ℤ G) (δ : minusGroupRing ℤ_[2] G c)
    (hδ : δ * (2 : minusGroupRing ℤ_[2] G c) ^ k =
      minusGroupRingMap (Int.castRingHom ℤ_[2]) c
        (Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) Θ)) :
    MonoidAlgebra ℤ G :=
  Classical.choose (exists_integral_groupRing_of_mul_two_pow hc2 hc1 k Θ δ hδ)

@[simp] theorem normalizedIntegralLift_map
    {G : Type*} [CommGroup G] [Finite G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) (k : ℕ)
    (Θ : MonoidAlgebra ℤ G) (δ : minusGroupRing ℤ_[2] G c)
    (hδ : δ * (2 : minusGroupRing ℤ_[2] G c) ^ k =
      minusGroupRingMap (Int.castRingHom ℤ_[2]) c
        (Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) Θ)) :
    minusGroupRingMap (Int.castRingHom ℤ_[2]) c
      (Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1})
        (normalizedIntegralLift hc2 hc1 k Θ δ hδ)) = δ :=
  (Classical.choose_spec (exists_integral_groupRing_of_mul_two_pow hc2 hc1 k Θ δ hδ)).1

@[simp] theorem normalizedIntegralLift_scale
    {G : Type*} [CommGroup G] [Finite G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) (k : ℕ)
    (Θ : MonoidAlgebra ℤ G) (δ : minusGroupRing ℤ_[2] G c)
    (hδ : δ * (2 : minusGroupRing ℤ_[2] G c) ^ k =
      minusGroupRingMap (Int.castRingHom ℤ_[2]) c
        (Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) Θ)) :
    Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1})
        (normalizedIntegralLift hc2 hc1 k Θ δ hδ *
          (2 : MonoidAlgebra ℤ G) ^ k) =
      Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) Θ :=
  (Classical.choose_spec (exists_integral_groupRing_of_mul_two_pow hc2 hc1 k Θ δ hδ)).2

/-- Joint dyadic and away-from-two annihilation on the selected normalized
integral representative gives its actual full-ring correction equation. -/
theorem exists_principal_correction_of_dyadic_normalization
    {G M : Type*} [CommGroup G] [Finite G]
    [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) (k : ℕ)
    (Θ : MonoidAlgebra ℤ G) (δ : minusGroupRing ℤ_[2] G c)
    (hδ : δ * (2 : minusGroupRing ℤ_[2] G c) ^ k =
      minusGroupRingMap (Int.castRingHom ℤ_[2]) c
        (Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) Θ))
    (P : Submodule (MonoidAlgebra ℤ G) M) (x : M)
    (h₂ : let ε := normalizedIntegralLift hc2 hc1 k Θ δ hδ
      let cR := MonoidAlgebra.of ℤ G c
      letI := (DKSW.QuotientLift.correction_torsionSet
        (N := DKSW.QuotientLift.ClassModule P) cR).hasSMul
      letI := (DKSW.QuotientLift.correction_torsionSet
        (N := DKSW.QuotientLift.ClassModule P) cR).module
      (1 : ℤ_[2]) ⊗ₜ[ℤ]
        ((Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal cR) ε) •
          (Submodule.Quotient.mk (Submodule.Quotient.mk x :
            DKSW.QuotientLift.ClassModule P) : DKSW.QuotientLift.MinusClass cR P)) = 0)
    (haw : let ε := normalizedIntegralLift hc2 hc1 k Θ δ hδ
      let cR := MonoidAlgebra.of ℤ G c
      letI := (DKSW.QuotientLift.correction_torsionSet
        (N := DKSW.QuotientLift.ClassModule P) cR).hasSMul
      letI := (DKSW.QuotientLift.correction_torsionSet
        (N := DKSW.QuotientLift.ClassModule P) cR).module
      (1 : Localization.Away (2 : ℤ)) ⊗ₜ[ℤ]
        ((Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal cR) ε) •
          (Submodule.Quotient.mk (Submodule.Quotient.mk x :
            DKSW.QuotientLift.ClassModule P) : DKSW.QuotientLift.MinusClass cR P)) = 0) :
    ∃ ε : MonoidAlgebra ℤ G, ∃ z : M, z ∈ P ∧ ∃ a : M,
      ε • x = z + (1 + MonoidAlgebra.of ℤ G c) • a ∧
      minusGroupRingMap (Int.castRingHom ℤ_[2]) c
        (Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) ε) = δ ∧
      Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1})
          (ε * (2 : MonoidAlgebra ℤ G) ^ k) =
        Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) Θ := by
  let ε := normalizedIntegralLift hc2 hc1 k Θ δ hδ
  let cR := MonoidAlgebra.of ℤ G c
  letI := (DKSW.QuotientLift.correction_torsionSet
    (N := DKSW.QuotientLift.ClassModule P) cR).hasSMul
  letI := (DKSW.QuotientLift.correction_torsionSet
    (N := DKSW.QuotientLift.ClassModule P) cR).module
  have h₂' : (1 : ℤ_[2]) ⊗ₜ[ℤ]
      ((Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal cR) ε) •
        (Submodule.Quotient.mk (Submodule.Quotient.mk x :
          DKSW.QuotientLift.ClassModule P) : DKSW.QuotientLift.MinusClass cR P)) = 0 := h₂
  have haw' : (1 : Localization.Away (2 : ℤ)) ⊗ₜ[ℤ]
      ((Ideal.Quotient.mk (DKSW.QuotientLift.minusIdeal cR) ε) •
        (Submodule.Quotient.mk (Submodule.Quotient.mk x :
          DKSW.QuotientLift.ClassModule P) : DKSW.QuotientLift.MinusClass cR P)) = 0 := haw
  have h9 := DKSW.SourceAnnihilation.minus_annihilation_of_dyadic_and_awayTwo_one_tmul_eq_zero
    cR P ε x h₂' haw'
  obtain ⟨z, hz, a, h10⟩ :=
    DKSW.QuotientLift.exists_principal_correction_of_minus_annihilation cR P ε x h9
  exact ⟨ε, z, hz, a, h10, normalizedIntegralLift_map hc2 hc1 k Θ δ hδ,
    normalizedIntegralLift_scale hc2 hc1 k Θ δ hδ⟩

#print axioms normalizedIntegralLift_map
#print axioms normalizedIntegralLift_scale
#print axioms exists_principal_correction_of_dyadic_normalization

end DKSW.IntegralLift
