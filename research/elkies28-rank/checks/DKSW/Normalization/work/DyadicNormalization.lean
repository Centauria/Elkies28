import New.Congruences.FirstOrder.RitterWeissLayerFitting

/-!
# Dyadic Stickelberger normalization on the actual layer

DKSW Theorem 1.2 on the cone with all real places marked concerns the raw
integral word `inverseClassTheta θ`.  Lemma 2.5 changes the Fitting ideal by a
power of `2` when real places are unmarked.  This file proves the two algebraic
steps which must not be confused with that arithmetic input:

* membership in `I * (2)^k` is equivalent to the existence of an actual
  `δ ∈ I` with `δ * 2^k = θ` (no cancellation or nonzerodivisor assumption);
* on the native minus ring, `(1-c)δ = 2δ`, and a `2^(n-1)` normalization
  gives the `2^(n-2)` normalization used in DKSW (11), for `n ≥ 2`.

The Dirichlet coefficients are not divided pointwise and no normalized element
is defined by fiat.  The input to the extraction theorem is an explicit
Fitting-product equality and raw-word membership.  The source theorem
`fitt_minus_layer_markedArch_univ` is the intended equality; proving its raw
membership is the separate Ribet/Fitting input.
-/

noncomputable section

open scoped MonoidAlgebra BigOperators TensorProduct
open New NumberField New.BrumerStark

namespace DKSW.Normalization

open New.Selmer

/-- Exact factorization of one member of a Fitting-product by a power of two.
The factor belongs to the unscaled Fitting ideal itself. -/
theorem exists_normalized_of_fitt_mul_two_pow
    {A : Type} {M N : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M]
    [AddCommGroup N] [Module A N] [Module.Finite A N]
    (k : ℕ) (θ : A)
    (hscale : fitt A M = fitt A N * Ideal.span {(2 : A)} ^ k)
    (hθ : θ ∈ fitt A M) :
    ∃ δ : A, δ ∈ fitt A N ∧ δ * (2 : A) ^ k = θ := by
  rw [hscale, Ideal.span_singleton_pow] at hθ
  exact Ideal.mem_mul_span_singleton.mp hθ

/-- The normalized factor annihilates the unscaled module. -/
theorem normalized_smul_eq_zero_of_fitt_mul_two_pow
    {A : Type} {M N : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M]
    [AddCommGroup N] [Module A N] [Module.Finite A N]
    (k : ℕ) (θ : A)
    (hscale : fitt A M = fitt A N * Ideal.span {(2 : A)} ^ k)
    (hθ : θ ∈ fitt A M) :
    ∃ δ : A, δ * (2 : A) ^ k = θ ∧ ∀ x : N, δ • x = 0 := by
  obtain ⟨δ, hδ, hscaleθ⟩ := exists_normalized_of_fitt_mul_two_pow k θ hscale hθ
  exact ⟨δ, hscaleθ, fun x ↦ smul_eq_zero_of_mem_fitt hδ x⟩

section ActualLayer

open New.OddPart New.OddPart.RitterWeiss.Tate

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
private local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
local notation "F" => maximalRealSubfield E
local instance (b : ℕ) : Algebra F (layerField 2 E b) := layerBaseAlgebra b
local instance (b : ℕ) : IsGalois F (layerField 2 E b) :=
  isGalois_layer_over_real (ℓ := 2) (E := E) b
open scoped IsMulCommutative in
local instance (b : ℕ) : CommGroup (layerField 2 E b ≃ₐ[F] layerField 2 E b) := by
  refine { (inferInstance : Group (layerField 2 E b ≃ₐ[F] layerField 2 E b)) with
    mul_comm := ?_ }
  let := isAbelianGalois_layer_over_real (ℓ := 2) (E := E) b
  exact mul_comm

variable (b : ℕ)
local notation "H" => layerField 2 E b
local notation "G" => H ≃ₐ[F] H
local notation "c" => layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true
local notation "A" => minusGroupRing ℤ_[2] G c
local instance : Algebra ℤ[G] A := minusScalarAlgebra ℤ_[2] c
local notation "labels" => (ZMod (2 ^ b))ˣ × ℤˣ

/-- The actual layer complex conjugation is `-1` in the native dyadic minus
ring.  This is the quotient relation `1+c=0`, not a character hypothesis. -/
theorem algebraMap_layerConjugation_eq_neg :
    algebraMap ℤ[G] A (MonoidAlgebra.of ℤ G c) = -1 := by
  rw [eq_neg_iff_add_eq_zero]
  have h : (MonoidAlgebra.mapAlgHom G (Algebra.ofId ℤ ℤ_[2])).toRingHom
      (MonoidAlgebra.of ℤ G c) = MonoidAlgebra.single c (1 : ℤ_[2]) := by
    simp [MonoidAlgebra.of_apply]
  change Ideal.Quotient.mk _
    ((MonoidAlgebra.mapAlgHom G (Algebra.ofId ℤ ℤ_[2])).toRingHom
      (MonoidAlgebra.of ℤ G c)) + 1 = 0
  rw [h, ← map_one (Ideal.Quotient.mk _), ← map_add]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)

/-- Multiplication by `1-c` on the actual dyadic minus ring is multiplication
by two, for every element (including a normalized factor not represented by an
integer class-label function). -/
theorem one_sub_conj_mul_eq_two_mul (δ : A) :
    (1 - algebraMap ℤ[G] A (MonoidAlgebra.of ℤ G c)) * δ = 2 * δ := by
  rw [algebraMap_layerConjugation_eq_neg]
  ring

/-- DKSW's identity `(1-c)Θ = 2Θ` for the literal integral inverse-class
word, after base change to the actual minus ring. -/
theorem map_one_sub_conj_mul_inverseClassTheta (θ : labels → ℤ) :
    algebraMap ℤ[G] A
      ((1 - MonoidAlgebra.of ℤ G c) * inverseClassTheta (E := E) b θ) =
        2 * algebraMap ℤ[G] A (inverseClassTheta (E := E) b θ) := by
  rw [map_mul, map_sub, map_one]
  exact one_sub_conj_mul_eq_two_mul b _

/-- If `2^(n-1) δ = Θ`, then `(1-c)δ` has exactly the `2^(n-2)`
normalization used in DKSW (11).  The hypothesis is an equation in the native
minus ring, so no division of integer coefficients occurs. -/
theorem one_sub_conj_normalized_eq_raw_of_two_le
    {n : ℕ} (hn : 2 ≤ n) (θ : labels → ℤ) (δ : A)
    (hδ : δ * (2 : A) ^ (n - 1) =
      algebraMap ℤ[G] A (inverseClassTheta (E := E) b θ)) :
    ((1 - algebraMap ℤ[G] A (MonoidAlgebra.of ℤ G c)) * δ) * (2 : A) ^ (n - 2) =
      algebraMap ℤ[G] A (inverseClassTheta (E := E) b θ) := by
  have hpow : (2 : A) ^ (n - 1) = 2 * (2 : A) ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    ring
  calc
    ((1 - algebraMap ℤ[G] A (MonoidAlgebra.of ℤ G c)) * δ) * (2 : A) ^ (n - 2) =
        (2 * δ) * (2 : A) ^ (n - 2) := by rw [one_sub_conj_mul_eq_two_mul]
    _ = δ * ((2 : A) * (2 : A) ^ (n - 2)) := by ring
    _ = δ * (2 : A) ^ (n - 1) := by rw [← hpow]
    _ = algebraMap ℤ[G] A (inverseClassTheta (E := E) b θ) := hδ

end ActualLayer

end DKSW.Normalization

#print axioms DKSW.Normalization.exists_normalized_of_fitt_mul_two_pow
#print axioms DKSW.Normalization.normalized_smul_eq_zero_of_fitt_mul_two_pow
#print axioms DKSW.Normalization.algebraMap_layerConjugation_eq_neg
#print axioms DKSW.Normalization.one_sub_conj_mul_eq_two_mul
#print axioms DKSW.Normalization.map_one_sub_conj_mul_inverseClassTheta
#print axioms DKSW.Normalization.one_sub_conj_normalized_eq_raw_of_two_le
