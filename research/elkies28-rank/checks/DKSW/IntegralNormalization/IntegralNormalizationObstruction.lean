import New.Congruences.FirstOrder.RitterWeissMinusCoefficients

/-!
# A kernel obstruction for integral normalized representatives

The raw word `1 + [c]` vanishes in the minus quotient, but it has no integral
representative of the form `(1 - [c]) * δ`, even after multiplication by an
arbitrary scalar.  The obstruction is the augmentation character, not a
failure of `2`-adic saturation.  Thus a quotient normalization cannot be
used as the exact raw-word premise of the normalized bridge without retaining
its `(1+c)` correction.
-/

noncomputable section

open scoped MonoidAlgebra

namespace DKSW.Adversarial

open New.BrumerStark
open New.OddPart.RitterWeiss.Tate

variable {G : Type} [CommGroup G]

/-- The constant group homomorphism used by augmentation. -/
def trivialHom : G →* ℤ where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The augmentation ring homomorphism, sending every group element to `1`. -/
noncomputable def augmentation : MonoidAlgebra ℤ G →ₐ[ℤ] ℤ :=
  MonoidAlgebra.lift ℤ ℤ G trivialHom

@[simp] theorem augmentation_single (g : G) (r : ℤ) :
    augmentation (MonoidAlgebra.single g r) = r := by
  simp [augmentation, MonoidAlgebra.lift_single, trivialHom]

@[simp] theorem augmentation_of (g : G) :
    augmentation (MonoidAlgebra.of ℤ G g) = 1 := by
  simp [MonoidAlgebra.of_apply]

@[simp] theorem augmentation_one_sub_of_mul (c : G) (δ : MonoidAlgebra ℤ G) :
    augmentation ((1 - MonoidAlgebra.of ℤ G c) * δ) = 0 := by
  simp

@[simp] theorem augmentation_one_add_of (c : G) :
    augmentation (1 + MonoidAlgebra.of ℤ G c) = 2 := by
  simp

/-- No scalar multiple of an anti-invariance representative can be exactly
`1+[c]`: the left side always has augmentation zero and the right side has
augmentation two. -/
theorem no_exact_integral_normalization_of_one_add_of (c : G) (N : MonoidAlgebra ℤ G) :
    ¬ ∃ δ : MonoidAlgebra ℤ G, ((1 - MonoidAlgebra.of ℤ G c) * δ) * N =
      1 + MonoidAlgebra.of ℤ G c := by
  rintro ⟨δ, h⟩
  have hh := congrArg augmentation h
  simp at hh

/-- A necessary consequence of the exact normalized raw-word identity: the
raw word is killed by `1+c`.  Quotient normalization alone gives this only
for an anti-invariant representative, not for an arbitrary raw lift. -/
theorem one_add_of_mul_eq_zero_of_exact_normalization
    (c : G) (hc : c * c = 1) (δ θ N : MonoidAlgebra ℤ G)
    (h : ((1 - MonoidAlgebra.of ℤ G c) * δ) * N = θ) :
    (1 + MonoidAlgebra.of ℤ G c) * θ = 0 := by
  rw [← h]
  have hoc : MonoidAlgebra.of ℤ G c * MonoidAlgebra.of ℤ G c = 1 := by
    rw [← map_mul, hc, map_one]
  calc
    (1 + MonoidAlgebra.of ℤ G c) *
        (((1 - MonoidAlgebra.of ℤ G c) * δ) * N) =
      ((1 - MonoidAlgebra.of ℤ G c * MonoidAlgebra.of ℤ G c) * δ) * N := by ring
    _ = 0 := by rw [hoc]; ring

/-- The same raw word does vanish in the actual integral minus quotient. -/
theorem algebraMap_one_add_of_eq_zero (c : G) :
    letI : Algebra ℤ[G] (minusGroupRing ℤ G c) := minusScalarAlgebra ℤ c
    algebraMap ℤ[G] (minusGroupRing ℤ G c) (1 + MonoidAlgebra.of ℤ G c) = 0 := by
  letI : Algebra ℤ[G] (minusGroupRing ℤ G c) := minusScalarAlgebra ℤ c
  change Ideal.Quotient.mk _
    ((MonoidAlgebra.mapAlgHom G (Algebra.ofId ℤ ℤ)) (1 + MonoidAlgebra.of ℤ G c)) = 0
  rw [map_add, map_one]
  have hof : (MonoidAlgebra.mapAlgHom G (Algebra.ofId ℤ ℤ))
      (MonoidAlgebra.of ℤ G c) = MonoidAlgebra.single c (1 : ℤ) := by
    simp [MonoidAlgebra.of_apply]
  rw [hof]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp [add_comm]))

/-- The corrected quotient equation does descend to the exact integral
normalization, after multiplication by `1-c` and use of the raw parity
`(1+c)θ=0`.  Only cancellation of the integer scalar `2` is used; no group-ring
element or Euler factor is cancelled. -/
theorem exact_integral_normalization_of_corrected_two_mul
    (c : G) (hc : c * c = 1) (M y θ a : MonoidAlgebra ℤ G)
    (hθ : (1 + MonoidAlgebra.of ℤ G c) * θ = 0)
    (h : (2 * M) * y = θ + (1 + MonoidAlgebra.of ℤ G c) * a) :
    M * ((1 - MonoidAlgebra.of ℤ G c) * y) = θ := by
  have hoc : MonoidAlgebra.of ℤ G c * MonoidAlgebra.of ℤ G c = 1 := by
    rw [← map_mul, hc, map_one]
  have hnorm : (1 - MonoidAlgebra.of ℤ G c) * (1 + MonoidAlgebra.of ℤ G c) = 0 := by
    calc
      (1 - MonoidAlgebra.of ℤ G c) * (1 + MonoidAlgebra.of ℤ G c) =
          1 - MonoidAlgebra.of ℤ G c * MonoidAlgebra.of ℤ G c := by ring
      _ = 0 := by rw [hoc]; ring
  have hminus : (1 - MonoidAlgebra.of ℤ G c) * θ = 2 * θ := by
    calc
      (1 - MonoidAlgebra.of ℤ G c) * θ =
          (1 - MonoidAlgebra.of ℤ G c) * θ +
            (1 + MonoidAlgebra.of ℤ G c) * θ := by rw [hθ]; ring
      _ = 2 * θ := by ring
  apply smul_right_injective (MonoidAlgebra ℤ G) (show (2 : ℤ) ≠ 0 by norm_num)
  simp only [zsmul_eq_mul, Int.cast_ofNat]
  calc
    (2 : MonoidAlgebra ℤ G) * (M * ((1 - MonoidAlgebra.of ℤ G c) * y)) =
        (1 - MonoidAlgebra.of ℤ G c) * ((2 * M) * y) := by ring
    _ = (1 - MonoidAlgebra.of ℤ G c) *
        (θ + (1 + MonoidAlgebra.of ℤ G c) * a) := by rw [h]
    _ = (1 - MonoidAlgebra.of ℤ G c) * θ := by
      rw [mul_add, ← mul_assoc, hnorm, zero_mul, add_zero]
    _ = 2 * θ := hminus

#print axioms DKSW.Adversarial.no_exact_integral_normalization_of_one_add_of
#print axioms DKSW.Adversarial.one_add_of_mul_eq_zero_of_exact_normalization
#print axioms DKSW.Adversarial.algebraMap_one_add_of_eq_zero
#print axioms DKSW.Adversarial.exact_integral_normalization_of_corrected_two_mul

end DKSW.Adversarial
