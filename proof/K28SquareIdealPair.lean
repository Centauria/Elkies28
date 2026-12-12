import Mathlib.RingTheory.FractionalIdeal.Operations
import K28Audit.AxiomCheck

/-!
# A two-generator square root of a principal ideal

A Bézout identity for `z` and `v`, together with `u² = zv`, certifies that
`(z,u)² = (z)`. Over the fraction field the square is a unit whenever `z`
represents a field unit, so the ideal itself is invertible. This applies to
`R = 𝓞 K` for the K28 field without any ideal factorization.
-/

open scoped nonZeroDivisors

namespace Elkies28.K28SquareIdealPair

variable {R : Type*} [CommRing R]

/-- The four products of generators are multiples of `z`, and multiplying
`a * z + b * v = 1` by `z` expresses `z` in the square of the pair ideal. -/
theorem span_pair_sq (z u v a b : R) (h1 : u ^ 2 = z * v) (h2 : a * z + b * v = 1) :
    Ideal.span {z, u} ^ 2 = Ideal.span {z} := by
  apply le_antisymm
  · rw [pow_two, Ideal.span_pair_mul_span_pair, ← pow_two u, h1, Ideal.span_le]
    simp [Set.insert_subset_iff, Ideal.mem_span_singleton]
  · rw [Ideal.span_singleton_le_iff_mem]
    have hz : z ∈ Ideal.span ({z, u} : Set R) := Ideal.subset_span (by simp)
    have hu : u ∈ Ideal.span ({z, u} : Set R) := Ideal.subset_span (by simp)
    have heq : a * z ^ 2 + b * u ^ 2 = z := by
      rw [h1, pow_two, mul_comm z v, ← mul_assoc, ← mul_assoc, ← add_mul, h2, one_mul]
    have h := Ideal.add_mem _ (Ideal.mul_mem_left _ a (Ideal.pow_mem_pow hz 2))
      (Ideal.mul_mem_left _ b (Ideal.pow_mem_pow hu 2))
    rwa [heq] at h

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (z u v a b : R) (h1 : u ^ 2 = z * v) (h2 : a * z + b * v = 1)
    (x : Kˣ) (hx : (x : K) = algebraMap R K z)
include h1 h2 hx

/-- The integral pair ideal, viewed as a fractional ideal, squares to `(x)`. -/
theorem spanSingleton_eq_span_pair_sq :
    FractionalIdeal.spanSingleton R⁰ (x : K) =
      ((Ideal.span {z, u} : Ideal R) : FractionalIdeal R⁰ K) ^ 2 := by
  rw [hx, ← FractionalIdeal.coeIdeal_pow, span_pair_sq z u v a b h1 h2,
    FractionalIdeal.coeIdeal_span_singleton]

/-- The invertible square root whose underlying fractional ideal is `(z,u)`. -/
noncomputable def fractionalRoot : (FractionalIdeal R⁰ K)ˣ := by
  have hI : IsUnit ((Ideal.span {z, u} : Ideal R) : FractionalIdeal R⁰ K) := by
    rw [← isUnit_pow_iff (by decide : 2 ≠ 0), ← spanSingleton_eq_span_pair_sq z u v a b h1 h2 x hx]
    exact x.isUnit.map (FractionalIdeal.spanSingleton R⁰)
  exact hI.unit

/-- Square-ideal input in the form used by the K28 class-group argument. -/
theorem exists_fractional_square :
    ∃ J : (FractionalIdeal R⁰ K)ˣ,
      FractionalIdeal.spanSingleton R⁰ (x : K) = (J : FractionalIdeal R⁰ K) ^ 2 :=
  ⟨fractionalRoot z u v a b h1 h2 x hx, spanSingleton_eq_span_pair_sq z u v a b h1 h2 x hx⟩

#print sig span_pair_sq
#print sig spanSingleton_eq_span_pair_sq
#print sig fractionalRoot
#print sig exists_fractional_square
#print axioms span_pair_sq
#print axioms spanSingleton_eq_span_pair_sq
#print axioms fractionalRoot
#print axioms exists_fractional_square
assert_axioms_only span_pair_sq spanSingleton_eq_span_pair_sq fractionalRoot exists_fractional_square

end Elkies28.K28SquareIdealPair
