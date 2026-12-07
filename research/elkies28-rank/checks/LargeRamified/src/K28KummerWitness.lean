/-
Concrete elements for the two recovered Kummer certificates.

This file deliberately stops at constructing nonzero elements of the actual K28
field.  It does not assert ideal-square, local-square, Artin-descent, character,
or dimension statements.  The generated support data are added separately.
-/
import K28Cubic

open Polynomial

namespace Elkies28.K28KummerWitness

noncomputable section

/-- The raw-model generator `alpha = -(beta + k) / c1` in the actual K28 field. -/
def rawAlpha : K28Cubic.K :=
  -(AdjoinRoot.root K28Cubic.hQ + (K28Cubic.k : K28Cubic.K)) /
    (K28Cubic.c1 : K28Cubic.K)

/-- The monic-model generator is not rational, since its minimal polynomial has degree three. -/
theorem root_not_rational :
    AdjoinRoot.root K28Cubic.hQ ∉ (algebraMap ℚ K28Cubic.K).range := by
  intro h
  have hn := (minpoly.natDegree_eq_one_iff).2 h
  rw [K28Cubic.minpoly_root, K28Cubic.hQ_natDegree] at hn
  omega

/-- The raw-model generator is not rational either. -/
theorem rawAlpha_not_rational : rawAlpha ∉ (algebraMap ℚ K28Cubic.K).range := by
  rintro ⟨q, hq⟩
  apply root_not_rational
  refine ⟨-(K28Cubic.c1 : ℚ) * q - K28Cubic.k, ?_⟩
  have hc : (K28Cubic.c1 : K28Cubic.K) ≠ 0 := by
    exact_mod_cast K28Cubic.c1_ne_zero
  simp only [rawAlpha] at hq
  push_cast
  simp only [map_intCast] at hq ⊢
  field_simp [hc] at hq ⊢
  linear_combination -hq

/-- A relation factor `a + (n+1) * alpha`; storing `n` makes the scalar
coefficient of `rawAlpha` visibly nonzero. -/
def relationFactor (a : ℚ) (n : ℕ) : K28Cubic.K :=
  algebraMap ℚ K28Cubic.K a + ((n : ℚ) + 1) • rawAlpha

/-- Every relation factor is nonzero, independently of its integer coefficient. -/
theorem relationFactor_ne_zero (a : ℚ) (n : ℕ) : relationFactor a n ≠ 0 := by
  intro h
  apply rawAlpha_not_rational
  refine ⟨-a / ((n : ℚ) + 1), ?_⟩
  have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
  simp only [relationFactor] at h
  rw [Algebra.smul_def] at h
  have hb : algebraMap ℚ K28Cubic.K ((n : ℚ) + 1) ≠ 0 :=
    (map_ne_zero (algebraMap ℚ K28Cubic.K)).2 hn
  rw [map_div₀, map_neg, div_eq_iff hb]
  have heq : algebraMap ℚ K28Cubic.K ((n : ℚ) + 1) * rawAlpha =
      -algebraMap ℚ K28Cubic.K a := eq_neg_of_add_eq_zero_right h
  rw [← heq, mul_comm]

/-- Product of an explicit list of relation factors. -/
def product (data : List (ℚ × ℕ)) : K28Cubic.K :=
  (data.map fun x => relationFactor x.1 x.2).prod

@[simp] theorem product_nil : product [] = 1 := rfl

@[simp] theorem product_cons (x : ℚ × ℕ) (xs : List (ℚ × ℕ)) :
    product (x :: xs) = relationFactor x.1 x.2 * product xs := rfl

/-- Any explicitly listed product of relation factors is nonzero. -/
theorem product_ne_zero (data : List (ℚ × ℕ)) : product data ≠ 0 := by
  induction data with
  | nil => simp
  | cons x xs ih => exact mul_ne_zero (relationFactor_ne_zero x.1 x.2) ih

end

end Elkies28.K28KummerWitness

#print sig Elkies28.K28KummerWitness.rawAlpha
#print sig Elkies28.K28KummerWitness.rawAlpha_not_rational
#print sig Elkies28.K28KummerWitness.relationFactor_ne_zero
#print sig Elkies28.K28KummerWitness.product_ne_zero
#print axioms Elkies28.K28KummerWitness.rawAlpha_not_rational
#print axioms Elkies28.K28KummerWitness.relationFactor_ne_zero
#print axioms Elkies28.K28KummerWitness.product_ne_zero
