/-
Copyright: research draft for the Elkies28 rank project (member m1, swarm smx41rtfi).

# The norm-square condition on square classes of an odd-degree extension

For `K/ℚ` of odd degree `d = 2k+1` and `c : ℚ`:

* `Algebra.norm ℚ (algebraMap ℚ K c) = c ^ d = c * (c ^ k) ^ 2`, so the norm map, read
  modulo squares, is the *identity* on rational square classes;
* `K` has no quadratic subfield, so a rational number that is a square in `K` is already
  a square in `ℚ`.

Consequences for the norm-square filter `{y : Kˣ : IsSquare (N y)}`:

1. every rational square class is the class of a norm (`norm_algebraMap_eq_mul_sq`), so
   `N` induces a *surjection* `Kˣ ⧸ Kˣ² → ℚˣ ⧸ ℚˣ²` and the norm-square subgroup is its
   kernel modulo squares: it has codimension exactly `dim ℚˣ ⧸ ℚˣ²`;
2. the norm-square condition removes exactly the rational square classes and no rational
   information beyond that (`isSquare_algebraMap_iff`), and on rational elements alone it
   is equivalent to being a rational square (`isSquare_norm_algebraMap_iff`).

For the Elkies28 field with `S` the 26 primes above the 12 bad rational primes this gives
`29 - 13 = 16` for the surviving `S`-unit square-class dimension (see the report); the
number `8` is not reachable from the norm condition alone.
-/

import Mathlib

open Polynomial

namespace Elkies28.NormSquareSplitting

section OddDegree

variable {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]

/-- **Odd degree means no quadratic subfield.**  A rational number that becomes a square
in `K` was already a square in `ℚ`.  Equivalently, the map on square classes
`ℚˣ ⧸ ℚˣ² → Kˣ ⧸ Kˣ²` is injective. -/
theorem isSquare_algebraMap_iff (hodd : Odd (Module.finrank ℚ K)) (c : ℚ) :
    IsSquare (algebraMap ℚ K c) ↔ IsSquare c := by
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    by_cases hmem : y ∈ (algebraMap ℚ K).range
    · obtain ⟨a, rfl⟩ := hmem
      exact ⟨a, (algebraMap ℚ K).injective (by rw [map_mul]; exact hy)⟩
    · exfalso
      have hint : IsIntegral ℚ y := Algebra.IsIntegral.isIntegral y
      have hge : 2 ≤ (minpoly ℚ y).natDegree :=
        (minpoly.two_le_natDegree_iff hint).mpr hmem
      have hroot : aeval y (X ^ 2 - C c) = 0 := by
        rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hy, ← pow_two,
          sub_self]
      have hdvd : minpoly ℚ y ∣ X ^ 2 - C c := minpoly.dvd ℚ y hroot
      have hne : (X ^ 2 - C c : ℚ[X]) ≠ 0 := by
        intro h
        have hc := congrArg (fun p : ℚ[X] => p.coeff 2) h
        simp at hc
      have hle : (minpoly ℚ y).natDegree ≤ 2 := by
        have h := natDegree_le_of_dvd hdvd hne
        simpa using h
      have hdeg : (minpoly ℚ y).natDegree = 2 := le_antisymm hle hge
      have hdvd2 : 2 ∣ Module.finrank ℚ K := hdeg ▸ minpoly.degree_dvd hint
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvd2)
  · rintro ⟨a, rfl⟩
    exact ⟨algebraMap ℚ K a, by rw [← map_mul]⟩

/-- **The norm of a rational element is that element times a square**, because the degree
is odd.  Hence the map induced by the norm on square classes is surjective onto
`ℚˣ ⧸ ℚˣ²`: every rational square class is a norm class. -/
theorem norm_algebraMap_eq_mul_sq (hodd : Odd (Module.finrank ℚ K)) (c : ℚ) :
    ∃ s : ℚ, Algebra.norm ℚ (algebraMap ℚ K c) = c * s ^ 2 := by
  obtain ⟨k, hk⟩ := hodd
  refine ⟨c ^ k, ?_⟩
  rw [Algebra.norm_algebraMap, hk,
    show 2 * k + 1 = 1 + k * 2 by ring, pow_add, pow_one, pow_mul]

/-- On *rational* elements the norm-square condition is exactly the rational square
condition: no rational square class is lost and none is gained. -/
theorem isSquare_norm_algebraMap_iff (hodd : Odd (Module.finrank ℚ K)) (c : ℚ) :
    IsSquare (Algebra.norm ℚ (algebraMap ℚ K c)) ↔ IsSquare c := by
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht⟩
    obtain ⟨k, hk⟩ := hodd
    rw [Algebra.norm_algebraMap, hk] at ht
    rcases eq_or_ne c 0 with hc0 | hc0
    · subst hc0
      exact ⟨0, by norm_num⟩
    · refine ⟨t / c ^ k, ?_⟩
      have hfac : c ^ (2 * k + 1) = c * (c ^ k) ^ 2 := by
        rw [show 2 * k + 1 = 1 + k * 2 by ring, pow_add, pow_one, pow_mul]
      rw [hfac] at ht
      field_simp
      nlinarith [ht]
  · rintro ⟨a, rfl⟩
    refine ⟨a ^ Module.finrank ℚ K, ?_⟩
    rw [Algebra.norm_algebraMap, ← mul_pow, ← pow_two]

/-- **Surjectivity of the norm on square classes.**  Every nonzero rational square class
is the class of a norm: take `y = c` itself, whose norm is `c` times a square. -/
theorem exists_norm_div_rat_isSquare (hodd : Odd (Module.finrank ℚ K)) {c : ℚ} (hc : c ≠ 0) :
    ∃ y : K, IsSquare (Algebra.norm ℚ y / c) := by
  refine ⟨algebraMap ℚ K c, ?_⟩
  obtain ⟨s, hs⟩ := norm_algebraMap_eq_mul_sq hodd c
  refine ⟨s, ?_⟩
  rw [hs]
  field_simp

/-- A cubic field has odd degree, so the previous lemmas apply to it. -/
theorem odd_finrank_of_eq_three (h : Module.finrank ℚ K = 3) : Odd (Module.finrank ℚ K) := by
  rw [h]
  decide

/-- Cubic form of `isSquare_algebraMap_iff`: a rational number that is a square in a
cubic field is a square in `ℚ`. -/
theorem isSquare_algebraMap_iff_of_finrank_three (h : Module.finrank ℚ K = 3) (c : ℚ) :
    IsSquare (algebraMap ℚ K c) ↔ IsSquare c :=
  isSquare_algebraMap_iff (odd_finrank_of_eq_three h) c

/-- Cubic form of `isSquare_norm_algebraMap_iff`. -/
theorem isSquare_norm_algebraMap_iff_of_finrank_three (h : Module.finrank ℚ K = 3) (c : ℚ) :
    IsSquare (Algebra.norm ℚ (algebraMap ℚ K c)) ↔ IsSquare c :=
  isSquare_norm_algebraMap_iff (odd_finrank_of_eq_three h) c

/-- **The norm-square condition sees exactly the rational square class of a scalar.**
Scaling `y` by `c : ℚ` multiplies the norm square class by the class of `c`, and by
nothing else: `N(c·y)/N(y) = c^d ≡ c` modulo squares for odd `d`. -/
theorem isSquare_norm_rat_mul_div (hodd : Odd (Module.finrank ℚ K)) (c : ℚ) {y : K}
    (hy : Algebra.norm ℚ y ≠ 0) :
    IsSquare (Algebra.norm ℚ (algebraMap ℚ K c * y) / Algebra.norm ℚ y) ↔ IsSquare c := by
  have hfac : ∀ k : ℕ, c ^ (2 * k + 1) = c * (c ^ k) ^ 2 := by
    intro k
    rw [show 2 * k + 1 = 1 + k * 2 by ring, pow_add, pow_one, pow_mul]
  obtain ⟨k, hk⟩ := hodd
  rw [map_mul, Algebra.norm_algebraMap, hk, hfac k, mul_div_assoc,
    div_self hy, mul_one]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht⟩
    rcases eq_or_ne c 0 with hc0 | hc0
    · subst hc0
      exact ⟨0, by norm_num⟩
    · refine ⟨t / c ^ k, ?_⟩
      field_simp
      nlinarith [ht]
  · intro h
    exact h.mul ⟨c ^ k, pow_two _⟩

end OddDegree

#print axioms Elkies28.NormSquareSplitting.isSquare_norm_rat_mul_div

#print axioms Elkies28.NormSquareSplitting.isSquare_algebraMap_iff
#print axioms Elkies28.NormSquareSplitting.norm_algebraMap_eq_mul_sq
#print axioms Elkies28.NormSquareSplitting.isSquare_norm_algebraMap_iff
#print axioms Elkies28.NormSquareSplitting.exists_norm_div_rat_isSquare
#print axioms Elkies28.NormSquareSplitting.isSquare_algebraMap_iff_of_finrank_three
#print axioms Elkies28.NormSquareSplitting.isSquare_norm_algebraMap_iff_of_finrank_three

end Elkies28.NormSquareSplitting
