import K28BDFPrimePower

/-!
# Inertia coefficients for the finite BDF prime-power sum

This file reduces prime-power summands to natural-number inertia coefficients.
At exponent one the coefficient retains exactly the degree-one places, so no
splitting information is hidden.  These are semantic identities for the actual
`New.vonMangoldtK`; no numerical threshold or generation is asserted.
-/

open scoped NumberField BigOperators
open IsDedekindDomain

namespace Elkies28.K28BDFPrimeCoefficient

noncomputable section

/-- The integer coefficient of `log p` in `New.vonMangoldtK K (p^e)`. -/
def coefficient (K : Type) [Field K] [NumberField K] (p e : ℕ) : ℕ :=
  ∑ v ∈ (New.finPlacesAbove K p).filter
    (fun v ↦ v.asIdeal.inertiaDeg ℤ ∣ e), v.asIdeal.inertiaDeg ℤ

lemma cast_coefficient (K : Type) [Field K] [NumberField K] (p e : ℕ) :
    (coefficient K p e : ℝ) =
      ∑ v ∈ (New.finPlacesAbove K p).filter
        (fun v ↦ v.asIdeal.inertiaDeg ℤ ∣ e), (v.asIdeal.inertiaDeg ℤ : ℝ) := by
  norm_num [coefficient]

theorem vonMangoldtK_prime_pow_eq_coefficient
    (K : Type) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime)
    {e : ℕ} (he : e ≠ 0) :
    New.vonMangoldtK K (p ^ e) = (coefficient K p e : ℝ) * Real.log p := by
  rw [New.vonMangoldtK_prime_pow K hp he, cast_coefficient]

/-- The coefficient uses only `log(p^e)/e`, making the grouped norm explicit. -/
theorem vonMangoldtK_prime_pow_eq_scaled_log
    (K : Type) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime)
    {e : ℕ} (he : e ≠ 0) :
    New.vonMangoldtK K (p ^ e) =
      ((coefficient K p e : ℝ) / e) * Real.log (p ^ e) := by
  rw [vonMangoldtK_prime_pow_eq_coefficient K hp he, Real.log_pow]
  have heR : (e : ℝ) ≠ 0 := by exact_mod_cast he
  field_simp

/-- At exponent one the coefficient selects exactly the degree-one places. -/
lemma coefficient_one (K : Type) [Field K] [NumberField K] (p : ℕ) :
    coefficient K p 1 =
      ∑ v ∈ (New.finPlacesAbove K p).filter
        (fun v ↦ v.asIdeal.inertiaDeg ℤ = 1), v.asIdeal.inertiaDeg ℤ := by
  simp [coefficient]

/-- The weighted summand at a prime power, as it occurs inside
`BDFExact.bdfPrimePowerSum`. -/
def weightedTerm (K : Type) [Field K] [NumberField K] (T n : ℕ) : ℝ :=
  2 * New.vonMangoldtK K n * (1 - Real.log n / Real.log T) / Real.sqrt n

lemma weightedTerm_prime_pow
    (K : Type) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime)
    {e : ℕ} (he : e ≠ 0) (T : ℕ) :
    weightedTerm K T (p ^ e) =
      2 * ((coefficient K p e : ℝ) / e) * Real.log (p ^ e) *
        (1 - Real.log (p ^ e) / Real.log T) / Real.sqrt (p ^ e) := by
  rw [weightedTerm, vonMangoldtK_prime_pow_eq_scaled_log K hp he]
  simp only [Nat.cast_pow]
  ring

/-- Every grouped BDF summand below the cutoff is nonnegative, so a numerical
certificate may discard unwanted prime-power terms when proving a lower bound. -/
lemma weightedTerm_nonneg_of_lt
    (K : Type) [Field K] [NumberField K] {T n : ℕ}
    (hT : 1 < T) (hn : n < T) : 0 ≤ weightedTerm K T n := by
  by_cases hn0 : n = 0
  · simp [weightedTerm, hn0]
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  have hTpos : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT)
  have hlogle : Real.log n ≤ Real.log T := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast hn.le
  have htent : 0 ≤ 1 - Real.log n / Real.log T := by
    have hratio : Real.log n / Real.log T ≤ 1 := (div_le_one hTpos).mpr hlogle
    linarith
  have hsqrt : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hvm : 0 ≤ New.vonMangoldtK K n := New.vonMangoldtK_nonneg K n
  unfold weightedTerm
  positivity

/-- Pointwise lower minorants give a lower bound for the literal BDF sum. -/
theorem sum_le_bdfPrimePowerSum_of_pointwise
    (K : Type) [Field K] [NumberField K] (T : ℕ) (L : ℕ → ℝ)
    (hL : ∀ n ∈ Finset.range T, L n ≤ weightedTerm K T n) :
    (∑ n ∈ Finset.range T, L n) ≤ BDFExact.bdfPrimePowerSum K T := by
  unfold BDFExact.bdfPrimePowerSum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have h := hL n hn
  unfold weightedTerm at h
  convert h using 1 <;> ring

#print axioms vonMangoldtK_prime_pow_eq_coefficient
#print axioms vonMangoldtK_prime_pow_eq_scaled_log
#print axioms weightedTerm_prime_pow
#print axioms weightedTerm_nonneg_of_lt
#print axioms sum_le_bdfPrimePowerSum_of_pointwise

end
end Elkies28.K28BDFPrimeCoefficient
