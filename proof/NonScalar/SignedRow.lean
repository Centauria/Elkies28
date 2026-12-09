import NonScalar.IdealBridge

/-! Merge sparse signed exponents and undo denominator clearing at the level of
actual fractional ideals. -/

open IsDedekindDomain
open scoped nonZeroDivisors

namespace K28NonScalar

/-- Add one coordinate to a list ordered by increasing column index, dropping zero powers. -/
def insertAdd {n : ℕ} (x : Fin n × ℤ) : List (Fin n × ℤ) → List (Fin n × ℤ)
  | [] => if x.2 = 0 then [] else [x]
  | y :: ys =>
    if x.1 < y.1 then
      if x.2 = 0 then y :: ys else x :: y :: ys
    else if x.1 = y.1 then
      let e := x.2 + y.2
      if e = 0 then ys else (x.1, e) :: ys
    else y :: insertAdd x ys

/-- Add the denominator powers to a signed row before testing the integral factorization. -/
def addPows {n : ℕ} (raw den : List (Fin n × ℤ)) : List (Fin n × ℤ) :=
  den.foldr insertAdd raw

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {n : ℕ}
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- Merging one coordinate multiplies its actual prime power into the evaluated product. -/
theorem primePowerProduct_insertAdd (v : Fin n → HeightOneSpectrum R)
    (x : Fin n × ℤ) (xs : List (Fin n × ℤ)) :
    primePowerProduct K v (insertAdd x xs) =
      FractionalIdeal.mk0 K (primeIdealNonzero (v x.1)) ^ x.2 * primePowerProduct K v xs := by
  induction xs with
  | nil => by_cases hx : x.2 = 0 <;> simp [insertAdd, hx]
  | cons y ys ih =>
    by_cases hlt : x.1 < y.1
    · by_cases hx : x.2 = 0 <;> simp [insertAdd, hlt, hx]
    · by_cases heq : x.1 = y.1
      · rewrite [insertAdd, if_neg hlt, if_pos heq]
        dsimp only
        by_cases hz : x.2 + y.2 = 0
        · simp only [hz, if_pos, primePowerProduct_cons, heq, ← mul_assoc,
            ← zpow_add, zpow_zero, one_mul]
        · simp only [hz, if_neg, primePowerProduct_cons, heq, ← mul_assoc, ← zpow_add]
          rfl
      · rw [insertAdd, if_neg hlt, if_neg heq, primePowerProduct_cons, ih,
          primePowerProduct_cons, mul_left_comm]

/-- The product identity does not depend on either list being sorted or duplicate-free. -/
theorem primePowerProduct_addPows (v : Fin n → HeightOneSpectrum R)
    (raw den : List (Fin n × ℤ)) :
    primePowerProduct K v (addPows raw den) =
      primePowerProduct K v raw * primePowerProduct K v den := by
  induction den with
  | nil => simp [addPows]
  | cons x xs ih =>
    change primePowerProduct K v (insertAdd x (addPows raw xs)) = _
    rw [primePowerProduct_insertAdd, ih, primePowerProduct_cons, mul_left_comm]

/-- Mapping column indices changes which family is evaluated, not the ideal product. -/
theorem primePowerProduct_map_index {m : ℕ} (v : Fin n → HeightOneSpectrum R)
    (f : Fin m → Fin n) (xs : List (Fin m × ℤ)) :
    primePowerProduct K v (xs.map fun x => (f x.1, x.2)) = primePowerProduct K (v ∘ f) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, primePowerProduct_cons, ih, Function.comp_apply]

/-- Mapping column indices changes which family is evaluated, not the integral ideal product. -/
theorem integralPrimePowerProduct_map_index {m : ℕ} (v : Fin n → HeightOneSpectrum R)
    (f : Fin m → Fin n) (xs : List (Fin m × ℕ)) :
    integralPrimePowerProduct v (xs.map fun x => (f x.1, x.2)) =
      integralPrimePowerProduct (v ∘ f) xs := by
  simp only [integralPrimePowerProduct, List.map_map, Function.comp_def]

/-- Removing certified denominator powers recovers the fractional principal ideal `span(x/d)`. -/
theorem primePowerProduct_eq_spanSingleton_div_of_addPows (v : Fin n → HeightOneSpectrum R)
    (row : List (Fin n × ℤ)) (den scaled : List (Fin n × ℕ)) {x d : R}
    (hmerge : addPows row (den.map fun z => (z.1, (z.2 : ℤ))) =
      scaled.map fun z => (z.1, (z.2 : ℤ)))
    (hscaled : integralPrimePowerProduct v scaled = Ideal.span {x})
    (hden : integralPrimePowerProduct v den = Ideal.span {d}) :
    (primePowerProduct K v row : FractionalIdeal R⁰ K) =
      FractionalIdeal.spanSingleton R⁰ (algebraMap R K x / algebraMap R K d) := by
  have hquot : primePowerProduct K v row =
      primePowerProduct K v (scaled.map fun z => (z.1, (z.2 : ℤ))) /
        primePowerProduct K v (den.map fun z => (z.1, (z.2 : ℤ))) := by
    apply eq_div_iff_mul_eq'.mpr
    rw [← primePowerProduct_addPows, hmerge]
  rw [hquot, Units.val_div_eq_div_val, coe_primePowerProduct_natCast K v scaled,
    coe_primePowerProduct_natCast K v den, hscaled, hden, FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_div_spanSingleton]

/-- Use an extended column family for the integral certificates, but recover the signed
product in the original family. The index map need not be injective for this identity. -/
theorem primePowerProduct_eq_spanSingleton_div_of_map_index_addPows {m : ℕ}
    (v : Fin n → HeightOneSpectrum R) (f : Fin m → Fin n)
    (row : List (Fin m × ℤ)) (den scaled : List (Fin n × ℕ)) {x d : R}
    (hmerge : addPows (row.map fun z => (f z.1, z.2)) (den.map fun z => (z.1, (z.2 : ℤ))) =
      scaled.map fun z => (z.1, (z.2 : ℤ)))
    (hscaled : integralPrimePowerProduct v scaled = Ideal.span {x})
    (hden : integralPrimePowerProduct v den = Ideal.span {d}) :
    (primePowerProduct K (v ∘ f) row : FractionalIdeal R⁰ K) =
      FractionalIdeal.spanSingleton R⁰ (algebraMap R K x / algebraMap R K d) := by
  rw [← primePowerProduct_map_index K v f row]
  exact primePowerProduct_eq_spanSingleton_div_of_addPows K v _ den scaled hmerge hscaled hden

end K28NonScalar
