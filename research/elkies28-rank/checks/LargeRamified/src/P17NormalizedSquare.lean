import P17HenselBridge
import K28PrimeFromLinearFactor

open scoped nonZeroDivisors
open Polynomial NumberField

namespace Elkies28.PositivityScout

open New

variable (v : FinPlace K28Cubic.K)

/-- An integral numerator and denominator whose difference has sufficiently
high valuation determine a local square. -/
theorem isSquare_algebraMap_div_of_mem_pow_of_exact_intValuation
    (h2 : (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal)
    (x y : 𝓞 K28Cubic.K) (n e : ℕ) (hn : 1 ≤ n) (hy0 : y ≠ 0)
    (hy : v.intValuation y =
      WithZero.exp (-(e : ℤ)))
    (hxy : x - y ∈ v.asIdeal ^ (n + e)) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v)
      ((algebraMap (𝓞 K28Cubic.K) K28Cubic.K x) /
        (algebraMap (𝓞 K28Cubic.K) K28Cubic.K y))) := by
  have hy0' : algebraMap (𝓞 K28Cubic.K) K28Cubic.K y ≠ 0 := by
    intro h
    apply hy0
    apply IsFractionRing.injective (𝓞 K28Cubic.K) K28Cubic.K
    simpa using h
  have hy0'' : algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K y) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K28Cubic.K (New.LocField v)).injective).2 hy0'
  have hdiff : Valued.v (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (x - y))) ≤
      WithZero.exp (-((n + e : ℕ) : ℤ)) := by
    rw [v_algebraMap_eq_valuation, v.valuation_of_algebraMap]
    exact (v.intValuation_le_pow_iff_mem (x - y) (n + e)).mpr hxy
  have hyval : Valued.v (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K y)) = WithZero.exp (-(e : ℤ)) := by
    rw [v_algebraMap_eq_valuation, v.valuation_of_algebraMap, hy]
  have heq : algebraMap K28Cubic.K (New.LocField v)
      ((algebraMap (𝓞 K28Cubic.K) K28Cubic.K x) /
        (algebraMap (𝓞 K28Cubic.K) K28Cubic.K y) - 1) =
      algebraMap K28Cubic.K (New.LocField v)
        (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (x - y)) /
      algebraMap K28Cubic.K (New.LocField v)
        (algebraMap (𝓞 K28Cubic.K) K28Cubic.K y) := by
    simp only [map_sub, map_one]
    rw [map_div₀]
    field_simp [hy0'']
  have hval : Valued.v (algebraMap K28Cubic.K (New.LocField v)
      ((algebraMap (𝓞 K28Cubic.K) K28Cubic.K x) /
        (algebraMap (𝓞 K28Cubic.K) K28Cubic.K y) - 1)) < 1 := by
    rw [heq, Valuation.map_div, hyval]
    calc
      Valued.v (algebraMap K28Cubic.K (New.LocField v)
          (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (x - y))) /
          WithZero.exp (-(e : ℤ)) ≤
          WithZero.exp (-((n + e : ℕ) : ℤ)) / WithZero.exp (-(e : ℤ)) := by
            gcongr
            exact WithZero.zero_le _
      _ = WithZero.exp (-(n : ℤ)) := by
            rw [← WithZero.exp_sub]
            congr 1
            omega
      _ < 1 := by
            rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
            omega
  exact New.isSquare_of_v_sub_one_lt_one h2 (by simpa only [map_sub, map_one] using hval)

theorem p_mem_of_liesOver_ramification_one (p : ℕ) [Fact p.Prime]
    (hp : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hram : v.asIdeal.ramificationIdx ℤ = 1) :
    (p : 𝓞 K28Cubic.K) ∈ v.asIdeal := by
  letI : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hp
  have h := Ideal.dvd_span_singleton.mp
    (SeventeenCertificate.HenselBridge.prime_pow_dvd_span_of_int_pow_dvd
      v p (p : ℤ) 1 hram (by simpa using dvd_refl (p : ℤ)))
  simpa using h

theorem p_not_mem_pow_two_of_liesOver_ramification_one (p : ℕ) [Fact p.Prime]
    (hp : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hram : v.asIdeal.ramificationIdx ℤ = 1) :
    (p : 𝓞 K28Cubic.K) ∉ v.asIdeal ^ 2 := by
  letI : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hp
  intro hmem
  have hd : (p : ℤ) ^ 2 ∣ (p : ℤ) :=
    SeventeenCertificate.HenselBridge.int_pow_dvd_of_map_mem_pow
      v p (p : ℤ) 2 hram (by simpa using hmem)
  have hdNat : p ^ 2 ∣ p := by exact_mod_cast hd
  have hd' : p * p ∣ p * 1 := by simpa [pow_two] using hdNat
  exact (Fact.out : p.Prime).not_dvd_one
    (Nat.dvd_of_mul_dvd_mul_left (Fact.out : p.Prime).pos hd')

/-- At an unramified rational prime, the exact integer valuation of `p^e` is
one unit of the place valuation per factor of `p`. -/
theorem intValuation_natCast_pow_of_ramification_one
    (p : ℕ) [Fact p.Prime]
    (hp : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hram : v.asIdeal.ramificationIdx ℤ = 1) (e : ℕ) :
    v.intValuation ((p : 𝓞 K28Cubic.K) ^ e) = WithZero.exp (-(e : ℤ)) := by
  have hp1 : v.intValuation (p : 𝓞 K28Cubic.K) = WithZero.exp (-1) := by
    simpa using Elkies28.ParityCertificate.intValuation_eq_exp_neg_of_mem_pow_not_mem_pow_succ
      v (x := ((p : ℤ) : 𝓞 K28Cubic.K)) (by exact_mod_cast (NeZero.ne p))
      (n := 1) (by simpa using p_mem_of_liesOver_ramification_one v p hp hram)
      (by simpa using p_not_mem_pow_two_of_liesOver_ramification_one v p hp hram)
  induction e with
  | zero => simp
  | succ e ih =>
      simp only [pow_succ, map_mul, ih, hp1, Nat.cast_add, Nat.cast_one]
      rw [← WithZero.exp_add]
      congr 1
      omega

/-- Odd local squares can be certified after removing the even rational-prime
valuation. The congruence is exactly `u ≡ p^(2e) (mod v^(2e+1))`. -/
theorem isSquare_algebraMap_of_prime_pow_normalized
    (p : ℕ) [Fact p.Prime]
    (h2 : (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal)
    (hp : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (u : 𝓞 K28Cubic.K) (e : ℕ)
    (hu : u - (p : 𝓞 K28Cubic.K) ^ (2 * e) ∈ v.asIdeal ^ (2 * e + 1)) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K u)) := by
  have hp0 : (p : 𝓞 K28Cubic.K) ≠ 0 := by simp [NeZero.ne p]
  have hpow0 : (p : 𝓞 K28Cubic.K) ^ (2 * e) ≠ 0 := pow_ne_zero _ hp0
  have hnorm := isSquare_algebraMap_div_of_mem_pow_of_exact_intValuation
    v h2 u ((p : 𝓞 K28Cubic.K) ^ (2 * e)) 1 (2 * e) (by omega) hpow0
    (intValuation_natCast_pow_of_ramification_one v p hp hram (2 * e))
    (by simpa [Nat.add_comm] using hu)
  have hpsquare : IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K
        ((p : 𝓞 K28Cubic.K) ^ (2 * e)))) := by
    refine ⟨algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K ((p : 𝓞 K28Cubic.K) ^ e)), ?_⟩
    simp only [map_pow, ← pow_two, ← pow_mul, Nat.mul_comm]
  have hprod := hnorm.mul hpsquare
  have hp0' : algebraMap (𝓞 K28Cubic.K) K28Cubic.K
      ((p : 𝓞 K28Cubic.K) ^ (2 * e)) ≠ 0 := by
    intro h
    apply hpow0
    apply IsFractionRing.injective (𝓞 K28Cubic.K) K28Cubic.K
    simpa using h
  have hp0'' : algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K
        ((p : 𝓞 K28Cubic.K) ^ (2 * e))) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K28Cubic.K (New.LocField v)).injective).2 hp0'
  simpa only [map_div₀, map_mul, div_mul_cancel₀ _ hp0''] using hprod

#print axioms Elkies28.PositivityScout.isSquare_algebraMap_of_prime_pow_normalized

end Elkies28.PositivityScout
