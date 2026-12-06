import Lib.Adelic.Adeles.Basic
import LocalProductCertificate

/- Aggregate odd-local square normalization.  Individual factors need not be
squares: their total prime exponent is even and their product residue is square. -/

open scoped nonZeroDivisors
open Polynomial NumberField

namespace Elkies28.SmallFiveSquareScout

open New
open Elkies28.PositivityScout

variable (v : FinPlace K28Cubic.K)

theorem isSquare_algebraMap_of_prime_pow_normalized_residue
    (p : ℕ) [Fact p.Prime]
    (h2 : (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal)
    (hp : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (u r s : 𝓞 K28Cubic.K) (half : ℕ)
    (hrs : r * s - 1 ∈ v.asIdeal)
    (hu : u - (p : 𝓞 K28Cubic.K) ^ (2 * half) * (r * r) ∈
      v.asIdeal ^ (2 * half + 1)) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K u)) := by
  have hr : r ∉ v.asIdeal := by
    intro hr
    have hmem := v.asIdeal.sub_mem hrs (v.asIdeal.mul_mem_left s hr)
    have hone : (1 : 𝓞 K28Cubic.K) ∈ v.asIdeal := by
      simpa [mul_comm s r] using v.asIdeal.neg_mem hmem
    exact v.isPrime.ne_top (v.asIdeal.eq_top_of_isUnit_mem hone isUnit_one)
  have hr0 : r ≠ 0 := by
    intro hr0
    apply hr
    rw [hr0]
    exact Ideal.zero_mem _
  have hrv : v.intValuation r = 1 := v.intValuation_eq_one_iff.mpr hr
  have hp0 : (p : 𝓞 K28Cubic.K) ≠ 0 := by simp [NeZero.ne p]
  have hpow0 : (p : 𝓞 K28Cubic.K) ^ (2 * half) ≠ 0 := pow_ne_zero _ hp0
  have hy0 : (p : 𝓞 K28Cubic.K) ^ (2 * half) * (r * r) ≠ 0 :=
    mul_ne_zero hpow0 (mul_ne_zero hr0 hr0)
  have hyval : v.intValuation ((p : 𝓞 K28Cubic.K) ^ (2 * half) * (r * r)) =
      WithZero.exp (-((2 * half : ℕ) : ℤ)) := by
    rw [map_mul, map_mul,
      intValuation_natCast_pow_of_ramification_one v p hp hram, hrv]
    simp
  have hnorm := isSquare_algebraMap_div_of_mem_pow_of_exact_intValuation
    v h2 u ((p : 𝓞 K28Cubic.K) ^ (2 * half) * (r * r)) 1 (2 * half)
    (by omega) hy0 hyval (by simpa [Nat.add_comm] using hu)
  have hysquare : IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K
        ((p : 𝓞 K28Cubic.K) ^ (2 * half) * (r * r)))) := by
    refine ⟨algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K
        ((p : 𝓞 K28Cubic.K) ^ half * r)), ?_⟩
    simp only [map_mul, map_pow]
    rw [show 2 * half = half + half by omega, pow_add]
    ring
  have hprod := hnorm.mul hysquare
  have hy0' : algebraMap (𝓞 K28Cubic.K) K28Cubic.K
      ((p : 𝓞 K28Cubic.K) ^ (2 * half) * (r * r)) ≠ 0 :=
    (FaithfulSMul.algebraMap_injective (𝓞 K28Cubic.K) K28Cubic.K).ne hy0
  have hy0'' : algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K
        ((p : 𝓞 K28Cubic.K) ^ (2 * half) * (r * r))) ≠ 0 :=
    (algebraMap K28Cubic.K (New.LocField v)).injective.ne hy0'
  rw [← div_mul_cancel₀
    (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K u)) hy0'']
  simpa only [map_div₀] using hprod

/-- Turn the row congruences into one aggregate normalized square hypothesis. -/
theorem isSquare_algebraMap_prod_of_row_certificates_residue
    (p : ℕ) [Fact p.Prime]
    (h2 : (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal)
    (hp : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (xs : List (𝓞 K28Cubic.K × ℕ × 𝓞 K28Cubic.K))
    (half : ℕ) (r s : 𝓞 K28Cubic.K)
    (hrs : r * s - 1 ∈ v.asIdeal)
    (hsum : (xs.map fun q => q.2.1).sum = 2 * half)
    (hdigits : (xs.map fun q => q.2.2).prod - r * r ∈ v.asIdeal)
    (hxs : ∀ q ∈ xs, q.1 - (p : 𝓞 K28Cubic.K) ^ q.2.1 * q.2.2 ∈
      v.asIdeal ^ (q.2.1 + 1)) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (xs.map fun q => q.1).prod)) := by
  apply isSquare_algebraMap_of_prime_pow_normalized_residue
    v p h2 hp hram _ r s half hrs
  have h := prod_sub_pow_sum_mul_prod_mem xs
    (p_mem_of_liesOver_ramification_one v p hp hram) hxs
  have hpE : (p : 𝓞 K28Cubic.K) ^ (2 * half) ∈ v.asIdeal ^ (2 * half) :=
    Ideal.pow_mem_pow (p_mem_of_liesOver_ramification_one v p hp hram) _
  have hcorr : (p : 𝓞 K28Cubic.K) ^ (2 * half) *
      ((xs.map fun q => q.2.2).prod - r * r) ∈ v.asIdeal ^ (2 * half + 1) := by
    have hm := Ideal.mul_mem_mul hpE hdigits
    simpa only [pow_succ, pow_one] using hm
  have hout := (v.asIdeal ^ (2 * half + 1)).add_mem (by simpa only [hsum] using h) hcorr
  convert hout using 1 <;> ring

#print axioms isSquare_algebraMap_of_prime_pow_normalized_residue
#print axioms isSquare_algebraMap_prod_of_row_certificates_residue

end Elkies28.SmallFiveSquareScout
