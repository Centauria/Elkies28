import LocalProductCertificate

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.K28Nineteen.UniformizerSquare

open New Elkies28.PositivityScout

variable (v : FinPlace K28Cubic.K)

/-- Odd-local Hensel normalization after removing an even power of a genuine
integral uniformizer. -/
theorem isSquare_algebraMap_of_uniformizer_pow_normalized_residue
    (h2 : (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal)
    (pi r s u : 𝓞 K28Cubic.K) (half : ℕ)
    (hpi0 : pi ≠ 0) (hpi : v.intValuation pi = WithZero.exp (-1))
    (hrs : r * s - 1 ∈ v.asIdeal)
    (hu : u - pi ^ (2 * half) * (r * r) ∈ v.asIdeal ^ (2 * half + 1)) :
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
  have hpival : ∀ e : ℕ, v.intValuation (pi ^ e) = WithZero.exp (-(e : ℤ)) := by
    intro e
    induction e with
    | zero => simp
    | succ e ih =>
        simp only [pow_succ, map_mul, ih, hpi, Nat.cast_add, Nat.cast_one]
        rw [← WithZero.exp_add]
        congr 1
        omega
  have hpow0 : pi ^ (2 * half) ≠ 0 := pow_ne_zero _ hpi0
  have hy0 : pi ^ (2 * half) * (r * r) ≠ 0 :=
    mul_ne_zero hpow0 (mul_ne_zero hr0 hr0)
  have hyval : v.intValuation (pi ^ (2 * half) * (r * r)) =
      WithZero.exp (-((2 * half : ℕ) : ℤ)) := by
    rw [map_mul, hpival, map_mul, hrv]
    simp
  have hnorm := isSquare_algebraMap_div_of_mem_pow_of_exact_intValuation
    v h2 u (pi ^ (2 * half) * (r * r)) 1 (2 * half)
    (by omega) hy0 hyval (by simpa [Nat.add_comm] using hu)
  have hysquare : IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (pi ^ (2 * half) * (r * r)))) := by
    refine ⟨algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (pi ^ half * r)), ?_⟩
    simp only [map_mul, map_pow]
    rw [show 2 * half = half + half by omega, pow_add]
    ring
  have hprod := hnorm.mul hysquare
  have hy0' : algebraMap (𝓞 K28Cubic.K) K28Cubic.K
      (pi ^ (2 * half) * (r * r)) ≠ 0 :=
    (FaithfulSMul.algebraMap_injective (𝓞 K28Cubic.K) K28Cubic.K).ne hy0
  have hy0'' : algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K
        (pi ^ (2 * half) * (r * r))) ≠ 0 :=
    (algebraMap K28Cubic.K (New.LocField v)).injective.ne hy0'
  rw [← div_mul_cancel₀
    (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K u)) hy0'']
  simpa only [map_div₀] using hprod

theorem isSquare_algebraMap_prod_of_row_certificates_uniformizer_residue
    (h2 : (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal)
    (pi : 𝓞 K28Cubic.K) (hpi0 : pi ≠ 0) (hpimem : pi ∈ v.asIdeal)
    (hpi : v.intValuation pi = WithZero.exp (-1))
    (xs : List (𝓞 K28Cubic.K × ℕ × 𝓞 K28Cubic.K))
    (half : ℕ) (r s : 𝓞 K28Cubic.K)
    (hrs : r * s - 1 ∈ v.asIdeal)
    (hsum : (xs.map fun q => q.2.1).sum = 2 * half)
    (hdigits : (xs.map fun q => q.2.2).prod - r * r ∈ v.asIdeal)
    (hxs : ∀ q ∈ xs, q.1 - pi ^ q.2.1 * q.2.2 ∈
      v.asIdeal ^ (q.2.1 + 1)) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (xs.map fun q => q.1).prod)) := by
  apply isSquare_algebraMap_of_uniformizer_pow_normalized_residue
    v h2 pi r s _ half hpi0 hpi hrs
  have h := prod_sub_pow_sum_mul_prod_mem xs hpimem hxs
  have hpiE : pi ^ (2 * half) ∈ v.asIdeal ^ (2 * half) :=
    Ideal.pow_mem_pow hpimem _
  have hcorr : pi ^ (2 * half) *
      ((xs.map fun q => q.2.2).prod - r * r) ∈ v.asIdeal ^ (2 * half + 1) := by
    have hm := Ideal.mul_mem_mul hpiE hdigits
    simpa only [pow_succ, pow_one] using hm
  have hout := (v.asIdeal ^ (2 * half + 1)).add_mem (by simpa only [hsum] using h) hcorr
  convert hout using 1 <;> ring

/-- Remove a global nonzero scale raised to an even power, not merely a square
residue.  This is what makes scaled-row certificates prove the original square. -/
theorem isSquare_of_scaled_square
    (c : 𝓞 K28Cubic.K) (hc : c ≠ 0) (x : 𝓞 K28Cubic.K) (half : ℕ)
    (h : IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (c ^ (2 * half) * x)))) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K x)) := by
  let F := algebraMap K28Cubic.K (New.LocField v)
  let G := algebraMap (𝓞 K28Cubic.K) K28Cubic.K
  have hcG : G c ≠ 0 := (FaithfulSMul.algebraMap_injective (𝓞 K28Cubic.K) K28Cubic.K).ne hc
  have hcF : F (G c) ≠ 0 := F.injective.ne hcG
  have hcroot : F (G (c ^ half)) ≠ 0 := by simpa only [map_pow] using pow_ne_zero half hcF
  have heven : F (G (c ^ (2 * half))) = F (G (c ^ half)) * F (G (c ^ half)) := by
    simp only [map_pow]
    rw [show 2 * half = half + half by omega, pow_add]
  obtain ⟨y, hy⟩ := h
  refine ⟨y * (F (G (c ^ half)))⁻¹, ?_⟩
  change F (G x) = _
  calc
    F (G x) = (F (G (c ^ (2 * half) * x))) * (F (G (c ^ half)) * F (G (c ^ half)))⁻¹ := by
      simp only [map_mul]
      rw [heven]
      field_simp
    _ = (y * y) * (F (G (c ^ half)) * F (G (c ^ half)))⁻¹ := by rw [hy]
    _ = (y * (F (G (c ^ half)))⁻¹) * (y * (F (G (c ^ half)))⁻¹) := by
      field_simp
      <;> ring

#print axioms isSquare_algebraMap_of_uniformizer_pow_normalized_residue
#print axioms isSquare_algebraMap_prod_of_row_certificates_uniformizer_residue
#print axioms isSquare_of_scaled_square

end Elkies28.K28Nineteen.UniformizerSquare
