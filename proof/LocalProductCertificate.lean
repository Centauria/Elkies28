import NormalizedSquare

open scoped nonZeroDivisors
open Polynomial NumberField

namespace Elkies28.PositivityScout

open New

/-- Aggregate row certificates `x ≃ p^e*d (mod I^(e+1))` without ever
constructing the enormous unreduced integer product. -/
theorem prod_sub_pow_sum_mul_prod_mem
    {I : Ideal (𝓞 K28Cubic.K)} {p : 𝓞 K28Cubic.K}
    (xs : List (𝓞 K28Cubic.K × ℕ × 𝓞 K28Cubic.K))
    (hp : p ∈ I)
    (hxs : ∀ q ∈ xs, q.1 - p ^ q.2.1 * q.2.2 ∈ I ^ (q.2.1 + 1)) :
    (xs.map fun q => q.1).prod -
        p ^ (xs.map fun q => q.2.1).sum * (xs.map fun q => q.2.2).prod ∈
      I ^ ((xs.map fun q => q.2.1).sum + 1) := by
  induction xs with
  | nil => simp
  | cons q xs ih =>
      rcases q with ⟨x, e, d⟩
      have hrow : x - p ^ e * d ∈ I ^ (e + 1) := hxs (x, e, d) (by simp)
      have hxs' : ∀ q ∈ xs, q.1 - p ^ q.2.1 * q.2.2 ∈ I ^ (q.2.1 + 1) :=
        fun q hq => hxs q (by simp [hq])
      have ih' := ih hxs'
      have hrow_le : x - p ^ e * d ∈ I ^ e :=
        Ideal.pow_le_pow_right (Nat.le_succ e) hrow
      have hped : p ^ e * d ∈ I ^ e :=
        Ideal.mul_mem_right d _ (Ideal.pow_mem_pow hp e)
      have hxpow : x ∈ I ^ e := by
        have h := Ideal.add_mem (I ^ e) hrow_le hped
        simpa only [sub_add_cancel] using h
      let E := (xs.map fun q => q.2.1).sum
      let A := (xs.map fun q => q.1).prod
      let D := (xs.map fun q => q.2.2).prod
      have hpE : p ^ E * D ∈ I ^ E := Ideal.mul_mem_right D _ (Ideal.pow_mem_pow hp E)
      have hterm₁ : (x - p ^ e * d) * (p ^ E * D) ∈ I ^ (e + E + 1) := by
        have h : (x - p ^ e * d) * (p ^ E * D) ∈ I ^ (e + 1) * I ^ E :=
          Ideal.mul_mem_mul hrow hpE
        have hideal : I ^ (e + 1) * I ^ E = I ^ (e + E + 1) := by
          rw [← pow_add]
          congr 1
          omega
        rwa [hideal] at h
      have hterm₂ : (A - p ^ E * D) * x ∈ I ^ (e + E + 1) := by
        have h : (A - p ^ E * D) * x ∈ I ^ (E + 1) * I ^ e :=
          Ideal.mul_mem_mul ih' hxpow
        have hideal : I ^ (E + 1) * I ^ e = I ^ (e + E + 1) := by
          rw [← pow_add]
          congr 1
          omega
        rwa [hideal] at h
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      simp only [pow_add, pow_one]
      rw [← pow_add]
      have hsum := Ideal.add_mem (I ^ (e + E + 1)) hterm₁ hterm₂
      convert hsum using 1 <;> ring

/-- The useful final specialization has all residue digits multiplying to one. -/
theorem isSquare_algebraMap_prod_of_row_certificates
    (v : FinPlace K28Cubic.K) (p : ℕ) [Fact p.Prime]
    (h2 : (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal)
    (hp : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (xs : List (𝓞 K28Cubic.K × ℕ × 𝓞 K28Cubic.K)) (e : ℕ)
    (hsum : (xs.map fun q => q.2.1).sum = 2 * e)
    (hdigits : (xs.map fun q => q.2.2).prod = 1)
    (hxs : ∀ q ∈ xs, q.1 - (p : 𝓞 K28Cubic.K) ^ q.2.1 * q.2.2 ∈
      v.asIdeal ^ (q.2.1 + 1)) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (xs.map fun q => q.1).prod)) := by
  apply isSquare_algebraMap_of_prime_pow_normalized v p h2 hp hram _ e
  have h := prod_sub_pow_sum_mul_prod_mem xs
    (p_mem_of_liesOver_ramification_one v p hp hram) hxs
  simpa only [hsum, hdigits, mul_one] using h

#print axioms Elkies28.PositivityScout.prod_sub_pow_sum_mul_prod_mem
#print axioms Elkies28.PositivityScout.isSquare_algebraMap_prod_of_row_certificates

end Elkies28.PositivityScout
