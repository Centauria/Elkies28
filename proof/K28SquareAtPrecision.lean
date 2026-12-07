import K28HenselSquareCompletion

/-! Powers-of-a-prime precision for an actual finite place.  The approximate
root may have any nonnegative valuation, not only valuation zero. -/

open NumberField IsDedekindDomain WithZero
open scoped NumberField

namespace Elkies28.K28SquareAtPrecision

noncomputable section

variable {K : Type} [Field K] [NumberField K]

/-- If the candidate root has additive valuation `n`, an error of additive
valuation at least `2*n + 2*t + 1` suffices, where `t` is the valuation of `2`. -/
theorem isSquare_of_sub_mul_mem_pow
    (v : HeightOneSpectrum (𝓞 K)) (t n : ℕ)
    (htwo : v.intValuation (2 : 𝓞 K) = exp (-(t : ℤ)))
    (x r : 𝓞 K) (hr : v.intValuation r = exp (-(n : ℤ)))
    (hx : x - r * r ∈ v.asIdeal ^ (2 * n + (2 * t + 1))) :
    IsSquare (algebraMap K (New.LocField v) (algebraMap (𝓞 K) K x)) := by
  let f : 𝓞 K →+* New.LocField v :=
    (algebraMap K (New.LocField v)).comp (algebraMap (𝓞 K) K)
  have hval (z : 𝓞 K) : Valued.v (f z) = v.intValuation z := by
    change Valued.v (algebraMap K (New.LocField v) (algebraMap (𝓞 K) K z)) = _
    rw [New.v_algebraMap_eq_valuation, v.valuation_of_algebraMap]
  change IsSquare (f x)
  have hrs : Valued.v (f r * f r) = exp (-(n : ℤ)) * exp (-(n : ℤ)) := by
    rw [Valuation.map_mul, hval, hr]
  have hr0 : f r * f r ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at hrs
    exact (mul_ne_zero exp_ne_zero exp_ne_zero) hrs.symm
  have hdiff : Valued.v (f (x - r * r)) ≤ exp (-((2 * n + (2 * t + 1) : ℕ) : ℤ)) := by
    rw [hval]
    exact (v.intValuation_le_pow_iff_mem _ _).mpr hx
  have h2v : Valued.v (2 : New.LocField v) = exp (-(t : ℤ)) := by
    rw [← map_ofNat f 2, hval, htwo]
  have hcalc : f x / (f r * f r) - 1 = f (x - r * r) / (f r * f r) := by
    rw [map_sub, map_mul, div_sub_one hr0]
  have hq : Valued.v (f x / (f r * f r) - 1) ≤ Valued.v (4 : New.LocField v) * exp (-1 : ℤ) := by
    rw [hcalc, Valuation.map_div, hrs,
      show (4 : New.LocField v) = 2 * 2 by norm_num, Valuation.map_mul, h2v]
    calc
      _ ≤ exp (-((2 * n + (2 * t + 1) : ℕ) : ℤ)) /
          (exp (-(n : ℤ)) * exp (-(n : ℤ))) := by
            gcongr
            exact WithZero.zero_le _
      _ = _ := by
        rw [← exp_add, ← exp_sub, ← exp_add, ← exp_add]
        congr 1
        push_cast
        ring
  have hs : IsSquare (f x / (f r * f r)) := New.isSquare_of_v_sub_one_le (v := v) hq
  have hprod := hs.mul (show IsSquare (f r * f r) from ⟨f r, rfl⟩)
  rwa [div_mul_cancel₀ _ hr0] at hprod

/-- Aggregate congruences with a common extra precision `d` and variable
prime-power factors. No exact valuation per row is required. -/
theorem product_sub_pow_mul_product_mem {R : Type*} [CommRing R]
    (I : Ideal R) (p : R) (hp : p ∈ I) (d : ℕ)
    (xs : List (R × ℕ × R))
    (hxs : ∀ q ∈ xs, q.1 - p ^ q.2.1 * q.2.2 ∈ I ^ (q.2.1 + d)) :
    (xs.map fun q => q.1).prod - p ^ (xs.map fun q => q.2.1).sum *
        (xs.map fun q => q.2.2).prod ∈ I ^ ((xs.map fun q => q.2.1).sum + d) := by
  induction xs with
  | nil => simp
  | cons q xs ih =>
    rcases q with ⟨x, e, a⟩
    let E := (xs.map fun q => q.2.1).sum
    let X := (xs.map fun q => q.1).prod
    let A := (xs.map fun q => q.2.2).prod
    have hx : x - p ^ e * a ∈ I ^ (e + d) := hxs _ List.mem_cons_self
    have hX : X - p ^ E * A ∈ I ^ (E + d) := ih (fun q hq => hxs q (List.mem_cons_of_mem _ hq))
    have ha : p ^ e * a ∈ I ^ e := Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp _)
    have hA : p ^ E * A ∈ I ^ E := Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp _)
    have hx' : x ∈ I ^ e := by
      have := Ideal.add_mem (I ^ e) (Ideal.pow_le_pow_right (Nat.le_add_right _ _) hx) ha
      rwa [sub_add_cancel] at this
    have h₁ : (x - p ^ e * a) * (p ^ E * A) ∈ I ^ (e + E + d) := by
      simpa only [← pow_add, show e + d + E = e + E + d by omega] using Ideal.mul_mem_mul hx hA
    have h₂ : x * (X - p ^ E * A) ∈ I ^ (e + E + d) := by
      simpa only [← pow_add, Nat.add_assoc] using Ideal.mul_mem_mul hx' hX
    change x * X - p ^ (e + E) * (a * A) ∈ I ^ (e + E + d)
    have heq : x * X - p ^ (e + E) * (a * A) =
        (x - p ^ e * a) * (p ^ E * A) + x * (X - p ^ E * A) := by
      rw [pow_add]
      ring
    rw [heq]
    exact Ideal.add_mem _ h₁ h₂

#print sig isSquare_of_sub_mul_mem_pow
#print sig product_sub_pow_mul_product_mem
#print axioms isSquare_of_sub_mul_mem_pow
#print axioms product_sub_pow_mul_product_mem

end
end Elkies28.K28SquareAtPrecision
