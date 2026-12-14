import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! # Assembling explicit integral-ideal factorizations

A list of pairwise distinct height-one primes with natural exponents determines an
integral ideal.  If every listed prime power divides a principal ideal, their product
divides it as well: recall that `J ∣ I` is equivalent to `I ≤ J` for ideals.  Equality
of absolute norms then upgrades this divisibility to equality.

The file also evaluates absolute norms on finite lists and turns a principal-ideal
factorization into a relation in the ordinary ideal class group.
-/

open IsDedekindDomain
open scoped nonZeroDivisors

namespace K28NonScalar.Factorization

noncomputable section

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- The product of the powers in a finite list of ideal-exponent pairs. -/
def powerProduct (xs : List (Ideal R × ℕ)) : Ideal R :=
  (xs.map fun x => x.1 ^ x.2).prod

omit [IsDedekindDomain R] in
@[simp] theorem powerProduct_nil : powerProduct ([] : List (Ideal R × ℕ)) = 1 := rfl

omit [IsDedekindDomain R] in
@[simp] theorem powerProduct_cons (x : Ideal R × ℕ) (xs : List (Ideal R × ℕ)) :
    powerProduct (x :: xs) = x.1 ^ x.2 * powerProduct xs := rfl

/-- Absolute norm computes a finite product of ideal powers entry by entry. -/
theorem absNorm_powerProduct (xs : List (Ideal R × ℕ)) :
    (powerProduct xs).absNorm = (xs.map fun x => x.1.absNorm ^ x.2).prod := by
  simp only [powerProduct, map_list_prod, List.map_map, Function.comp_def, map_pow]

omit [IsDedekindDomain R] in
/-- An ideal is coprime to a product if it is coprime to every factor. -/
theorem isCoprime_list_prod_right (I : Ideal R) (xs : List (Ideal R))
    (h : ∀ J ∈ xs, IsCoprime I J) : IsCoprime I xs.prod := by
  induction xs with
  | nil =>
      simp only [List.prod_nil, Ideal.one_eq_top]
      exact Ideal.isCoprime_iff_sup_eq.mpr (by simp)
  | cons J xs ih =>
      rw [List.prod_cons]
      exact (h J (by simp)).mul_right
        (ih fun P hP => h P (List.mem_cons_of_mem J hP))

/-- Containment in every member of a pairwise-coprime list implies containment in its product. -/
theorem le_list_prod_of_pairwise_isCoprime (I : Ideal R) (xs : List (Ideal R))
    (hcoprime : xs.Pairwise IsCoprime) (hle : ∀ J ∈ xs, I ≤ J) : I ≤ xs.prod := by
  induction xs with
  | nil => simp only [List.prod_nil, Ideal.one_eq_top, le_top]
  | cons J xs ih =>
      obtain ⟨hJ, hxs⟩ := List.pairwise_cons.mp hcoprime
      rw [List.prod_cons]
      exact Ideal.dvd_iff_le.mp ((isCoprime_list_prod_right J xs hJ).mul_dvd
        (Ideal.dvd_iff_le.mpr (hle J (by simp)))
        (Ideal.dvd_iff_le.mpr
          (ih hxs fun P hP => hle P (List.mem_cons_of_mem J hP))))

/-- Divisibility form of `le_list_prod_of_pairwise_isCoprime`. -/
theorem list_prod_dvd_of_pairwise_isCoprime {I : Ideal R} {xs : List (Ideal R)}
    (hcoprime : xs.Pairwise IsCoprime) (hdvd : ∀ J ∈ xs, J ∣ I) : xs.prod ∣ I := by
  apply Ideal.dvd_iff_le.mpr
  exact le_list_prod_of_pairwise_isCoprime I xs hcoprime
    (fun J hJ => Ideal.dvd_iff_le.mp (hdvd J hJ))

/-- The product of powers of the height-one primes in a finite list. -/
def primePowerProduct (xs : List (HeightOneSpectrum R × ℕ)) : Ideal R :=
  powerProduct (xs.map fun x => (x.1.asIdeal, x.2))

omit [IsDedekindDomain R] in
@[simp] theorem primePowerProduct_nil :
    primePowerProduct ([] : List (HeightOneSpectrum R × ℕ)) = 1 := rfl

omit [IsDedekindDomain R] in
@[simp] theorem primePowerProduct_cons (x : HeightOneSpectrum R × ℕ)
    (xs : List (HeightOneSpectrum R × ℕ)) :
    primePowerProduct (x :: xs) = x.1.asIdeal ^ x.2 * primePowerProduct xs := rfl

/-- Absolute norm of an explicit product of height-one prime powers. -/
theorem absNorm_primePowerProduct (xs : List (HeightOneSpectrum R × ℕ)) :
    (primePowerProduct xs).absNorm =
      (xs.map fun x => x.1.asIdeal.absNorm ^ x.2).prod := by
  simp only [primePowerProduct, absNorm_powerProduct, List.map_map, Function.comp_def]

/-- Pairwise distinct prime powers dividing `I` assemble into a product dividing `I`.
No norm hypothesis is needed for this step. -/
theorem primePowerProduct_dvd_of_pairwise_ne {I : Ideal R}
    {xs : List (HeightOneSpectrum R × ℕ)}
    (hdist : xs.Pairwise fun x y => x.1 ≠ y.1)
    (hfac : ∀ x ∈ xs, x.1.asIdeal ^ x.2 ∣ I) : primePowerProduct xs ∣ I := by
  simp only [primePowerProduct, powerProduct, List.map_map, Function.comp_def]
  apply list_prod_dvd_of_pairwise_isCoprime
  · rw [List.pairwise_map]
    apply hdist.imp
    intro x y hxy
    exact x.1.isCoprime_pow_of_ne y.1 hxy x.2 y.2
  · intro J hJ
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hJ
    exact hfac x hx

/-- Containment and equality of absolute norms certify equality of ideals. -/
theorem eq_of_le_of_absNorm_eq [Ring.HasFiniteQuotients R] {I J : Ideal R}
    (hle : I ≤ J) (hnorm : I.absNorm = J.absNorm) : I = J := by
  obtain rfl | hJ := eq_or_ne J ⊥
  · exact le_bot_iff.mp hle
  obtain ⟨L, rfl⟩ := Ideal.dvd_iff_le.mpr hle
  rw [map_mul] at hnorm
  have hL : L.absNorm = 1 :=
    mul_left_cancel₀ (Ideal.absNorm_eq_zero_iff.not.mpr hJ)
      (hnorm.trans (mul_one _).symm)
  rw [Ideal.absNorm_eq_one_iff.mp hL, Ideal.mul_top]

/-- A divisor of a principal ideal with the same absolute norm is the whole principal ideal.
In particular, this applies to the ring of integers of a number field. -/
theorem eq_span_singleton_of_dvd_of_absNorm_eq [Ring.HasFiniteQuotients R]
    [Module.Finite ℤ R] [Module.Free ℤ R] {x : R} {J : Ideal R}
    (hdiv : J ∣ Ideal.span {x})
    (hnorm : J.absNorm = (Algebra.norm ℤ x).natAbs) : J = Ideal.span {x} := by
  symm
  apply eq_of_le_of_absNorm_eq (Ideal.dvd_iff_le.mp hdiv)
  rw [Ideal.absNorm_span_singleton, hnorm]

/-- Assemble individual prime-power divisibility certificates and compare the product's norm. -/
theorem primePowerProduct_eq_span_singleton [Ring.HasFiniteQuotients R]
    [Module.Finite ℤ R] [Module.Free ℤ R] {x : R}
    {xs : List (HeightOneSpectrum R × ℕ)}
    (hdist : xs.Pairwise fun x y => x.1 ≠ y.1)
    (hfac : ∀ p ∈ xs, p.1.asIdeal ^ p.2 ∣ Ideal.span {x})
    (hnorm : (primePowerProduct xs).absNorm = (Algebra.norm ℤ x).natAbs) :
    primePowerProduct xs = Ideal.span {x} :=
  eq_span_singleton_of_dvd_of_absNorm_eq
    (primePowerProduct_dvd_of_pairwise_ne hdist hfac) hnorm

/-- The class of the nonzero integral ideal underlying a height-one prime. -/
def primeClass (v : HeightOneSpectrum R) : ClassGroup R :=
  ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩

/-- The multiplicative class product attached to a prime-power list. -/
def primeClassProduct (xs : List (HeightOneSpectrum R × ℕ)) : ClassGroup R :=
  (xs.map fun x => primeClass x.1 ^ x.2).prod

/-- The corresponding additive class sum, with exponents cast to integers. -/
def primeClassSum (xs : List (HeightOneSpectrum R × ℕ)) : Additive (ClassGroup R) :=
  (xs.map fun x => (x.2 : ℤ) • Additive.ofMul (primeClass x.1)).sum

@[simp] theorem primeClassProduct_nil :
    primeClassProduct ([] : List (HeightOneSpectrum R × ℕ)) = 1 := rfl

@[simp] theorem primeClassProduct_cons (x : HeightOneSpectrum R × ℕ)
    (xs : List (HeightOneSpectrum R × ℕ)) :
    primeClassProduct (x :: xs) = primeClass x.1 ^ x.2 * primeClassProduct xs := rfl

@[simp] theorem primeClassSum_nil :
    primeClassSum ([] : List (HeightOneSpectrum R × ℕ)) = 0 := rfl

@[simp] theorem primeClassSum_cons (x : HeightOneSpectrum R × ℕ)
    (xs : List (HeightOneSpectrum R × ℕ)) :
    primeClassSum (x :: xs) =
      (x.2 : ℤ) • Additive.ofMul (primeClass x.1) + primeClassSum xs := rfl

/-- The additive class sum is the additive form of the multiplicative class product. -/
theorem primeClassSum_eq_ofMul_product (xs : List (HeightOneSpectrum R × ℕ)) :
    primeClassSum xs = Additive.ofMul (primeClassProduct xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [primeClassSum_cons, ih, primeClassProduct_cons]
      change Additive.ofMul (primeClass x.1 ^ x.2) + Additive.ofMul (primeClassProduct xs) =
        Additive.ofMul (primeClass x.1 ^ x.2 * primeClassProduct xs)
      rfl

/-- A principal ideal factorization gives a multiplicative class relation. -/
theorem primeClassProduct_eq_one_of_factorization {x : R}
    {xs : List (HeightOneSpectrum R × ℕ)}
    (hfac : primePowerProduct xs = Ideal.span {x}) : primeClassProduct xs = 1 := by
  simp only [primeClassProduct, primeClass, ← map_pow]
  let f : HeightOneSpectrum R × ℕ → (Ideal R)⁰ := fun p =>
    ⟨p.1.asIdeal, mem_nonZeroDivisors_of_ne_zero p.1.ne_bot⟩ ^ p.2
  change (xs.map (ClassGroup.mk0 ∘ f)).prod = 1
  rw [← List.map_map, ← map_list_prod, ClassGroup.mk0_eq_one_iff]
  have hcoe : (((xs.map f).prod : (Ideal R)⁰) : Ideal R) = primePowerProduct xs := by
    simp only [SubmonoidClass.coe_list_prod, f, List.map_map, Function.comp_def,
      SubmonoidClass.coe_pow, primePowerProduct, powerProduct]
  rw [hcoe, hfac]
  infer_instance

/-- A principal ideal factorization gives the additive class-group relation `∑ e • [P] = 0`. -/
theorem primeClassSum_eq_zero_of_factorization {x : R}
    {xs : List (HeightOneSpectrum R × ℕ)}
    (hfac : primePowerProduct xs = Ideal.span {x}) : primeClassSum xs = 0 := by
  rw [primeClassSum_eq_ofMul_product, primeClassProduct_eq_one_of_factorization hfac]
  rfl

/-- Combine factor assembly with the additive class-group relation. -/
theorem primeClassSum_eq_zero_of_absNorm_eq [Ring.HasFiniteQuotients R]
    [Module.Finite ℤ R] [Module.Free ℤ R] {x : R}
    {xs : List (HeightOneSpectrum R × ℕ)}
    (hdist : xs.Pairwise fun x y => x.1 ≠ y.1)
    (hfac : ∀ p ∈ xs, p.1.asIdeal ^ p.2 ∣ Ideal.span {x})
    (hnorm : (primePowerProduct xs).absNorm = (Algebra.norm ℤ x).natAbs) :
    primeClassSum xs = 0 :=
  primeClassSum_eq_zero_of_factorization
    (primePowerProduct_eq_span_singleton hdist hfac hnorm)

end
end K28NonScalar.Factorization
