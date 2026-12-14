import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! A sparse prime-ideal factorization gives a relation in the ordinary class group.
The bridge is proved once for an arbitrary finite family of actual height-one primes; neither
checking a factorization nor applying the bridge requires enumerating the full family. -/

open IsDedekindDomain
open scoped nonZeroDivisors

namespace K28NonScalar

/-- The coordinate vector of a sparse list of signed exponents. Repeated indices add. -/
def sparseRow {n : ℕ} (xs : List (Fin n × ℤ)) : Fin n → ℤ :=
  (xs.map fun x => Pi.single x.1 x.2).sum

@[simp] theorem sparseRow_nil {n : ℕ} : sparseRow ([] : List (Fin n × ℤ)) = 0 := rfl

@[simp] theorem sparseRow_cons {n : ℕ} (x : Fin n × ℤ) (xs : List (Fin n × ℤ)) :
    sparseRow (x :: xs) = Pi.single x.1 x.2 + sparseRow xs := rfl

/-- A coordinate can be read directly from the sparse list. -/
theorem sparseRow_apply {n : ℕ} (xs : List (Fin n × ℤ)) (j : Fin n) :
    sparseRow xs j = (xs.map fun x => if x.1 = j then x.2 else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Pi.single_apply, ih, eq_comm]

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {n : ℕ}

/-- The actual nonzero ideal underlying a height-one prime. -/
def primeIdealNonzero (v : HeightOneSpectrum R) : (Ideal R)⁰ :=
  ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩

/-- The class of the actual prime ideal, not its image modulo squares. -/
noncomputable def primeClass (v : HeightOneSpectrum R) : ClassGroup R :=
  ClassGroup.mk0 (primeIdealNonzero v)

/-- The integer linear combination of the ordinary classes of the given prime ideals. -/
noncomputable def ordinaryPi (v : Fin n → HeightOneSpectrum R) :
    (Fin n → ℤ) →ₗ[ℤ] Additive (ClassGroup R) :=
  Fintype.linearCombination ℤ fun j => Additive.ofMul (primeClass (v j))

@[simp] theorem ordinaryPi_single (v : Fin n → HeightOneSpectrum R) (j : Fin n) (e : ℤ) :
    ordinaryPi v (Pi.single j e) = e • Additive.ofMul (primeClass (v j)) :=
  Fintype.linearCombination_apply_single ℤ _ j e

variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- Evaluate the signed exponents as a product in the group of nonzero fractional ideals. -/
noncomputable def primePowerProduct (v : Fin n → HeightOneSpectrum R)
    (xs : List (Fin n × ℤ)) : (FractionalIdeal R⁰ K)ˣ :=
  (xs.map fun x => FractionalIdeal.mk0 K (primeIdealNonzero (v x.1)) ^ x.2).prod

@[simp] theorem primePowerProduct_nil (v : Fin n → HeightOneSpectrum R) :
    primePowerProduct K v [] = 1 := rfl

@[simp] theorem primePowerProduct_cons (v : Fin n → HeightOneSpectrum R)
    (x : Fin n × ℤ) (xs : List (Fin n × ℤ)) :
    primePowerProduct K v (x :: xs) =
      FractionalIdeal.mk0 K (primeIdealNonzero (v x.1)) ^ x.2 * primePowerProduct K v xs := rfl

/-- The dense linear combination is the class of the sparse ideal product. -/
theorem ordinaryPi_sparseRow (v : Fin n → HeightOneSpectrum R) (xs : List (Fin n × ℤ)) :
    ordinaryPi v (sparseRow xs) = Additive.ofMul (ClassGroup.mk K (primePowerProduct K v xs)) := by
  induction xs with
  | nil =>
    rewrite [sparseRow_nil, map_zero, primePowerProduct_nil, map_one]
    rfl
  | cons x xs ih =>
    rewrite [sparseRow_cons, map_add, ordinaryPi_single, ih, primePowerProduct_cons,
      map_mul, map_zpow, ClassGroup.mk_mk0]
    rfl

/-- A principal fractional ideal gives an integer relation in the ordinary class group. -/
theorem ordinaryPi_sparseRow_eq_zero_of_principal (v : Fin n → HeightOneSpectrum R)
    (xs : List (Fin n × ℤ)) (u : Kˣ)
    (h : primePowerProduct K v xs = toPrincipalIdeal R K u) :
    ordinaryPi v (sparseRow xs) = 0 := by
  have hu : ClassGroup.mk K (toPrincipalIdeal R K u) = 1 := by
    apply ClassGroup.mk_eq_one_iff.mpr
    exact ⟨⟨(u : K), by rw [coe_toPrincipalIdeal, FractionalIdeal.coeToSubmodule_spanSingleton]⟩⟩
  rewrite [ordinaryPi_sparseRow K, h, hu]
  rfl

/-- The same bridge with an equality of underlying fractional ideals. -/
theorem ordinaryPi_sparseRow_eq_zero_of_spanSingleton (v : Fin n → HeightOneSpectrum R)
    (xs : List (Fin n × ℤ)) (x : K)
    (h : (primePowerProduct K v xs : FractionalIdeal R⁰ K) = FractionalIdeal.spanSingleton R⁰ x) :
    ordinaryPi v (sparseRow xs) = 0 := by
  have hx : x ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mp
    (h ▸ (primePowerProduct K v xs).ne_zero)
  apply ordinaryPi_sparseRow_eq_zero_of_principal K v xs (Units.mk0 x hx)
  apply Units.ext
  simpa only [coe_toPrincipalIdeal, Units.val_mk0] using h

/-- Evaluate a list of nonnegative exponents as a product of integral ideals. -/
noncomputable def integralPrimePowerProduct (v : Fin n → HeightOneSpectrum R)
    (xs : List (Fin n × ℕ)) : Ideal R :=
  (xs.map fun x => (v x.1).asIdeal ^ x.2).prod

theorem coe_primePowerProduct_natCast (v : Fin n → HeightOneSpectrum R)
    (xs : List (Fin n × ℕ)) :
    (primePowerProduct K v (xs.map fun x => (x.1, (x.2 : ℤ))) : FractionalIdeal R⁰ K) =
      (integralPrimePowerProduct v xs : FractionalIdeal R⁰ K) := by
  induction xs with
  | nil => simp [integralPrimePowerProduct, Ideal.one_eq_top]
  | cons x xs ih =>
    rewrite [List.map_cons, primePowerProduct_cons, zpow_natCast, Units.val_mul,
      Units.val_pow_eq_pow_val, FractionalIdeal.coe_mk0, ih]
    rewrite [show integralPrimePowerProduct v (x :: xs) =
      (v x.1).asIdeal ^ x.2 * integralPrimePowerProduct v xs from rfl,
      FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_pow]
    rfl

/-- An integral principal factorization also gives the ordinary class-group relation. -/
theorem ordinaryPi_sparseRow_eq_zero_of_integral (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (v : Fin n → HeightOneSpectrum R)
    (xs : List (Fin n × ℕ)) (x : R) (h : integralPrimePowerProduct v xs = Ideal.span {x}) :
    ordinaryPi v (sparseRow (xs.map fun p => (p.1, (p.2 : ℤ)))) = 0 := by
  apply ordinaryPi_sparseRow_eq_zero_of_spanSingleton K v _ (algebraMap R K x)
  rw [coe_primePowerProduct_natCast, h, FractionalIdeal.coeIdeal_span_singleton]

/-- Lift an integer divisibility certificate to ideal-power membership, cancelling a cofactor
outside the maximal ideal. -/
theorem mem_pow_of_mul_int_eq_of_dvd_of_notMem (v : HeightOneSpectrum R) {p e : ℕ}
    {x y : R} {N : ℤ} (hp : (p : R) ∈ v.asIdeal) (hxy : x * y = (N : R))
    (hd : (p : ℤ) ^ e ∣ N) (hy : y ∉ v.asIdeal) : x ∈ v.asIdeal ^ e := by
  have hprod : x * y ∈ v.asIdeal ^ e := by
    obtain ⟨m, hm⟩ := hd
    rw [hxy, hm, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    exact (v.asIdeal ^ e).mul_mem_right (m : R) (Ideal.pow_mem_pow hp e)
  exact (Ideal.IsMaximal.mem_pow_mul v.asIdeal hprod).resolve_right hy

/-- Absolute norms of the factors can be multiplied along the sparse list. -/
theorem absNorm_integralPrimePowerProduct (v : Fin n → HeightOneSpectrum R)
    (xs : List (Fin n × ℕ)) :
    (integralPrimePowerProduct v xs).absNorm =
      (xs.map fun x => (v x.1).asIdeal.absNorm ^ x.2).prod := by
  simp only [integralPrimePowerProduct, map_list_prod, List.map_map, Function.comp_def, map_pow]

private theorem isCoprime_list_prod_right (I : Ideal R) (xs : List (Ideal R))
    (h : ∀ J ∈ xs, IsCoprime I J) : IsCoprime I xs.prod := by
  induction xs with
  | nil =>
    simp only [List.prod_nil, Ideal.one_eq_top]
    exact Ideal.isCoprime_iff_sup_eq.mpr (by simp)
  | cons J xs ih =>
    rw [List.prod_cons]
    exact (h J (by simp)).mul_right (ih fun P hP => h P (List.mem_cons_of_mem J hP))

private theorem le_list_prod_of_pairwise_isCoprime (I : Ideal R) (xs : List (Ideal R))
    (hcoprime : xs.Pairwise IsCoprime) (hle : ∀ J ∈ xs, I ≤ J) : I ≤ xs.prod := by
  induction xs with
  | nil => simp only [List.prod_nil, Ideal.one_eq_top, le_top]
  | cons J xs ih =>
    obtain ⟨hJ, hxs⟩ := List.pairwise_cons.mp hcoprime
    rw [List.prod_cons]
    exact Ideal.dvd_iff_le.mp ((isCoprime_list_prod_right J xs hJ).mul_dvd
      (Ideal.dvd_iff_le.mpr (hle J (by simp)))
      (Ideal.dvd_iff_le.mpr (ih hxs fun P hP => hle P (List.mem_cons_of_mem J hP))))

/-- Containment in each of the powers of distinct primes implies containment in the product. -/
theorem le_integralPrimePowerProduct_of_pairwise_ne (v : Fin n → HeightOneSpectrum R)
    (xs : List (Fin n × ℕ)) {I : Ideal R}
    (hdist : xs.Pairwise (fun x y => v x.1 ≠ v y.1))
    (hle : ∀ x ∈ xs, I ≤ (v x.1).asIdeal ^ x.2) : I ≤ integralPrimePowerProduct v xs := by
  unfold integralPrimePowerProduct
  apply le_list_prod_of_pairwise_isCoprime
  · rw [List.pairwise_map]
    apply hdist.imp
    intro x y hxy
    have hc : IsCoprime (v x.1).asIdeal (v y.1).asIdeal := Ideal.isCoprime_iff_sup_eq.mpr
      (Ideal.IsMaximal.coprime_of_ne ((v x.1).isPrime.isMaximal (v x.1).ne_bot)
        ((v y.1).isPrime.isMaximal (v y.1).ne_bot)
        (fun h => hxy (HeightOneSpectrum.ext h)))
    exact hc.pow_left.pow_right
  · intro J hJ
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hJ
    exact hle x hx

/-- Containment and equality of absolute norms certify equality of integral ideals. -/
theorem ideal_eq_of_le_of_absNorm_eq [Ring.HasFiniteQuotients R] {I J : Ideal R}
    (hle : I ≤ J) (hnorm : I.absNorm = J.absNorm) : I = J := by
  obtain rfl | hJ := eq_or_ne J ⊥
  · exact le_bot_iff.mp hle
  obtain ⟨L, rfl⟩ := Ideal.dvd_iff_le.mpr hle
  rw [map_mul] at hnorm
  have hL : L.absNorm = 1 :=
    mul_left_cancel₀ (Ideal.absNorm_eq_zero_iff.not.mpr hJ) (hnorm.trans (mul_one _).symm)
  rw [Ideal.absNorm_eq_one_iff.mp hL, Ideal.mul_top]

end K28NonScalar
