import K28OrdinaryPresentation

/-!
Fully split scalar principal ideals in a cubic field.

The proof uses only three distinct degree-one primes over `p`. Their product
has the same norm as `(p)` and divides it, so no polynomial-normalization
computation is needed.
-/

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28ScalarFactorization

noncomputable section

open Elkies28.K28PrimeThree

/-- Cancellation of a nonzero ideal norm along divisibility. -/
theorem eq_of_absNorm_eq_of_dvd {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I J : Ideal R} (hN : I.absNorm = J.absNorm) (hI : I.absNorm ≠ 0)
    (hdiv : I ∣ J) : I = J := by
  obtain ⟨K, rfl⟩ := hdiv
  rw [map_mul] at hN
  have hn : 0 < I.absNorm := Nat.pos_of_ne_zero hI
  have heq : I.absNorm * K.absNorm = I.absNorm * 1 := by
    rw [mul_one]
    exact hN.symm
  have hK : K.absNorm = 1 := Nat.mul_left_cancel hn heq
  rw [Ideal.absNorm_eq_one_iff.mp hK, Ideal.mul_top]

/-- A rational prime with three distinct degree-one primes above it splits
completely in the K28 cubic. -/
theorem span_natCast_eq_mul_three (p : ℕ) [Fact p.Prime]
    (v₀ v₁ v₂ : HeightOneSpectrum (𝓞 K28Cubic.K))
    (h₀ : v₀.asIdeal ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K))
    (h₁ : v₁.asIdeal ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K))
    (h₂ : v₂.asIdeal ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K))
    (hN₀ : v₀.asIdeal.absNorm = p)
    (hN₁ : v₁.asIdeal.absNorm = p)
    (hN₂ : v₂.asIdeal.absNorm = p)
    (h₀₁ : v₀ ≠ v₁) (h₀₂ : v₀ ≠ v₂) (h₁₂ : v₁ ≠ v₂) :
    Ideal.span {(p : 𝓞 K28Cubic.K)} = v₀.asIdeal * v₁.asIdeal * v₂.asIdeal := by
  let J : Ideal (𝓞 K28Cubic.K) := Ideal.span {(p : 𝓞 K28Cubic.K)}
  letI : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by
      simpa using (Fact.out : p.Prime).ne_zero : (p : ℤ) ≠ 0)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by simpa using (Fact.out : p.Prime)))).isMaximal
        (by simpa using (Fact.out : p.Prime).ne_zero)
  have hd₀ : v₀.asIdeal ∣ J := by
    have h := (Ideal.liesOver_iff_dvd_map v₀.isPrime.ne_top).mp h₀.2
    simpa [J, Ideal.map_span] using h
  have hd₁ : v₁.asIdeal ∣ J := by
    have h := (Ideal.liesOver_iff_dvd_map v₁.isPrime.ne_top).mp h₁.2
    simpa [J, Ideal.map_span] using h
  have hd₂ : v₂.asIdeal ∣ J := by
    have h := (Ideal.liesOver_iff_dvd_map v₂.isPrime.ne_top).mp h₂.2
    simpa [J, Ideal.map_span] using h
  have hc₀₂ : IsCoprime v₀.asIdeal v₂.asIdeal := v₀.isCoprime_of_ne v₂ h₀₂
  have hc₁₂ : IsCoprime v₁.asIdeal v₂.asIdeal := v₁.isCoprime_of_ne v₂ h₁₂
  have hdiv : (v₀.asIdeal * v₁.asIdeal) * v₂.asIdeal ∣ J :=
    (hc₀₂.mul_left hc₁₂).mul_dvd
      ((v₀.isCoprime_of_ne v₁ h₀₁).mul_dvd hd₀ hd₁) hd₂
  symm
  apply eq_of_absNorm_eq_of_dvd _ _ hdiv
  · simp only [map_mul, hN₀, hN₁, hN₂, J, Ideal.absNorm_span_natCast,
      RingOfIntegers.rank, K28Cubic.finrank_K]
    ring
  · simp [map_mul, hN₀, hN₁, hN₂, (Fact.out : p.Prime).ne_zero]

/-- Kummer--Dedekind primes attached to distinct translated roots are distinct. -/
theorem prime_ne_of_roots_ne (p : ℕ) [Fact p.Prime] (t u : ℤ)
    (hexpt hexpu : ¬ p ∣ NumberField.RingOfIntegers.exponent theta)
    (ht : K28GlobalPrime.hEval p (t : ZMod p) = 0)
    (hu : K28GlobalPrime.hEval p (u : ZMod p) = 0)
    (hne : (t : ZMod p) ≠ (u : ZMod p)) :
    K28GlobalPrime.prime p t hexpt ht ≠ K28GlobalPrime.prime p u hexpu hu := by
  have he : hexpt = hexpu := Subsingleton.elim _ _
  subst hexpu
  intro h
  have hs : K28GlobalPrime.primeOver p t hexpt ht =
      K28GlobalPrime.primeOver p u hexpt hu := by
    apply Subtype.ext
    exact congrArg HeightOneSpectrum.asIdeal h
  have he' := congrArg (fun z : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexpt z : (ZMod p)[X])) hs
  have hp : (K28GlobalPrime.linearLift t).map (Int.castRingHom (ZMod p)) =
      (K28GlobalPrime.linearLift u).map (Int.castRingHom (ZMod p)) := by
    simpa [K28GlobalPrime.primeOver] using he'
  have he0 := congrArg (Polynomial.eval 0) hp
  apply hne
  simpa [K28GlobalPrime.linearLift_map] using he0

/-- The class relation attached to the three-prime scalar factorization. -/
theorem three_classes_eq_zero (p : ℕ) [Fact p.Prime]
    (v₀ v₁ v₂ : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hfac : Ideal.span {(p : 𝓞 K28Cubic.K)} =
      v₀.asIdeal * v₁.asIdeal * v₂.asIdeal) :
    (1 : ℤ) • Additive.ofMul v₀.classGroupMk +
      (1 : ℤ) • Additive.ofMul v₁.classGroupMk +
        (1 : ℤ) • Additive.ofMul v₂.classGroupMk = 0 := by
  have hprod : v₀.classGroupMk * v₁.classGroupMk * v₂.classGroupMk = 1 := by
    change ClassGroup.mk0 ⟨v₀.asIdeal, mem_nonZeroDivisors_of_ne_zero v₀.ne_bot⟩ *
      ClassGroup.mk0 ⟨v₁.asIdeal, mem_nonZeroDivisors_of_ne_zero v₁.ne_bot⟩ *
      ClassGroup.mk0 ⟨v₂.asIdeal, mem_nonZeroDivisors_of_ne_zero v₂.ne_bot⟩ = 1
    rw [← map_mul, ← map_mul, ClassGroup.mk0_eq_one_iff]
    change (v₀.asIdeal * v₁.asIdeal * v₂.asIdeal).IsPrincipal
    rw [← hfac]
    infer_instance
  simp only [one_zsmul]
  change Additive.ofMul (v₀.classGroupMk * v₁.classGroupMk * v₂.classGroupMk) =
    Additive.ofMul 1
  rw [hprod]

open Elkies28.K28OrdinaryPresentation

/-- Sparse support at three retained coordinates reduces `ordinaryPi` to the
three corresponding ideal-class terms. -/
theorem ordinaryPi_eq_three {row : Fin 92638 → ℤ} (j₀ j₁ j₂ : Fin 92638)
    (h₀ : row j₀ = 1) (h₁ : row j₁ = 1) (h₂ : row j₂ = 1)
    (hout : ∀ j, j ≠ j₀ → j ≠ j₁ → j ≠ j₂ → row j = 0)
    (h₀₁ : j₀ ≠ j₁) (h₀₂ : j₀ ≠ j₂) (h₁₂ : j₁ ≠ j₂) :
    ordinaryPi row =
      (1 : ℤ) • ordinaryClass j₀ + (1 : ℤ) • ordinaryClass j₁ +
        (1 : ℤ) • ordinaryClass j₂ := by
  classical
  rw [ordinaryPi_apply]
  symm
  calc
    _ = ∑ j ∈ ({j₀, j₁, j₂} : Finset (Fin 92638)), row j • ordinaryClass j := by
      simp [h₀, h₁, h₂, h₀₁, h₀₂, h₁₂, add_assoc]
    _ = ∑ j, row j • ordinaryClass j := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [hout j hj.1 hj.2.1 hj.2.2, zero_zsmul]

/-- Evaluate a projected packed-CSR entry after identifying the complete decode. -/
theorem A_apply_of_decode (i : Fin 149155) (j : Fin 92638)
    (es : List (ℕ × ℕ))
    (h : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode i.val) = es) :
    FullData.A.row i j = Elkies28.PackedCSR.lookup es (FullData.keep j).val := by
  change Elkies28.PackedCSR.lookup
    (Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode i.val))
    (FullData.keep j).val = _
  rw [h]

end
end Elkies28.K28ScalarFactorization

#print sig Elkies28.K28ScalarFactorization.eq_of_absNorm_eq_of_dvd
#print sig Elkies28.K28ScalarFactorization.span_natCast_eq_mul_three
#print axioms Elkies28.K28ScalarFactorization.eq_of_absNorm_eq_of_dvd
#print axioms Elkies28.K28ScalarFactorization.span_natCast_eq_mul_three
