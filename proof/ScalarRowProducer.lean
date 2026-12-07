import ScalarFactorization

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28ScalarFactorization

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28GlobalPrime Elkies28.K28RootDatum
open Elkies28.K28OrdinaryPresentation

/-- A root-labelled Kummer--Dedekind prime in the cubic has absolute norm `p`. -/
theorem prime_absNorm (p : ℕ) [Fact p.Prime] (t : ℤ)
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent theta)
    (ht : hEval p (t : ZMod p) = 0) :
    (prime p t hexp ht).asIdeal.absNorm = p := by
  letI : (primeOver p t hexp ht).1.LiesOver (Ideal.span {(p : ℤ)}) :=
    (primeOver p t hexp ht).2.2
  have h := Ideal.pow_inertiaDeg p (primeOver p t hexp ht).1
  rw [primeOver_inertia p t hexp ht, pow_one] at h
  exact h.symm

/-- Produce the actual relation for a fully split scalar packed-CSR row.
The prime, roots, retained coordinates, original coordinates and complete decode
are explicit inputs. No relation or generation statement occurs as a hypothesis. -/
theorem ordinaryPi_A_row_of_three_roots (i : Fin 149155)
    (p : ℕ) [Fact p.Prime] (t₀ t₁ t₂ : ℤ)
    (e₀ e₁ e₂ : ¬ p ∣ NumberField.RingOfIntegers.exponent theta)
    (hr₀ : hEval p (t₀ : ZMod p) = 0)
    (hr₁ : hEval p (t₁ : ZMod p) = 0)
    (hr₂ : hEval p (t₂ : ZMod p) = 0)
    (j₀ j₁ j₂ : Fin 92638) (c₀ c₁ c₂ : ℕ)
    (hp₀ : ordinaryPrime j₀ = prime p t₀ e₀ hr₀)
    (hp₁ : ordinaryPrime j₁ = prime p t₁ e₁ hr₁)
    (hp₂ : ordinaryPrime j₂ = prime p t₂ e₂ hr₂)
    (hk₀ : (FullData.keep j₀).val = c₀)
    (hk₁ : (FullData.keep j₁).val = c₁)
    (hk₂ : (FullData.keep j₂).val = c₂)
    (hc₀₁ : c₀ ≠ c₁) (hc₀₂ : c₀ ≠ c₂) (hc₁₂ : c₁ ≠ c₂)
    (ht₀₁ : (t₀ : ZMod p) ≠ (t₁ : ZMod p))
    (ht₀₂ : (t₀ : ZMod p) ≠ (t₂ : ZMod p))
    (ht₁₂ : (t₁ : ZMod p) ≠ (t₂ : ZMod p))
    (hdecode : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode i.val) =
      [(c₀, 2), (c₁, 2), (c₂, 2)]) :
    ordinaryPi (FullData.A.row i) = 0 := by
  let v₀ : HeightOneSpectrum (𝓞 K28Cubic.K) := prime p t₀ e₀ hr₀
  let v₁ : HeightOneSpectrum (𝓞 K28Cubic.K) := prime p t₁ e₁ hr₁
  let v₂ : HeightOneSpectrum (𝓞 K28Cubic.K) := prime p t₂ e₂ hr₂
  change ordinaryPrime j₀ = v₀ at hp₀
  change ordinaryPrime j₁ = v₁ at hp₁
  change ordinaryPrime j₂ = v₂ at hp₂
  have hd₀₁ : v₀ ≠ v₁ := prime_ne_of_roots_ne p t₀ t₁ e₀ e₁ hr₀ hr₁ ht₀₁
  have hd₀₂ : v₀ ≠ v₂ := prime_ne_of_roots_ne p t₀ t₂ e₀ e₂ hr₀ hr₂ ht₀₂
  have hd₁₂ : v₁ ≠ v₂ := prime_ne_of_roots_ne p t₁ t₂ e₁ e₂ hr₁ hr₂ ht₁₂
  have hfac : Ideal.span {(p : 𝓞 K28Cubic.K)} =
      v₀.asIdeal * v₁.asIdeal * v₂.asIdeal := by
    apply span_natCast_eq_mul_three p v₀ v₁ v₂
    · exact (primeOver p t₀ e₀ hr₀).2
    · exact (primeOver p t₁ e₁ hr₁).2
    · exact (primeOver p t₂ e₂ hr₂).2
    · exact prime_absNorm p t₀ e₀ hr₀
    · exact prime_absNorm p t₁ e₁ hr₁
    · exact prime_absNorm p t₂ e₂ hr₂
    · exact hd₀₁
    · exact hd₀₂
    · exact hd₁₂
  have hA₀ : FullData.A.row i j₀ = 1 := by
    rw [A_apply_of_decode i j₀ _ hdecode, hk₀]
    simp [Elkies28.PackedCSR.lookup, Elkies28.PackedCSR.lookupField,
      Elkies28.PackedCSR.signed]
  have hA₁ : FullData.A.row i j₁ = 1 := by
    rw [A_apply_of_decode i j₁ _ hdecode, hk₁]
    simp [Elkies28.PackedCSR.lookup, Elkies28.PackedCSR.lookupField,
      Elkies28.PackedCSR.signed, hc₀₁.symm]
  have hA₂ : FullData.A.row i j₂ = 1 := by
    rw [A_apply_of_decode i j₂ _ hdecode, hk₂]
    simp [Elkies28.PackedCSR.lookup, Elkies28.PackedCSR.lookupField,
      Elkies28.PackedCSR.signed, hc₀₂.symm, hc₁₂.symm]
  have hout : ∀ j : Fin 92638, j ≠ j₀ → j ≠ j₁ → j ≠ j₂ →
      FullData.A.row i j = 0 := by
    intro j hj₀ hj₁ hj₂
    rw [A_apply_of_decode i j _ hdecode]
    apply Elkies28.PackedCSR.lookup_eq_zero_of_notMem
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or]
    refine ⟨?_, ?_, ?_⟩
    · intro hk
      apply hj₀
      apply FullData.keep_injective
      apply Fin.ext
      exact hk.trans hk₀.symm
    · intro hk
      apply hj₁
      apply FullData.keep_injective
      apply Fin.ext
      exact hk.trans hk₁.symm
    · intro hk
      apply hj₂
      apply FullData.keep_injective
      apply Fin.ext
      exact hk.trans hk₂.symm
  have hij₀₁ : j₀ ≠ j₁ := by
    intro heq
    apply hc₀₁
    rw [← hk₀, ← hk₁, heq]
  have hij₀₂ : j₀ ≠ j₂ := by
    intro heq
    apply hc₀₂
    rw [← hk₀, ← hk₂, heq]
  have hij₁₂ : j₁ ≠ j₂ := by
    intro heq
    apply hc₁₂
    rw [← hk₁, ← hk₂, heq]
  rw [ordinaryPi_eq_three j₀ j₁ j₂ hA₀ hA₁ hA₂ hout hij₀₁ hij₀₂ hij₁₂]
  simp only [ordinaryClass, hp₀, hp₁, hp₂]
  exact three_classes_eq_zero p v₀ v₁ v₂ hfac

end
end Elkies28.K28ScalarFactorization

#print sig Elkies28.K28ScalarFactorization.prime_absNorm
#print sig Elkies28.K28ScalarFactorization.ordinaryPi_A_row_of_three_roots
#print axioms Elkies28.K28ScalarFactorization.prime_absNorm
#print axioms Elkies28.K28ScalarFactorization.ordinaryPi_A_row_of_three_roots
