import ScalarRowProducer
import K28SparseMain

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28ScalarFactorization

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28GlobalPrime Elkies28.K28RootDatum
open Elkies28.K28OrdinaryPresentation Elkies28.K28SparseRowAssembly
open Elkies28.PackedCSR

/-- Fully split scalar-row producer on raw sparse coordinates, avoiding any
per-entry retained-column computation. The accepted sparse/zero-extension
assembly converts the three-entry class relation to the literal retained row. -/
theorem ordinaryPi_A_row_of_three_roots_sparse (i : Fin 149155)
    (p : ℕ) [Fact p.Prime] (t₀ t₁ t₂ : ℤ)
    (e₀ e₁ e₂ : ¬ p ∣ NumberField.RingOfIntegers.exponent theta)
    (hr₀ : hEval p (t₀ : ZMod p) = 0)
    (hr₁ : hEval p (t₁ : ZMod p) = 0)
    (hr₂ : hEval p (t₂ : ZMod p) = 0)
    (c₀ c₁ c₂ : ℕ) (hb₀ : c₀ < 92945) (hb₁ : c₁ < 92945) (hb₂ : c₂ < 92945)
    (hp₀ : rawPrime ⟨c₀, hb₀⟩ = prime p t₀ e₀ hr₀)
    (hp₁ : rawPrime ⟨c₁, hb₁⟩ = prime p t₁ e₁ hr₁)
    (hp₂ : rawPrime ⟨c₂, hb₂⟩ = prime p t₂ e₂ hr₂)
    (hu : UniqueCols [(c₀, 2), (c₁, 2), (c₂, 2)])
    (ht₀₁ : (t₀ : ZMod p) ≠ (t₁ : ZMod p))
    (ht₀₂ : (t₀ : ZMod p) ≠ (t₂ : ZMod p))
    (ht₁₂ : (t₁ : ZMod p) ≠ (t₂ : ZMod p))
    (hdecode : decode 131072 32 (FullData.rowCode i.val) =
      [(c₀, 2), (c₁, 2), (c₂, 2)]) :
    ordinaryPi (FullData.A.row i) = 0 := by
  let v₀ : HeightOneSpectrum (𝓞 K28Cubic.K) := prime p t₀ e₀ hr₀
  let v₁ : HeightOneSpectrum (𝓞 K28Cubic.K) := prime p t₁ e₁ hr₁
  let v₂ : HeightOneSpectrum (𝓞 K28Cubic.K) := prime p t₂ e₂ hr₂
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
  have ht₀ : rawEntryTerm (c₀, 2) =
      (1 : ℤ) • Additive.ofMul v₀.classGroupMk := by
    unfold rawEntryTerm SparseCSR.entryTerm
    rw [dif_pos hb₀]
    change signed 2 • Additive.ofMul (rawPrime ⟨c₀, hb₀⟩).classGroupMk = _
    rw [hp₀]
    rfl
  have ht₁ : rawEntryTerm (c₁, 2) =
      (1 : ℤ) • Additive.ofMul v₁.classGroupMk := by
    unfold rawEntryTerm SparseCSR.entryTerm
    rw [dif_pos hb₁]
    change signed 2 • Additive.ofMul (rawPrime ⟨c₁, hb₁⟩).classGroupMk = _
    rw [hp₁]
    rfl
  have ht₂ : rawEntryTerm (c₂, 2) =
      (1 : ℤ) • Additive.ofMul v₂.classGroupMk := by
    unfold rawEntryTerm SparseCSR.entryTerm
    rw [dif_pos hb₂]
    change signed 2 • Additive.ofMul (rawPrime ⟨c₂, hb₂⟩).classGroupMk = _
    rw [hp₂]
    rfl
  have hb : ∀ e ∈ [(c₀, 2), (c₁, 2), (c₂, 2)], e.1 < 92945 := by
    intro e he
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact hb₀
    · exact hb₁
    · exact hb₂
  have hzero : (1 : ℤ) • Additive.ofMul v₀.classGroupMk +
      ((1 : ℤ) • Additive.ofMul v₁.classGroupMk +
        ((1 : ℤ) • Additive.ofMul v₂.classGroupMk + 0)) = 0 := by
    simpa [add_assoc] using three_classes_eq_zero p v₀ v₁ v₂ hfac
  have hrel : ([(c₀, 2), (c₁, 2), (c₂, 2)].map rawEntryTerm).sum = 0 := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht₀, ht₁, ht₂]
    exact hzero
  exact ordinaryPi_A_of_decoded_entry_sum i _ hdecode hu hb hrel

end
end Elkies28.K28ScalarFactorization

#print sig Elkies28.K28ScalarFactorization.ordinaryPi_A_row_of_three_roots_sparse
#print axioms Elkies28.K28ScalarFactorization.ordinaryPi_A_row_of_three_roots_sparse
