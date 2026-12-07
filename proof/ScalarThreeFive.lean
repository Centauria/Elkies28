import SparseScalarProducer

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28ScalarFactorization.SpecialThreeFive

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28GlobalPrime Elkies28.K28RootDatum
open Elkies28.K28OrdinaryPresentation Elkies28.K28SparseRowAssembly
open Elkies28.K28Special Elkies28.GeneralKummer
open Elkies28.PackedCSR

/-- Actual fully split scalar row 133641, above three. -/
theorem ordinaryPi_A_row_133641 : ordinaryPi (FullData.A.row (133641 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact Elkies28.K28ScalarFactorization.ordinaryPi_A_row_of_three_roots_sparse
    (133641 : Fin 149155) 3 2 1 0
    not_three_dvd_exponent not_three_dvd_exponent not_three_dvd_exponent
    (by decide) (by decide) (by decide)
    2 3 4 (by decide) (by decide) (by decide)
    (by rfl) (by rfl) (by rfl) (by decide)
    (by decide) (by decide) (by decide)
    (by decide +kernel : decode 131072 32 (FullData.rowCode 133641) =
      [(2, 2), (3, 2), (4, 2)])

/-- Distinct modular factors give distinct Kummer--Dedekind primes. -/
theorem primeQ_ne_of_map_ne {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (Q R : ℤ[X])
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ)
    (hQ : Q.map (Int.castRingHom (ZMod p)) ∈ NumberField.RingOfIntegers.monicFactorsMod θ p)
    (hR : R.map (Int.castRingHom (ZMod p)) ∈ NumberField.RingOfIntegers.monicFactorsMod θ p)
    (hne : Q.map (Int.castRingHom (ZMod p)) ≠ R.map (Int.castRingHom (ZMod p))) :
    primeQ θ p Q hexp hQ ≠ primeQ θ p R hexp hR := by
  intro heq
  apply hne
  have hs : primeOverQ θ p Q hexp hQ = primeOverQ θ p R hexp hR := by
    apply Subtype.ext
    exact congrArg HeightOneSpectrum.asIdeal heq
  have he' := congrArg (fun z : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp z : (ZMod p)[X])) hs
  simpa only [GeneralKummer.primeOverQ, Equiv.apply_symm_apply] using he'

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The three accepted special primes above five factor `(5)` completely. -/
theorem span_five_factorization : Ideal.span {(5 : 𝓞 K28Cubic.K)} =
    column005.prime.asIdeal * column006.prime.asIdeal * column007.prime.asIdeal := by
  have h05 : column005.prime.asIdeal.absNorm = 5 := by
    exact primeQ_absNorm_of_degree_one K28PrimeFive.eta 5 (Qadd 4)
      K28PrimeFive.not_five_dvd_exponent_eta Five.mem4 (by simp [Qadd_map])
  have h06 : column006.prime.asIdeal.absNorm = 5 := by
    exact primeQ_absNorm_of_degree_one K28PrimeFive.eta 5 (Qadd 2)
      K28PrimeFive.not_five_dvd_exponent_eta Five.mem2 (by simp [Qadd_map])
  have h07 : column007.prime.asIdeal.absNorm = 5 := by
    exact primeQ_absNorm_of_degree_one K28PrimeFive.eta 5 (Qadd 3)
      K28PrimeFive.not_five_dvd_exponent_eta Five.mem3 (by simp [Qadd_map])
  have h56 : column005.prime ≠ column006.prime := by
    exact primeQ_ne_of_map_ne K28PrimeFive.eta 5 (Qadd 4) (Qadd 2)
      K28PrimeFive.not_five_dvd_exponent_eta Five.mem4 Five.mem2 (by
      rw [Qadd_map, Qadd_map]
      intro h
      have h0 := congrArg (Polynomial.eval 0) h
      exact (by decide : (4 : ZMod 5) ≠ 2) (by simpa using h0))
  have h57 : column005.prime ≠ column007.prime := by
    exact primeQ_ne_of_map_ne K28PrimeFive.eta 5 (Qadd 4) (Qadd 3)
      K28PrimeFive.not_five_dvd_exponent_eta Five.mem4 Five.mem3 (by
      rw [Qadd_map, Qadd_map]
      intro h
      have h0 := congrArg (Polynomial.eval 0) h
      exact (by decide : (4 : ZMod 5) ≠ 3) (by simpa using h0))
  have h67 : column006.prime ≠ column007.prime := by
    exact primeQ_ne_of_map_ne K28PrimeFive.eta 5 (Qadd 2) (Qadd 3)
      K28PrimeFive.not_five_dvd_exponent_eta Five.mem2 Five.mem3 (by
      rw [Qadd_map, Qadd_map]
      intro h
      have h0 := congrArg (Polynomial.eval 0) h
      exact (by decide : (2 : ZMod 5) ≠ 3) (by simpa using h0))
  exact Elkies28.K28ScalarFactorization.span_natCast_eq_mul_three 5
    column005.prime column006.prime column007.prime
    column005.mem_primesOver column006.mem_primesOver column007.mem_primesOver
    h05 h06 h07 h56 h57 h67

/-- Actual fully split scalar row 133642, above five. -/
theorem ordinaryPi_A_row_133642 : ordinaryPi (FullData.A.row (133642 : Fin 149155)) = 0 := by
  have hdecode : decode 131072 32 (FullData.rowCode 133642) =
      [(5, 2), (6, 2), (7, 2)] := by decide +kernel
  have hu : UniqueCols [(5, 2), (6, 2), (7, 2)] := by decide
  have hb : ∀ e ∈ [(5, 2), (6, 2), (7, 2)], e.1 < 92945 := by decide
  have ht0 : rawEntryTerm (5, 2) =
      (1 : ℤ) • Additive.ofMul column005.prime.classGroupMk := by rfl
  have ht1 : rawEntryTerm (6, 2) =
      (1 : ℤ) • Additive.ofMul column006.prime.classGroupMk := by rfl
  have ht2 : rawEntryTerm (7, 2) =
      (1 : ℤ) • Additive.ofMul column007.prime.classGroupMk := by rfl
  have hzero := Elkies28.K28ScalarFactorization.three_classes_eq_zero 5
    column005.prime column006.prime column007.prime span_five_factorization
  have hrel : ([(5, 2), (6, 2), (7, 2)].map rawEntryTerm).sum = 0 := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2]
    simpa [add_assoc] using hzero
  exact ordinaryPi_A_of_decoded_entry_sum (133642 : Fin 149155) _ hdecode hu hb hrel

end
end Elkies28.K28ScalarFactorization.SpecialThreeFive

#print sig Elkies28.K28ScalarFactorization.SpecialThreeFive.ordinaryPi_A_row_133641
#print sig Elkies28.K28ScalarFactorization.SpecialThreeFive.span_five_factorization
#print sig Elkies28.K28ScalarFactorization.SpecialThreeFive.ordinaryPi_A_row_133642
#print axioms Elkies28.K28ScalarFactorization.SpecialThreeFive.ordinaryPi_A_row_133641
#print axioms Elkies28.K28ScalarFactorization.SpecialThreeFive.span_five_factorization
#print axioms Elkies28.K28ScalarFactorization.SpecialThreeFive.ordinaryPi_A_row_133642
