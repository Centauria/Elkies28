import K28SmallFibreCases

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28NormCert

/-- Transport an existing two-ideal fibre decomposition to height-one
primes, without treating modular roots as maximal-order primes. -/
theorem eq_of_mem_prime_fibre_pair (p : ℕ)
    (v w₁ w₂ : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hpair : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K) =
      {w₁.asIdeal, w₂.asIdeal}) :
    v = w₁ ∨ v = w₂ := by
  have hv' : v.asIdeal ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
    ⟨v.isPrime, hv⟩
  rw [hpair, Set.mem_insert_iff, Set.mem_singleton_iff] at hv'
  rcases hv' with h | h
  · exact Or.inl (HeightOneSpectrum.ext h)
  · exact Or.inr (HeightOneSpectrum.ext h)

/-- Height-one converse of a maximal-order three-prime fibre theorem. -/
theorem eq_of_mem_prime_fibre_triple (p : ℕ)
    (v w₁ w₂ w₃ : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (htriple : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K) =
      {w₁.asIdeal, w₂.asIdeal, w₃.asIdeal}) :
    v = w₁ ∨ v = w₂ ∨ v = w₃ := by
  have hv' : v.asIdeal ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
    ⟨v.isPrime, hv⟩
  rw [htriple] at hv'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv'
  rcases hv' with h | h | h
  · exact Or.inl (HeightOneSpectrum.ext h)
  · exact Or.inr (Or.inl (HeightOneSpectrum.ext h))
  · exact Or.inr (Or.inr (HeightOneSpectrum.ext h))

#print sig eq_of_mem_prime_fibre_pair
#print sig eq_of_mem_prime_fibre_triple
#print axioms eq_of_mem_prime_fibre_pair
#print axioms eq_of_mem_prime_fibre_triple

end Elkies28.K28NormCert
