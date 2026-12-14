import K28GeneralKummer
import RawLocal
import NonScalar.Factorization

/-!
# Exact normalized primes from an integral numerator

This module contains the generic ideal argument used at ramified degree-one
places.  It deliberately separates Kummer--Dedekind's construction of the
prime from the arithmetic of a numerator: once the numerator is in the prime
and its absolute norm is the norm of the prime, no list of row roots or
factorization certificates is needed.

In particular, no identity between a norm form and the square of a linear form
is used here.  Such an identity is false for the cubic `X^3+A*X+C`.
-/

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

namespace Elkies28.NonScalar.RamifiedC1

noncomputable section

open Elkies28.GeneralKummer
open K28NonScalar.Factorization

/-- The absolute norm of a Kummer--Dedekind prime is determined by the degree
of its normalized factor.  The ramification index is irrelevant. -/
theorem primeQ_absNorm {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (Q : ℤ[X])
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ)
    (hQ : Q.map (Int.castRingHom (ZMod p)) ∈ NumberField.RingOfIntegers.monicFactorsMod θ p) :
    (primeQ θ p Q hexp hQ).asIdeal.absNorm = p ^ (Q.map (Int.castRingHom (ZMod p))).natDegree := by
  letI : (primeQ θ p Q hexp hQ).asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (primeQ_mem θ p Q hexp hQ).2
  have h := Ideal.pow_inertiaDeg p (primeQ θ p Q hexp hQ).asIdeal
  change p ^ (primeQ θ p Q hexp hQ).asIdeal.inertiaDeg ℤ =
    (primeQ θ p Q hexp hQ).asIdeal.absNorm at h
  rw [primeQ_inertia θ p Q hexp hQ] at h
  exact h.symm

/-- Exact principal generation at a normalized prime of any inertia degree.
This is the norm-comparison step, not a per-row root-certificate assumption. -/
theorem normalized_exact {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (Q : ℤ[X])
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ)
    (hQ : Q.map (Int.castRingHom (ZMod p)) ∈ NumberField.RingOfIntegers.monicFactorsMod θ p)
    (x : 𝓞 K) (hx : x ∈ (primeQ θ p Q hexp hQ).asIdeal)
    (hnorm : (Algebra.norm ℤ x).natAbs = p ^ (Q.map (Int.castRingHom (ZMod p))).natDegree) :
    Ideal.span {x} = (primeQ θ p Q hexp hQ).asIdeal := by
  symm
  apply eq_span_singleton_of_dvd_of_absNorm_eq (Ideal.dvd_span_singleton.mpr hx)
  rw [primeQ_absNorm θ p Q hexp hQ, hnorm]

/-- The two standard generators belong to their Kummer--Dedekind prime. -/
theorem primeQ_integer_mem {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (Q : ℤ[X])
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ)
    (hQ : Q.map (Int.castRingHom (ZMod p)) ∈ NumberField.RingOfIntegers.monicFactorsMod θ p) :
    (p : 𝓞 K) ∈ (primeQ θ p Q hexp hQ).asIdeal := by
  rw [primeQ_eq_span θ p Q hexp hQ]
  apply Ideal.subset_span
  simp

theorem primeQ_polynomial_mem {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (Q : ℤ[X])
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ)
    (hQ : Q.map (Int.castRingHom (ZMod p)) ∈ NumberField.RingOfIntegers.monicFactorsMod θ p) :
    aeval θ Q ∈ (primeQ θ p Q hexp hQ).asIdeal := by
  rw [primeQ_eq_span θ p Q hexp hQ]
  apply Ideal.subset_span
  simp

/-- For a linear normalized factor, membership of an arbitrary linear form is
forced by its scalar residue, without any coprimality assumption on `b`.
In particular `p ∣ b` is allowed. -/
theorem linearForm_mem_primeQ {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (r : ℤ)
    (hr : (X - C r : ℤ[X]).map (Int.castRingHom (ZMod p)) ∈
      NumberField.RingOfIntegers.monicFactorsMod θ p)
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ)
    (s b : ℤ) (hsp : (p : ℤ) ∣ s - b * r) :
    algebraMap ℤ (𝓞 K) s - algebraMap ℤ (𝓞 K) b * θ ∈
      (primeQ θ p (X - C r) hexp hr).asIdeal := by
  have hp : (p : 𝓞 K) ∈ (primeQ θ p (X - C r) hexp hr).asIdeal :=
    primeQ_integer_mem θ p (X - C r) hexp hr
  have hθ : θ - algebraMap ℤ (𝓞 K) r ∈ (primeQ θ p (X - C r) hexp hr).asIdeal := by
    have h := primeQ_polynomial_mem θ p (X - C r) hexp hr
    rw [map_sub, aeval_X] at h
    have hc : aeval θ (C r : ℤ[X]) = algebraMap ℤ (𝓞 K) r := by
      exact aeval_C θ r
    rw [hc] at h
    exact h
  obtain ⟨n, hn⟩ := hsp
  rw [sub_eq_iff_eq_add] at hn
  have hmem := (primeQ θ p (X - C r) hexp hr).asIdeal.sub_mem
    ((primeQ θ p (X - C r) hexp hr).asIdeal.mul_mem_left n hp)
    ((primeQ θ p (X - C r) hexp hr).asIdeal.mul_mem_left
      (algebraMap ℤ (𝓞 K) b) hθ)
  convert hmem using 1
  rw [hn]
  push_cast
  simp only [map_mul, algebraMap_int_eq, eq_intCast]
  ring

/-- Generic exact generation at a degree-one normalized place.  This theorem
also applies at a ramified place, and therefore supplies the normalized
ramified `C1` engine for every coefficient pair whose residual norm is exact. -/
theorem normalized_ramified_exact {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (Q : ℤ[X])
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ)
    (hQ : Q.map (Int.castRingHom (ZMod p)) ∈ NumberField.RingOfIntegers.monicFactorsMod θ p)
    (hdeg : (Q.map (Int.castRingHom (ZMod p))).natDegree = 1)
    (x : 𝓞 K) (hx : x ∈ (primeQ θ p Q hexp hQ).asIdeal)
    (hnorm : (Algebra.norm ℤ x).natAbs = p) :
    Ideal.span {x} = (primeQ θ p Q hexp hQ).asIdeal := by
  apply normalized_exact θ p Q hexp hQ x hx
  simpa [hdeg] using hnorm

/-- The linear-form specialization, with the membership condition reduced to
one integer congruence. -/
theorem normalized_ramified_linearForm_exact {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (r s b : ℤ)
    (hr : (X - C r : ℤ[X]).map (Int.castRingHom (ZMod p)) ∈
      NumberField.RingOfIntegers.monicFactorsMod θ p)
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ)
    (hsp : (p : ℤ) ∣ s - b * r)
    (hnorm : (Algebra.norm ℤ
      (algebraMap ℤ (𝓞 K) s - algebraMap ℤ (𝓞 K) b * θ)).natAbs = p) :
    Ideal.span {algebraMap ℤ (𝓞 K) s - algebraMap ℤ (𝓞 K) b * θ} =
      (primeQ θ p (X - C r) hexp hr).asIdeal :=
  normalized_ramified_exact θ p (X - C r) hexp hr (by
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.natDegree_X_sub_C]) _
    (linearForm_mem_primeQ θ p r hr hexp s b hsp) hnorm

/-- Distinct irreducible normalized factors are coprime to a chosen linear
factor.  Repeated occurrences of the selected factor do not affect this. -/
theorem isCoprime_linear_of_mem_normalizedFactors_ne
    {p : ℕ} [Fact p.Prime] {A F : (ZMod p)[X]} (t : ZMod p)
    (hL : X - C t ∈ (normalizedFactors A).toFinset)
    (hF : F ∈ (normalizedFactors A).toFinset)
    (hne : F ≠ X - C t) : IsCoprime (X - C t) F := by
  apply (irreducible_X_sub_C t).coprime_iff_not_dvd.mpr
  intro hd
  exact hne (normalizedFactors_eq_of_dvd A _ (Multiset.mem_toFinset.mp hL) _
    (Multiset.mem_toFinset.mp hF) hd).symm

/-- Exclusion of all other normalized fibre primes for a linear form.  This
works at arbitrary degree-one places, including when `p` divides the raw
model's leading coefficient; no raw-root unit denominator is used. -/
theorem not_dvd_linearForm_of_ne_primeQ {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (r s b : ℤ)
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ)
    (hr : (X - C r : ℤ[X]).map (Int.castRingHom (ZMod p)) ∈
      NumberField.RingOfIntegers.monicFactorsMod θ p)
    (hb : ¬ (p : ℤ) ∣ b) (hsp : (p : ℤ) ∣ s - b * r)
    (J : Ideal (𝓞 K)) (hJmax : J.IsMaximal)
    (hJunder : J.under ℤ = Ideal.span {(p : ℤ)})
    (hJne : J ≠ (primeQ θ p (X - C r) hexp hr).asIdeal)
    (hJdiv : J ∣ Ideal.span {algebraMap ℤ (𝓞 K) s - algebraMap ℤ (𝓞 K) b * θ}) : False := by
  obtain ⟨n, hn⟩ := hsp
  have hxeq : algebraMap ℤ (𝓞 K) s - algebraMap ℤ (𝓞 K) b * θ =
      (n : 𝓞 K) * (p : 𝓞 K) - (b : 𝓞 K) * (θ - (r : 𝓞 K)) := by
    have hn' : s = b * r + (p : ℤ) * n := by linear_combination hn
    rw [hn']
    push_cast
    simp only [algebraMap_int_eq, eq_intCast]
    ring
  have hJmem : J ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) :=
    ⟨hJmax.isPrime, ⟨hJunder.symm⟩⟩
  let Jp : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := ⟨J, hJmem⟩
  let E := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp
  have hFne : (E Jp : (ZMod p)[X]) ≠ (X - C r : ℤ[X]).map (Int.castRingHom (ZMod p)) := by
    intro hF
    have hJeq : Jp = primeOverQ θ p (X - C r) hexp hr := by
      apply E.injective
      apply Subtype.ext
      simpa [E, primeOverQ] using hF
    apply hJne
    exact congrArg Subtype.val hJeq
  have hFmem : (E Jp : (ZMod p)[X]) ∈
      (normalizedFactors ((minpoly ℤ θ).map (Int.castRingHom (ZMod p)))).toFinset :=
    (E Jp).property
  have hLmem : (X - C r : ℤ[X]).map (Int.castRingHom (ZMod p)) ∈
      (normalizedFactors ((minpoly ℤ θ).map (Int.castRingHom (ZMod p)))).toFinset := hr
  have hmap : (X - C r : ℤ[X]).map (Int.castRingHom (ZMod p)) =
      X - C ((Int.castRingHom (ZMod p)) r) := by
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hcop : IsCoprime (X - C ((Int.castRingHom (ZMod p)) r)) (E Jp : (ZMod p)[X]) :=
    isCoprime_linear_of_mem_normalizedFactors_ne ((Int.castRingHom (ZMod p)) r)
      (by rw [← hmap]; exact hLmem) hFmem (by rw [← hmap]; exact hFne)
  obtain ⟨F, hF⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod p))
    (ZMod.ringHom_surjective _) (E Jp : (ZMod p)[X])
  have hFmod : F.map (Int.castRingHom (ZMod p)) ∈ NumberField.RingOfIntegers.monicFactorsMod θ p := by
    rw [hF]
    exact (E Jp).property
  have hJspan : J = Ideal.span {(p : 𝓞 K), aeval θ F} := by
    have hs := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
      hexp hFmod
    have he : (⟨F.map (Int.castRingHom (ZMod p)), hFmod⟩ :
        NumberField.RingOfIntegers.monicFactorsMod θ p) = E Jp := Subtype.ext hF
    rw [he, E.symm_apply_apply] at hs
    exact hs
  have hFmemJ : aeval θ F ∈ J := by
    rw [hJspan]
    exact Ideal.subset_span (by simp)
  apply Elkies28.K28RawLocal.not_mem_of_coprime_eval J p (Fact.out : p.Prime)
    hJmax hJunder θ b r n hb
  · rw [← hxeq]
    exact (Ideal.span_singleton_le_iff_mem J).mp (Ideal.dvd_iff_le.mp hJdiv)
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr hFmemJ
  · rw [hF]
    exact hcop

/-- Higher-exact normalized generation/counting at a degree-one place.  This
is the generic normalized ramified engine: only the local linear congruence,
exclusion of other normalized factors, and the global `p`-adic norm enter. -/
theorem multiplicity_linearForm_primeQ {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (r s b : ℤ)
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ)
    (hr : (X - C r : ℤ[X]).map (Int.castRingHom (ZMod p)) ∈
      NumberField.RingOfIntegers.monicFactorsMod θ p)
    (hb : ¬ (p : ℤ) ∣ b) (hsp : (p : ℤ) ∣ s - b * r) (e : ℕ)
    (he : p ^ e ∣ (Algebra.norm ℤ
      (algebraMap ℤ (𝓞 K) s - algebraMap ℤ (𝓞 K) b * θ)).natAbs)
    (he1 : ¬ p ^ (e + 1) ∣ (Algebra.norm ℤ
      (algebraMap ℤ (𝓞 K) s - algebraMap ℤ (𝓞 K) b * θ)).natAbs) :
    multiplicity (primeQ θ p (X - C r) hexp hr).asIdeal
      (Ideal.span {algebraMap ℤ (𝓞 K) s - algebraMap ℤ (𝓞 K) b * θ}) = e := by
  have hx : algebraMap ℤ (𝓞 K) s - algebraMap ℤ (𝓞 K) b * θ ≠ 0 := by
    intro hx
    apply he1
    rw [hx]
    simp
  apply Elkies28.K28RawLocal.multiplicity_span_eq_of_norm _ hx
    (primeQ θ p (X - C r) hexp hr) p e (Fact.out : p.Prime)
    (primeQ_absNorm_of_degree_one θ p (X - C r) hexp hr (by
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.natDegree_X_sub_C]))
  · intro J hJmax hJunder hJne hdiv
    exact not_dvd_linearForm_of_ne_primeQ θ p r s b hexp hr hb hsp J hJmax hJunder hJne hdiv
  · exact he
  · exact he1

end
end Elkies28.NonScalar.RamifiedC1
