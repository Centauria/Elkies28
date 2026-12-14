import NonScalar.RamifiedC1

/-!
# Exact normalized quadratic primes

The generic quadratic `C1` engine uses the same Kummer--Dedekind prime and
ideal-norm comparison as the degree-one case.  It works for every integral
numerator, including the numerators obtained after clearing common `p`-power
scaling.

A non-scalar coefficient pair `s-b*theta` is *not* generically a generator of
an irreducible quadratic prime.  The final theorem makes this obstruction
formal: with `p ∤ b`, membership would give a root of the irreducible
quadratic modulo `p`.  Thus membership of the actual normalized numerator is
a necessary input of the exact engine, not a consequence of `gcd(s,b,p)=1`.
-/

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.NonScalar.QuadraticC1

noncomputable section

open Elkies28.GeneralKummer Elkies28.NonScalar.RamifiedC1

/-- The genuine absolute norm of a normalized quadratic prime is `p^2`. -/
theorem normalized_quadratic_absNorm {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (Q : ℤ[X])
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ)
    (hQ : Q.map (Int.castRingHom (ZMod p)) ∈ NumberField.RingOfIntegers.monicFactorsMod θ p)
    (hdeg : (Q.map (Int.castRingHom (ZMod p))).natDegree = 2) :
    (primeQ θ p Q hexp hQ).asIdeal.absNorm = p ^ 2 := by
  rw [primeQ_absNorm θ p Q hexp hQ, hdeg]

/-- Generic exact generation at a normalized quadratic place.  No row table,
small-prime case split, or factorization of the remaining fibre is required. -/
theorem normalized_quadratic_exact {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (Q : ℤ[X])
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ)
    (hQ : Q.map (Int.castRingHom (ZMod p)) ∈ NumberField.RingOfIntegers.monicFactorsMod θ p)
    (hdeg : (Q.map (Int.castRingHom (ZMod p))).natDegree = 2)
    (x : 𝓞 K) (hx : x ∈ (primeQ θ p Q hexp hQ).asIdeal)
    (hnorm : (Algebra.norm ℤ x).natAbs = p ^ 2) :
    Ideal.span {x} = (primeQ θ p Q hexp hQ).asIdeal :=
  normalized_exact θ p Q hexp hQ x hx (by simpa [hdeg] using hnorm)

/-- The integer polynomial generator supplied by Kummer--Dedekind belongs to
the normalized quadratic prime, independently of how the numerator is scaled. -/
theorem normalized_quadratic_polynomial_mem {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (Q : ℤ[X])
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ)
    (hQ : Q.map (Int.castRingHom (ZMod p)) ∈ NumberField.RingOfIntegers.monicFactorsMod θ p) :
    aeval θ Q ∈ (primeQ θ p Q hexp hQ).asIdeal :=
  primeQ_polynomial_mem θ p Q hexp hQ

/-- A non-scalar elementary generator has norm the norm of its quadratic
prime.  As noted above, irreducibility prevents a generic linear form
`s-b*theta` from being such a generator when `p ∤ b`; hence the numerator
membership and norm premises are essential. -/
theorem normalized_quadratic_polynomial_exact {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (Q : ℤ[X])
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ)
    (hQ : Q.map (Int.castRingHom (ZMod p)) ∈ NumberField.RingOfIntegers.monicFactorsMod θ p)
    (hdeg : (Q.map (Int.castRingHom (ZMod p))).natDegree = 2)
    (hnorm : (Algebra.norm ℤ (aeval θ Q)).natAbs = p ^ 2) :
    Ideal.span {aeval θ Q} = (primeQ θ p Q hexp hQ).asIdeal :=
  normalized_quadratic_exact θ p Q hexp hQ hdeg (aeval θ Q)
    (normalized_quadratic_polynomial_mem θ p Q hexp hQ) hnorm

/-- At an irreducible quadratic place, a linear form with `p ∤ b` is never
in the place: otherwise `theta` would reduce to the scalar `s/b`. -/
theorem linearForm_not_mem_normalized_quadratic {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (Q : ℤ[X])
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ)
    (hQ : Q.map (Int.castRingHom (ZMod p)) ∈ NumberField.RingOfIntegers.monicFactorsMod θ p)
    (hirr : Irreducible (Q.map (Int.castRingHom (ZMod p))))
    (hdeg : (Q.map (Int.castRingHom (ZMod p))).natDegree = 2)
    (s b : ℤ) (hb : ¬ (p : ℤ) ∣ b) :
    algebraMap ℤ (𝓞 K) s - algebraMap ℤ (𝓞 K) b * θ ∉
      (primeQ θ p Q hexp hQ).asIdeal := by
  have hb0 : (b : ZMod p) ≠ 0 := by
    intro h
    apply hb
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  let t : ZMod p := (s : ZMod p) * (b : ZMod p)⁻¹
  let ti : ℤ := (t.val : ℤ)
  have hbt : (b : ZMod p) * t = (s : ZMod p) := by
    dsimp [t]
    field_simp [hb0]
  have hti : ((ti : ℤ) : ZMod p) = t := by simp [ti, ZMod.intCast_zmod_cast]
  have hzero : ((s - b * ti : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hti, hbt]
    exact sub_self _
  obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
  have hxeq : algebraMap ℤ (𝓞 K) s - algebraMap ℤ (𝓞 K) b * θ =
      (n : 𝓞 K) * (p : 𝓞 K) - (b : 𝓞 K) * (θ - (ti : 𝓞 K)) := by
    have hn' : s = b * ti + (p : ℤ) * n := by linear_combination hn
    rw [hn']
    push_cast
    simp only [algebraMap_int_eq, eq_intCast]
    ring
  have hPmax : (primeQ θ p Q hexp hQ).asIdeal.IsMaximal :=
    (primeQ θ p Q hexp hQ).isPrime.isMaximal (primeQ θ p Q hexp hQ).ne_bot
  have hPunder : (primeQ θ p Q hexp hQ).asIdeal.under ℤ = Ideal.span {(p : ℤ)} :=
    (primeQ_mem θ p Q hexp hQ).2.1.symm
  intro hx
  apply Elkies28.K28RawLocal.not_mem_of_coprime_eval
    (primeQ θ p Q hexp hQ).asIdeal p (Fact.out : p.Prime) hPmax hPunder θ b ti n hb
  · rw [← hxeq]
    exact hx
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr (primeQ_polynomial_mem θ p Q hexp hQ)
  · rw [hti]
    apply (irreducible_X_sub_C t).coprime_iff_not_dvd.mpr
    rw [dvd_iff_isRoot]
    exact hirr.not_isRoot_of_natDegree_ne_one (by omega)

/-- If `p ∣ b` and `p ∤ s`, the linear form is outside every prime above `p`.
Together with the previous theorem this covers the coprime scalar case at an
irreducible quadratic place, including when `p` divides the raw leading term. -/
theorem linearForm_not_mem_of_p_dvd_b {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (Q : ℤ[X])
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ)
    (hQ : Q.map (Int.castRingHom (ZMod p)) ∈ NumberField.RingOfIntegers.monicFactorsMod θ p)
    (s b : ℤ) (hb : (p : ℤ) ∣ b) (hs : ¬ (p : ℤ) ∣ s) :
    algebraMap ℤ (𝓞 K) s - algebraMap ℤ (𝓞 K) b * θ ∉
      (primeQ θ p Q hexp hQ).asIdeal := by
  let P := (primeQ θ p Q hexp hQ).asIdeal
  have hp : (p : 𝓞 K) ∈ P := primeQ_integer_mem θ p Q hexp hQ
  have hbmem : algebraMap ℤ (𝓞 K) b * θ ∈ P := by
    obtain ⟨c, rfl⟩ := hb
    have hpθ : (p : 𝓞 K) * θ ∈ P := P.mul_mem_right θ hp
    have hpc : (c : 𝓞 K) * ((p : 𝓞 K) * θ) ∈ P := P.mul_mem_left _ hpθ
    simpa only [map_mul, map_natCast, Nat.cast_ofNat, algebraMap_int_eq, eq_intCast,
      mul_assoc, mul_comm, mul_left_comm] using hpc
  intro hx
  have hs0 : algebraMap ℤ (𝓞 K) s ∈ P := by
    have h := P.add_mem hx hbmem
    convert h using 1 <;> ring
  apply hs
  have hPunder : P.under ℤ = Ideal.span {(p : ℤ)} := (primeQ_mem θ p Q hexp hQ).2.1.symm
  rw [← Ideal.mem_span_singleton, ← hPunder, Ideal.mem_under]
  exact hs0

end
end Elkies28.NonScalar.QuadraticC1
