import K28EvennessPrime3Root0
import K28EvennessPrime3Root1
import K28EvennessPrime3Root2
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! Exhaustion of the actual prime fibre above three. -/

namespace Elkies28.K28KummerThree

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors
open Elkies28.K28PrimeThree

noncomputable section
open scoped Classical

local instance : Algebra.IsIntegral ℤ (𝓞 K28Cubic.K) := Algebra.IsIntegral.of_finite ℤ (𝓞 K28Cubic.K)
local instance : (Ideal.span {(3 : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime 3

private lemma linear_root_mem_primesOver
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (q : ℤ[X])
    (hq : q.map (Int.castRingHom (ZMod 3)) ∈
      NumberField.RingOfIntegers.monicFactorsMod theta 3)
    (hdef : v = Elkies28.ParityCertificate.primeOverTheta 3
      not_three_dvd_exponent (q.map (Int.castRingHom (ZMod 3))) hq) :
    v.asIdeal ∈ (Ideal.span {(3 : ℤ)}).primesOver (𝓞 K28Cubic.K) := by
  subst v
  let P := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_three_dvd_exponent).symm ⟨q.map (Int.castRingHom (ZMod 3)), hq⟩
  change P.val ∈ (Ideal.span {(3 : ℤ)}).primesOver (𝓞 K28Cubic.K)
  exact P.prop

private lemma roots_ne (v₁ v₂ : HeightOneSpectrum (𝓞 K28Cubic.K))
    (r₁ r₂ : ℤ)
    (hnorm : (v₁.asIdeal.under ℤ).absNorm = 3)
    (h₁ : theta - algebraMap ℤ (𝓞 K28Cubic.K) r₁ ∈ v₁.asIdeal)
    (h₂ : theta - algebraMap ℤ (𝓞 K28Cubic.K) r₂ ∈ v₂.asIdeal)
    (hne : ¬ (3 : ℤ) ∣ r₂ - r₁) : v₁ ≠ v₂ := by
  intro heq
  rw [← heq] at h₂
  have hsub := v₁.asIdeal.sub_mem h₂ h₁
  have hd : ((r₁ - r₂ : ℤ) : 𝓞 K28Cubic.K) ∈ v₁.asIdeal := by
    have heq : ((r₁ - r₂ : ℤ) : 𝓞 K28Cubic.K) =
        (theta - algebraMap ℤ (𝓞 K28Cubic.K) r₂) -
          (theta - algebraMap ℤ (𝓞 K28Cubic.K) r₁) := by
      simp only [Int.cast_sub, algebraMap_int_eq]
      change ((r₁ : 𝓞 K28Cubic.K) - (r₂ : 𝓞 K28Cubic.K)) =
        (theta - (r₂ : 𝓞 K28Cubic.K)) - (theta - (r₁ : 𝓞 K28Cubic.K))
      ring
    rw [heq]
    exact hsub
  have hdvd := (Int.cast_mem_ideal_iff (R := 𝓞 K28Cubic.K)
    (I := v₁.asIdeal)).mp hd
  have hthree : (3 : ℤ) ∣ r₁ - r₂ := by simpa [hnorm] using hdvd
  obtain ⟨c, hc⟩ := hthree
  exact hne ⟨-c, by linarith [hc]⟩

private lemma mem₀ : K28Evenness.Prime3Root0.v.asIdeal ∈
    (Ideal.span {(3 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  linear_root_mem_primesOver _ _ K28Evenness.Prime3Root0.q_mem rfl

private lemma mem₁ : K28Evenness.Prime3Root1.v.asIdeal ∈
    (Ideal.span {(3 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  linear_root_mem_primesOver _ _ K28Evenness.Prime3Root1.q_mem rfl

private lemma mem₂ : K28Evenness.Prime3Root2.v.asIdeal ∈
    (Ideal.span {(3 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  linear_root_mem_primesOver _ _ K28Evenness.Prime3Root2.q_mem rfl

private lemma norm_three_of_mem (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v.asIdeal ∈ (Ideal.span {(3 : ℤ)}).primesOver (𝓞 K28Cubic.K)) :
    (v.asIdeal.under ℤ).absNorm = 3 := by
  letI : v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)}) := hv.2
  have hu : v.asIdeal.under ℤ = Ideal.span {(3 : ℤ)} :=
    (Ideal.over_def v.asIdeal (Ideal.span {(3 : ℤ)})).symm
  rw [hu]
  simpa using Ideal.absNorm_span_singleton (3 : ℤ)

private lemma ne₀₁ : K28Evenness.Prime3Root0.v ≠ K28Evenness.Prime3Root1.v :=
  roots_ne _ _ 0 1 (norm_three_of_mem _ mem₀) K28Evenness.Prime3Root0.theta_sub_nine_mem
    K28Evenness.Prime3Root1.theta_sub_nine_mem (by decide)

private lemma ne₀₂ : K28Evenness.Prime3Root0.v ≠ K28Evenness.Prime3Root2.v :=
  roots_ne _ _ 0 2 (norm_three_of_mem _ mem₀) K28Evenness.Prime3Root0.theta_sub_nine_mem
    K28Evenness.Prime3Root2.theta_sub_nine_mem (by decide)

private lemma ne₁₂ : K28Evenness.Prime3Root1.v ≠ K28Evenness.Prime3Root2.v :=
  roots_ne _ _ 1 2 (norm_three_of_mem _ mem₁) K28Evenness.Prime3Root1.theta_sub_nine_mem
    K28Evenness.Prime3Root2.theta_sub_nine_mem (by decide)

/-- Every actual maximal-order prime over three is one of the three linear
Kummer--Dedekind primes used by the actual local-square proofs. -/
theorem eq_root_of_liesOver_three
    (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})) :
    v = K28Evenness.Prime3Root0.v ∨ v = K28Evenness.Prime3Root1.v ∨
      v = K28Evenness.Prime3Root2.v := by
  let i₀ : (Ideal.span {(3 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
    ⟨K28Evenness.Prime3Root0.v.asIdeal, mem₀⟩
  let i₁ : (Ideal.span {(3 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
    ⟨K28Evenness.Prime3Root1.v.asIdeal, mem₁⟩
  let i₂ : (Ideal.span {(3 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
    ⟨K28Evenness.Prime3Root2.v.asIdeal, mem₂⟩
  have h₀₁ : i₀ ≠ i₁ := fun h =>
    ne₀₁ (HeightOneSpectrum.ext (congrArg Subtype.val h))
  have h₀₂ : i₀ ≠ i₂ := fun h =>
    ne₀₂ (HeightOneSpectrum.ext (congrArg Subtype.val h))
  have h₁₂ : i₁ ≠ i₂ := fun h =>
    ne₁₂ (HeightOneSpectrum.ext (congrArg Subtype.val h))
  let t : Finset ((Ideal.span {(3 : ℤ)}).primesOver (𝓞 K28Cubic.K)) := {i₀, i₁, i₂}
  have ht : t.card = 3 := by simp [t, h₀₁, h₀₂, h₁₂]
  have htuniv : t = Finset.univ := by
    apply Finset.eq_univ_of_card
    exact ht.trans (card_primesOver_three.symm.trans Nat.card_eq_fintype_card)
  let iv : (Ideal.span {(3 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
    ⟨v.asIdeal, v.isPrime, hv⟩
  have hmem : iv ∈ t := by rw [htuniv]; exact Finset.mem_univ iv
  simp only [t, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h
  · exact Or.inl (HeightOneSpectrum.ext (congrArg Subtype.val h))
  · exact Or.inr (Or.inl (HeightOneSpectrum.ext (congrArg Subtype.val h)))
  · exact Or.inr (Or.inr (HeightOneSpectrum.ext (congrArg Subtype.val h)))

#print sig eq_root_of_liesOver_three
#print axioms eq_root_of_liesOver_three

end
end Elkies28.K28KummerThree
