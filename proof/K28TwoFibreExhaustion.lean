import K28PrimeTwo
import K28SimpleTwoPlace
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! Classification of the two genuine maximal-order dyadic primes. -/

namespace Elkies28.K28KummerTwo

open scoped NumberField
open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors
open Elkies28.K28PrimeThree Elkies28.K28SimpleTwoPlace

local instance : Algebra.IsIntegral ℤ (𝓞 K28Cubic.K) :=
  Algebra.IsIntegral.of_finite ℤ (𝓞 K28Cubic.K)
local instance : (Ideal.span {(2 : ℤ)}).IsMaximal :=
  Int.ideal_span_isMaximal_of_prime 2

noncomputable section
open scoped Classical

private noncomputable def secondIdeal : Ideal (𝓞 K28Cubic.K) :=
  Classical.choose Elkies28.K28PrimeTwo.exists_prime_two_theta_add_one

private lemma secondIdeal_spec : secondIdeal ∈
      (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K28Cubic.K) ∧
    theta + 1 ∈ secondIdeal :=
  Classical.choose_spec Elkies28.K28PrimeTwo.exists_prime_two_theta_add_one

/-- The actual second prime, chosen from the shifted-root exhibition. -/
noncomputable def secondTwo : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := secondIdeal
  isPrime := secondIdeal_spec.1.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) secondIdeal_spec.1

lemma secondTwo_liesOver : secondTwo.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) :=
  secondIdeal_spec.1.2

lemma theta_add_one_mem_secondTwo : theta + 1 ∈ secondTwo.asIdeal :=
  secondIdeal_spec.2

lemma secondTwo_ne_simpleTwo : secondTwo ≠ simpleTwo := by
  intro heq
  have ht : theta ∈ secondTwo.asIdeal := by
    rw [heq]
    exact theta_mem_simpleTwo
  have hone : (1 : 𝓞 K28Cubic.K) ∈ secondTwo.asIdeal := by
    simpa using secondTwo.asIdeal.sub_mem theta_add_one_mem_secondTwo ht
  exact secondTwo.isPrime.ne_top (secondTwo.asIdeal.eq_top_iff_one.mpr hone)

theorem eq_secondTwo_of_ne_simpleTwo (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}))
    (hne : v ≠ simpleTwo) : v = secondTwo := by
  have hnot : theta ∉ v.asIdeal := by
    intro ht
    exact hne (eq_simpleTwo v hv ht)
  let i₁ : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
    ⟨secondTwo.asIdeal, secondTwo.isPrime, secondTwo_liesOver⟩
  let i₂ : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
    ⟨simpleTwo.asIdeal, simpleTwo.isPrime, simpleTwo_liesOver⟩
  have hn : i₁ ≠ i₂ := by
    intro he
    apply secondTwo_ne_simpleTwo
    exact HeightOneSpectrum.ext (congrArg Subtype.val he)
  let t : Finset ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K28Cubic.K)) := {i₁, i₂}
  have ht : t.card = 2 := by simp [t, hn]
  have htuniv : t = Finset.univ := by
    apply Finset.eq_univ_of_card
    exact ht.trans (Elkies28.K28PrimeTwo.card_primesOver_two.symm.trans
      Nat.card_eq_fintype_card)
  let iv : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
    ⟨v.asIdeal, v.isPrime, hv⟩
  have hmem : iv ∈ t := by rw [htuniv]; exact Finset.mem_univ iv
  simp only [t, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h
  · exact HeightOneSpectrum.ext (congrArg Subtype.val h)
  · exfalso
    apply hnot
    have has : v.asIdeal = simpleTwo.asIdeal := congrArg Subtype.val h
    rw [has]
    exact theta_mem_simpleTwo

theorem dyadic_fibre_cases (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})) :
    v = simpleTwo ∨ v = secondTwo := by
  by_cases hne : v = simpleTwo
  · exact Or.inl hne
  · exact Or.inr (eq_secondTwo_of_ne_simpleTwo v hv hne)

#print sig secondTwo
#print sig secondTwo_liesOver
#print sig theta_add_one_mem_secondTwo
#print sig eq_secondTwo_of_ne_simpleTwo
#print sig dyadic_fibre_cases
#print axioms secondTwo
#print axioms secondTwo_liesOver
#print axioms dyadic_fibre_cases

end
end Elkies28.K28KummerTwo
