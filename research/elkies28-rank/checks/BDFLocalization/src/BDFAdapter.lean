import ClassRankMatrix
import TauCeti.RingTheory.DedekindDomain.SInteger.ClassGroup

open Elkies28 IsDedekindDomain
open scoped NumberField

namespace Elkies28.BDFExact

noncomputable section

/-- The prime-ideal classes to which BDF Theorem 2.1/Corollary 2.2 applies.
This uses the genuine height-one primes and absolute ideal norm of a number field. -/
def smallPrimeClasses (K : Type*) [Field K] [NumberField K] (T : ℕ) :
    Set (ClassGroup (𝓞 K)) :=
  (fun v : HeightOneSpectrum (𝓞 K) ↦ v.classGroupMk) ''
    {v | v.asIdeal.absNorm < T}

/-- Exact BDF-to-factor-base adapter.  The named analytic premise is generation by every
prime class of norm `< T`; coverage is separate finite ideal data.  No relation matrix or
class-number assertion is used. -/
theorem twoSpan_of_bdf_small_prime_generation
    {K : Type*} [Field K] [NumberField K] (T : ℕ) (B : Set (ClassGroup (𝓞 K)))
    (hBDF : Subgroup.closure (smallPrimeClasses K T) = ⊤)
    (hcover : smallPrimeClasses K T ⊆ Subgroup.closure B) :
    F2Duality.twoSpan (Additive (ClassGroup (𝓞 K))) (Additive.ofMul '' B) = ⊤ := by
  have hret : Subgroup.closure B = ⊤ := by
    apply top_unique
    rw [← hBDF]
    exact (Subgroup.closure_le _).mpr hcover
  have hG : Additive.toMul ⁻¹' B = Additive.ofMul '' B := by
    ext x
    constructor
    · intro hx
      exact ⟨Additive.toMul x, hx, by simp⟩
    · rintro ⟨b, hb, rfl⟩
      simpa using hb
  have hreta : AddSubgroup.closure (Additive.ofMul '' B) = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hx : Additive.toMul x ∈ Subgroup.closure B := by
      rw [hret]
      trivial
    have hx' : x ∈ (Subgroup.closure B).toAddSubgroup := hx
    rwa [Subgroup.toAddSubgroup_closure, hG] at hx'
  apply top_unique
  rw [← hreta, F2Duality.twoSpan]
  exact AddSubgroup.closure_mono Set.subset_union_left

#print axioms Elkies28.BDFExact.twoSpan_of_bdf_small_prime_generation

end
end Elkies28.BDFExact
