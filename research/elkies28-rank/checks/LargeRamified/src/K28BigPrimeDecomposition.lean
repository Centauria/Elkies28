import BigPrimeKummer
import Mathlib.RingTheory.ClassGroup.ExtendedHom
import Mathlib.RingTheory.DedekindDomain.SInteger

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module

namespace Elkies28.BigPrimeKummer

noncomputable section

open Elkies28.K28PrimeThree Elkies28.ExponentDiscriminant
open Elkies28.K28RepeatedRoots

local instance : Fact (Nat.Prime 20650099) := ⟨by norm_num⟩

local instance : (Ideal.span {(20650099 : ℤ)}).IsMaximal :=
  Int.ideal_span_isMaximal_of_prime 20650099

/-- The two exhibited primes exhaust the fibre above `20650099`. -/
theorem primesOver_20650099_eq_pair :
    (Ideal.span {(20650099 : ℤ)}).primesOver (𝓞 K28Cubic.K) =
      {w.asIdeal, u.asIdeal} := by
  have hw : w.asIdeal ∈ (Ideal.span {(20650099 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
    ramifiedPrime.2
  have hu : u.asIdeal ∈ (Ideal.span {(20650099 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
    simplePrime.2
  have hwu : w.asIdeal ≠ u.asIdeal := by
    intro heq
    have he := congrArg (fun I : Ideal (𝓞 K28Cubic.K) ↦ I.ramificationIdx ℤ) heq
    rw [w_ramification, u_ramification] at he
    omega
  have hcard : ((Ideal.span {(20650099 : ℤ)}).primesOver
      (𝓞 K28Cubic.K)).ncard = 2 := by
    rw [← Nat.card_coe_set_eq]
    exact Big20650099.card_primesOver
  symm
  apply Set.eq_of_subset_of_ncard_le
  · intro P hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl
    · exact hw
    · exact hu
  · rw [hcard, Set.ncard_pair hwu]
  · exact IsDedekindDomain.primesOver_finite _ _

/-- The genuine maximal-order ideal decomposition above the large ramified prime. -/
theorem span_20650099_eq_ramified_sq_mul_simple :
    Ideal.span {(20650099 : 𝓞 K28Cubic.K)} = w.asIdeal ^ 2 * u.asIdeal := by
  have hfactor := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (p := Ideal.span {(20650099 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hfactor
  simp only [Set.image_singleton, map_natCast] at hfactor
  simp only [primesOver_20650099_eq_pair] at hfactor
  have hwu : w.asIdeal ≠ u.asIdeal := by
    intro heq
    have he := congrArg (fun I : Ideal (𝓞 K28Cubic.K) ↦ I.ramificationIdx ℤ) heq
    rw [w_ramification, u_ramification] at he
    omega
  simpa [hwu, w_ramification, u_ramification] using hfactor

/-- The ideal decomposition gives the corresponding relation in the ordinary class group. -/
theorem classGroupMk_ramified_sq_mul_simple_eq_one :
    w.classGroupMk ^ 2 * u.classGroupMk = 1 := by
  change (ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩) ^ 2 *
    ClassGroup.mk0 ⟨u.asIdeal, mem_nonZeroDivisors_of_ne_zero u.ne_bot⟩ = 1
  rw [← map_pow, ← map_mul, ClassGroup.mk0_eq_one_iff]
  change (w.asIdeal ^ 2 * u.asIdeal).IsPrincipal
  rw [← span_20650099_eq_ramified_sq_mul_simple]
  infer_instance

/-- Additive form of the principal relation, matching the localized ramified adapter. -/
theorem two_nsmul_ramified_add_simple_eq_zero :
    (2 : ℕ) • Additive.ofMul w.classGroupMk + Additive.ofMul u.classGroupMk = 0 := by
  change Additive.ofMul (w.classGroupMk ^ 2 * u.classGroupMk) = Additive.ofMul 1
  exact congrArg Additive.ofMul classGroupMk_ramified_sq_mul_simple_eq_one

/-- The same relation after extension to any ring of `S₀`-integers of the actual K28 field. -/
theorem extendedHom_two_nsmul_ramified_add_simple_eq_zero
    (S₀ : Set (HeightOneSpectrum (𝓞 K28Cubic.K))) :
    (2 : ℕ) • Additive.ofMul
        (ClassGroup.extendedHom (𝓞 K28Cubic.K) (S₀.integer K28Cubic.K) w.classGroupMk) +
      Additive.ofMul
        (ClassGroup.extendedHom (𝓞 K28Cubic.K) (S₀.integer K28Cubic.K) u.classGroupMk) = 0 := by
  change Additive.ofMul
    ((ClassGroup.extendedHom (𝓞 K28Cubic.K) (S₀.integer K28Cubic.K) w.classGroupMk) ^ 2 *
      ClassGroup.extendedHom (𝓞 K28Cubic.K) (S₀.integer K28Cubic.K) u.classGroupMk) =
    Additive.ofMul 1
  rw [← map_pow, ← map_mul, classGroupMk_ramified_sq_mul_simple_eq_one, map_one]

#print axioms Elkies28.BigPrimeKummer.primesOver_20650099_eq_pair
#print axioms Elkies28.BigPrimeKummer.span_20650099_eq_ramified_sq_mul_simple
#print axioms Elkies28.BigPrimeKummer.classGroupMk_ramified_sq_mul_simple_eq_one
#print axioms Elkies28.BigPrimeKummer.two_nsmul_ramified_add_simple_eq_zero
#print axioms Elkies28.BigPrimeKummer.extendedHom_two_nsmul_ramified_add_simple_eq_zero

end
end Elkies28.BigPrimeKummer
