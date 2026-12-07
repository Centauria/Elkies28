import Lib.ClassField.Global.QuadraticHeckeFamily

open scoped NumberField
open NumberField IsDedekindDomain

namespace Elkies28.K28ActualKummerCharacter

open New WithZero

private theorem valued_sub_one_lt_one_of_odd_mem
    {K : Type} [Field K] [NumberField K]
    (v : FinPlace K) (x : 𝓞 K) (hx : x - 1 ∈ v.asIdeal) :
    Valued.v (algebraMap K (LocField v) (algebraMap (𝓞 K) K x) - 1) < 1 := by
  have heq : algebraMap K (LocField v) (algebraMap (𝓞 K) K x) - 1 =
      algebraMap K (LocField v) (algebraMap (𝓞 K) K (x - 1)) := by simp
  rw [heq, v_algebraMap_eq_valuation, v.valuation_of_algebraMap]
  have hle := (v.intValuation_le_pow_iff_mem (x - 1) 1).mpr (by simpa using hx)
  refine hle.trans_lt ?_
  rw [← exp_zero, exp_lt_exp]
  omega

/-- An odd local square need not be proved factor by factor: an integral unit
whose residue is an invertible square is itself a square in the completion. -/
theorem isSquare_of_odd_residue_square
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (h2 : (2 : 𝓞 K) ∉ v.asIdeal)
    (x r s : 𝓞 K)
    (hrs : r * s - 1 ∈ v.asIdeal) (hxr : x - r * r ∈ v.asIdeal) :
    IsSquare (algebraMap K (New.LocField v) (algebraMap (𝓞 K) K x)) := by
  have hr : r ∉ v.asIdeal := by
    intro hr
    have hmem := v.asIdeal.sub_mem hrs (v.asIdeal.mul_mem_left s hr)
    have : (1 : 𝓞 K) ∈ v.asIdeal := by
      simpa [mul_comm s r] using v.asIdeal.neg_mem hmem
    exact v.isPrime.ne_top (v.asIdeal.eq_top_of_isUnit_mem this isUnit_one)
  have hs : s ∉ v.asIdeal := by
    intro hs
    have hmem := v.asIdeal.sub_mem hrs (v.asIdeal.mul_mem_left r hs)
    have : (1 : 𝓞 K) ∈ v.asIdeal := by
      simpa [mul_comm r s] using v.asIdeal.neg_mem hmem
    exact v.isPrime.ne_top (v.asIdeal.eq_top_of_isUnit_mem this isUnit_one)
  have hy : x * s * s - 1 ∈ v.asIdeal := by
    have hmul := v.asIdeal.mul_mem_left (s * s) hxr
    have hother := v.asIdeal.mul_mem_left (r * s) hrs
    convert v.asIdeal.add_mem (v.asIdeal.add_mem hmul hother) hrs using 1 <;> ring
  obtain ⟨y, hy⟩ := New.isSquare_of_v_sub_one_lt_one h2
    (valued_sub_one_lt_one_of_odd_mem v (x * s * s) hy)
  have hs0 : s ≠ 0 := by rintro rfl; exact hs (Ideal.zero_mem _)
  have hsK : algebraMap (𝓞 K) K s ≠ 0 :=
    (FaithfulSMul.algebraMap_injective (𝓞 K) K).ne hs0
  have hsL : algebraMap K (New.LocField v) (algebraMap (𝓞 K) K s) ≠ 0 :=
    (algebraMap K (New.LocField v)).injective.ne hsK
  refine ⟨y * (algebraMap K (New.LocField v) (algebraMap (𝓞 K) K s))⁻¹, ?_⟩
  simp only [map_mul] at hy ⊢
  calc
    _ = ((algebraMap K (New.LocField v) (algebraMap (𝓞 K) K x)) *
        (algebraMap K (New.LocField v) (algebraMap (𝓞 K) K s)) *
        (algebraMap K (New.LocField v) (algebraMap (𝓞 K) K s))) *
        ((algebraMap K (New.LocField v) (algebraMap (𝓞 K) K s)) *
        (algebraMap K (New.LocField v) (algebraMap (𝓞 K) K s)))⁻¹ := by
      field_simp
    _ = _ := by rw [hy]; ring

#print sig isSquare_of_odd_residue_square
#print axioms isSquare_of_odd_residue_square

end Elkies28.K28ActualKummerCharacter
