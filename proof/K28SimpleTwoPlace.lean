import K28PrimeThree
import K28HenselSquareCompletion

/-! The dyadic place where the certified integral cubic generator is even.
This construction does not require an enumeration of the dyadic fibre. -/

open Polynomial NumberField IsDedekindDomain WithZero
open scoped NumberField

namespace Elkies28.K28SimpleTwoPlace

noncomputable section

open Elkies28.K28PrimeThree (theta theta_coe theta_generates root_cubic)

local notation "O" => 𝓞 K28Cubic.K
local notation "A" => K28Cubic.cubA
local notation "C₀" => K28Cubic.cubC
local notation "p₂" => (Ideal.span {(2 : ℤ)} : Ideal ℤ)

private local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private local instance : (p₂).IsMaximal := Int.ideal_span_isMaximal_of_prime 2

lemma theta_cubic : theta ^ 3 + (A : O) * theta + (C₀ : O) = 0 := by
  apply RingOfIntegers.coe_injective
  simpa only [map_add, map_mul, map_pow, map_intCast, map_zero, theta_coe] using root_cubic

/-- Norm of the genuine integral generator, from the monic cubic power basis. -/
lemma norm_theta : Algebra.norm ℤ theta = -C₀ := by
  rw [Algebra.norm_eq_iff ℤ (Sₘ := K28Cubic.K) (Rₘ := ℚ) le_rfl]
  change Algebra.norm ℚ (theta : K28Cubic.K) = ((-C₀ : ℤ) : ℚ)
  let pb := PowerBasis.ofAdjoinEqTop
    (Algebra.IsIntegral.isIntegral (theta : K28Cubic.K)) theta_generates
  have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
  have hgen : pb.gen = (theta : K28Cubic.K) := PowerBasis.ofAdjoinEqTop_gen _ _
  rw [hgen] at h
  rw [h]
  have hmin : minpoly ℚ (theta : K28Cubic.K) = K28Cubic.hQ := by
    rw [theta_coe, K28Cubic.minpoly_root]
  rw [hmin]
  have hdim : pb.dim = 3 := by
    dsimp only [pb]
    rw [PowerBasis.ofAdjoinEqTop_dim, hmin, K28Cubic.hQ_natDegree]
  rw [hdim]
  norm_num [K28Cubic.hQ, K28Cubic.h]

private lemma prime_two_ne_bot : p₂ ≠ ⊥ := by simp

lemma exists_simple_two : ∃ v : HeightOneSpectrum O, v.asIdeal.LiesOver p₂ ∧ theta ∈ v.asIdeal := by
  have hd : 2 ∣ (Ideal.span {theta}).absNorm := by
    rw [Ideal.absNorm_span_singleton, norm_theta]
    norm_num [K28Cubic.cubC]
  obtain ⟨P, hmax, hunder, hdvd⟩ :=
    Ideal.exists_isMaximal_dvd_of_dvd_absNorm' (p := 2) (by decide)
      (Ideal.span {theta}) hd
  have hP : P ∈ (p₂).primesOver O := ⟨hmax.isPrime, ⟨hunder.symm⟩⟩
  exact ⟨⟨P, hP.1, Ideal.ne_bot_of_mem_primesOver prime_two_ne_bot hP⟩,
    hP.2, Ideal.dvd_span_singleton.mp hdvd⟩

/-- The selected genuine height-one prime: the simple zero of the cubic at two. -/
def simpleTwo : HeightOneSpectrum O := exists_simple_two.choose

lemma simpleTwo_liesOver : simpleTwo.asIdeal.LiesOver p₂ := exists_simple_two.choose_spec.1
lemma theta_mem_simpleTwo : theta ∈ simpleTwo.asIdeal := exists_simple_two.choose_spec.2

lemma two_mem (v : HeightOneSpectrum O) (hv : v.asIdeal.LiesOver p₂) :
    (2 : O) ∈ v.asIdeal := by
  have h : (2 : ℤ) ∈ v.asIdeal.under ℤ := by
    rw [← hv.over]
    exact Ideal.mem_span_singleton_self _
  simpa only [Ideal.mem_under, map_ofNat] using h

private lemma two_dvd_absNorm (v : HeightOneSpectrum O) (hv : v.asIdeal.LiesOver p₂) :
    2 ∣ v.asIdeal.absNorm := by
  have h : (v.asIdeal.absNorm : ℤ) ∈ p₂ := by
    rw [hv.over, Ideal.mem_under]
    exact Ideal.absNorm_mem v.asIdeal
  exact_mod_cast (Ideal.mem_span_singleton.mp h)

private lemma four_not_dvd_absNorm_theta : ¬ (4 : ℕ) ∣ (Ideal.span {theta}).absNorm := by
  rw [Ideal.absNorm_span_singleton, norm_theta]
  norm_num [K28Cubic.cubC]

/-- This characterization identifies the same place regardless of the witness of existence. -/
lemma eq_simpleTwo (v : HeightOneSpectrum O) (hv : v.asIdeal.LiesOver p₂)
    (ht : theta ∈ v.asIdeal) : v = simpleTwo := by
  by_contra hn
  have hd : v.asIdeal ≠ simpleTwo.asIdeal := fun h => hn (HeightOneSpectrum.ext h)
  have htop : v.asIdeal ⊔ simpleTwo.asIdeal = ⊤ := by
    by_contra hne
    have he := (v.isPrime.isMaximal v.ne_bot).eq_of_le hne le_sup_left
    exact hd ((simpleTwo.isPrime.isMaximal simpleTwo.ne_bot).eq_of_le v.isPrime.ne_top
      (he ▸ le_sup_right)).symm
  have hm : theta ∈ v.asIdeal * simpleTwo.asIdeal := by
    rw [Ideal.mul_eq_inf_of_coprime htop]
    exact ⟨ht, theta_mem_simpleTwo⟩
  have hnorm := Ideal.absNorm_dvd_absNorm_of_le
    (Ideal.dvd_iff_le.mp (Ideal.dvd_span_singleton.mpr hm))
  rw [map_mul] at hnorm
  apply four_not_dvd_absNorm_theta
  exact (show (4 : ℕ) ∣ v.asIdeal.absNorm * simpleTwo.asIdeal.absNorm from
    mul_dvd_mul (two_dvd_absNorm v hv) (two_dvd_absNorm simpleTwo simpleTwo_liesOver)).trans hnorm

lemma intValuation_theta (v : HeightOneSpectrum O) (hv : v.asIdeal.LiesOver p₂)
    (ht : theta ∈ v.asIdeal) : v.intValuation theta = exp (-1 : ℤ) := by
  have hnot : theta ∉ v.asIdeal ^ 2 := by
    intro hm
    have hnorm := Ideal.absNorm_dvd_absNorm_of_le
      (Ideal.dvd_iff_le.mp (Ideal.dvd_span_singleton.mpr hm))
    rw [map_pow] at hnorm
    exact four_not_dvd_absNorm_theta
      ((pow_dvd_pow_of_dvd (two_dvd_absNorm v hv) 2).trans hnorm)
  have ht0 : theta ≠ 0 := fun h => hnot (h ▸ Ideal.zero_mem _)
  have hm : multiplicity v.asIdeal (Ideal.span {theta}) = 1 :=
    multiplicity_eq_of_dvd_of_not_dvd
      (by simpa only [pow_one] using Ideal.dvd_span_singleton.mpr ht)
      (fun h => hnot (Ideal.dvd_span_singleton.mp h))
  rw [v.intValuation_eq_exp_neg_multiplicity ht0, hm]
  rfl

lemma odd_intCast_not_mem (v : HeightOneSpectrum O) (h2 : (2 : O) ∈ v.asIdeal)
    (z : ℤ) (hz : z % 2 = 1) : (z : O) ∉ v.asIdeal := by
  intro hm
  have he := Int.emod_add_ediv_mul z 2
  rw [hz] at he
  have he' : (z : O) = 1 + (z / 2 : ℤ) * (2 : O) := by exact_mod_cast he.symm
  have ht := v.asIdeal.sub_mem hm (v.asIdeal.mul_mem_left ((z / 2 : ℤ) : O) h2)
  rw [he', add_sub_cancel_right] at ht
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr ht)

private lemma A_not_mem (v : HeightOneSpectrum O) (h2 : (2 : O) ∈ v.asIdeal) :
    (A : O) ∉ v.asIdeal :=
  odd_intCast_not_mem v h2 _ (by decide)

/-- At the simple dyadic place the rational uniformizer 2 has normalized valuation 1. -/
lemma intValuation_two (v : HeightOneSpectrum O) (hv : v.asIdeal.LiesOver p₂)
    (ht : theta ∈ v.asIdeal) : v.intValuation (2 : O) = exp (-1 : ℤ) := by
  have h2 := two_mem v hv
  have hq : theta ^ 2 + (A : O) ∉ v.asIdeal := by
    intro hm
    apply A_not_mem v h2
    simpa only [add_sub_cancel_left] using v.asIdeal.sub_mem hm (v.asIdeal.pow_mem_of_mem ht 2 (by decide))
  have hc : theta * (theta ^ 2 + (A : O)) = -(C₀ : O) := by
    linear_combination theta_cubic
  have hd : -(C₀ : O) = (2 : O) * ((-C₀ / 2 : ℤ) : O) := by
    have hh : -C₀ = 2 * (-C₀ / 2) := by decide
    exact_mod_cast hh
  have hodd := odd_intCast_not_mem v h2 (-C₀ / 2) (by decide)
  have he := congrArg v.intValuation (hc.trans hd)
  simp only [map_mul, HeightOneSpectrum.intValuation_eq_one_iff.mpr hq,
    HeightOneSpectrum.intValuation_eq_one_iff.mpr hodd, mul_one, intValuation_theta v hv ht] at he
  exact he.symm

/-- A checked Taylor factorization gives the root approximation used for residues. -/
lemma theta_sub_two_mem_cube (v : HeightOneSpectrum O) (hv : v.asIdeal.LiesOver p₂)
    (ht : theta ∈ v.asIdeal) : theta - 2 ∈ v.asIdeal ^ 3 := by
  have h2 := two_mem v hv
  let q : O := theta ^ 2 + 2 * theta + 4 + (A : O)
  have hq : q ∉ v.asIdeal := by
    intro hm
    apply A_not_mem v h2
    have h4 : (4 : O) ∈ v.asIdeal := by
      rw [show (4 : O) = 2 * 2 by norm_num]
      exact v.asIdeal.mul_mem_left _ h2
    have hsum := v.asIdeal.add_mem
      (v.asIdeal.add_mem (v.asIdeal.pow_mem_of_mem ht 2 (by decide)) (v.asIdeal.mul_mem_left (2 : O) ht)) h4
    simpa only [q, add_sub_cancel_left] using v.asIdeal.sub_mem hm hsum
  have hEq : (theta - 2) * q = -((2 : O) ^ 3 + (A : O) * 2 + (C₀ : O)) := by
    dsimp [q]
    linear_combination theta_cubic
  have hd : (2 : ℤ) ^ 3 ∣ -((2 : ℤ) ^ 3 + A * 2 + C₀) := by decide
  obtain ⟨z, hz⟩ := hd
  have hEq' : -((2 : O) ^ 3 + (A : O) * 2 + (C₀ : O)) = (2 : O) ^ 3 * (z : O) := by
    exact_mod_cast hz
  have hm : (theta - 2) * q ∈ v.asIdeal ^ 3 := by
    rw [hEq, hEq']
    exact (v.asIdeal ^ 3).mul_mem_right _ (Ideal.pow_mem_pow h2 3)
  have hP : v.asIdeal ^ 3 ∣ Ideal.span {theta - 2} * Ideal.span {q} := by
    rw [Ideal.span_singleton_mul_span_singleton]
    exact Ideal.dvd_span_singleton.mpr hm
  apply Ideal.dvd_span_singleton.mp
  exact v.prime.pow_dvd_of_dvd_mul_right 3 (fun h => hq (Ideal.dvd_span_singleton.mp h)) hP

/-- The precise cube congruence implies a square in the actual completion. -/
lemma isSquare_of_sub_one_mem_cube (v : HeightOneSpectrum O) (hv : v.asIdeal.LiesOver p₂)
    (ht : theta ∈ v.asIdeal) (x : O) (hx : x - 1 ∈ v.asIdeal ^ 3) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v) (x : K28Cubic.K)) := by
  apply K28HenselSquareCompletion.isSquare_algebraMap_of_valuation_sub_sq_le v _ 1
  · simp
  simp only [map_one, mul_one]
  have hxv := (v.intValuation_le_pow_iff_mem (x - 1) 3).mpr hx
  have h2v : Valued.v (2 : New.LocField v) = exp (-1 : ℤ) := by
    rw [show (2 : New.LocField v) = algebraMap K28Cubic.K (New.LocField v)
          (algebraMap O K28Cubic.K (2 : O)) by rw [map_ofNat, map_ofNat],
        New.v_algebraMap_eq_valuation, v.valuation_of_algebraMap, intValuation_two v hv ht]
  rw [show (4 : New.LocField v) = 2 * 2 by norm_num, map_mul, h2v, ← exp_add, ← exp_add]
  have hmap : algebraMap K28Cubic.K (New.LocField v) (x : K28Cubic.K) - 1 =
      algebraMap K28Cubic.K (New.LocField v) (algebraMap O K28Cubic.K (x - 1)) := by
    simp
  rw [hmap, New.v_algebraMap_eq_valuation, v.valuation_of_algebraMap]
  exact hxv

#print axioms simpleTwo
#print axioms eq_simpleTwo
#print axioms intValuation_two
#print axioms theta_sub_two_mem_cube
#print axioms isSquare_of_sub_one_mem_cube

end
end Elkies28.K28SimpleTwoPlace
