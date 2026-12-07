import IntermediateDelta

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28PrimeTwo

noncomputable section

open Elkies28.K28PrimeThree
open Elkies28.IntermediatePrimes

set_option maxHeartbeats 800000

local instance span_two_isMaximal : (Ideal.span {(2 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (2 : ℤ))).isMaximal (by simp)

/-- The norm of the canonical generator is the negative constant coefficient of
its minimal cubic. -/
theorem norm_theta : Algebra.norm ℤ theta = -K28Cubic.cubC := by
  rw [Algebra.norm_eq_iff ℤ (Sₘ := K28Cubic.K) (Rₘ := ℚ) le_rfl]
  change Algebra.norm ℚ (theta : K28Cubic.K) = ((-K28Cubic.cubC : ℤ) : ℚ)
  let pb := PowerBasis.ofAdjoinEqTop
    (Algebra.IsIntegral.isIntegral (theta : K28Cubic.K)) theta_generates
  have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
  have hgen : pb.gen = (theta : K28Cubic.K) := by
    exact PowerBasis.ofAdjoinEqTop_gen _ _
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

/-- The norm of the alternative integral generator is the negative constant
coefficient of its certified minimal cubic. -/
theorem norm_delta : Algebra.norm ℤ delta = -deltaC := by
  rw [Algebra.norm_eq_iff ℤ (Sₘ := K28Cubic.K) (Rₘ := ℚ) le_rfl]
  change Algebra.norm ℚ deltaK = ((-deltaC : ℤ) : ℚ)
  let pb := PowerBasis.ofAdjoinEqTop isIntegral_deltaK.tower_top delta_generates
  have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
  have hgen : pb.gen = deltaK := by
    exact PowerBasis.ofAdjoinEqTop_gen _ _
  rw [hgen] at h
  rw [h]
  have hmin : minpoly ℚ deltaK = deltaPolyQ := minpoly_deltaK
  rw [hmin]
  have hdim : pb.dim = 3 := by
    dsimp only [pb]
    rw [PowerBasis.ofAdjoinEqTop_dim, minpoly_deltaK, deltaPolyQ_natDegree]
  rw [hdim]
  norm_num [deltaPolyQ, deltaPoly]

/-- The norm of `theta + 1`, computed on the canonical power basis. -/
theorem norm_theta_add_one : Algebra.norm ℤ (theta + 1) = 1 + K28Cubic.cubA - K28Cubic.cubC := by
  rw [Algebra.norm_eq_iff ℤ (Sₘ := K28Cubic.K) (Rₘ := ℚ) le_rfl]
  change Algebra.norm ℚ ((theta : K28Cubic.K) + 1) =
    ((1 + K28Cubic.cubA - K28Cubic.cubC : ℤ) : ℚ)
  rw [Algebra.norm_eq_matrix_det cubicBasis]
  have hmul0 : ((theta : K28Cubic.K) + 1) * cubicBasis 0 =
      (1 : ℚ) • cubicBasis 0 + (1 : ℚ) • cubicBasis 1 := by
    simp [cubicBasis_apply, theta_coe, Algebra.smul_def]
    ring
  have hmul1 : ((theta : K28Cubic.K) + 1) * cubicBasis 1 =
      (1 : ℚ) • cubicBasis 1 + (1 : ℚ) • cubicBasis 2 := by
    simp [cubicBasis_apply, theta_coe, Algebra.smul_def]
    ring
  have hmul2 : ((theta : K28Cubic.K) + 1) * cubicBasis 2 =
      (-K28Cubic.cubC : ℚ) • cubicBasis 0 +
        (-K28Cubic.cubA : ℚ) • cubicBasis 1 + (1 : ℚ) • cubicBasis 2 := by
    simp [cubicBasis_apply, theta_coe, Algebra.smul_def]
    linear_combination root_cubic
  have hmatrix : Algebra.leftMulMatrix cubicBasis ((theta : K28Cubic.K) + 1) =
      !![(1 : ℚ), 0, -K28Cubic.cubC;
        1, 1, -K28Cubic.cubA;
        0, 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Algebra.leftMulMatrix_eq_repr_mul, theta_coe] at hmul0 hmul1 hmul2 ⊢
    all_goals simp [hmul0, hmul1, hmul2]
  rw [hmatrix, Matrix.det_fin_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val', Matrix.of_apply]
  push_cast
  ring

/-- A nonzero element of even norm has a maximal ideal above two containing it. -/
theorem exists_dyadic_prime_of_even_norm (x : 𝓞 K28Cubic.K)
    (hx : 2 ∣ (Algebra.norm ℤ x).natAbs) :
    ∃ P : Ideal (𝓞 K28Cubic.K), P.IsMaximal ∧
      P ∈ (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K28Cubic.K) ∧ x ∈ P := by
  obtain ⟨P, hmax, hunder, hdvd⟩ :=
    Ideal.exists_isMaximal_dvd_of_dvd_absNorm' (p := 2) (by norm_num)
      (Ideal.span {x}) (by simpa only [Ideal.absNorm_span_singleton] using hx)
  refine ⟨P, hmax, ⟨hmax.isPrime, ⟨hunder.symm⟩⟩, ?_⟩
  exact Ideal.dvd_span_singleton.mp hdvd

/-- Every dyadic prime contains `delta`, because its certified cubic has all
non-leading coefficients divisible by two. -/
theorem delta_mem_of_mem_primesOver {P : Ideal (𝓞 K28Cubic.K)}
    (hP : P ∈ (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K28Cubic.K)) : delta ∈ P := by
  have htwo : (2 : 𝓞 K28Cubic.K) ∈ P := by
    have h := hP.2.over
    have hm : (2 : ℤ) ∈ Ideal.span {(2 : ℤ)} := Ideal.mem_span_singleton_self _
    rw [h, Ideal.mem_under] at hm
    exact hm
  have hcubic : delta ^ 3 + (deltaB : 𝓞 K28Cubic.K) * delta ^ 2 +
      (deltaA : 𝓞 K28Cubic.K) * delta + (deltaC : 𝓞 K28Cubic.K) = 0 := by
    apply RingOfIntegers.coe_injective
    simp only [map_add, map_mul, map_pow, map_intCast, map_zero, delta_coe]
    exact deltaK_cubic
  have hB : (2 : 𝓞 K28Cubic.K) ∣ (deltaB : 𝓞 K28Cubic.K) :=
    map_dvd (algebraMap ℤ (𝓞 K28Cubic.K)) (by norm_num [deltaB])
  have hA : (2 : 𝓞 K28Cubic.K) ∣ (deltaA : 𝓞 K28Cubic.K) :=
    map_dvd (algebraMap ℤ (𝓞 K28Cubic.K)) (by norm_num [deltaA])
  have hC : (2 : 𝓞 K28Cubic.K) ∣ (deltaC : 𝓞 K28Cubic.K) :=
    map_dvd (algebraMap ℤ (𝓞 K28Cubic.K)) (by norm_num [deltaC])
  have hBmem : (deltaB : 𝓞 K28Cubic.K) ∈ P := by
    obtain ⟨z, hz⟩ := hB
    rw [hz]
    exact P.mul_mem_right z htwo
  have hAmem : (deltaA : 𝓞 K28Cubic.K) ∈ P := by
    obtain ⟨z, hz⟩ := hA
    rw [hz]
    exact P.mul_mem_right z htwo
  have hCmem : (deltaC : 𝓞 K28Cubic.K) ∈ P := by
    obtain ⟨z, hz⟩ := hC
    rw [hz]
    exact P.mul_mem_right z htwo
  have hcube : delta ^ 3 ∈ P := by
    have hsum : (deltaB : 𝓞 K28Cubic.K) * delta ^ 2 +
        (deltaA : 𝓞 K28Cubic.K) * delta + (deltaC : 𝓞 K28Cubic.K) ∈ P := by
      exact P.add_mem (P.add_mem (P.mul_mem_right _ hBmem)
        (P.mul_mem_right _ hAmem)) hCmem
    have hn : delta ^ 3 = -((deltaB : 𝓞 K28Cubic.K) * delta ^ 2 +
        (deltaA : 𝓞 K28Cubic.K) * delta + (deltaC : 𝓞 K28Cubic.K)) := by
      linear_combination hcubic
    rw [hn]
    exact P.neg_mem hsum
  exact (hP.1.pow_mem_iff_mem 3 (by norm_num)).mp hcube

/-- There is a dyadic prime containing the canonical root. -/
theorem exists_prime_two_theta :
    ∃ P : Ideal (𝓞 K28Cubic.K),
      P ∈ (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K28Cubic.K) ∧ theta ∈ P := by
  obtain ⟨P, _, hP, hθ⟩ := exists_dyadic_prime_of_even_norm theta (by
    rw [norm_theta]
    norm_num [K28Cubic.cubC])
  exact ⟨P, hP, hθ⟩

/-- There is a dyadic prime containing the shifted canonical root. -/
theorem exists_prime_two_theta_add_one :
    ∃ P : Ideal (𝓞 K28Cubic.K),
      P ∈ (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K28Cubic.K) ∧ theta + 1 ∈ P := by
  obtain ⟨P, _, hP, hθ⟩ := exists_dyadic_prime_of_even_norm (theta + 1) (by
    rw [norm_theta_add_one]
    norm_num [K28Cubic.cubA, K28Cubic.cubC])
  exact ⟨P, hP, hθ⟩

/-- The two displayed prime divisors are distinct. -/
theorem two_le_card_primesOver_two :
    2 ≤ Nat.card ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K28Cubic.K)) := by
  obtain ⟨P, hP, hθ⟩ := exists_prime_two_theta
  obtain ⟨Q, hQ, hθ1⟩ := exists_prime_two_theta_add_one
  let a : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨P, hP⟩
  let b : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨Q, hQ⟩
  have hab : a ≠ b := by
    intro he
    have hPQ : P = Q := congrArg Subtype.val he
    subst Q
    have hone : (1 : 𝓞 K28Cubic.K) ∈ P := by
      have h := P.sub_mem hθ1 hθ
      simpa using h
    exact hP.1.ne_top (P.eq_top_iff_one.mpr hone)
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩

/-- A dyadic prime has even absolute norm. -/
theorem two_dvd_absNorm_of_mem_primesOver {P : Ideal (𝓞 K28Cubic.K)}
    (hP : P ∈ (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K28Cubic.K)) :
    2 ∣ P.absNorm := by
  have hm : (P.absNorm : ℤ) ∈ Ideal.span {(2 : ℤ)} := by
    rw [hP.2.over, Ideal.mem_under]
    exact Ideal.absNorm_mem P
  exact_mod_cast (Ideal.mem_span_singleton.mp hm)

/-- Three distinct dyadic primes cannot occur: their product divides the
principal ideal generated by `delta`, whose norm has two-adic valuation two. -/
theorem not_two_lt_card_primesOver_two :
    ¬ 2 < Nat.card ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K28Cubic.K)) := by
  rw [Nat.card_eq_fintype_card]
  intro hcard
  obtain ⟨P, Q, R, hPQ, hPR, hQR⟩ := Fintype.two_lt_card_iff.mp hcard
  have hne : (Ideal.span {(2 : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simp only [ne_eq, Ideal.span_singleton_eq_bot]
    norm_num
  have hp : Prime P.1 := Ideal.prime_of_mem_primesOver hne P.2
  have hq : Prime Q.1 := Ideal.prime_of_mem_primesOver hne Q.2
  have hr : Prime R.1 := Ideal.prime_of_mem_primesOver hne R.2
  have hPm : P.1.IsMaximal := P.2.1.isMaximal hp.ne_zero
  have hQm : Q.1.IsMaximal := Q.2.1.isMaximal hq.ne_zero
  have hRm : R.1.IsMaximal := R.2.1.isMaximal hr.ne_zero
  have hPQ' : P.1 ≠ Q.1 := fun h => hPQ (Subtype.ext h)
  have hPR' : P.1 ≠ R.1 := fun h => hPR (Subtype.ext h)
  have hQR' : Q.1 ≠ R.1 := fun h => hQR (Subtype.ext h)
  have hδP : P.1 ∣ Ideal.span {delta} :=
    Ideal.dvd_span_singleton.mpr (delta_mem_of_mem_primesOver P.2)
  have hδQ : Q.1 ∣ Ideal.span {delta} :=
    Ideal.dvd_span_singleton.mpr (delta_mem_of_mem_primesOver Q.2)
  have hδR : R.1 ∣ Ideal.span {delta} :=
    Ideal.dvd_span_singleton.mpr (delta_mem_of_mem_primesOver R.2)
  obtain ⟨I, hI⟩ := hδP
  have hQPI : Q.1 ∣ P.1 * I := by
    rw [← hI]
    exact hδQ
  have hQP : ¬ Q.1 ∣ P.1 := by
    intro h
    apply hPQ'
    exact hPm.eq_of_le hQm.ne_top (Ideal.dvd_iff_le.mp h)
  obtain ⟨J, hJ⟩ := (hq.dvd_or_dvd hQPI).resolve_left hQP
  have hRPQI : R.1 ∣ P.1 * (Q.1 * J) := by
    calc
      R.1 ∣ Ideal.span {delta} := hδR
      _ = P.1 * I := hI
      _ = P.1 * (Q.1 * J) := by rw [hJ]
  have hRJ : R.1 ∣ J := by
    rcases hr.dvd_or_dvd hRPQI with hRP | hRQJ
    · exfalso
      apply hPR'
      exact hPm.eq_of_le hRm.ne_top (Ideal.dvd_iff_le.mp hRP)
    rcases hr.dvd_or_dvd hRQJ with hRQ | hRJ
    · exfalso
      apply hQR'
      exact hQm.eq_of_le hRm.ne_top (Ideal.dvd_iff_le.mp hRQ)
    · exact hRJ
  obtain ⟨N, hN⟩ := hRJ
  have hdvd : P.1 * Q.1 * R.1 ∣ Ideal.span {delta} := by
    refine ⟨N, ?_⟩
    calc
      Ideal.span {delta} = P.1 * I := hI
      _ = P.1 * (Q.1 * J) := by rw [hJ]
      _ = (P.1 * Q.1 * R.1) * N := by rw [hN]; ac_rfl
  have hnorm := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hdvd)
  rw [map_mul, map_mul, Ideal.absNorm_span_singleton] at hnorm
  have h8 : 2 ^ 3 ∣ P.1.absNorm * Q.1.absNorm * R.1.absNorm := by
    have h2 := mul_dvd_mul
      (two_dvd_absNorm_of_mem_primesOver P.2)
      (two_dvd_absNorm_of_mem_primesOver Q.2)
    have h3 := mul_dvd_mul h2 (two_dvd_absNorm_of_mem_primesOver R.2)
    norm_num only [pow_succ, pow_zero, one_mul] at h3 ⊢
    exact h3
  have hbad : 2 ^ 3 ∣ (Algebra.norm ℤ delta).natAbs := h8.trans hnorm
  rw [norm_delta] at hbad
  norm_num [deltaC] at hbad

/-- Exactly two prime ideals of the actual maximal order lie above two. -/
theorem card_primesOver_two :
    Nat.card ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2 := by
  have hlo := two_le_card_primesOver_two
  have hhi := not_two_lt_card_primesOver_two
  omega

#print axioms Elkies28.K28PrimeTwo.norm_theta
#print axioms Elkies28.K28PrimeTwo.norm_delta
#print axioms Elkies28.K28PrimeTwo.norm_theta_add_one
#print axioms Elkies28.K28PrimeTwo.exists_dyadic_prime_of_even_norm
#print axioms Elkies28.K28PrimeTwo.delta_mem_of_mem_primesOver
#print axioms Elkies28.K28PrimeTwo.two_le_card_primesOver_two
#print axioms Elkies28.K28PrimeTwo.not_two_lt_card_primesOver_two
#print axioms Elkies28.K28PrimeTwo.card_primesOver_two

end
end Elkies28.K28PrimeTwo
