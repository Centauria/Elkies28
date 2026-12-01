import IntermediateDelta

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open Module

namespace Elkies28.IntermediatePrimes

noncomputable section

open Elkies28.K28PrimeThree Elkies28.ConductorDiscr

private abbrev deltaAdjoin := Algebra.adjoin ℤ {delta}
private noncomputable def deltaIntPB : PowerBasis ℤ deltaAdjoin :=
  Algebra.adjoin.powerBasis' delta.isIntegral

 theorem deltaIntPB_dim : deltaIntPB.dim = 3 := by
  rw [deltaIntPB, Algebra.adjoin.powerBasis'_dim, minpoly_delta]
  simp only [deltaPoly, deltaB, deltaA, deltaC]
  compute_degree!

private noncomputable def deltaIntBasis : Basis (Fin 3) ℤ deltaAdjoin :=
  deltaIntPB.basis.reindex (finCongr deltaIntPB_dim)

 theorem deltaIntBasis_coe (i : Fin 3) :
    (deltaIntBasis i : 𝓞 K28Cubic.K) = delta ^ (i : ℕ) := by
  rw [deltaIntBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  change ((deltaIntPB.gen : deltaAdjoin) : 𝓞 K28Cubic.K) ^ (i : ℕ) = _
  have hg : ((deltaIntPB.gen : deltaAdjoin) : 𝓞 K28Cubic.K) = delta := by
    unfold deltaIntPB
    rw [Algebra.adjoin.powerBasis'_gen]
  rw [hg]

private noncomputable def deltaRatPB : PowerBasis ℚ K28Cubic.K :=
  PowerBasis.ofAdjoinEqTop isIntegral_deltaK.tower_top delta_generates

 theorem deltaRatPB_dim : deltaRatPB.dim = 3 := by
  rw [deltaRatPB, PowerBasis.ofAdjoinEqTop_dim, minpoly_deltaK, deltaPolyQ_natDegree]

private noncomputable def deltaRatBasis : Basis (Fin 3) ℚ K28Cubic.K :=
  deltaRatPB.basis.reindex (finCongr deltaRatPB_dim)

 theorem deltaRatBasis_apply (i : Fin 3) : deltaRatBasis i = deltaK ^ (i : ℕ) := by
  rw [deltaRatBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

 theorem coe_aeval_derivative_delta :
    ((aeval delta (derivative (minpoly ℤ delta)) : 𝓞 K28Cubic.K) : K28Cubic.K) =
      aeval deltaK (derivative deltaPolyQ) := by
  calc
    _ = aeval deltaK (derivative (minpoly ℤ delta)) :=
      (aeval_algebraMap_apply K28Cubic.K delta (derivative (minpoly ℤ delta))).symm
    _ = _ := by
      rw [minpoly_delta, deltaPolyQ, derivative_map, aeval_map_algebraMap ℚ]

 theorem discr_delta_pow_eq_neg_norm_derivative :
    Algebra.discr ℤ (fun i : Fin 3 => delta ^ (i : ℕ)) =
      - Algebra.norm ℤ (aeval delta (derivative (minpoly ℤ delta))) := by
  let d := Algebra.discr ℤ (fun i : Fin 3 => delta ^ (i : ℕ))
  have hQ : algebraMap ℤ ℚ d =
      - Algebra.norm ℚ (aeval deltaK (derivative deltaPolyQ)) := by
    calc
      _ = Algebra.discr ℚ (fun i : Fin 3 => ((delta ^ (i : ℕ) : 𝓞 K28Cubic.K) : K28Cubic.K)) :=
        map_discr_ringOfIntegers _
      _ = Algebra.discr ℚ (fun i : Fin 3 => deltaK ^ (i : ℕ)) := by
        apply congrArg (Algebra.discr ℚ)
        funext i
        simp only [map_pow, delta_coe]
      _ = Algebra.discr ℚ deltaRatBasis := by
        apply congrArg (Algebra.discr ℚ)
        funext i
        exact (deltaRatBasis_apply i).symm
      _ = Algebra.discr ℚ deltaRatPB.basis := by
        rw [deltaRatBasis, Basis.coe_reindex]
        exact Algebra.discr_reindex ℚ deltaRatPB.basis (finCongr deltaRatPB_dim)
      _ = _ := by
        rw [Algebra.discr_powerBasis_eq_norm]
        simp only [deltaRatPB, PowerBasis.ofAdjoinEqTop_gen, minpoly_deltaK,
          K28Cubic.finrank_K]
        norm_num
  apply (algebraMap ℤ ℚ).injective_int
  change algebraMap ℤ ℚ d = _
  have hn : Algebra.norm ℤ (aeval delta (derivative (minpoly ℤ delta))) = -d := by
    rw [Algebra.norm_eq_iff ℤ (Sₘ := K28Cubic.K) (Rₘ := ℚ) le_rfl]
    change Algebra.norm ℚ
      (((aeval delta (derivative (minpoly ℤ delta)) : 𝓞 K28Cubic.K) : K28Cubic.K)) = _
    rw [coe_aeval_derivative_delta, map_neg, hQ]
    simp
  rw [map_neg, hn, map_neg]
  simp

 theorem pow_two_dvd_norm_derivative_of_dvd_exponent (p : ℕ)
    (hp : p ∣ RingOfIntegers.exponent delta) :
    (p : ℤ) ^ 2 ∣ Algebra.norm ℤ (aeval delta (derivative (minpoly ℤ delta))) := by
  let N : Submodule ℤ (𝓞 K28Cubic.K) := deltaAdjoin.toSubmodule
  have hc : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K28Cubic.K)) =
      Fintype.card (Fin 3) := by
    rw [← Module.finrank_eq_card_basis (RingOfIntegers.basis K28Cubic.K),
      RingOfIntegers.rank, K28Cubic.finrank_K]
    simp
  let b : Basis (Fin 3) ℤ (𝓞 K28Cubic.K) :=
    (RingOfIntegers.basis K28Cubic.K).reindex (Fintype.equivOfCardEq hc)
  have hpq : p ∣ AddMonoid.exponent ((𝓞 K28Cubic.K) ⧸ N) := by
    rw [← exponent_eq_addExponent delta]
    exact hp
  have h := pow_two_dvd_discr_lattice_of_prime_dvd_addExponent b N deltaIntBasis p hpq
  have h' : (p : ℤ) ^ 2 ∣ Algebra.discr ℤ (fun i : Fin 3 => delta ^ (i : ℕ)) := by
    have hf : (fun i : Fin 3 => (deltaIntBasis i : 𝓞 K28Cubic.K)) =
        (fun i : Fin 3 => delta ^ (i : ℕ)) := by
      funext i
      exact deltaIntBasis_coe i
    rw [hf] at h
    exact h
  rw [discr_delta_pow_eq_neg_norm_derivative] at h'
  exact (dvd_neg.mp h')

 theorem coe_aeval_derivative_delta_explicit :
    ((aeval delta (derivative (minpoly ℤ delta)) : 𝓞 K28Cubic.K) : K28Cubic.K) =
      3 * deltaK ^ 2 + 2 * (deltaB : K28Cubic.K) * deltaK + (deltaA : K28Cubic.K) := by
  calc
    _ = aeval deltaK (derivative (minpoly ℤ delta)) :=
      (aeval_algebraMap_apply K28Cubic.K delta (derivative (minpoly ℤ delta))).symm
    _ = aeval deltaK (derivative deltaPoly) := by rw [minpoly_delta]
    _ = _ := by
      have h3 : (aeval deltaK) (3 : ℤ[X]) = 3 := by
        rw [aeval_def]
        apply eval₂_ofNat
      have h2 : (aeval deltaK) (2 : ℤ[X]) = 2 := by
        rw [aeval_def]
        apply eval₂_ofNat
      simp [deltaPoly, derivative_add, derivative_mul, derivative_pow, h3, h2]
      ring

 theorem derivative_mul_deltaBasis_zero :
    (3 * deltaK ^ 2 + 2 * (deltaB : K28Cubic.K) * deltaK + (deltaA : K28Cubic.K)) *
        deltaRatBasis 0 =
      (deltaA : ℚ) • deltaRatBasis 0 + (2 * deltaB : ℚ) • deltaRatBasis 1 +
        (3 : ℚ) • deltaRatBasis 2 := by
  simp [deltaRatBasis_apply, Algebra.smul_def]
  ring

 theorem derivative_mul_deltaBasis_one :
    (3 * deltaK ^ 2 + 2 * (deltaB : K28Cubic.K) * deltaK + (deltaA : K28Cubic.K)) *
        deltaRatBasis 1 =
      (-3 * deltaC : ℚ) • deltaRatBasis 0 + (-2 * deltaA : ℚ) • deltaRatBasis 1 +
        (-deltaB : ℚ) • deltaRatBasis 2 := by
  simp [deltaRatBasis_apply, Algebra.smul_def]
  linear_combination 3 * deltaK_cubic

 theorem derivative_mul_deltaBasis_two :
    (3 * deltaK ^ 2 + 2 * (deltaB : K28Cubic.K) * deltaK + (deltaA : K28Cubic.K)) *
        deltaRatBasis 2 =
      (deltaB * deltaC : ℚ) • deltaRatBasis 0 +
        (deltaA * deltaB - 3 * deltaC : ℚ) • deltaRatBasis 1 +
        (deltaB ^ 2 - 2 * deltaA : ℚ) • deltaRatBasis 2 := by
  simp [deltaRatBasis_apply, Algebra.smul_def]
  linear_combination (3 * deltaK - deltaB) * deltaK_cubic

 theorem leftMulMatrix_delta_derivative :
    Algebra.leftMulMatrix deltaRatBasis
      (3 * deltaK ^ 2 + 2 * (deltaB : K28Cubic.K) * deltaK + (deltaA : K28Cubic.K)) =
        !![(deltaA : ℚ), -3 * deltaC, deltaB * deltaC;
          2 * deltaB, -2 * deltaA, deltaA * deltaB - 3 * deltaC;
          3, -deltaB, deltaB ^ 2 - 2 * deltaA] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Algebra.leftMulMatrix_eq_repr_mul, derivative_mul_deltaBasis_zero,
      derivative_mul_deltaBasis_one, derivative_mul_deltaBasis_two]

 theorem norm_delta_derivative_rat :
    Algebra.norm ℚ
      (3 * deltaK ^ 2 + 2 * (deltaB : K28Cubic.K) * deltaK + (deltaA : K28Cubic.K)) =
      ((4 * deltaA ^ 3 - deltaA ^ 2 * deltaB ^ 2 -
        18 * deltaA * deltaB * deltaC + 4 * deltaB ^ 3 * deltaC + 27 * deltaC ^ 2 : ℤ) : ℚ) := by
  rw [Algebra.norm_eq_matrix_det deltaRatBasis, leftMulMatrix_delta_derivative,
    Matrix.det_fin_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val', Matrix.of_apply]
  push_cast
  ring

 theorem norm_delta_derivative_int :
    Algebra.norm ℤ (aeval delta (derivative (minpoly ℤ delta))) =
      4 * deltaA ^ 3 - deltaA ^ 2 * deltaB ^ 2 -
        18 * deltaA * deltaB * deltaC + 4 * deltaB ^ 3 * deltaC + 27 * deltaC ^ 2 := by
  rw [Algebra.norm_eq_iff ℤ (Sₘ := K28Cubic.K) (Rₘ := ℚ) le_rfl]
  change Algebra.norm ℚ
    (((aeval delta (derivative (minpoly ℤ delta)) : 𝓞 K28Cubic.K) : K28Cubic.K)) = _
  rw [coe_aeval_derivative_delta_explicit, norm_delta_derivative_rat]
  simp only [algebraMap_int_eq]
  rfl

 theorem not_seventeen_sq_dvd_norm_delta_derivative :
    ¬ (17 : ℤ) ^ 2 ∣ Algebra.norm ℤ (aeval delta (derivative (minpoly ℤ delta))) := by
  rw [norm_delta_derivative_int]
  norm_num [deltaA, deltaB, deltaC]

 theorem not_nineteen_sq_dvd_norm_delta_derivative :
    ¬ (19 : ℤ) ^ 2 ∣ Algebra.norm ℤ (aeval delta (derivative (minpoly ℤ delta))) := by
  rw [norm_delta_derivative_int]
  norm_num [deltaA, deltaB, deltaC]

 theorem not_seventeen_dvd_exponent_delta : ¬ 17 ∣ RingOfIntegers.exponent delta := by
  intro h
  exact not_seventeen_sq_dvd_norm_delta_derivative
    (pow_two_dvd_norm_derivative_of_dvd_exponent 17 h)

 theorem not_nineteen_dvd_exponent_delta : ¬ 19 ∣ RingOfIntegers.exponent delta := by
  intro h
  exact not_nineteen_sq_dvd_norm_delta_derivative
    (pow_two_dvd_norm_derivative_of_dvd_exponent 19 h)

end
end Elkies28.IntermediatePrimes
