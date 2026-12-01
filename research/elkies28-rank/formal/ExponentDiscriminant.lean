import K28PrimeThree
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module

namespace Elkies28.ExponentDiscriminant

noncomputable section

/-- The conductor exponent divides the additive index of the polynomial order.
No maximality hypothesis on the polynomial order is used. -/
theorem exponent_dvd_adjoin_index {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) :
    RingOfIntegers.exponent θ ∣
      (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule.toAddSubgroup.index := by
  let A := Algebra.adjoin ℤ ({θ} : Set (𝓞 K))
  change Ideal.absNorm (Ideal.under ℤ (conductor ℤ θ)) ∣
    A.toSubmodule.toAddSubgroup.index
  rw [← Int.natCast_dvd_natCast]
  rw [← Int.cast_mem_ideal_iff]
  change (((A.toSubmodule.toAddSubgroup.index : ℕ) : ℤ) : 𝓞 K) ∈ conductor ℤ θ
  rw [mem_conductor_iff]
  intro b
  change (((A.toSubmodule.toAddSubgroup.index : ℕ) : ℤ) : 𝓞 K) * b ∈ A
  have h := AddSubgroup.nsmul_index_mem A.toSubmodule.toAddSubgroup b
  change ((A.toSubmodule.toAddSubgroup.index : ℕ) • b) ∈ A at h
  simpa only [Int.cast_natCast, nsmul_eq_mul] using h

#print axioms Elkies28.ExponentDiscriminant.exponent_dvd_adjoin_index

/-- For the canonical rational power basis of a field generator, the power-basis
discriminant is the field discriminant times the square of an integer whose
absolute value is the index of the integral polynomial order. -/
theorem exists_natAbs_eq_index_and_discr_eq {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    let pbQ := PowerBasis.ofAdjoinEqTop
      (Algebra.IsIntegral.isIntegral (θ : K)) hgen
    Algebra.discr ℚ pbQ.basis =
      ((NumberField.discr K *
        ((Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule.toAddSubgroup.index : ℤ) ^ 2 : ℤ) : ℚ) := by
  dsimp only
  let A := Algebra.adjoin ℤ ({θ} : Set (𝓞 K))
  let N : Submodule ℤ (𝓞 K) := A.toSubmodule
  let pbZ := Algebra.adjoin.powerBasis' θ.isIntegral
  let pbQ := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral (θ : K)) hgen
  have hdim : pbQ.dim = pbZ.dim := by
    dsimp only [pbQ, pbZ]
    rw [PowerBasis.ofAdjoinEqTop_dim, Algebra.adjoin.powerBasis'_dim,
      minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ.isIntegral,
      (minpoly.monic θ.isIntegral).natDegree_map]
  let e : Fin pbZ.dim ≃ Fin pbQ.dim := finCongr hdim.symm
  let eO : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin pbQ.dim :=
    (NumberField.integralBasis K).indexEquiv pbQ.basis
  let bO := (RingOfIntegers.basis K).reindex eO
  let bOQ := (NumberField.integralBasis K).reindex eO
  let bZ := pbZ.basis.reindex e
  let v : Fin pbQ.dim → 𝓞 K := fun i => (bZ i : N)
  have hv (i : Fin pbQ.dim) : algebraMap (𝓞 K) K (v i) = pbQ.basis i := by
    dsimp only [v, bZ]
    rw [Basis.reindex_apply]
    change algebraMap (𝓞 K) K ((pbZ.basis (e.symm i) : A) : 𝓞 K) = pbQ.basis i
    rw [pbZ.basis_eq_pow, pbQ.basis_eq_pow]
    change algebraMap (𝓞 K) K
      (((pbZ.gen : A) : 𝓞 K) ^ ((e.symm i : Fin pbZ.dim) : ℕ)) = _
    rw [map_pow]
    have hz : (algebraMap (𝓞 K) K) ((pbZ.gen : A) : 𝓞 K) = pbQ.gen := by
      dsimp only [pbZ, pbQ]
      rw [Algebra.adjoin.powerBasis'_gen, PowerBasis.ofAdjoinEqTop_gen]
    rw [hz]
    congr 1
  have hMatrix : bOQ.toMatrix pbQ.basis =
      (bO.toMatrix v).map (algebraMap ℤ ℚ) := by
    ext i j
    simp only [bO, bOQ, Basis.toMatrix_apply, Basis.repr_reindex_apply]
    rw [← hv j]
    exact NumberField.integralBasis_repr_apply K (v j) (eO.symm i)
  have hindex : N.toAddSubgroup.index = (bO.det v).natAbs := by
    exact AddSubgroup.index_eq_natAbs_det bO N.toAddSubgroup bZ
  have hdet : (bO.det v : ℚ) = (bOQ.toMatrix pbQ.basis).det := by
    rw [Basis.det_apply, hMatrix]
    convert RingHom.map_det (algebraMap ℤ ℚ) (bO.toMatrix v) using 1
    · simp only [eq_intCast]
    · apply congrArg Matrix.det
      ext i j
      rfl
  have hbOQ : Algebra.discr ℚ bOQ = (NumberField.discr K : ℚ) := by
    dsimp only [bOQ]
    rw [Basis.coe_reindex, Algebra.discr_reindex, ← NumberField.coe_discr]
  have key : Algebra.discr ℚ pbQ.basis =
      (bOQ.toMatrix pbQ.basis).det ^ 2 * Algebra.discr ℚ bOQ := by
    nth_rw 1 [← bOQ.toMatrix_map_vecMul pbQ.basis]
    rw [Algebra.discr_of_matrix_vecMul]
  change Algebra.discr ℚ pbQ.basis = _
  rw [key, ← hdet, hbOQ]
  change (bO.det v : ℚ) ^ 2 * (NumberField.discr K : ℚ) =
    ((NumberField.discr K * (N.toAddSubgroup.index : ℤ) ^ 2 : ℤ) : ℚ)
  rw [hindex]
  have hi : (bO.det v) ^ 2 * NumberField.discr K =
      NumberField.discr K * ((bO.det v).natAbs : ℤ) ^ 2 := by
    rw [Int.natAbs_sq]
    ring
  exact_mod_cast hi

#print axioms Elkies28.ExponentDiscriminant.exists_natAbs_eq_index_and_discr_eq


/-- A prime occurring less than twice in a generator's power-basis
discriminant cannot divide the Kummer--Dedekind conductor exponent. -/
theorem not_dvd_exponent_of_not_sq_dvd_discr {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (p : ℕ) (D : ℤ)
    (hd : Algebra.discr ℚ (PowerBasis.ofAdjoinEqTop
      (Algebra.IsIntegral.isIntegral (θ : K)) hgen).basis = (D : ℚ))
    (hp : ¬ (p : ℤ) ^ 2 ∣ D) : ¬ p ∣ RingOfIntegers.exponent θ := by
  intro he
  have hi : p ∣ (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule.toAddSubgroup.index :=
    he.trans (exponent_dvd_adjoin_index θ)
  rcases hi with ⟨k, hk⟩
  have hsquare : (p : ℤ) ^ 2 ∣ NumberField.discr K *
      (((Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule.toAddSubgroup.index : ℤ) ^ 2) := by
    refine ⟨NumberField.discr K * (k : ℤ) ^ 2, ?_⟩
    rw [hk]
    push_cast
    ring
  have hform := exists_natAbs_eq_index_and_discr_eq θ hgen
  dsimp only at hform
  have hD : D = NumberField.discr K *
      (((Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule.toAddSubgroup.index : ℤ) ^ 2) := by
    exact_mod_cast hd.symm.trans hform
  apply hp
  rw [hD]
  exact hsquare

#print axioms Elkies28.ExponentDiscriminant.not_dvd_exponent_of_not_sq_dvd_discr

open Elkies28.K28PrimeThree

/-- The canonical power-basis discriminant of the actual K28 generator is the
negative of the explicitly computed derivative norm. -/
theorem discr_canonical_K28_theta :
    let pbQ := PowerBasis.ofAdjoinEqTop
      (Algebra.IsIntegral.isIntegral (theta : K28Cubic.K)) theta_generates
    Algebra.discr ℚ pbQ.basis =
      ((-(4 * K28Cubic.cubA ^ 3 + 27 * K28Cubic.cubC ^ 2) : ℤ) : ℚ) := by
  dsimp only
  have hnorm : Algebra.norm ℚ
      (aeval (theta : K28Cubic.K) (derivative (minpoly ℚ (theta : K28Cubic.K)))) =
      ((4 * K28Cubic.cubA ^ 3 + 27 * K28Cubic.cubC ^ 2 : ℤ) : ℚ) := by
    calc
      _ = Algebra.norm ℚ
          ((aeval theta (derivative (minpoly ℤ theta)) : 𝓞 K28Cubic.K) : K28Cubic.K) := by
        congr 1
        rw [minpoly.isIntegrallyClosed_eq_field_fractions ℚ K28Cubic.K theta.isIntegral,
          derivative_map, aeval_map_algebraMap]
        exact aeval_algebraMap_apply K28Cubic.K theta
          (derivative (minpoly ℤ theta))
      _ = _ := by rw [coe_aeval_derivative_theta, norm_derivative_rat]
  rw [Algebra.discr_powerBasis_eq_norm]
  have hgen : (PowerBasis.ofAdjoinEqTop
      (Algebra.IsIntegral.isIntegral (theta : K28Cubic.K)) theta_generates).gen =
      (theta : K28Cubic.K) := PowerBasis.ofAdjoinEqTop_gen _ _
  rw [hgen, hnorm, K28Cubic.finrank_K]
  norm_num

#print axioms Elkies28.ExponentDiscriminant.discr_canonical_K28_theta

/-- Actual K28 criterion, phrased using only the exact derivative norm already
proved by its multiplication matrix. -/
theorem not_dvd_exponent_K28_of_not_sq_dvd (p : ℕ)
    (hp : ¬ (p : ℤ) ^ 2 ∣ 4 * K28Cubic.cubA ^ 3 + 27 * K28Cubic.cubC ^ 2) :
    ¬ p ∣ RingOfIntegers.exponent theta := by
  apply not_dvd_exponent_of_not_sq_dvd_discr theta theta_generates p
    (-(4 * K28Cubic.cubA ^ 3 + 27 * K28Cubic.cubC ^ 2))
    discr_canonical_K28_theta
  intro h
  apply hp
  exact dvd_neg.mp h

#print axioms Elkies28.ExponentDiscriminant.not_dvd_exponent_K28_of_not_sq_dvd



end
end Elkies28.ExponentDiscriminant
