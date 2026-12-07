import K28NormalBridge

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28PrimeThree

noncomputable section

/-- The Kummer--Dedekind exponent divides the absolute norm of the derivative
of the minimal polynomial.  No maximality or discriminant input is assumed. -/
theorem exponent_dvd_norm_derivative {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K)
    (hgen : Algebra.adjoin ℚ {algebraMap (𝓞 K) K θ} = ⊤) :
    RingOfIntegers.exponent θ ∣
      (Algebra.norm ℤ (aeval θ (derivative (minpoly ℤ θ)))).natAbs := by
  have hprod := conductor_mul_differentIdeal ℤ ℚ K θ hgen
  have hnorm := congrArg Ideal.absNorm hprod
  rw [map_mul, Ideal.absNorm_span_singleton] at hnorm
  rw [RingOfIntegers.exponent]
  exact (Int.absNorm_under_dvd_absNorm (conductor ℤ θ)).trans
    ⟨Ideal.absNorm (differentIdeal ℤ (𝓞 K)), hnorm.symm⟩

/-- The AdjoinRoot generator is integral over `ℤ`, using the monic integral
model rather than an assertion that it generates the maximal order. -/
theorem aeval_root_int : aeval (AdjoinRoot.root K28Cubic.hQ) K28Cubic.h = 0 := by
  rw [← aeval_map_algebraMap ℚ]
  exact AdjoinRoot.eval₂_root K28Cubic.hQ

theorem isIntegral_root_int : IsIntegral ℤ (AdjoinRoot.root K28Cubic.hQ) :=
  ⟨K28Cubic.h, K28Cubic.h_monic, aeval_root_int⟩

/-- The root regarded as an element of the full ring of integers. -/
def theta : 𝓞 K28Cubic.K := ⟨AdjoinRoot.root K28Cubic.hQ, isIntegral_root_int⟩

@[simp] theorem theta_coe : (theta : K28Cubic.K) = AdjoinRoot.root K28Cubic.hQ := rfl

theorem theta_generates : Algebra.adjoin ℚ {(theta : K28Cubic.K)} = ⊤ := by
  exact K28Cubic.adjoin_root_eq_top

theorem minpoly_theta : minpoly ℤ theta = K28Cubic.h := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions ℚ K28Cubic.K theta.isIntegral]
  change minpoly ℚ (theta : K28Cubic.K) = K28Cubic.hQ
  rw [theta_coe, K28Cubic.minpoly_root]

theorem root_cubic : (AdjoinRoot.root K28Cubic.hQ) ^ 3
      + (K28Cubic.cubA : K28Cubic.K) * AdjoinRoot.root K28Cubic.hQ
      + (K28Cubic.cubC : K28Cubic.K) = 0 := by
  rw [← K28NormForm.eval₂_hQ_eq]
  exact K28Cubic.eval₂_root_eq_zero

@[simp] theorem coe_aeval_derivative_theta :
    ((aeval theta (derivative (minpoly ℤ theta)) : 𝓞 K28Cubic.K) : K28Cubic.K) =
      3 * (AdjoinRoot.root K28Cubic.hQ) ^ 2 + (K28Cubic.cubA : K28Cubic.K) := by
  calc
    ((aeval theta (derivative (minpoly ℤ theta)) : 𝓞 K28Cubic.K) : K28Cubic.K) =
        aeval (theta : K28Cubic.K) (derivative (minpoly ℤ theta)) :=
      (aeval_algebraMap_apply K28Cubic.K theta (derivative (minpoly ℤ theta))).symm
    _ = _ := by
      have h3 : (aeval (AdjoinRoot.root K28Cubic.hQ)) (3 : ℤ[X]) = 3 := by
        rw [aeval_def]
        apply eval₂_ofNat
      rw [theta_coe, minpoly_theta]
      simp [K28Cubic.h, derivative_add, derivative_mul, derivative_pow, h3]

/-- The power basis `1, θ, θ²`, with its index type simplified to `Fin 3`. -/
def cubicBasis : Module.Basis (Fin 3) ℚ K28Cubic.K :=
  (AdjoinRoot.powerBasis K28Cubic.hQ_ne_zero).basis.reindex
    (finCongr K28Cubic.hQ_natDegree)

theorem cubicBasis_apply (i : Fin 3) :
    cubicBasis i = AdjoinRoot.root K28Cubic.hQ ^ (i : ℕ) := by
  rw [cubicBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
    AdjoinRoot.powerBasis_gen]
  rfl

theorem derivative_mul_basis_zero :
    (3 * AdjoinRoot.root K28Cubic.hQ ^ 2 + (K28Cubic.cubA : K28Cubic.K)) * cubicBasis 0 =
      (K28Cubic.cubA : ℚ) • cubicBasis 0 + (3 : ℚ) • cubicBasis 2 := by
  simp [cubicBasis_apply, Algebra.smul_def]
  ring

theorem derivative_mul_basis_one :
    (3 * AdjoinRoot.root K28Cubic.hQ ^ 2 + (K28Cubic.cubA : K28Cubic.K)) * cubicBasis 1 =
      (-3 * K28Cubic.cubC : ℚ) • cubicBasis 0
        + (-2 * K28Cubic.cubA : ℚ) • cubicBasis 1 := by
  simp [cubicBasis_apply, Algebra.smul_def]
  linear_combination 3 * root_cubic

theorem derivative_mul_basis_two :
    (3 * AdjoinRoot.root K28Cubic.hQ ^ 2 + (K28Cubic.cubA : K28Cubic.K)) * cubicBasis 2 =
      (-3 * K28Cubic.cubC : ℚ) • cubicBasis 1
        + (-2 * K28Cubic.cubA : ℚ) • cubicBasis 2 := by
  simp [cubicBasis_apply, Algebra.smul_def]
  linear_combination 3 * AdjoinRoot.root K28Cubic.hQ * root_cubic

theorem leftMulMatrix_derivative :
    Algebra.leftMulMatrix cubicBasis
      (3 * AdjoinRoot.root K28Cubic.hQ ^ 2 + (K28Cubic.cubA : K28Cubic.K)) =
        !![(K28Cubic.cubA : ℚ), -3 * K28Cubic.cubC, 0;
          0, -2 * K28Cubic.cubA, -3 * K28Cubic.cubC;
          3, 0, -2 * K28Cubic.cubA] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Algebra.leftMulMatrix_eq_repr_mul, derivative_mul_basis_zero,
      derivative_mul_basis_one, derivative_mul_basis_two]

 theorem norm_derivative_rat :
    Algebra.norm ℚ
      (3 * AdjoinRoot.root K28Cubic.hQ ^ 2 + (K28Cubic.cubA : K28Cubic.K)) =
        ((4 * K28Cubic.cubA ^ 3 + 27 * K28Cubic.cubC ^ 2 : ℤ) : ℚ) := by
  rw [Algebra.norm_eq_matrix_det cubicBasis, leftMulMatrix_derivative,
    Matrix.det_fin_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val', Matrix.of_apply]
  push_cast
  ring

 theorem norm_derivative_int :
    Algebra.norm ℤ (aeval theta (derivative (minpoly ℤ theta))) =
      4 * K28Cubic.cubA ^ 3 + 27 * K28Cubic.cubC ^ 2 := by
  rw [Algebra.norm_eq_iff ℤ (Sₘ := K28Cubic.K) (Rₘ := ℚ) le_rfl]
  change Algebra.norm ℚ
    ((aeval theta (derivative (minpoly ℤ theta)) : 𝓞 K28Cubic.K) : K28Cubic.K) =
      ((4 * K28Cubic.cubA ^ 3 + 27 * K28Cubic.cubC ^ 2 : ℤ) : ℚ)
  rw [coe_aeval_derivative_theta, norm_derivative_rat]

 theorem norm_derivative_not_dvd_three :
    ¬ 3 ∣ (4 * K28Cubic.cubA ^ 3 + 27 * K28Cubic.cubC ^ 2).natAbs := by
  norm_num [K28Cubic.cubA, K28Cubic.cubC]

local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

 theorem not_three_dvd_exponent : ¬ 3 ∣ RingOfIntegers.exponent theta := by
  intro h
  have h' := h.trans (exponent_dvd_norm_derivative theta theta_generates)
  rw [norm_derivative_int] at h'
  exact norm_derivative_not_dvd_three h'

/-- The three distinct monic linear factors of `h` modulo three. -/
def threeFactors : Multiset ((ZMod 3)[X]) :=
  X ::ₘ (X + C 1) ::ₘ (X + C 2) ::ₘ 0

theorem h_map_three :
    K28Cubic.h.map (Int.castRingHom (ZMod 3)) = threeFactors.prod := by
  change K28Cubic.h.map (Int.castRingHom (ZMod 3)) =
    X * ((X + C 1) * ((X + C 2) * 1))
  have hC : (C (2 : ZMod 3) : (ZMod 3)[X]) = -1 := by
    rw [show (2 : ZMod 3) = -1 by decide]
    simp
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 3) K28Cubic.cubA = 2 from by decide,
    show Int.castRingHom (ZMod 3) K28Cubic.cubC = 0 from by decide]
  rw [hC]
  simp only [C_1, C_0, mul_one, add_zero]
  ring

theorem normalizedFactors_h_map_three :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod 3))) = threeFactors := by
  have hi : ∀ q ∈ threeFactors, Irreducible q := by
    intro q hq
    simp only [threeFactors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact irreducible_X
    · simpa only [sub_eq_add_neg, C_neg, neg_neg] using
        (irreducible_X_sub_C (-1 : ZMod 3))
    · simpa only [sub_eq_add_neg, C_neg, neg_neg] using
        (irreducible_X_sub_C (-2 : ZMod 3))
  rw [h_map_three, normalizedFactors_prod_eq threeFactors hi]
  simp only [threeFactors, Multiset.map_cons, Multiset.map_zero]
  rw [monic_X.normalize_eq_self,
    (monic_X_add_C (1 : ZMod 3)).normalize_eq_self,
    (monic_X_add_C (2 : ZMod 3)).normalize_eq_self]

/-- Kummer--Dedekind at three, with the proved conductor-coprime hypothesis. -/
noncomputable def primesOverThreeEquiv :
    (Ideal.span {(3 : ℤ)}).primesOver (𝓞 K28Cubic.K) ≃
      RingOfIntegers.monicFactorsMod theta 3 :=
  NumberField.Ideal.primesOverSpanEquivMonicFactorsMod not_three_dvd_exponent

/-- There are exactly three prime ideals of the actual maximal order above `3`.
The factor-list calculation proves both distinctness and exhaustion. -/
theorem card_primesOver_three :
    Nat.card ((Ideal.span {(3 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 3 := by
  rw [Nat.card_congr primesOverThreeEquiv, Nat.card_eq_fintype_card, Fintype.card_coe]
  change (normalizedFactors
    ((minpoly ℤ theta).map (Int.castRingHom (ZMod 3)))).toFinset.card = 3
  rw [minpoly_theta, normalizedFactors_h_map_three]
  apply Multiset.toFinset_card_of_nodup
  have h01 : (X : (ZMod 3)[X]) ≠ X + C 1 := by
    intro h
    have h' := congrArg (Polynomial.eval 0) h
    norm_num at h'
  have h02 : (X : (ZMod 3)[X]) ≠ X + C 2 := by
    intro h
    have h' := congrArg (Polynomial.eval 0) h
    norm_num only [eval_add, eval_X, eval_C, zero_add] at h'
    exact (by decide : (0 : ZMod 3) ≠ 2) h'
  have h12 : (X + C 1 : (ZMod 3)[X]) ≠ X + C 2 := by
    intro h
    have h' := congrArg (Polynomial.eval 0) h
    norm_num only [eval_add, eval_X, eval_C, zero_add] at h'
    exact (by decide : (1 : ZMod 3) ≠ 2) h'
  unfold threeFactors
  refine Multiset.nodup_cons.mpr ⟨?_, Multiset.nodup_cons.mpr ⟨?_, ?_⟩⟩
  · simpa only [Multiset.mem_cons, Multiset.notMem_zero, or_false] using
      (not_or_intro h01 h02)
  · simpa only [Multiset.mem_cons, Multiset.notMem_zero, or_false] using h12
  · simp

#print axioms Elkies28.K28PrimeThree.exponent_dvd_norm_derivative
#print axioms Elkies28.K28PrimeThree.minpoly_theta
#print axioms Elkies28.K28PrimeThree.norm_derivative_int
#print axioms Elkies28.K28PrimeThree.not_three_dvd_exponent
#print axioms Elkies28.K28PrimeThree.normalizedFactors_h_map_three
#print axioms Elkies28.K28PrimeThree.card_primesOver_three

end
end Elkies28.K28PrimeThree
