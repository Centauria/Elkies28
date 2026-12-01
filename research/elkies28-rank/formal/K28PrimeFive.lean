import K28PrimeThree

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28PrimeFive

noncomputable section

open Elkies28.K28PrimeThree

/-- Coefficients of an integral cubic for a second generator of the K28 field. -/
def qA : ℤ := -570816353154148311752055700176740771582015439990868096

def qB : ℤ :=
  81457827257050340823648163002183585044968135644715574706564256742235880623668737312059630600442312844182996

def qC : ℤ :=
  -3420404718387725243061769134355617439556252464513002948584026395636607090996257310172315136733847650047840826876392573527552602187744072544347496466495626891216

noncomputable def q : ℤ[X] := X ^ 3 + C qA * X ^ 2 + C qB * X + C qC

noncomputable def qQ : ℚ[X] := q.map (algebraMap ℤ ℚ)

/-- A generator whose denominator is sufficiently small to repair the
Kummer--Dedekind reduction at five. -/
noncomputable def xi : K28Cubic.K :=
  ((AdjoinRoot.root K28Cubic.hQ) ^ 2 + AdjoinRoot.root K28Cubic.hQ - 2) / 125

 theorem q_monic : q.Monic := by
  simp only [q, qA, qB, qC]
  monicity!

 theorem qQ_monic : qQ.Monic := q_monic.map _

/-- Exact polynomial remainder certificate for the displayed generator. -/
 theorem root_q_xi : xi ^ 3 + (qA : K28Cubic.K) * xi ^ 2
      + (qB : K28Cubic.K) * xi + (qC : K28Cubic.K) = 0 := by
  have hr : (AdjoinRoot.root K28Cubic.hQ) ^ 3
      + ((-35676022072134269484503481261046298223875964999429256003 : ℤ) :
          K28Cubic.K) * AdjoinRoot.root K28Cubic.hQ
      + ((-81734190921553911625559669772737848345984148653181341176726216553622238508296306498 : ℤ) :
          K28Cubic.K) = 0 := by
    simpa only [K28Cubic.cubA, K28Cubic.cubC] using root_cubic
  have hmul : (125 : K28Cubic.K) ^ 3 *
      (xi ^ 3 + (qA : K28Cubic.K) * xi ^ 2
        + (qB : K28Cubic.K) * xi + (qC : K28Cubic.K)) = 0 := by
    dsimp only [xi, qA, qB, qC]
    linear_combination
      ((AdjoinRoot.root K28Cubic.hQ) ^ 3
        + 3 * (AdjoinRoot.root K28Cubic.hQ) ^ 2
        + ((-35676022072134269484503481261046298223875964999429256000 : ℤ) :
            K28Cubic.K) * AdjoinRoot.root K28Cubic.hQ
        + ((81734190921553911625559669737061826273849879168677859915679918329746273508867050496 : ℤ) :
            K28Cubic.K)) * hr
  exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)

 theorem aeval_xi_q : aeval xi q = 0 := by
  rw [aeval_def]
  simp only [q, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  exact root_q_xi

 theorem isIntegral_xi : IsIntegral ℤ xi := ⟨q, q_monic, aeval_xi_q⟩

 theorem aeval_xi_qQ : aeval xi qQ = 0 := by
  rw [aeval_def]
  simp only [qQ, q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X,
    eval₂_C]
  simpa only [eq_intCast, map_intCast] using root_q_xi

local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩

 theorem q_map23 :
    q.map (Int.castRingHom (ZMod 23)) =
      (X ^ 3 + C 10 * X ^ 2 + C 13 * X + C 10 : (ZMod 23)[X]) := by
  simp only [q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 23) qA = 10 from by decide,
    show Int.castRingHom (ZMod 23) qB = 13 from by decide,
    show Int.castRingHom (ZMod 23) qC = 10 from by decide]

 theorem q23_monic :
    (X ^ 3 + C 10 * X ^ 2 + C 13 * X + C 10 : (ZMod 23)[X]).Monic := by
  monicity!

 theorem q23_no_root :
    ∀ x : ZMod 23, ¬ (X ^ 3 + C 10 * X ^ 2 + C 13 * X + C 10 :
      (ZMod 23)[X]).IsRoot x := by
  intro x hx
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
  revert hx; revert x; decide

 theorem q23_irreducible : Irreducible (q.map (Int.castRingHom (ZMod 23))) := by
  rw [q_map23]
  have hd : (X ^ 3 + C 10 * X ^ 2 + C 13 * X + C 10 :
      (ZMod 23)[X]).natDegree = 3 := by compute_degree!
  refine (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    q23_monic ?_ ?_).mpr ?_
  · norm_num [hd]
  · norm_num [hd]
  · rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    rw [mem_roots q23_monic.ne_zero] at hr
    exact q23_no_root r hr

 theorem q_irreducible_int : Irreducible q := by
  have : (nilradical ℤ).IsPrime := by
    rw [nilradical_eq_zero ℤ]
    exact Ideal.isPrime_bot
  haveI := this
  exact Polynomial.Monic.irreducible_of_irreducible_map_of_isPrime_nilradical
    (Int.castRingHom (ZMod 23)) q q_monic q23_irreducible

 theorem qQ_irreducible : Irreducible qQ :=
  (q_monic.irreducible_iff_irreducible_map_fraction_map).mp q_irreducible_int

 theorem minpoly_xi_Q : minpoly ℚ xi = qQ :=
  (minpoly.eq_of_irreducible_of_monic qQ_irreducible aeval_xi_qQ qQ_monic).symm

 theorem qQ_natDegree : qQ.natDegree = 3 := by
  rw [qQ, q_monic.natDegree_map]
  simp only [q, qA, qB, qC]
  compute_degree!

 theorem adjoin_xi_eq_top : Algebra.adjoin ℚ {xi} = ⊤ := by
  apply Algebra.adjoin_eq_top_of_primitive_element (Algebra.IsAlgebraic.isAlgebraic xi)
  apply IntermediateField.eq_of_le_of_finrank_eq le_top
  rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ xi),
    IntermediateField.finrank_top', minpoly_xi_Q, qQ_natDegree, K28Cubic.finrank_K]

/-- The same element as an actual algebraic integer. -/
def eta : 𝓞 K28Cubic.K := ⟨xi, isIntegral_xi⟩

@[simp] theorem eta_coe : (eta : K28Cubic.K) = xi := rfl

 theorem eta_generates : Algebra.adjoin ℚ {algebraMap (𝓞 K28Cubic.K) K28Cubic.K eta} = ⊤ :=
  adjoin_xi_eq_top

 theorem minpoly_eta : minpoly ℤ eta = q := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions ℚ K28Cubic.K eta.isIntegral]
  change minpoly ℚ xi = qQ
  exact minpoly_xi_Q

/-- The integral generator supplies a power basis of the original K28 field. -/
noncomputable def xiPowerBasis : PowerBasis ℚ K28Cubic.K :=
  PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ xi) adjoin_xi_eq_top

 theorem xiPowerBasis_dim : xiPowerBasis.dim = 3 := by
  rw [xiPowerBasis, PowerBasis.ofAdjoinEqTop_dim, minpoly_xi_Q, qQ_natDegree]

noncomputable def xiBasis : Module.Basis (Fin 3) ℚ K28Cubic.K :=
  xiPowerBasis.basis.reindex (finCongr xiPowerBasis_dim)

 theorem xiBasis_apply (i : Fin 3) : xiBasis i = xi ^ (i : ℕ) := by
  rw [xiBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

@[simp] theorem coe_aeval_derivative_eta :
    ((aeval eta (derivative (minpoly ℤ eta)) : 𝓞 K28Cubic.K) : K28Cubic.K) =
      3 * xi ^ 2 + 2 * (qA : K28Cubic.K) * xi + (qB : K28Cubic.K) := by
  calc
    ((aeval eta (derivative (minpoly ℤ eta)) : 𝓞 K28Cubic.K) : K28Cubic.K) =
        aeval (eta : K28Cubic.K) (derivative (minpoly ℤ eta)) :=
      (aeval_algebraMap_apply K28Cubic.K eta (derivative (minpoly ℤ eta))).symm
    _ = _ := by
      have h2 : (aeval xi) (2 : ℤ[X]) = 2 := by
        rw [aeval_def]
        apply eval₂_ofNat
      have h3 : (aeval xi) (3 : ℤ[X]) = 3 := by
        rw [aeval_def]
        apply eval₂_ofNat
      rw [eta_coe, minpoly_eta]
      simp [q, derivative_add, derivative_mul, derivative_pow, h2, h3]
      ring

 theorem derivative_mul_xiBasis_zero :
    (3 * xi ^ 2 + 2 * (qA : K28Cubic.K) * xi + (qB : K28Cubic.K)) * xiBasis 0 =
      (qB : ℚ) • xiBasis 0 + (2 * qA : ℚ) • xiBasis 1 + (3 : ℚ) • xiBasis 2 := by
  simp [xiBasis_apply, Algebra.smul_def]
  ring

 theorem derivative_mul_xiBasis_one :
    (3 * xi ^ 2 + 2 * (qA : K28Cubic.K) * xi + (qB : K28Cubic.K)) * xiBasis 1 =
      (-3 * qC : ℚ) • xiBasis 0 + (-2 * qB : ℚ) • xiBasis 1
        + (-qA : ℚ) • xiBasis 2 := by
  simp [xiBasis_apply, Algebra.smul_def]
  linear_combination 3 * root_q_xi

 theorem derivative_mul_xiBasis_two :
    (3 * xi ^ 2 + 2 * (qA : K28Cubic.K) * xi + (qB : K28Cubic.K)) * xiBasis 2 =
      (qA * qC : ℚ) • xiBasis 0 + (qA * qB - 3 * qC : ℚ) • xiBasis 1
        + (qA ^ 2 - 2 * qB : ℚ) • xiBasis 2 := by
  simp [xiBasis_apply, Algebra.smul_def]
  linear_combination 3 * xi * root_q_xi - (qA : K28Cubic.K) * root_q_xi

 theorem leftMulMatrix_derivative_xi :
    Algebra.leftMulMatrix xiBasis
      (3 * xi ^ 2 + 2 * (qA : K28Cubic.K) * xi + (qB : K28Cubic.K)) =
        !![(qB : ℚ), -3 * qC, qA * qC;
          2 * qA, -2 * qB, qA * qB - 3 * qC;
          3, -qA, qA ^ 2 - 2 * qB] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Algebra.leftMulMatrix_eq_repr_mul, derivative_mul_xiBasis_zero,
      derivative_mul_xiBasis_one, derivative_mul_xiBasis_two]

/-- The norm of the derivative is minus the cubic discriminant. -/
def qNormDeriv : ℤ :=
  4 * qA ^ 3 * qC - qA ^ 2 * qB ^ 2 - 18 * qA * qB * qC
    + 4 * qB ^ 3 + 27 * qC ^ 2

 theorem norm_derivative_xi_rat :
    Algebra.norm ℚ (3 * xi ^ 2 + 2 * (qA : K28Cubic.K) * xi + (qB : K28Cubic.K)) =
      (qNormDeriv : ℚ) := by
  rw [Algebra.norm_eq_matrix_det xiBasis, leftMulMatrix_derivative_xi,
    Matrix.det_fin_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val', Matrix.of_apply]
  push_cast
  simp only [qNormDeriv]
  push_cast
  ring

 theorem norm_derivative_eta_int :
    Algebra.norm ℤ (aeval eta (derivative (minpoly ℤ eta))) = qNormDeriv := by
  rw [Algebra.norm_eq_iff ℤ (Sₘ := K28Cubic.K) (Rₘ := ℚ) le_rfl]
  change Algebra.norm ℚ
    ((aeval eta (derivative (minpoly ℤ eta)) : 𝓞 K28Cubic.K) : K28Cubic.K) =
      (qNormDeriv : ℚ)
  rw [coe_aeval_derivative_eta, norm_derivative_xi_rat]

 theorem qNormDeriv_not_dvd_five : ¬ 5 ∣ qNormDeriv.natAbs := by
  norm_num [qNormDeriv, qA, qB, qC]

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

 theorem not_five_dvd_exponent_eta : ¬ 5 ∣ RingOfIntegers.exponent eta := by
  intro h
  have h' := h.trans (exponent_dvd_norm_derivative eta eta_generates)
  rw [norm_derivative_eta_int] at h'
  exact qNormDeriv_not_dvd_five h'

/-- Three distinct normalized linear factors modulo five. -/
def fiveFactors : Multiset ((ZMod 5)[X]) :=
  (X + C 2) ::ₘ (X + C 3) ::ₘ (X + C 4) ::ₘ 0

 theorem q_map_five :
    q.map (Int.castRingHom (ZMod 5)) = fiveFactors.prod := by
  change q.map (Int.castRingHom (ZMod 5)) =
    (X + C 2) * ((X + C 3) * ((X + C 4) * 1))
  simp only [q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 5) qA = 4 from by decide,
    show Int.castRingHom (ZMod 5) qB = 1 from by decide,
    show Int.castRingHom (ZMod 5) qC = 4 from by decide]
  simp only [C_ofNat]
  norm_num
  ring_nf
  norm_num
  simp only [← C_ofNat, show (24 : ZMod 5) = 4 by decide,
    show (26 : ZMod 5) = 1 by decide, show (9 : ZMod 5) = 4 by decide, C_1, mul_one]

 theorem normalizedFactors_q_map_five :
    normalizedFactors (q.map (Int.castRingHom (ZMod 5))) = fiveFactors := by
  have hi : ∀ r ∈ fiveFactors, Irreducible r := by
    intro r hr
    simp only [fiveFactors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · simpa only [sub_eq_add_neg, C_neg, neg_neg] using
        (irreducible_X_sub_C (-2 : ZMod 5))
    · simpa only [sub_eq_add_neg, C_neg, neg_neg] using
        (irreducible_X_sub_C (-3 : ZMod 5))
    · simpa only [sub_eq_add_neg, C_neg, neg_neg] using
        (irreducible_X_sub_C (-4 : ZMod 5))
  rw [q_map_five, normalizedFactors_prod_eq fiveFactors hi]
  simp only [fiveFactors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_add_C (2 : ZMod 5)).normalize_eq_self,
    (monic_X_add_C (3 : ZMod 5)).normalize_eq_self,
    (monic_X_add_C (4 : ZMod 5)).normalize_eq_self]

/-- Kummer--Dedekind at five for the repaired integral generator. -/
noncomputable def primesOverFiveEquiv :
    (Ideal.span {(5 : ℤ)}).primesOver (𝓞 K28Cubic.K) ≃
      RingOfIntegers.monicFactorsMod eta 5 :=
  NumberField.Ideal.primesOverSpanEquivMonicFactorsMod not_five_dvd_exponent_eta

/-- The actual maximal order of K28 has exactly three prime ideals above five. -/
 theorem card_primesOver_five :
    Nat.card ((Ideal.span {(5 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 3 := by
  rw [Nat.card_congr primesOverFiveEquiv, Nat.card_eq_fintype_card, Fintype.card_coe]
  change (normalizedFactors
    ((minpoly ℤ eta).map (Int.castRingHom (ZMod 5)))).toFinset.card = 3
  rw [minpoly_eta, normalizedFactors_q_map_five]
  apply Multiset.toFinset_card_of_nodup
  have h23 : (X + C 2 : (ZMod 5)[X]) ≠ X + C 3 := by
    intro h
    have h' := congrArg (Polynomial.eval 0) h
    norm_num only [eval_add, eval_X, eval_C, zero_add] at h'
    exact (by decide : (2 : ZMod 5) ≠ 3) h'
  have h24 : (X + C 2 : (ZMod 5)[X]) ≠ X + C 4 := by
    intro h
    have h' := congrArg (Polynomial.eval 0) h
    norm_num only [eval_add, eval_X, eval_C, zero_add] at h'
    exact (by decide : (2 : ZMod 5) ≠ 4) h'
  have h34 : (X + C 3 : (ZMod 5)[X]) ≠ X + C 4 := by
    intro h
    have h' := congrArg (Polynomial.eval 0) h
    norm_num only [eval_add, eval_X, eval_C, zero_add] at h'
    exact (by decide : (3 : ZMod 5) ≠ 4) h'
  unfold fiveFactors
  refine Multiset.nodup_cons.mpr ⟨?_, Multiset.nodup_cons.mpr ⟨?_, ?_⟩⟩
  · simpa only [Multiset.mem_cons, Multiset.notMem_zero, or_false] using
      (not_or_intro h23 h24)
  · simpa only [Multiset.mem_cons, Multiset.notMem_zero, or_false] using h34
  · simp

#print axioms Elkies28.K28PrimeFive.root_q_xi
#print axioms Elkies28.K28PrimeFive.minpoly_eta
#print axioms Elkies28.K28PrimeFive.adjoin_xi_eq_top
#print axioms Elkies28.K28PrimeFive.norm_derivative_eta_int
#print axioms Elkies28.K28PrimeFive.not_five_dvd_exponent_eta
#print axioms Elkies28.K28PrimeFive.normalizedFactors_q_map_five
#print axioms Elkies28.K28PrimeFive.card_primesOver_five

end
end Elkies28.K28PrimeFive
