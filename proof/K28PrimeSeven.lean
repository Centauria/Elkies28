import K28PrimeThree

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28PrimeSeven

noncomputable section

open Elkies28.K28PrimeThree

/-- Coefficients of an integral cubic for a second generator of the K28 field. -/
def qA : ℤ := 1

/-- The constant in the original integral-basis denominator formula. -/
def xiD : ℤ :=
  11892007357378089828167827087015432741291999003664280001

def qB : ℤ :=
  -716769199257024818225650967991032195887590641450968268435481292171614262123762699

def qC : ℤ :=
  614649976825565933708049955958278526362621584238520490726291661485598276563628646397559416973410799816935462660533107361

noncomputable def q : ℤ[X] := X ^ 3 + C qA * X ^ 2 + C qB * X + C qC

noncomputable def qQ : ℚ[X] := q.map (algebraMap ℤ ℚ)

/-- A generator whose denominator is sufficiently small to repair the
Kummer--Dedekind reduction at five. -/
noncomputable def xi : K28Cubic.K :=
  ((AdjoinRoot.root K28Cubic.hQ) ^ 2 - (K28Cubic.k : K28Cubic.K) * AdjoinRoot.root K28Cubic.hQ
    - 2 * (xiD : K28Cubic.K)) / (K28Cubic.c1 : K28Cubic.K)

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
  have hmul : (K28Cubic.c1 : K28Cubic.K) ^ 3 *
      (xi ^ 3 + (qA : K28Cubic.K) * xi ^ 2
        + (qB : K28Cubic.K) * xi + (qC : K28Cubic.K)) = 0 := by
    dsimp only [xi, xiD, qA, qB, qC, K28Cubic.c1, K28Cubic.k]
    linear_combination
      ((AdjoinRoot.root K28Cubic.hQ) ^ 3
        + ((-10309553525987840512490787747 : ℤ) : K28Cubic.K) *
            (AdjoinRoot.root K28Cubic.hQ) ^ 2
        + ((-247057437064831184053400070266505379609136485894144000 : ℤ) :
            K28Cubic.K) * AdjoinRoot.root K28Cubic.hQ
        + ((163751387606598024254626067380387328929715640583664518732918210534499558615568612996 : ℤ) :
            K28Cubic.K)) * hr
  exact (mul_eq_zero.mp hmul).resolve_left (by norm_num [K28Cubic.c1])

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
      (X ^ 3 + C 1 * X ^ 2 + C 22 * X + C 20 : (ZMod 23)[X]) := by
  simp only [q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 23) qA = 1 from by decide,
    show Int.castRingHom (ZMod 23) qB = 22 from by decide,
    show Int.castRingHom (ZMod 23) qC = 20 from by decide]

 theorem q23_monic :
    (X ^ 3 + C 1 * X ^ 2 + C 22 * X + C 20 : (ZMod 23)[X]).Monic := by
  monicity!

 theorem q23_no_root :
    ∀ x : ZMod 23, ¬ (X ^ 3 + C 1 * X ^ 2 + C 22 * X + C 20 :
      (ZMod 23)[X]).IsRoot x := by
  intro x hx
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
  revert hx; revert x; decide

 theorem q23_irreducible : Irreducible (q.map (Int.castRingHom (ZMod 23))) := by
  rw [q_map23]
  have hd : (X ^ 3 + C 1 * X ^ 2 + C 22 * X + C 20 :
      (ZMod 23)[X]).natDegree = 3 := by compute_degree!
  refine (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    q23_monic ?_ ?_).mpr ?_
  · norm_num only [hd]
  · norm_num only [hd]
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

 theorem qNormDeriv_not_dvd_seven : ¬ 7 ∣ qNormDeriv.natAbs := by
  norm_num [qNormDeriv, qA, qB, qC]

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

 theorem not_seven_dvd_exponent_eta : ¬ 7 ∣ RingOfIntegers.exponent eta := by
  intro h
  have h' := h.trans (exponent_dvd_norm_derivative eta eta_generates)
  rw [norm_derivative_eta_int] at h'
  exact qNormDeriv_not_dvd_seven h'

/-- A linear and an irreducible quadratic normalized factor modulo seven. -/
def sevenQuadratic : (ZMod 7)[X] := X ^ 2 + C 4 * X + C 1

def sevenFactors : Multiset ((ZMod 7)[X]) := (X + C 4) ::ₘ sevenQuadratic ::ₘ 0

 theorem q_map_seven :
    q.map (Int.castRingHom (ZMod 7)) = sevenFactors.prod := by
  change q.map (Int.castRingHom (ZMod 7)) = (X + C 4) * (sevenQuadratic * 1)
  simp only [q, sevenQuadratic, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 7) qA = 1 from by decide,
    show Int.castRingHom (ZMod 7) qB = 3 from by decide,
    show Int.castRingHom (ZMod 7) qC = 4 from by decide]
  simp only [C_ofNat]
  norm_num
  ring_nf
  norm_num
  simp only [← C_ofNat, show (8 : ZMod 7) = 1 by decide,
    show (17 : ZMod 7) = 3 by decide, C_1, mul_one]

 theorem sevenQuadratic_monic : sevenQuadratic.Monic := by
  simp only [sevenQuadratic]
  monicity!

 theorem sevenQuadratic_natDegree : sevenQuadratic.natDegree = 2 := by
  simp only [sevenQuadratic]
  compute_degree!

 theorem sevenQuadratic_no_root : ∀ x : ZMod 7, ¬ sevenQuadratic.IsRoot x := by
  intro x hx
  simp only [sevenQuadratic, IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
  revert hx; revert x; decide

 theorem sevenQuadratic_irreducible : Irreducible sevenQuadratic := by
  refine (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    sevenQuadratic_monic ?_ ?_).mpr ?_
  · norm_num [sevenQuadratic_natDegree]
  · norm_num [sevenQuadratic_natDegree]
  · rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    rw [mem_roots sevenQuadratic_monic.ne_zero] at hr
    exact sevenQuadratic_no_root r hr

 theorem normalizedFactors_q_map_seven :
    normalizedFactors (q.map (Int.castRingHom (ZMod 7))) = sevenFactors := by
  have hi : ∀ r ∈ sevenFactors, Irreducible r := by
    intro r hr
    simp only [sevenFactors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hr
    rcases hr with rfl | rfl
    · simpa only [sub_eq_add_neg, C_neg, neg_neg] using
        (irreducible_X_sub_C (-4 : ZMod 7))
    · exact sevenQuadratic_irreducible
  rw [q_map_seven, normalizedFactors_prod_eq sevenFactors hi]
  simp only [sevenFactors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_add_C (4 : ZMod 7)).normalize_eq_self,
    sevenQuadratic_monic.normalize_eq_self]

/-- Kummer--Dedekind at seven for the repaired integral generator. -/
noncomputable def primesOverSevenEquiv :
    (Ideal.span {(7 : ℤ)}).primesOver (𝓞 K28Cubic.K) ≃
      RingOfIntegers.monicFactorsMod eta 7 :=
  NumberField.Ideal.primesOverSpanEquivMonicFactorsMod not_seven_dvd_exponent_eta

/-- Exactly two primes lie above seven; the factor degrees are one and two. -/
 theorem card_primesOver_seven :
    Nat.card ((Ideal.span {(7 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2 := by
  rw [Nat.card_congr primesOverSevenEquiv, Nat.card_eq_fintype_card, Fintype.card_coe]
  change (normalizedFactors
    ((minpoly ℤ eta).map (Int.castRingHom (ZMod 7)))).toFinset.card = 2
  rw [minpoly_eta, normalizedFactors_q_map_seven]
  apply Multiset.toFinset_card_of_nodup
  have hne : (X + C 4 : (ZMod 7)[X]) ≠ sevenQuadratic := by
    intro h
    have h' := congrArg Polynomial.natDegree h
    have hlin : (X + C 4 : (ZMod 7)[X]).natDegree = 1 := by compute_degree!
    rw [hlin, sevenQuadratic_natDegree] at h'
    norm_num at h'
  unfold sevenFactors
  refine Multiset.nodup_cons.mpr ⟨?_, Multiset.nodup_cons.mpr ⟨?_, ?_⟩⟩
  · simpa only [Multiset.mem_cons, Multiset.notMem_zero, or_false] using hne
  · simp only [Multiset.notMem_zero, not_false_eq_true]
  · simp

#print axioms Elkies28.K28PrimeSeven.root_q_xi
#print axioms Elkies28.K28PrimeSeven.minpoly_eta
#print axioms Elkies28.K28PrimeSeven.adjoin_xi_eq_top
#print axioms Elkies28.K28PrimeSeven.norm_derivative_eta_int
#print axioms Elkies28.K28PrimeSeven.not_seven_dvd_exponent_eta
#print axioms Elkies28.K28PrimeSeven.normalizedFactors_q_map_seven
#print axioms Elkies28.K28PrimeSeven.card_primesOver_seven

end
end Elkies28.K28PrimeSeven
