import K28MaximalBasis

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module

namespace Elkies28.K28MaximalOrder

noncomputable section

open Elkies28.K28IndexCertificate

theorem trace_one_K : Algebra.trace ℚ K28Cubic.K (1 : K28Cubic.K) = 3 := by
  simpa [K28Cubic.finrank_K] using
    (Algebra.trace_algebraMap (R := ℚ) (S := K28Cubic.K) (1 : ℚ))

theorem alpha_mul_basis_zero :
    alpha * cubicBasis 0 = (1 : ℚ) • cubicBasis 1 := by
  simp [cubicBasis_apply, alpha, pow_two]

theorem alpha_mul_basis_one :
    alpha * cubicBasis 1 = (1 : ℚ) • cubicBasis 2 := by
  simp [cubicBasis_apply, alpha, pow_two]

theorem alpha_mul_basis_two :
    alpha * cubicBasis 2 =
      (-K28Cubic.cubC : ℚ) • cubicBasis 0 + (-K28Cubic.cubA : ℚ) • cubicBasis 1 := by
  simp [cubicBasis_apply, alpha, Algebra.smul_def]
  linear_combination root_cubic

theorem leftMulMatrix_alpha :
    Algebra.leftMulMatrix cubicBasis alpha =
      !![0, 0, (-K28Cubic.cubC : ℚ);
        1, 0, (-K28Cubic.cubA : ℚ);
        0, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Algebra.leftMulMatrix_eq_repr_mul, alpha_mul_basis_zero,
      alpha_mul_basis_one, alpha_mul_basis_two]

theorem alphaSq_mul_basis_zero :
    alpha ^ 2 * cubicBasis 0 = (1 : ℚ) • cubicBasis 2 := by
  simp [cubicBasis_apply, alpha, pow_two]

theorem alphaSq_mul_basis_one :
    alpha ^ 2 * cubicBasis 1 =
      (-K28Cubic.cubC : ℚ) • cubicBasis 0 + (-K28Cubic.cubA : ℚ) • cubicBasis 1 := by
  simp [cubicBasis_apply, alpha, Algebra.smul_def]
  linear_combination root_cubic

theorem alphaSq_mul_basis_two :
    alpha ^ 2 * cubicBasis 2 =
      (-K28Cubic.cubC : ℚ) • cubicBasis 1 + (-K28Cubic.cubA : ℚ) • cubicBasis 2 := by
  simp [cubicBasis_apply, alpha, Algebra.smul_def]
  linear_combination alpha * root_cubic

theorem leftMulMatrix_alphaSq :
    Algebra.leftMulMatrix cubicBasis (alpha ^ 2) =
      !![0, (-K28Cubic.cubC : ℚ), 0;
        0, (-K28Cubic.cubA : ℚ), (-K28Cubic.cubC : ℚ);
        1, 0, (-K28Cubic.cubA : ℚ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Algebra.leftMulMatrix_eq_repr_mul, alphaSq_mul_basis_zero,
      alphaSq_mul_basis_one, alphaSq_mul_basis_two]

theorem trace_alpha : Algebra.trace ℚ K28Cubic.K alpha = 0 := by
  rw [Algebra.trace_eq_matrix_trace cubicBasis, leftMulMatrix_alpha,
    Matrix.trace_fin_three]
  simp

theorem trace_alphaSq : Algebra.trace ℚ K28Cubic.K (alpha ^ 2) = -2 * K28Cubic.cubA := by
  rw [Algebra.trace_eq_matrix_trace cubicBasis, leftMulMatrix_alphaSq,
    Matrix.trace_fin_three]
  simp
  ring

theorem alpha_cubic_smul :
    alpha ^ 3 = (-K28Cubic.cubC : ℚ) • (1 : K28Cubic.K) +
      (-K28Cubic.cubA : ℚ) • alpha := by
  simp [Algebra.smul_def, alpha]
  linear_combination root_cubic

theorem alpha_fourth_smul :
    alpha ^ 4 = (-K28Cubic.cubA : ℚ) • alpha ^ 2 +
      (-K28Cubic.cubC : ℚ) • alpha := by
  simp [Algebra.smul_def, alpha]
  linear_combination alpha * root_cubic

theorem trace_alpha_cubic : Algebra.trace ℚ K28Cubic.K (alpha ^ 3) = -3 * K28Cubic.cubC := by
  rw [alpha_cubic_smul]
  simp only [map_add, map_smul, trace_one_K, trace_alpha]
  ring

theorem trace_alpha_fourth : Algebra.trace ℚ K28Cubic.K (alpha ^ 4) = 2 * K28Cubic.cubA ^ 2 := by
  rw [alpha_fourth_smul]
  simp only [map_add, map_smul, trace_alphaSq, trace_alpha]
  ring

theorem eta_smul :
    eta = (K28Cubic.c1 : ℚ)⁻¹ •
      (alpha ^ 2 - (etaK : ℚ) • alpha + (etaD : ℚ) • (1 : K28Cubic.K)) := by
  simp only [eta, Algebra.smul_def]
  push_cast
  norm_num
  ring

theorem alphaEta_smul :
    alpha * eta = (K28Cubic.c1 : ℚ)⁻¹ •
      (alpha ^ 3 - (etaK : ℚ) • alpha ^ 2 + (etaD : ℚ) • alpha) := by
  simp only [eta, Algebra.smul_def]
  push_cast
  norm_num
  ring

theorem etaSq_smul :
    eta ^ 2 = ((K28Cubic.c1 : ℚ) ^ 2)⁻¹ •
      (alpha ^ 4 - (2 * etaK : ℚ) • alpha ^ 3 +
        ((etaK : ℚ) ^ 2 + 2 * etaD : ℚ) • alpha ^ 2 -
        (2 * etaK * etaD : ℚ) • alpha + ((etaD : ℚ) ^ 2 : ℚ) • (1 : K28Cubic.K)) := by
  simp only [eta, Algebra.smul_def]
  push_cast
  field_simp [show (K28Cubic.c1 : K28Cubic.K) ≠ 0 by norm_num [K28Cubic.c1]]
  norm_num
  ring

theorem trace_eta : Algebra.trace ℚ K28Cubic.K eta = -1 := by
  rw [eta_smul]
  simp only [map_smul, map_add, map_sub, trace_alphaSq, trace_alpha, trace_one_K]
  norm_num [etaK, etaD, K28Cubic.k, K28Cubic.c1, K28Cubic.cubA]

theorem trace_alphaEta : Algebra.trace ℚ K28Cubic.K (alpha * eta) =
    (7498856718385121603852803983452574627088271705579605392 : ℚ) := by
  rw [alphaEta_smul]
  simp only [map_smul, map_add, map_sub, trace_alpha_cubic, trace_alphaSq, trace_alpha]
  norm_num [etaK, etaD, K28Cubic.k, K28Cubic.c1, K28Cubic.cubA, K28Cubic.cubC]

theorem trace_etaSq : Algebra.trace ℚ K28Cubic.K (eta ^ 2) = 1 - 2 * (etaB : ℚ) := by
  rw [etaSq_smul]
  simp only [map_smul, map_add, map_sub, trace_alpha_fourth, trace_alpha_cubic,
    trace_alphaSq, trace_alpha, trace_one_K]
  norm_num [etaK, etaD, etaB, K28Cubic.k, K28Cubic.c1, K28Cubic.cubA, K28Cubic.cubC]

/-- An arbitrary element of the dyadic half lattice, with scalar coordinates. -/
noncomputable def halfVec (a b c : ℚ) : K28Cubic.K :=
  (2 : ℚ)⁻¹ • ((a : ℚ) • (1 : K28Cubic.K) + (b : ℚ) • alpha + (c : ℚ) • eta)

theorem trace_halfVec (a b c : ℚ) :
    Algebra.trace ℚ K28Cubic.K (halfVec a b c) = (3 * a - c) / 2 := by
  simp only [halfVec, map_smul, map_add, trace_one_K, trace_alpha, trace_eta]
  ring

theorem halfVec_sq (a b c : ℚ) :
    (halfVec a b c) ^ 2 = (4 : ℚ)⁻¹ •
      (((a ^ 2 : ℚ) • (1 : K28Cubic.K)) + (b ^ 2 : ℚ) • alpha ^ 2 +
        (c ^ 2 : ℚ) • eta ^ 2 + (2 * a * b : ℚ) • alpha +
        (2 * a * c : ℚ) • eta + (2 * b * c : ℚ) • (alpha * eta)) := by
  simp only [halfVec, Algebra.smul_def]
  push_cast
  norm_num
  ring

theorem trace_halfVec_sq (a b c : ℚ) :
    Algebra.trace ℚ K28Cubic.K ((halfVec a b c) ^ 2) = (4 : ℚ)⁻¹ *
      (3 * a ^ 2 + b ^ 2 * (-2 * (K28Cubic.cubA : ℚ)) +
        c ^ 2 * (1 - 2 * (etaB : ℚ)) + 2 * a * c * (-1 : ℚ) +
        2 * b * c * (7498856718385121603852803983452574627088271705579605392 : ℚ)) := by
  rw [halfVec_sq]
  simp only [map_smul, map_add, trace_one_K, trace_alphaSq, trace_etaSq,
    trace_alpha, trace_eta, trace_alphaEta]
  ring

/-- A rational with odd numerator over two is not an algebraic integer. -/
theorem not_isIntegral_half_of_odd (n : ℤ) (hn : Odd n) :
    ¬ IsIntegral ℤ ((n : ℚ) / 2) := by
  intro h
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  norm_num at hz
  have heQ : ((2 * z : ℤ) : ℚ) = (n : ℤ) := by
    push_cast
    linarith [hz]
  have he : 2 * z = n := by exact_mod_cast heQ
  rcases hn with ⟨m, hm⟩
  omega


theorem etaAddOne_generates : Algebra.adjoin ℚ ({eta + 1} : Set K28Cubic.K) = ⊤ := by
  apply top_unique
  rw [← eta_generates]
  apply Algebra.adjoin_le
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst x
  have hy : eta + 1 ∈ Algebra.adjoin ℚ ({eta + 1} : Set K28Cubic.K) :=
    Algebra.subset_adjoin (Set.mem_singleton _)
  have h1 : (1 : K28Cubic.K) ∈ Algebra.adjoin ℚ ({eta + 1} : Set K28Cubic.K) :=
    Subalgebra.one_mem _
  simpa using Subalgebra.sub_mem _ hy h1

noncomputable def etaAddOnePB : PowerBasis ℚ K28Cubic.K :=
  PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral (eta + 1)) etaAddOne_generates

@[simp] theorem etaAddOnePB_gen : etaAddOnePB.gen = eta + 1 := by
  exact PowerBasis.ofAdjoinEqTop_gen _ _

theorem minpoly_etaAddOne :
    minpoly ℚ (eta + 1) = etaPolyQ.comp (X - C 1) := by
  simpa [minpoly_eta] using (minpoly.add_algebraMap (A := ℚ) eta (1 : ℚ))

theorem minpoly_etaAddOne_natDegree : (minpoly ℚ (eta + 1)).natDegree = 3 := by
  rw [minpoly_etaAddOne, natDegree_comp, natDegree_X_sub_C, mul_one, etaPolyQ_natDegree]

@[simp] theorem etaAddOnePB_dim : etaAddOnePB.dim = 3 := by
  rw [etaAddOnePB, PowerBasis.ofAdjoinEqTop_dim, minpoly_etaAddOne_natDegree]

theorem norm_etaAddOne :
    Algebra.norm ℚ (eta + 1) = (etaB : ℚ) - (etaE : ℚ) := by
  rw [← etaAddOnePB_gen, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly etaAddOnePB,
    etaAddOnePB_dim, etaAddOnePB_gen, minpoly_etaAddOne]
  simp [Polynomial.coeff_zero_eq_eval_zero, etaPolyQ]
  ring

/-- The odd numerator in the norm obstruction for `(1 + eta) / 2`. -/
def etaNormObstruction : ℤ :=
  153662494206391483427012488989569631590834588359444378886129328113397327189879059259752596310461570277276769230664217515

theorem norm_half_one_eta :
    Algebra.norm ℚ (halfVec 1 0 1) = -(etaNormObstruction : ℚ) / 2 := by
  have hform : halfVec 1 0 1 = (eta + 1) / (2 : K28Cubic.K) := by
    simp only [halfVec, Algebra.smul_def]
    push_cast
    field_simp
    norm_num
    ring
  rw [hform, div_eq_mul_inv, map_mul, Algebra.norm_inv]
  have hN2 : Algebra.norm ℚ (2 : K28Cubic.K) = 8 := by
    rw [show (2 : K28Cubic.K) = ((2 : ℕ) : K28Cubic.K) by norm_num,
      Algebra.norm_natCast, K28Cubic.finrank_K]
    norm_num
  rw [hN2, norm_etaAddOne]
  norm_num [etaB, etaE, etaNormObstruction]

theorem not_integral_of_trace {x : K28Cubic.K} {q : ℚ}
    (hval : Algebra.trace ℚ K28Cubic.K x = q) (hq : ¬ IsIntegral ℤ q) :
    ¬ IsIntegral ℤ x := by
  intro hx
  exact hq (hval ▸ Algebra.isIntegral_trace hx)

theorem not_integral_of_norm {x : K28Cubic.K} {q : ℚ}
    (hval : Algebra.norm ℚ x = q) (hq : ¬ IsIntegral ℤ q) :
    ¬ IsIntegral ℤ x := by
  intro hx
  exact hq (hval ▸ Algebra.isIntegral_norm ℚ hx)

theorem not_integral_half_eta : ¬ IsIntegral ℤ (halfVec 0 0 1) := by
  apply not_integral_of_trace (q := ((-1 : ℤ) : ℚ) / 2)
  · rw [trace_halfVec]
    norm_num
  · exact not_isIntegral_half_of_odd (-1) (by norm_num)

theorem not_integral_half_alpha : ¬ IsIntegral ℤ (halfVec 0 1 0) := by
  intro hx
  have hi := Algebra.isIntegral_trace (R := ℤ) (L := ℚ) (hx.pow 2)
  have hval : Algebra.trace ℚ K28Cubic.K ((halfVec 0 1 0) ^ 2) =
      ((-K28Cubic.cubA : ℤ) : ℚ) / 2 := by
    rw [trace_halfVec_sq]
    norm_num [K28Cubic.cubA]
  exact (not_isIntegral_half_of_odd (-K28Cubic.cubA) (by
    norm_num [K28Cubic.cubA])) (hval ▸ hi)

theorem not_integral_half_alpha_eta : ¬ IsIntegral ℤ (halfVec 0 1 1) := by
  apply not_integral_of_trace (q := ((-1 : ℤ) : ℚ) / 2)
  · rw [trace_halfVec]
    norm_num
  · exact not_isIntegral_half_of_odd (-1) (by norm_num)

theorem not_integral_half_one : ¬ IsIntegral ℤ (halfVec 1 0 0) := by
  apply not_integral_of_trace (q := ((3 : ℤ) : ℚ) / 2)
  · rw [trace_halfVec]
    norm_num
  · exact not_isIntegral_half_of_odd 3 (by norm_num)

theorem not_integral_half_one_eta : ¬ IsIntegral ℤ (halfVec 1 0 1) := by
  exact not_integral_of_norm norm_half_one_eta
    (not_isIntegral_half_of_odd (-etaNormObstruction) (by
      norm_num [etaNormObstruction]))

theorem not_integral_half_one_alpha : ¬ IsIntegral ℤ (halfVec 1 1 0) := by
  apply not_integral_of_trace (q := ((3 : ℤ) : ℚ) / 2)
  · rw [trace_halfVec]
    norm_num
  · exact not_isIntegral_half_of_odd 3 (by norm_num)

/-- The odd numerator in the final trace-of-square dyadic obstruction. -/
def dyadicLastNumerator : ℤ :=
  716769199257024818225651011165910986406981729807253512934354143135850967132624095

theorem not_integral_half_one_alpha_eta : ¬ IsIntegral ℤ (halfVec 1 1 1) := by
  intro hx
  have hi := Algebra.isIntegral_trace (R := ℤ) (L := ℚ) (hx.pow 2)
  have hval : Algebra.trace ℚ K28Cubic.K ((halfVec 1 1 1) ^ 2) =
      (dyadicLastNumerator : ℚ) / 2 := by
    rw [trace_halfVec_sq]
    norm_num [K28Cubic.cubA, etaB, dyadicLastNumerator]
  exact (not_isIntegral_half_of_odd dyadicLastNumerator (by
    norm_num [dyadicLastNumerator])) (hval ▸ hi)

end
end Elkies28.K28MaximalOrder

#print axioms Elkies28.K28MaximalOrder.trace_eta
#print axioms Elkies28.K28MaximalOrder.trace_etaSq
#print axioms Elkies28.K28MaximalOrder.trace_halfVec
#print axioms Elkies28.K28MaximalOrder.trace_halfVec_sq
#print axioms Elkies28.K28MaximalOrder.not_isIntegral_half_of_odd

#print axioms Elkies28.K28MaximalOrder.norm_half_one_eta
#print axioms Elkies28.K28MaximalOrder.not_integral_half_eta
#print axioms Elkies28.K28MaximalOrder.not_integral_half_alpha
#print axioms Elkies28.K28MaximalOrder.not_integral_half_alpha_eta
#print axioms Elkies28.K28MaximalOrder.not_integral_half_one
#print axioms Elkies28.K28MaximalOrder.not_integral_half_one_eta
#print axioms Elkies28.K28MaximalOrder.not_integral_half_one_alpha
#print axioms Elkies28.K28MaximalOrder.not_integral_half_one_alpha_eta
