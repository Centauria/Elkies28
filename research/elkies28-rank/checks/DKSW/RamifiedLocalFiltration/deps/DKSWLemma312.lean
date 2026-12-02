import Mathlib

/-!
# DKSW Lemma 3.12: triangularization in a quadratic coefficient algebra

Let `A` be a two-by-two matrix over a field `E` with minimal polynomial
`X²-cX+d`.  Over every commutative `E`-algebra `K` containing a root `u` of
this polynomial, we construct an actual element of `GL₂(K)` conjugating `A` to
an explicit lower-triangular matrix.  The other diagonal entry is `c-u`.

Neither irreducibility of the quadratic nor invertibility of `d` is assumed.
In particular `K` need not be a field.  A cyclic basis over `E` supplies the
first change of basis.  The second is the involutory matrix with rows `(1,u)`
and `(0,-1)`, whose construction uses only `u²-cu+d=0`.
-/

noncomputable section

namespace ERH.DKRibet

open Matrix Polynomial Module

/-- DKSW Lemma 3.12, with the full coefficient-ring generality needed when
`X²-cX+d` is reducible over `E`. -/
theorem exists_gl2_conj_of_minpoly_eq_quadratic
    {E K : Type*} [Field E] [CommRing K] [Algebra E K]
    (A : Matrix (Fin 2) (Fin 2) E) (c d : E)
    (hmin : minpoly E A = X ^ 2 - C c * X + C d)
    (u : K) (hu : u ^ 2 - algebraMap E K c * u + algebraMap E K d = 0) :
    ∃ M : GL (Fin 2) K,
      (M⁻¹).val * A.map (algebraMap E K) * M.val =
        !![u, 0; -1, algebraMap E K c - u] := by
  classical
  let φ : E →+* K := algebraMap E K
  let f : Module.End E (Fin 2 → E) := A.mulVecLin
  have hfmin : minpoly E f = X ^ 2 - C c * X + C d := by
    change minpoly E A.mulVecLin = _
    rw [← Matrix.toLin'_apply', Matrix.minpoly_toLin']
    exact hmin
  have hnotScalar : f ∉ (algebraMap E (Module.End E (Fin 2 → E))).range := by
    intro hscalar
    have hone : (minpoly E f).natDegree = 1 := minpoly.natDegree_eq_one_iff.mpr hscalar
    have htwo : (X ^ 2 - C c * X + C d).natDegree = 2 := by compute_degree!
    rw [hfmin, htwo] at hone
    omega
  obtain ⟨v, hv⟩ : ∃ v : Fin 2 → E, LinearIndependent E ![v, f v] := by
    by_contra! h
    obtain ⟨a, ha⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent h
    apply hnotScalar
    exact ⟨a, (Module.algebraMap_end_eq_smul_id E E (Fin 2 → E) a).trans ha.symm⟩
  let b : Basis (Fin 2) E (Fin 2 → E) :=
    basisOfLinearIndependentOfCardEqFinrank hv (by simp)
  have hb : ⇑b = ![v, f v] := coe_basisOfLinearIndependentOfCardEqFinrank hv (by simp)
  have hb0 : b 0 = v := congrFun hb 0
  have hb1 : b 1 = f v := congrFun hb 1
  have hzero : aeval f (X ^ 2 - C c * X + C d) = 0 := by
    rw [← hfmin]
    exact minpoly.aeval E f
  have hz := congrArg (fun L : Module.End E (Fin 2 → E) ↦ L v) hzero
  have hf2 : f (f v) = c • f v - d • v := by
    simp [pow_two, Module.algebraMap_end_apply] at hz
    apply eq_of_sub_eq_zero
    convert hz using 1 <;> abel
  let e : Basis (Fin 2) E (Fin 2 → E) := Pi.basisFun E (Fin 2)
  let P : Matrix (Fin 2) (Fin 2) E := e.toMatrix b
  let C₀ : Matrix (Fin 2) (Fin 2) E := !![0, -d; 1, c]
  have hA : A = LinearMap.toMatrix e e f := by
    dsimp [e, f]
    rw [← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
  have hP : P = LinearMap.toMatrix b e LinearMap.id := by
    simp [P]
  have hf0 : f (b 0) = b 1 := (congrArg f hb0).trans hb1.symm
  have hf1 : f (b 1) = c • b 1 - d • b 0 := by
    calc
      f (b 1) = f (f v) := congrArg f hb1
      _ = c • f v - d • v := hf2
      _ = c • b 1 - d • b 0 :=
        congrArg₂ (fun x y : Fin 2 → E ↦ c • x - d • y) hb1.symm hb0.symm
  have hC : C₀ = LinearMap.toMatrix b b f := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j
    · change C₀ 0 0 = b.repr (f (b 0)) 0
      rw [hf0]
      simp [C₀]
    · change C₀ 0 1 = b.repr (f (b 1)) 0
      rw [hf1]
      simp [C₀]
    · change C₀ 1 0 = b.repr (f (b 0)) 1
      rw [hf0]
      simp [C₀]
    · change C₀ 1 1 = b.repr (f (b 1)) 1
      rw [hf1]
      simp [C₀]
  have hAP : A * P = P * C₀ := by
    rw [hA, hP, hC, ← LinearMap.toMatrix_comp b e e f LinearMap.id,
      ← LinearMap.toMatrix_comp b b e LinearMap.id f]
    simp
  have hdetP : IsUnit P.det := by
    have hbasis : LinearIndependent E (b : Fin 2 → (Fin 2 → E)) ∧
        Submodule.span E (Set.range b) = ⊤ := ⟨b.linearIndependent, b.span_eq⟩
    have h := e.is_basis_iff_det.mp hbasis
    simpa [P, Basis.det_apply] using h
  let Q₀ : Matrix (Fin 2) (Fin 2) K := !![1, u; 0, -1]
  let T₀ : Matrix (Fin 2) (Fin 2) K := !![u, 0; -1, φ c - u]
  have hQT : Q₀ * C₀.map φ * Q₀ = T₀ := by
    have hu' : u ^ 2 - φ c * u + φ d = 0 := hu
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Q₀, C₀, T₀, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Matrix.map_apply, Fin.sum_univ_two]
    · simp [Q₀, C₀, T₀, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Matrix.map_apply, Fin.sum_univ_two]
      simpa only [pow_two, mul_comm u (φ c), sub_eq_add_neg, add_comm, add_left_comm,
        add_assoc] using hu'
    · simp [Q₀, C₀, T₀, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Matrix.map_apply, Fin.sum_univ_two]
    · simp [Q₀, C₀, T₀, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Matrix.map_apply, Fin.sum_univ_two, sub_eq_add_neg]
  have hQQ : Q₀ * Q₀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hdetPK : IsUnit (P.map φ).det := by
    have h := hdetP.map φ
    rw [RingHom.map_det] at h
    exact h
  have hdetQ : IsUnit Q₀.det := by
    simp [Q₀, Matrix.det_fin_two]
  let PU : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' (P.map φ) hdetPK
  let QU : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' Q₀ hdetQ
  have hPU : PU.val = P.map φ := rfl
  have hQU : QU.val = Q₀ := rfl
  have hQUself : QU * QU = 1 := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change (Q₀ * Q₀) i j = (1 : Matrix (Fin 2) (Fin 2) K) i j
    rw [hQQ]
  have hQUinv : QU⁻¹ = QU := inv_eq_of_mul_eq_one_right hQUself
  have hAPK : A.map φ * P.map φ = P.map φ * C₀.map φ := by
    simpa only [Matrix.map_mul] using congrArg (fun B : Matrix (Fin 2) (Fin 2) E ↦ B.map φ) hAP
  have hPconj : (PU⁻¹).val * A.map φ * PU.val = C₀.map φ := by
    calc
      (PU⁻¹).val * A.map φ * PU.val = (PU⁻¹).val * (A.map φ * PU.val) := by rw [mul_assoc]
      _ = (PU⁻¹).val * (PU.val * C₀.map φ) := by rw [hPU, hAPK]
      _ = ((PU⁻¹ * PU).val) * C₀.map φ := by simp only [Units.val_mul, mul_assoc]
      _ = C₀.map φ := by simp
  refine ⟨PU * QU, ?_⟩
  calc
    ((PU * QU)⁻¹).val * A.map (algebraMap E K) * (PU * QU).val =
        (QU⁻¹).val * ((PU⁻¹).val * A.map φ * PU.val) * QU.val := by
          simp only [Units.val_mul, _root_.mul_inv_rev, φ, mul_assoc]
    _ = (QU⁻¹).val * C₀.map φ * QU.val := by rw [hPconj]
    _ = Q₀ * C₀.map φ * Q₀ := by rw [hQUinv, hQU]
    _ = T₀ := hQT

end ERH.DKRibet
end

#print axioms ERH.DKRibet.exists_gl2_conj_of_minpoly_eq_quadratic
