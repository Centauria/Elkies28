import K28IndexField

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module

namespace Elkies28.K28MaximalOrder

noncomputable section

open Elkies28.K28IndexCertificate

/-- The second and third members of the explicit maximal-order basis use the
same translation constants as the original K28 raw model. -/
def etaK : ℤ := K28Cubic.k

/-- Integer constant term in `c1 * eta = alpha^2 - k * alpha + etaD`. -/
def etaD : ℤ :=
  -23784014714756179656335654174030865482583998007328560002

/-- The coefficient of `X` in the minimal polynomial of `eta`. -/
def etaB : ℤ :=
  -716769199257024818225650967991032195887590641450968268435481292171614262123762699

/-- The constant coefficient of the minimal polynomial of `eta`. -/
def etaE : ℤ :=
  614649976825565933708049955958278526362621584238520490726291661485598276563628646397559416973410799816935462660533107361

abbrev alpha : K28Cubic.K := AdjoinRoot.root K28Cubic.hQ

/-- The non-polynomial-order element supplied by the integral-basis certificate. -/
def eta : K28Cubic.K :=
  (alpha ^ 2 - (etaK : K28Cubic.K) * alpha + (etaD : K28Cubic.K)) /
    (K28Cubic.c1 : K28Cubic.K)

/-- A monic integral cubic for `eta`. -/
noncomputable def etaPolyZ : ℤ[X] := X ^ 3 + X ^ 2 + C etaB * X + C etaE

/-- The same cubic over `Q`. -/
noncomputable def etaPolyQ : ℚ[X] :=
  X ^ 3 + X ^ 2 + C (etaB : ℚ) * X + C (etaE : ℚ)

theorem etaPolyZ_monic : etaPolyZ.Monic := by
  simp only [etaPolyZ]
  monicity!

theorem etaPolyZ_natDegree : etaPolyZ.natDegree = 3 := by
  simp only [etaPolyZ]
  compute_degree!

theorem etaPolyQ_eq_map : etaPolyZ.map (algebraMap ℤ ℚ) = etaPolyQ := by
  simp only [etaPolyZ, etaPolyQ, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
  simp

theorem etaPolyQ_monic : etaPolyQ.Monic := by
  rw [← etaPolyQ_eq_map]
  exact etaPolyZ_monic.map _

theorem etaPolyQ_natDegree : etaPolyQ.natDegree = 3 := by
  rw [← etaPolyQ_eq_map, etaPolyZ_monic.natDegree_map, etaPolyZ_natDegree]

theorem etaPolyZ_map23 :
    etaPolyZ.map (Int.castRingHom (ZMod 23)) =
      (X ^ 3 + X ^ 2 - X - C (3 : ZMod 23) : (ZMod 23)[X]) := by
  simp only [etaPolyZ, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
  rw [show Int.castRingHom (ZMod 23) etaB = -1 by
        simp only [etaB]; decide,
      show Int.castRingHom (ZMod 23) etaE = -3 by
        simp only [etaE]; decide]
  simp
  ring

theorem etaPoly23_monic :
    ((X ^ 3 + X ^ 2 - X - C (3 : ZMod 23) : (ZMod 23)[X])).Monic := by
  monicity!

theorem etaPoly23_no_root :
    ∀ x : ZMod 23,
      ¬ (X ^ 3 + X ^ 2 - X - C (3 : ZMod 23) : (ZMod 23)[X]).IsRoot x := by
  intro x hx
  simp only [IsRoot, eval_sub, eval_add, eval_pow, eval_X, eval_C] at hx
  revert hx
  revert x
  decide

theorem etaPoly23_irreducible :
    Irreducible (X ^ 3 + X ^ 2 - X - C (3 : ZMod 23) : (ZMod 23)[X]) := by
  have hd : ((X ^ 3 + X ^ 2 - X - C (3 : ZMod 23) : (ZMod 23)[X])).natDegree = 3 := by
    compute_degree!
  refine (Monic.irreducible_iff_roots_eq_zero_of_degree_le_three etaPoly23_monic ?_ ?_).mpr ?_
  · norm_num [hd]
  · norm_num [hd]
  · rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    rw [mem_roots etaPoly23_monic.ne_zero] at hr
    exact etaPoly23_no_root r hr

theorem etaPolyZ_irreducible : Irreducible etaPolyZ := by
  haveI : (nilradical ℤ).IsPrime := by
    rw [nilradical_eq_zero ℤ]
    exact Ideal.isPrime_bot
  apply Monic.irreducible_of_irreducible_map_of_isPrime_nilradical
    (Int.castRingHom (ZMod 23)) etaPolyZ etaPolyZ_monic
  rw [etaPolyZ_map23]
  exact etaPoly23_irreducible

theorem etaPolyQ_irreducible : Irreducible etaPolyQ := by
  have h := (etaPolyZ_monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
    etaPolyZ_irreducible
  rwa [etaPolyQ_eq_map] at h

/-- Exact clearing-denominators identity, divided out from the original cubic. -/
theorem eta_aeval_polyQ : (aeval eta) etaPolyQ = 0 := by
  have hrel := root_cubic
  have hc : (K28Cubic.c1 : K28Cubic.K) ≠ 0 := by
    norm_num [K28Cubic.c1]
  simp only [etaPolyQ, map_add, map_mul, map_pow, map_C, aeval_X, aeval_C]
  simp only [eta, alpha, etaK, etaD, etaB, etaE, K28Cubic.k, K28Cubic.c1]
  field_simp
  simp only [K28Cubic.cubA, K28Cubic.cubC] at hrel
  push_cast at hrel ⊢
  norm_num at hrel ⊢
  linear_combination
    (alpha ^ 3
      - (10309553525987840512490787747 : K28Cubic.K) * alpha ^ 2
      - (247057437064831184053400070266505379609136485894144000 : K28Cubic.K) * alpha
      + (163751387606598024254626067380387328929715640583664518732918210534499558615568612996 : K28Cubic.K))
      * hrel

theorem isIntegral_eta : IsIntegral ℤ eta := by
  refine ⟨etaPolyZ, etaPolyZ_monic, ?_⟩
  have h : (aeval eta) (etaPolyZ.map (algebraMap ℤ ℚ)) = 0 := by
    rw [etaPolyQ_eq_map]
    exact eta_aeval_polyQ
  rw [aeval_map_algebraMap ℚ] at h
  simpa only [Polynomial.aeval_def] using h

theorem minpoly_eta : minpoly ℚ eta = etaPolyQ := by
  have h := minpoly.eq_of_irreducible etaPolyQ_irreducible eta_aeval_polyQ
  rw [etaPolyQ_monic.leadingCoeff, inv_one, C_1, mul_one] at h
  exact h.symm

theorem eta_isIntegral_rat : IsIntegral ℚ eta := Algebra.IsIntegral.isIntegral eta

theorem eta_generates : Algebra.adjoin ℚ ({eta} : Set K28Cubic.K) = ⊤ := by
  apply Subalgebra.toSubmodule_injective
  apply Submodule.eq_top_of_finrank_eq
  change Module.finrank ℚ (Algebra.adjoin ℚ ({eta} : Set K28Cubic.K)) =
    Module.finrank ℚ K28Cubic.K
  rw [PowerBasis.finrank (Algebra.adjoin.powerBasis eta_isIntegral_rat),
    Algebra.adjoin.powerBasis_dim, minpoly_eta, etaPolyQ_natDegree, K28Cubic.finrank_K]

/-- The power basis generated by the new integral element. -/
noncomputable def etaPB : PowerBasis ℚ K28Cubic.K :=
  PowerBasis.ofAdjoinEqTop eta_isIntegral_rat eta_generates

@[simp] theorem etaPB_gen : etaPB.gen = eta := by
  exact PowerBasis.ofAdjoinEqTop_gen _ _

@[simp] theorem etaPB_dim : etaPB.dim = 3 := by
  rw [etaPB, PowerBasis.ofAdjoinEqTop_dim, minpoly_eta, etaPolyQ_natDegree]

end
end Elkies28.K28MaximalOrder

#print axioms Elkies28.K28MaximalOrder.eta_aeval_polyQ
#print axioms Elkies28.K28MaximalOrder.isIntegral_eta
#print axioms Elkies28.K28MaximalOrder.minpoly_eta
#print axioms Elkies28.K28MaximalOrder.eta_generates
