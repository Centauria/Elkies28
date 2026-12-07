import ConductorDiscr

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.IntermediatePrimes

noncomputable section

open Elkies28.K28PrimeThree

def deltaU : ℤ := 28726466206751
def deltaV : ℤ := 16167499087998
def deltaB : ℤ := -1114472961575854947295269276311470353946082
def deltaA : ℤ := 310512495520912546005841277893131876111513812669920995845843572691359596740191106346
def deltaC : ℤ := -25456394134274919537573492454230228076376500486824924312982520162986041456394418592780004607944612123051664380783411984561140

/-- An explicitly certified element of the K28 maximal order, written in the
original root coordinate. -/
def deltaK : K28Cubic.K :=
  ((AdjoinRoot.root K28Cubic.hQ) ^ 2 + (deltaU : K28Cubic.K) *
    AdjoinRoot.root K28Cubic.hQ + (deltaV : K28Cubic.K)) /
    (K28Cubic.c1 : K28Cubic.K)

/-- Its monic integral cubic, with coefficients independently checkable by
  the displayed root identity. -/
noncomputable def deltaPoly : ℤ[X] :=
  X ^ 3 + C deltaB * X ^ 2 + C deltaA * X + C deltaC

 theorem deltaPoly_monic : deltaPoly.Monic := by
  simp only [deltaPoly, deltaB, deltaA, deltaC]; monicity!

 theorem deltaK_cubic : deltaK ^ 3 + (deltaB : K28Cubic.K) * deltaK ^ 2 +
    (deltaA : K28Cubic.K) * deltaK + (deltaC : K28Cubic.K) = 0 := by
  have hc1 : (K28Cubic.c1 : K28Cubic.K) ≠ 0 := by
    norm_num [K28Cubic.c1]
  unfold deltaK
  field_simp
  have hr := root_cubic
  norm_num [K28Cubic.cubA, K28Cubic.cubC] at hr
  norm_num [deltaU, deltaV, deltaB, deltaA, deltaC, K28Cubic.c1,
    K28Cubic.cubA, K28Cubic.cubC]
  linear_combination
    ((AdjoinRoot.root K28Cubic.hQ) ^ 3 + 86179398620253 *
      (AdjoinRoot.root K28Cubic.hQ) ^ 2 -
      35676022072134269484503481258570668641693143439395328000 *
        AdjoinRoot.root K28Cubic.hQ +
      81734190921552886779517223304858631086852654695679962229532383433484660435472612996) *
      hr

 theorem eval_deltaPoly : Polynomial.eval₂ (algebraMap ℤ K28Cubic.K) deltaK deltaPoly = 0 := by
  simp only [deltaPoly, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  change deltaK ^ 3 + (deltaB : K28Cubic.K) * deltaK ^ 2 +
    (deltaA : K28Cubic.K) * deltaK + (deltaC : K28Cubic.K) = 0
  exact deltaK_cubic

 theorem isIntegral_deltaK : IsIntegral ℤ deltaK :=
  ⟨deltaPoly, deltaPoly_monic, eval_deltaPoly⟩

/-- The replacement element as a genuine element of the maximal order. -/
def delta : 𝓞 K28Cubic.K := ⟨deltaK, isIntegral_deltaK⟩

@[simp] theorem delta_coe : (delta : K28Cubic.K) = deltaK := rfl

 theorem deltaPoly_map23 :
    deltaPoly.map (Int.castRingHom (ZMod 23)) =
      (X ^ 3 + C (15 : ZMod 23) * X ^ 2 + C (9 : ZMod 23) * X +
        C (8 : ZMod 23) : (ZMod 23)[X]) := by
  simp only [deltaPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 23) deltaB = 15 from by decide,
    show Int.castRingHom (ZMod 23) deltaA = 9 from by decide,
    show Int.castRingHom (ZMod 23) deltaC = 8 from by decide]

 theorem delta23_monic : ((X ^ 3 + C (15 : ZMod 23) * X ^ 2 +
    C (9 : ZMod 23) * X + C (8 : ZMod 23) : (ZMod 23)[X])).Monic := by
  monicity!

 theorem delta23_no_root :
    ∀ x : ZMod 23, ¬ (X ^ 3 + C (15 : ZMod 23) * X ^ 2 +
      C (9 : ZMod 23) * X + C (8 : ZMod 23) : (ZMod 23)[X]).IsRoot x := by
  intro x hx
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
  revert hx
  revert x
  decide

 theorem delta23_irreducible : Irreducible (deltaPoly.map (Int.castRingHom (ZMod 23))) := by
  rw [deltaPoly_map23]
  have hd : ((X ^ 3 + C (15 : ZMod 23) * X ^ 2 + C (9 : ZMod 23) * X +
      C (8 : ZMod 23) : (ZMod 23)[X])).natDegree = 3 := by compute_degree!
  refine (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    delta23_monic ?_ ?_).mpr ?_
  · norm_num [hd]
  · norm_num [hd]
  · rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    rw [mem_roots delta23_monic.ne_zero] at hr
    exact delta23_no_root r hr

 theorem deltaPoly_irreducible_int : Irreducible deltaPoly := by
  have hnil : (nilradical ℤ).IsPrime := by
    rw [nilradical_eq_zero ℤ]
    exact Ideal.isPrime_bot
  letI := hnil
  exact Polynomial.Monic.irreducible_of_irreducible_map_of_isPrime_nilradical
    (Int.castRingHom (ZMod 23)) deltaPoly deltaPoly_monic delta23_irreducible

/-- The replacement cubic over `ℚ`. -/
noncomputable def deltaPolyQ : ℚ[X] := deltaPoly.map (algebraMap ℤ ℚ)

 theorem deltaPolyQ_monic : deltaPolyQ.Monic := deltaPoly_monic.map _

 theorem deltaPolyQ_irreducible : Irreducible deltaPolyQ :=
  (deltaPoly_monic.irreducible_iff_irreducible_map_fraction_map).mp
    deltaPoly_irreducible_int

 theorem aeval_deltaPolyQ : aeval deltaK deltaPolyQ = 0 := by
  rw [deltaPolyQ]
  exact (aeval_map_algebraMap ℚ deltaK deltaPoly).trans eval_deltaPoly

 theorem minpoly_deltaK : minpoly ℚ deltaK = deltaPolyQ :=
  (minpoly.eq_of_irreducible_of_monic deltaPolyQ_irreducible aeval_deltaPolyQ
    deltaPolyQ_monic).symm

 theorem deltaPolyQ_natDegree : deltaPolyQ.natDegree = 3 := by
  rw [deltaPolyQ, deltaPoly_monic.natDegree_map]
  simp only [deltaPoly, deltaB, deltaA, deltaC]
  compute_degree!

 theorem delta_generates : Algebra.adjoin ℚ {deltaK} = ⊤ := by
  rw [← Algebra.toSubmodule_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  rw [Subalgebra.finrank_toSubmodule]
  let pb := Algebra.adjoin.powerBasis (K := ℚ) (x := deltaK) isIntegral_deltaK.tower_top
  rw [pb.finrank, Algebra.adjoin.powerBasis_dim, minpoly_deltaK,
    deltaPolyQ_natDegree, K28Cubic.finrank_K]

 theorem minpoly_delta : minpoly ℤ delta = deltaPoly := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions ℚ K28Cubic.K delta.isIntegral]
  change minpoly ℚ deltaK = deltaPolyQ
  exact minpoly_deltaK

end
end Elkies28.IntermediatePrimes
