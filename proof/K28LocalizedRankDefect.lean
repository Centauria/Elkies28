import K28LocalizedSmallEndpoint
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Elkies28.K28LocalizedRankDefect
noncomputable section
open scoped NumberField
open Elkies28.NormalFactor Elkies28.LargeRamifiedFactorCover Elkies28.FactorRingTransport
open Elkies28.K28LocalizedDimensionBridge
open Elkies28.RealSignClosure SelmerUnitClass WeierstrassCurve
set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩
local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor
local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor
local instance : Finite (ClassGroup FactorIntegers) :=
  Finite.of_equiv _ factorClassGroupEquiv_K28.toEquiv.symm

/-- A nonzero real Kummer-killing functional reduces the norm-Selmer bound by
exactly one, uniformly in the localized class-rank defect. -/
theorem rank_le_fifteen_add_class (d : ℕ)
    (hg : classTorsionRank2 (fullPlaces.integer FactorField) ≤ 13 + d) :
    Module.finrank ℤ
      (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point ≤ 28 + d := by
  letI (p : ElkiesDescent.e28Normal.f.Factors) :
      Finite (ClassGroup (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) p)) :=
    NumberField.finite_classGroup_integralClosure ℚ (AdjoinRoot (p : Polynomial ℚ))
  letI (p : ElkiesDescent.e28Normal.f.Factors) :
      IsMulFG (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) p)ˣ :=
    NumberField.fg_units_integralClosure ℚ (AdjoinRoot (p : Polynomial ℚ))
  letI : Finite Elkies28.E28Norm.NormSel :=
    Elkies28.KummerNorm.finite_normRestricted
      (W := ElkiesDescent.e28Normal) (R := 𝓞 ℚ)
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))
      (ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ))
  obtain ⟨φ, hφ, hkill⟩ := exists_pairSignFunctional_killing_normMu
  have heq : Module.finrank ℤ
      (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point =
      Module.finrank ℤ ElkiesDescent.e28Normal.Point :=
    (WeierstrassCurve.Affine.Point.equivVariableChange
      (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ)
      EllipticCurveRank.WeierstrassCurve.elkies28.toCharNeTwoNF).toIntLinearEquiv.finrank_eq.symm
  rw [heq, ← Elkies28.E28Norm.finrank_kummerImage]
  have hk : Elkies28.E28Norm.kummerImage ≤ LinearMap.ker φ := by
    intro x hx
    change x ∈ LinearMap.range Elkies28.E28Norm.normMu.toIntLinearMap at hx
    obtain ⟨P, rfl⟩ := hx
    exact LinearMap.mem_ker.mpr (hkill P)
  letI : Module.Finite (ZMod 2) (LinearMap.ker φ) := inferInstance
  letI : FiniteDimensional (ZMod 2) (LinearMap.ker φ) := inferInstance
  have hkdim : Module.finrank (ZMod 2) Elkies28.E28Norm.kummerImage ≤
      Module.finrank (ZMod 2) (LinearMap.ker φ) := Submodule.finrank_mono hk
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero hφ
  have hd := Elkies28.E28Norm.dimNormSel_le_sixteen_add_localized_class_of_26_places
    Elkies28.BadPrimeFibreSum.Elkies28.PrimeAbove26.ncard_primesAbove_eq_26
  change Elkies28.E28Norm.dimNormSel ≤
    16 + classTorsionRank2
      ((Elkies28.NormalFactor.FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) Elkies28.E28Norm.e28Factor).integer
          (AdjoinRoot (Elkies28.E28Norm.e28Factor : Polynomial ℚ))) at hd
  change Module.finrank (ZMod 2) Elkies28.E28Norm.NormSel ≤
    16 + classTorsionRank2 (fullPlaces.integer FactorField) at hd
  have hbound : Module.finrank (ZMod 2) (LinearMap.ker φ) ≤ 28 + d := by omega
  exact hkdim.trans hbound

/-- The two-dimensional large-ramified kernel transfers a small-localized class
rank defect `d` to the exact upper bound `28 + d` for the Elkies rank. -/
theorem rank_elkies28_le_twenty_eight_add_defect_of_small_class
    (d : ℕ)
    (hg : SelmerUnitClass.classTorsionRank2
      (Elkies28.LargeRamifiedFactorCover.smallPlaces.integer
        Elkies28.FactorRingTransport.FactorField) ≤ 15 + d) :
    Module.finrank ℤ
      (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point ≤ 28 + d := by
  have hd := finrank_V_add_two_eq_finrank_V0
  letI : Fintype (Additive (ClassGroup (smallPlaces.integer FactorField))) := Fintype.ofFinite _
  letI : Fintype (Additive (ClassGroup (fullPlaces.integer FactorField))) := Fintype.ofFinite _
  rw [TwoRankQuotient.finrank_quotient_range_eq_twoRank,
    TwoRankQuotient.finrank_quotient_range_eq_twoRank] at hd
  change ClassCount.twoRank (Additive (ClassGroup (fullPlaces.integer FactorField))) + 2 =
    ClassCount.twoRank (Additive (ClassGroup (smallPlaces.integer FactorField))) at hd
  apply rank_le_fifteen_add_class d
  have heq : classTorsionRank2 (fullPlaces.integer FactorField) + 2 =
      classTorsionRank2 (smallPlaces.integer FactorField) := hd
  change classTorsionRank2 (fullPlaces.integer FactorField) ≤ 13 + d
  omega

/-- The zero-defect case combines the upper bound with the existing lower bound. -/
theorem rank_elkies28_eq_twenty_eight_of_small_class15
    (hg : SelmerUnitClass.classTorsionRank2
      (Elkies28.LargeRamifiedFactorCover.smallPlaces.integer
        Elkies28.FactorRingTransport.FactorField) ≤ 15) :
    Module.finrank ℤ
      (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point = 28 :=
  Elkies28.K28LocalizedSmallEndpoint.rank_elkies28_of_small_class15 hg

#print sig Elkies28.K28LocalizedRankDefect.rank_elkies28_le_twenty_eight_add_defect_of_small_class
#print axioms Elkies28.K28LocalizedRankDefect.rank_le_fifteen_add_class
#print axioms Elkies28.K28LocalizedRankDefect.rank_elkies28_le_twenty_eight_add_defect_of_small_class
#print axioms Elkies28.K28LocalizedRankDefect.rank_elkies28_eq_twenty_eight_of_small_class15
assert_axioms_only Elkies28.K28LocalizedRankDefect.rank_le_fifteen_add_class
assert_axioms_only Elkies28.K28LocalizedRankDefect.rank_elkies28_le_twenty_eight_add_defect_of_small_class
assert_axioms_only Elkies28.K28LocalizedRankDefect.rank_elkies28_eq_twenty_eight_of_small_class15

end
end Elkies28.K28LocalizedRankDefect
