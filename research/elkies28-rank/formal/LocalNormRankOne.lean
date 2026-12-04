/-
The one-functional form of the local-condition rank criterion, and its actual
norm-restricted Kummer-image interface for Elkies28.
-/
import NormUnitFullAdapter
import NormBoundary
import Elkies28TwoTorsion

open Module WeierstrassCurve IsDedekindDomain

namespace Elkies28.LocalNorm

/-- A nonzero functional kills a subspace of codimension at least one.  In
particular, if the ambient space has dimension at most 29, the killed subspace
has dimension at most 28. -/
theorem finrank_le_28_of_dim_le_29_of_ne_zero_of_le_ker
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V]
    (U : Submodule (ZMod 2) V) (φ : V →ₗ[ZMod 2] ZMod 2)
    (hφ : φ ≠ 0) (hU : U ≤ φ.ker) (hV : finrank (ZMod 2) V ≤ 29) :
    finrank (ZMod 2) U ≤ 28 := by
  by_contra h
  have hU29 : 29 ≤ finrank (ZMod 2) U := by omega
  have hUV : finrank (ZMod 2) U ≤ finrank (ZMod 2) V := Submodule.finrank_le U
  have htop : U = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  apply hφ
  ext x
  have hx : x ∈ φ.ker := hU (by rw [htop]; trivial)
  exact LinearMap.mem_ker.mp hx

end Elkies28.LocalNorm

namespace Elkies28.E28Norm

open Elkies28.NormalFactor NumberField

noncomputable section

/-- The real Kummer map into the actual norm-restricted candidate space. -/
noncomputable def normMu : ElkiesDescent.e28Normal.Point →+ NormSel :=
  Elkies28.KummerNorm.normRestrictedMu
    (W := ElkiesDescent.e28Normal) (R := 𝓞 ℚ)
    (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))
    (fun _ hv => ElkiesDescent.e28Normal.isIntegralAt_of_notMem_badPrimes (𝓞 ℚ) hv)
    (fun _ hv => ElkiesDescent.e28Normal.valuation_discr_eq_one_of_notMem_badPrimes (𝓞 ℚ) hv)
    (fun x => K28NormForm.cubicX_no_rat_root x)

/-- The F2-module structure on the same actual candidate space used by
`dimNormSel`. -/
noncomputable instance normSelModule : Module (ZMod 2) NormSel :=
  Elkies28.KummerNorm.normRestrictedZMod2Module
    (W := ElkiesDescent.e28Normal) (R := 𝓞 ℚ)
    (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))

/-- The Kummer image, viewed as an F2-subspace of the candidate. -/
noncomputable def kummerImage : Submodule (ZMod 2) NormSel :=
  AddSubgroup.toZModSubmodule 2 (LinearMap.range normMu.toIntLinearMap).toAddSubgroup

end
end Elkies28.E28Norm

namespace Elkies28.E28Norm

open Elkies28.NormalFactor NumberField SelmerUnitClass

noncomputable section

local instance : Fact (Irreducible (e28Factor : Polynomial ℚ)) :=
  ⟨e28Factor.irreducible⟩

local instance : IsDedekindDomain
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor) :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ) e28Factor

local instance : IsFractionRing
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)
    (AdjoinRoot (e28Factor : Polynomial ℚ)) :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ) e28Factor

/-- Variable-change transport of the independently proved trivial rational
2-torsion to the normalized model used by the descent map. -/
theorem e28Normal_no_two_torsion (P : ElkiesDescent.e28Normal.Point)
    (hP : (2 : ℕ) • P = 0) : P = 0 := by
  let e := WeierstrassCurve.Affine.Point.equivVariableChange
    (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ)
    (EllipticCurveRank.WeierstrassCurve.elkies28.toCharNeTwoNF)
  have he : (2 : ℕ) • e P = 0 := by
    rw [← map_nsmul, hP, map_zero]
  have hz : e P = 0 := Elkies28.elk28_no_two_torsion (e P) he
  exact e.injective (by simpa using hz)

/-- The normalized model has no nonzero 2-torsion submodule. -/
theorem torsionBy_two_eq_bot :
    Submodule.torsionBy ℤ ElkiesDescent.e28Normal.Point ((2 : ℕ) : ℤ) = ⊥ := by
  rw [eq_bot_iff]
  intro P hP
  rw [Submodule.mem_bot]
  apply e28Normal_no_two_torsion
  rw [← ofNat_smul_eq_nsmul ℤ 2]
  exact hP

/-- The kernel of the actual bounded Kummer map is exactly the subgroup of
-doubles. -/
theorem normMu_eq_zero_iff (P : ElkiesDescent.e28Normal.Point) :
    normMu P = 0 ↔ ∃ Q : ElkiesDescent.e28Normal.Point, Q + Q = P := by
  exact Elkies28.NormBoundary.ker_normRestrictedMu P

local instance : Module.Finite ℤ ElkiesDescent.e28Normal.Point :=
  Module.Finite.iff_addGroup_fg.mpr
    (WeierstrassCurve.Affine.fg_point_of_numberField
      (W := ElkiesDescent.e28Normal))

local instance (p : ElkiesDescent.e28Normal.f.Factors) :
    Finite (ClassGroup (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) p)) :=
  NumberField.finite_classGroup_integralClosure ℚ (AdjoinRoot (p : Polynomial ℚ))

local instance (p : ElkiesDescent.e28Normal.f.Factors) :
    IsMulFG (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) p)ˣ :=
  NumberField.fg_units_integralClosure ℚ (AdjoinRoot (p : Polynomial ℚ))

local instance : Finite NormSel :=
  Elkies28.KummerNorm.finite_normRestricted
    (W := ElkiesDescent.e28Normal) (R := 𝓞 ℚ)
    (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))
    (ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ))

/-- The kernel statement in the linear-map form used by the quotient/range
isomorphism. -/
theorem ker_normMu_toIntLinearMap :
    LinearMap.ker normMu.toIntLinearMap =
      LinearMap.range (LinearMap.lsmul ℤ ElkiesDescent.e28Normal.Point (2 : ℤ)) := by
  ext P
  change (normMu P = 0) ↔ ∃ Q : ElkiesDescent.e28Normal.Point, (2 : ℤ) • Q = P
  rw [normMu_eq_zero_iff]
  constructor
  · rintro ⟨Q, hQ⟩
    refine ⟨Q, ?_⟩
    rw [ofNat_smul_eq_nsmul ℤ 2 Q, two_nsmul]
    exact hQ
  · rintro ⟨Q, hQ⟩
    refine ⟨Q, ?_⟩
    rw [ofNat_smul_eq_nsmul ℤ 2 Q, two_nsmul] at hQ
    exact hQ

/-- Exact cardinality of the Kummer image: since `E[2](ℚ)=0`, it is `2^rank`,
with no torsion factor. -/
theorem natCard_kummerImage :
    Nat.card kummerImage = 2 ^ Module.finrank ℤ ElkiesDescent.e28Normal.Point := by
  let φ := normMu.toIntLinearMap
  have hker : LinearMap.ker φ =
      LinearMap.range (LinearMap.lsmul ℤ ElkiesDescent.e28Normal.Point (2 : ℤ)) :=
    ker_normMu_toIntLinearMap
  have hker' : (LinearMap.lsmul ℤ ElkiesDescent.e28Normal.Point (2 : ℤ)).range.toAddSubgroup =
      (LinearMap.ker φ).toAddSubgroup :=
    congrArg (fun H : Submodule ℤ ElkiesDescent.e28Normal.Point => H.toAddSubgroup) hker.symm
  let e : ModN ElkiesDescent.e28Normal.Point 2 ≃+ (LinearMap.range φ) :=
    (QuotientAddGroup.quotientAddEquivOfEq hker').trans φ.quotKerEquivRange.toAddEquiv
  calc
    Nat.card kummerImage = Nat.card (LinearMap.range φ) := rfl
    _ = Nat.card (ModN ElkiesDescent.e28Normal.Point 2) :=
      Nat.card_congr e.toEquiv.symm
    _ = 2 ^ Module.finrank ℤ ElkiesDescent.e28Normal.Point *
        Nat.card (Submodule.torsionBy ℤ ElkiesDescent.e28Normal.Point ((2 : ℕ) : ℤ)) :=
      ModN.natCard_modN
    _ = 2 ^ Module.finrank ℤ ElkiesDescent.e28Normal.Point := by
      rw [torsionBy_two_eq_bot]
      simp

/-- The actual global Kummer image has F2-dimension exactly equal to the
Mordell--Weil rank. -/
theorem finrank_kummerImage :
    finrank (ZMod 2) kummerImage = Module.finrank ℤ ElkiesDescent.e28Normal.Point := by
  have hc := natCard_kummerImage
  have hk : Nat.card kummerImage = 2 ^ finrank (ZMod 2) kummerImage := by
    simpa using Module.natCard_eq_pow_finrank (K := ZMod 2) (V := kummerImage)
  rw [hk] at hc
  exact Nat.pow_right_injective (a := 2) (by norm_num) hc

/-- **Actual rank-one closing criterion.**  One nonzero F2-functional on the
real candidate space which kills every Kummer image reduces a 29-dimensional
ambient estimate to the rank upper bound 28.  No lower bound is used here. -/
theorem rank_elkies28_le_28_of_dimNormSel_le_29_of_kummer_kill
    (hV : dimNormSel ≤ 29) (φ : NormSel →ₗ[ZMod 2] ZMod 2)
    (hφ : φ ≠ 0) (hkill : ∀ P, φ (normMu P) = 0) :
    Module.finrank ℤ (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point ≤ 28 := by
  have hV' : finrank (ZMod 2) NormSel ≤ 29 := hV
  have hle : kummerImage ≤ φ.ker := by
    intro x hx
    change x ∈ LinearMap.range normMu.toIntLinearMap at hx
    rcases hx with ⟨P, rfl⟩
    exact LinearMap.mem_ker.mpr (hkill P)
  have hn : Module.finrank ℤ ElkiesDescent.e28Normal.Point ≤ 28 := by
    rw [← finrank_kummerImage]
    exact Elkies28.LocalNorm.finrank_le_28_of_dim_le_29_of_ne_zero_of_le_ker
      kummerImage φ hφ hle hV'
  have heq : Module.finrank ℤ (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point =
      Module.finrank ℤ ElkiesDescent.e28Normal.Point :=
    (WeierstrassCurve.Affine.Point.equivVariableChange
      (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ)
      EllipticCurveRank.WeierstrassCurve.elkies28.toCharNeTwoNF).toIntLinearEquiv.finrank_eq.symm
  exact heq.trans_le hn

/-- With the existing norm/unit calculation, the weaker localized-class bound
13 gives the required ambient estimate 29.  The additional input is precisely
one actual nonzero Kummer-killing functional. -/
theorem rank_elkies28_le_28_of_26_places_and_localized_class13_of_kummer_kill
    (hcard : (FactorPrimesAbove ElkiesDescent.e28Normal
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).ncard = 26)
    (hg : classTorsionRank2
      ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).integer
          (AdjoinRoot (e28Factor : Polynomial ℚ))) ≤ 13)
    (φ : NormSel →ₗ[ZMod 2] ZMod 2)
    (hφ : φ ≠ 0) (hkill : ∀ P, φ (normMu P) = 0) :
    Module.finrank ℤ (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point ≤ 28 := by
  apply rank_elkies28_le_28_of_dimNormSel_le_29_of_kummer_kill _ φ hφ hkill
  have hd := dimNormSel_le_sixteen_add_localized_class_of_26_places hcard
  omega

/-- Equality form with the lower bound left as an explicit argument. -/
theorem rank_elkies28_eq_28_of_26_places_and_localized_class13_of_kummer_kill
    (hcard : (FactorPrimesAbove ElkiesDescent.e28Normal
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).ncard = 26)
    (hg : classTorsionRank2
      ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).integer
          (AdjoinRoot (e28Factor : Polynomial ℚ))) ≤ 13)
    (φ : NormSel →ₗ[ZMod 2] ZMod 2)
    (hφ : φ ≠ 0) (hkill : ∀ P, φ (normMu P) = 0)
    (hlower : 28 ≤ Module.finrank ℤ
      (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point) :
    Module.finrank ℤ (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point = 28 :=
  le_antisymm
    (rank_elkies28_le_28_of_26_places_and_localized_class13_of_kummer_kill
      hcard hg φ hφ hkill) hlower

#print axioms Elkies28.LocalNorm.finrank_le_28_of_dim_le_29_of_ne_zero_of_le_ker
#print axioms Elkies28.E28Norm.e28Normal_no_two_torsion
#print axioms Elkies28.E28Norm.torsionBy_two_eq_bot
#print axioms Elkies28.E28Norm.normMu_eq_zero_iff
#print axioms Elkies28.E28Norm.natCard_kummerImage
#print axioms Elkies28.E28Norm.finrank_kummerImage
#print axioms Elkies28.E28Norm.rank_elkies28_le_28_of_dimNormSel_le_29_of_kummer_kill
#print axioms Elkies28.E28Norm.rank_elkies28_le_28_of_26_places_and_localized_class13_of_kummer_kill
#print axioms Elkies28.E28Norm.rank_elkies28_eq_28_of_26_places_and_localized_class13_of_kummer_kill

end
end Elkies28.E28Norm
