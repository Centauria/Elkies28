/-
Exact F2-dimension accounting for the norm on S-unit square classes.  The last
section states precisely which numerical inputs yield the candidate constant 16;
those inputs are not proved here.
-/
import FactorUnitDimension

open Polynomial
open WeierstrassCurve IsDedekindDomain
open SelmerUnitClass

namespace Elkies28.NormUnitClass

noncomputable section

variable {B F M : Type*} [CommRing B] [IsDedekindDomain B]
  [Field F] [Algebra B F] [IsFractionRing B F] [CommMonoid M]

/-- Any full square-class group is an F2-vector space. -/
noncomputable def modPowZMod2Module : Module (ZMod 2) (Additive (Units.modPow M 2)) :=
  AddCommGroup.zmodModule (n := 2) (G := Additive (Units.modPow M 2)) (fun x => by
    rw [two_nsmul]
    have hsq : (Additive.toMul x) ^ 2 = 1 :=
      Units.modPow.pow_eq_one (Additive.toMul x)
    simpa only [two_nsmul, ofMul_pow, ofMul_toMul, ofMul_one] using
      congrArg Additive.ofMul hsq)

/-- The norm range is likewise an F2-vector space. -/
noncomputable def unitNormRangeZMod2Module
    (N : Units.modPow F 2 →* Units.modPow M 2) (S : Set (HeightOneSpectrum B)) :
    Module (ZMod 2) (Additive (unitNormClass (F := F) N S).range) :=
  AddCommGroup.zmodModule (n := 2)
    (G := Additive (unitNormClass (F := F) N S).range) (fun x => by
      rw [two_nsmul]
      have hsq : (Additive.toMul x) ^ 2 = 1 :=
        Subtype.ext (Units.modPow.pow_eq_one (m := (Additive.toMul x).1))
      simpa only [two_nsmul, ofMul_pow, ofMul_toMul, ofMul_one] using
        congrArg Additive.ofMul hsq)

/-- F2-dimension of the norm range on S-unit square classes. -/
noncomputable def dimUnitNormRange (N : Units.modPow F 2 →* Units.modPow M 2)
    (S : Set (HeightOneSpectrum B)) : ℕ :=
  letI : Module (ZMod 2) (Additive (unitNormClass (F := F) N S).range) :=
    unitNormRangeZMod2Module N S
  Module.finrank (ZMod 2) (Additive (unitNormClass (F := F) N S).range)

/-- Exact dimension formula for a finite S-unit square-class group. -/
theorem finrank_unitNormClass_eq [IsMulFG Bˣ]
    (N : Units.modPow F 2 →* Units.modPow M 2) (S : Set (HeightOneSpectrum B))
    (hS : S.Finite) :
    letI : Module (ZMod 2) (Additive (UnitSquareClasses (F := F) S)) :=
      unitSquareClassesZMod2Module S
    letI : Module (ZMod 2) (Additive (unitNormClass (F := F) N S).ker) :=
      unitNormKernelZMod2Module N S
    Module.finrank (ZMod 2) (Additive (UnitSquareClasses (F := F) S)) =
      dimUnitNormRange N S + Module.finrank (ZMod 2)
        (Additive (unitNormClass (F := F) N S).ker) := by
  let f := unitNormClass (F := F) N S
  letI : Module (ZMod 2) (Additive (UnitSquareClasses (F := F) S)) :=
    unitSquareClassesZMod2Module S
  letI : Module (ZMod 2) (Additive f.ker) := unitNormKernelZMod2Module N S
  letI : Module (ZMod 2) (Additive f.range) := unitNormRangeZMod2Module N S
  letI : Finite (UnitSquareClasses (F := F) S) := finite_unitSquareClasses S hS
  letI : Finite f.range := Finite.of_surjective f.rangeRestrict
    (MonoidHom.rangeRestrict_surjective f)
  have hcard : Nat.card (UnitSquareClasses (F := F) S) =
      Nat.card f.range * Nat.card f.ker := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker]
    congr 1
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv
  have hU : Nat.card (UnitSquareClasses (F := F) S) =
      2 ^ Module.finrank (ZMod 2) (Additive (UnitSquareClasses (F := F) S)) := by
    calc
      Nat.card (UnitSquareClasses (F := F) S) =
          Nat.card (Additive (UnitSquareClasses (F := F) S)) :=
        Nat.card_congr (Additive.ofMul : UnitSquareClasses (F := F) S ≃
          Additive (UnitSquareClasses (F := F) S))
      _ = 2 ^ Module.finrank (ZMod 2) (Additive (UnitSquareClasses (F := F) S)) := by
        simpa using Module.natCard_eq_pow_finrank (K := ZMod 2)
          (V := Additive (UnitSquareClasses (F := F) S))
  have hR : Nat.card f.range = 2 ^ dimUnitNormRange N S := by
    calc
      Nat.card f.range = Nat.card (Additive f.range) :=
        Nat.card_congr (Additive.ofMul : f.range ≃ Additive f.range)
      _ = 2 ^ dimUnitNormRange N S := by
        simpa [dimUnitNormRange] using Module.natCard_eq_pow_finrank
          (K := ZMod 2) (V := Additive f.range)
  have hK : Nat.card f.ker = 2 ^ Module.finrank (ZMod 2) (Additive f.ker) := by
    calc
      Nat.card f.ker = Nat.card (Additive f.ker) :=
        Nat.card_congr (Additive.ofMul : f.ker ≃ Additive f.ker)
      _ = 2 ^ Module.finrank (ZMod 2) (Additive f.ker) := by
        simpa using Module.natCard_eq_pow_finrank
          (K := ZMod 2) (V := Additive f.ker)
  rw [hU, hR, hK, ← pow_add] at hcard
  exact Nat.pow_right_injective (a := 2) (by norm_num) hcard

end

end Elkies28.NormUnitClass

namespace Elkies28.E28Norm

open Elkies28.NormalFactor NumberField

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

/-- Dimension of the actual Elkies S-unit square-class space. -/
noncomputable def dimE28UnitSquare : ℕ :=
  letI : Module (ZMod 2) (Additive (Elkies28.NormUnitClass.UnitSquareClasses
    (B := ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)
    (F := AdjoinRoot (e28Factor : Polynomial ℚ))
    (FactorPrimesAbove ElkiesDescent.e28Normal
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor))) :=
    Elkies28.NormUnitClass.unitSquareClassesZMod2Module _
  Module.finrank (ZMod 2) (Additive (Elkies28.NormUnitClass.UnitSquareClasses
    (B := ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)
    (F := AdjoinRoot (e28Factor : Polynomial ℚ))
    (FactorPrimesAbove ElkiesDescent.e28Normal
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor)))

/-- **Precise reduction of the constant 16.**  If the actual unit space has
29 dimensions and at least 13 independent norm images, its norm kernel has at
most 16 dimensions.  Neither numerical premise is asserted by this file. -/
theorem dimNormSel_le_sixteen_add_class_of_unit_data
    (hU : dimE28UnitSquare = 29)
    (him : 13 ≤ Elkies28.NormUnitClass.dimUnitNormRange
      (factorNormMap ElkiesDescent.e28Normal e28Factor)
      (FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor)) :
    dimNormSel ≤ 16 + classTorsionRank2
      (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor) := by
  letI : IsMulFG (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)ˣ :=
    NumberField.fg_units_integralClosure ℚ (AdjoinRoot (e28Factor : Polynomial ℚ))
  let T := FactorPrimesAbove ElkiesDescent.e28Normal
    (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor
  letI : Module.IsTorsionFree (𝓞 ℚ)
      (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor) :=
    ElkiesDescent.e28Normal.instIsTorsionFreeRingOfIntegersFactor (𝓞 ℚ) e28Factor
  have hT : T.Finite := HeightOneSpectrum.primesAbove_finite (𝓞 ℚ)
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)
    (ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ))
  have heq := Elkies28.NormUnitClass.finrank_unitNormClass_eq
    (factorNormMap ElkiesDescent.e28Normal e28Factor) T hT
  letI : Module (ZMod 2) (Additive (FactorUnitNormKernel ElkiesDescent.e28Normal
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor)) :=
    Elkies28.NormUnitClass.unitNormKernelZMod2Module
      (factorNormMap ElkiesDescent.e28Normal e28Factor) T
  have hk : dimFactorUnitNormKernel ElkiesDescent.e28Normal
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor ≤ 16 := by
    change Module.finrank (ZMod 2) (Additive
      (FactorUnitNormKernel ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor)) ≤ 16
    letI : Module (ZMod 2) (Additive (Elkies28.NormUnitClass.UnitSquareClasses
      (B := ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)
      (F := AdjoinRoot (e28Factor : Polynomial ℚ)) T)) :=
      Elkies28.NormUnitClass.unitSquareClassesZMod2Module T
    change Module.finrank (ZMod 2) (Additive
      (Elkies28.NormUnitClass.UnitSquareClasses
        (B := ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)
        (F := AdjoinRoot (e28Factor : Polynomial ℚ)) T)) = 29 at hU
    rw [hU] at heq
    change 13 ≤ Elkies28.NormUnitClass.dimUnitNormRange
      (factorNormMap ElkiesDescent.e28Normal e28Factor) T at him
    change Module.finrank (ZMod 2) (Additive
      (Elkies28.NormUnitClass.unitNormClass
        (factorNormMap ElkiesDescent.e28Normal e28Factor) T).ker) ≤ 16
    omega
  calc
    dimNormSel = dimFactorNormSel := dimNormSel_eq_dimFactorNormSel
    _ ≤ dimFactorUnitNormKernel ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor +
        classTorsionRank2
          (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor) :=
      dimFactorNormSel_le_unit_add_class
    _ ≤ 16 + classTorsionRank2
        (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor) :=
      Nat.add_le_add_right hk _

#print axioms Elkies28.NormUnitClass.finrank_unitNormClass_eq
#print axioms Elkies28.E28Norm.dimNormSel_le_sixteen_add_class_of_unit_data

end

end Elkies28.E28Norm
