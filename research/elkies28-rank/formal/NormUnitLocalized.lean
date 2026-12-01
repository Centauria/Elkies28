/-
The localized-class form of the actual norm-restricted factor dimension bound.
The unit-space and norm-image numerical facts are explicit hypotheses, not
silently discharged by this file.
-/
import NormUnitRank

open Polynomial WeierstrassCurve IsDedekindDomain
open SelmerUnitClass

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

/-- With the actual 29-dimensional S-unit square-class space and at least
13 independent norm images, the real norm-restricted factor model is bounded
by 16 plus the LOCALIZED S-integer class 2-rank.  The numerical premises are
not proved here. -/
theorem dimNormSel_le_sixteen_add_localized_class_of_unit_data
    (hU : dimE28UnitSquare = 29)
    (him : 13 ≤ Elkies28.NormUnitClass.dimUnitNormRange
      (factorNormMap ElkiesDescent.e28Normal e28Factor)
      (FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor)) :
    dimNormSel ≤ 16 + classTorsionRank2
      ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).integer
          (AdjoinRoot (e28Factor : Polynomial ℚ))) := by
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
        classTorsionRank2 ((FactorPrimesAbove ElkiesDescent.e28Normal
          (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).integer
            (AdjoinRoot (e28Factor : Polynomial ℚ))) :=
      dimFactorNormSel_le_unit_add_localized_class
    _ ≤ 16 + classTorsionRank2 ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).integer
          (AdjoinRoot (e28Factor : Polynomial ℚ))) :=
      Nat.add_le_add_right hk _

#print axioms Elkies28.E28Norm.dimNormSel_le_sixteen_add_localized_class_of_unit_data

end

end Elkies28.E28Norm
