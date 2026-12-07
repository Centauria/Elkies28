import K28LargeRamifiedDimTwo
import RepeatedPrimeTotals

/-!
Concrete χ110/χ101 Frobenius evaluations on the three real ramified primes.
`vr` is ordered (Big, P1, P2), matching repeated-prime data and runtime Frobenius.
-/

open scoped NumberField BigOperators Pointwise
open IsDedekindDomain NumberField

noncomputable section

open Elkies28 LargeRamifiedFactorCover
open Elkies28.K28ActualKummerCharacter Elkies28.K28ActualCharacterData
open Elkies28.FactorRingTransport

namespace Elkies28.LargeRamifiedDimTwo

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : Algebra K28Cubic.K New.Ω := (New.Ω.fieldEmb K28Cubic.K).toAlgebra

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- Character values of χ110 on the real ramified ideals. -/
theorem largeRamifiedFrobeniusBits_chi110 (heven : ∀ v ∉ smallKPlaces,
      Even ((v.valuation K28Cubic.K) chi110Unit.val).log)
    (hsq : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) chi110Unit.val)) :
    largeRamifiedFrobeniusBits (factorCharacter chi110Unit chi110Unit_totallyPositive
      two_notMem_of_notMem_smallKPlaces heven hsq) = ![1, 0, 1] := by
  funext i
  fin_cases i <;>
    simp [largeRamifiedFrobeniusBits, vr, factorCharacter_apply_ofK28,
      Elkies28.BigFrobenius.ordinaryCharacter_chi110_big_eq_one,
      Elkies28.BigFrobenius.ordinaryCharacter_chi110_p1_eq_zero,
      Elkies28.BigFrobenius.ordinaryCharacter_chi110_p2_eq_one]

/-- Runtime χ101 vector on the same real ramified ideals. -/
theorem largeRamifiedFrobeniusBits_chi101 (heven : ∀ v ∉ smallKPlaces,
      Even ((v.valuation K28Cubic.K) chi101Unit.val).log)
    (hsq : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) chi101Unit.val)) :
    largeRamifiedFrobeniusBits (factorCharacter chi101Unit chi101Unit_totallyPositive
      two_notMem_of_notMem_smallKPlaces heven hsq) = ![1, 1, 0] := by
  funext i
  fin_cases i <;>
    simp [largeRamifiedFrobeniusBits, vr, factorCharacter_apply_ofK28,
      Elkies28.BigFrobenius.ordinaryCharacter_chi101_big_eq_one,
      Elkies28.BigFrobenius.ordinaryCharacter_chi101_p1_eq_one,
      Elkies28.BigFrobenius.ordinaryCharacter_chi101_p2_eq_zero]

end Elkies28.LargeRamifiedDimTwo

#print axioms Elkies28.LargeRamifiedDimTwo.largeRamifiedFrobeniusBits_chi110
#print axioms Elkies28.LargeRamifiedDimTwo.largeRamifiedFrobeniusBits_chi101
