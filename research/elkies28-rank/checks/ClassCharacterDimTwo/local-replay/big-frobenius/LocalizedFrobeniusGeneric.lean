import FinalBits

/-! The real localized-`modTwo` functional evaluations and the conditional rank-two assembly.
The remaining Kummer hypotheses are explicit arguments; no certificate is assumed globally. `vr = (Big, P1, P2)`. -/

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
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ) Elkies28.E28Norm.e28Factor
local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ) Elkies28.E28Norm.e28Factor

theorem largeRamifiedFrobeniusBits_chi110Functional (heven : ∀ v ∉ smallKPlaces,
      Even ((v.valuation K28Cubic.K) chi110Unit.val).log)
  (hsq : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) chi110Unit.val)) :
  ∀ i, K28ActualFunctionals.chi110Functional heven hsq (largeRamifiedClass i) = ![1, 0, 1] i := by
  intro i
  have h := congrArg (fun q : Fin 3 → ZMod 2 => q i)
    (largeRamifiedFrobeniusBits_chi110 heven hsq)
  dsimp [largeRamifiedFrobeniusBits] at h
  rw [K28ActualFunctionals.chi110Functional_largeRamifiedClass]
  fin_cases i <;> simpa using h

theorem largeRamifiedFrobeniusBits_chi101Functional (heven : ∀ v ∉ smallKPlaces,
      Even ((v.valuation K28Cubic.K) chi101Unit.val).log)
  (hsq : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) chi101Unit.val)) :
  ∀ i, K28ActualFunctionals.chi101Functional heven hsq (largeRamifiedClass i) = ![1, 1, 0] i := by
  intro i
  have h := congrArg (fun q : Fin 3 → ZMod 2 => q i)
    (largeRamifiedFrobeniusBits_chi101 heven hsq)
  dsimp [largeRamifiedFrobeniusBits] at h
  rw [K28ActualFunctionals.chi101Functional_largeRamifiedClass]
  fin_cases i <;> simpa using h

theorem largeRamifiedW_finrank_eq_two
  (heven110 : ∀ v ∉ smallKPlaces, Even ((v.valuation K28Cubic.K) chi110Unit.val).log)
  (hsq110 : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) chi110Unit.val))
  (heven101 : ∀ v ∉ smallKPlaces, Even ((v.valuation K28Cubic.K) chi101Unit.val).log)
  (hsq101 : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) chi101Unit.val)) :
  Module.finrank (ZMod 2) largeRamifiedW = 2 :=
  finrank_largeRamifiedW_eq_two_of_kummer_certificates heven110 hsq110
    (largeRamifiedFrobeniusBits_chi110 heven110 hsq110) heven101 hsq101
    (largeRamifiedFrobeniusBits_chi101 heven101 hsq101)

#print axioms Elkies28.LargeRamifiedDimTwo.largeRamifiedFrobeniusBits_chi110Functional
#print axioms Elkies28.LargeRamifiedDimTwo.largeRamifiedFrobeniusBits_chi101Functional
#print axioms Elkies28.LargeRamifiedDimTwo.largeRamifiedW_finrank_eq_two

end Elkies28.LargeRamifiedDimTwo
