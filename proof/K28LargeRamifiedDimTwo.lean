import K28ActualFunctionals
import K28LargeRamifiedUpperBound
import ClassCharacterDimTwo

/-!
# The final linear-independence assembly on the actual K28 classes.

The hypotheses of the conditional theorem are precisely the still-to-be-discharged
numerical Kummer certificates.  They are not definitions of the answer: the
conclusion is obtained from the actual localized functionals and the proved
relation `largeRamifiedClass_two_eq_add`.  Once the numerical certificates are
proved, this file is also the place for the unconditional `dim W = 2` theorem.
-/

open scoped NumberField BigOperators Pointwise
open IsDedekindDomain NumberField

namespace Elkies28
namespace LargeRamifiedDimTwo

open LargeRamifiedFactorCover LargeRamifiedUpperBound
open K28ActualFunctionals K28ActualKummerCharacter K28ActualCharacterData ClassRankMatrix
open FactorRingTransport

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

abbrev ModTwoClassGroup :=
  (Additive (ClassGroup (smallPlaces.integer FactorField))) ⧸
    (TwoRankQuotient.twoMap
      (Additive (ClassGroup (smallPlaces.integer FactorField)))).range

/-- Additive Frobenius bits at the three actual large ramified ideals, in the
order `vr = (20650099, P1, P2)`. -/
noncomputable def largeRamifiedFrobeniusBits
    (factorCharacter : ClassGroup FactorIntegers →* Multiplicative (ZMod 2)) : Fin 3 → ZMod 2 :=
  ![Multiplicative.toAdd (factorCharacter (vr 0).classGroupMk),
    Multiplicative.toAdd (factorCharacter (vr 1).classGroupMk),
    Multiplicative.toAdd (factorCharacter (vr 2).classGroupMk)]

/-- The real K28 dimension conclusion from the two actual Kummer functionals.
This conditional formulation keeps every outstanding numerical input visible. -/
theorem finrank_largeRamifiedW_eq_two_of_kummer_certificates
    (heven110 : ∀ v ∉ smallKPlaces,
      Even ((v.valuation K28Cubic.K) chi110Unit.val).log)
    (hsq110 : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) chi110Unit.val))
    (hbits110 : largeRamifiedFrobeniusBits
      (factorCharacter chi110Unit chi110Unit_totallyPositive
        two_notMem_of_notMem_smallKPlaces heven110 hsq110) = ![1, 0, 1])
    (heven101 : ∀ v ∉ smallKPlaces,
      Even ((v.valuation K28Cubic.K) chi101Unit.val).log)
    (hsq101 : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) chi101Unit.val))
    (hbits101 : largeRamifiedFrobeniusBits
      (factorCharacter chi101Unit chi101Unit_totallyPositive
        two_notMem_of_notMem_smallKPlaces heven101 hsq101) = ![1, 1, 0]) :
    Module.finrank (ZMod 2) largeRamifiedW = 2 := by
  let chi := chi101Functional heven101 hsq101
  let psi := chi110Functional heven110 hsq110
  have hc (i : Fin 3) : chi (largeRamifiedClass i) =
      largeRamifiedFrobeniusBits (factorCharacter chi101Unit chi101Unit_totallyPositive
        two_notMem_of_notMem_smallKPlaces heven101 hsq101) i := by
    rw [chi101Functional_largeRamifiedClass]
    fin_cases i <;> rfl
  have hp (i : Fin 3) : psi (largeRamifiedClass i) =
      largeRamifiedFrobeniusBits (factorCharacter chi110Unit chi110Unit_totallyPositive
        two_notMem_of_notMem_smallKPlaces heven110 hsq110) i := by
    rw [chi110Functional_largeRamifiedClass]
    fin_cases i <;> rfl
  have heq := finrank_span_three_eq_two_of_character_evaluations
    (largeRamifiedClass 0) (largeRamifiedClass 1) (largeRamifiedClass 2) chi psi
    largeRamifiedClass_two_eq_add
    (by rw [hc 0, hbits101]; rfl)
    (by rw [hc 1, hbits101]; rfl)
    (by rw [hc 2, hbits101]; rfl)
    (by rw [hp 0, hbits110]; rfl)
    (by rw [hp 1, hbits110]; rfl)
    (by rw [hp 2, hbits110]; rfl)
  have hvec : ![largeRamifiedClass 0, largeRamifiedClass 1, largeRamifiedClass 2] =
      largeRamifiedClass := by
    funext i
    fin_cases i <;> rfl
  rw [hvec] at heq
  exact heq

end LargeRamifiedDimTwo
end Elkies28

#print sig Elkies28.LargeRamifiedDimTwo.largeRamifiedFrobeniusBits
#print axioms Elkies28.LargeRamifiedDimTwo.largeRamifiedFrobeniusBits
#print sig Elkies28.LargeRamifiedDimTwo.finrank_largeRamifiedW_eq_two_of_kummer_certificates
#print axioms Elkies28.LargeRamifiedDimTwo.finrank_largeRamifiedW_eq_two_of_kummer_certificates
