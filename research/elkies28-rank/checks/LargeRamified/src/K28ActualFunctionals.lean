import K28ActualCharacterData
import K28ActualKummerCharacter

open scoped NumberField
open NumberField IsDedekindDomain

namespace Elkies28.K28ActualFunctionals

noncomputable section

open Elkies28.K28ActualCharacterData
open Elkies28.K28ActualKummerCharacter
open Elkies28.LargeRamifiedFactorCover
open Elkies28.FactorRingTransport

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- The first actual recovered Kummer functional.  Only its finite-place
valuation and local-square certificates remain as explicit inputs. -/
def chi110Functional
    (heven : ∀ v ∉ smallKPlaces,
      Even ((v.valuation K28Cubic.K) chi110Unit.val).log)
    (hsq : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) chi110Unit.val)) :
    (Additive (ClassGroup (smallPlaces.integer FactorField)) ⧸
      (TwoRankQuotient.twoMap
        (Additive (ClassGroup (smallPlaces.integer FactorField)))).range) →ₗ[ZMod 2]
      ZMod 2 :=
  kummerFunctional chi110Unit chi110Unit_totallyPositive
    two_notMem_of_notMem_smallKPlaces heven hsq

/-- The second actual recovered Kummer functional, with the same two remaining
finite-place certificate inputs. -/
def chi101Functional
    (heven : ∀ v ∉ smallKPlaces,
      Even ((v.valuation K28Cubic.K) chi101Unit.val).log)
    (hsq : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) chi101Unit.val)) :
    (Additive (ClassGroup (smallPlaces.integer FactorField)) ⧸
      (TwoRankQuotient.twoMap
        (Additive (ClassGroup (smallPlaces.integer FactorField)))).range) →ₗ[ZMod 2]
      ZMod 2 :=
  kummerFunctional chi101Unit chi101Unit_totallyPositive
    two_notMem_of_notMem_smallKPlaces heven hsq

theorem chi110Functional_largeRamifiedClass
    (heven : ∀ v ∉ smallKPlaces,
      Even ((v.valuation K28Cubic.K) chi110Unit.val).log)
    (hsq : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) chi110Unit.val)) (i : Fin 3) :
    chi110Functional heven hsq (largeRamifiedClass i) =
      Multiplicative.toAdd
        ((factorCharacter chi110Unit chi110Unit_totallyPositive
          two_notMem_of_notMem_smallKPlaces heven hsq) (vr i).classGroupMk) :=
  kummerFunctional_largeRamifiedClass chi110Unit chi110Unit_totallyPositive
    two_notMem_of_notMem_smallKPlaces heven hsq i

theorem chi101Functional_largeRamifiedClass
    (heven : ∀ v ∉ smallKPlaces,
      Even ((v.valuation K28Cubic.K) chi101Unit.val).log)
    (hsq : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) chi101Unit.val)) (i : Fin 3) :
    chi101Functional heven hsq (largeRamifiedClass i) =
      Multiplicative.toAdd
        ((factorCharacter chi101Unit chi101Unit_totallyPositive
          two_notMem_of_notMem_smallKPlaces heven hsq) (vr i).classGroupMk) :=
  kummerFunctional_largeRamifiedClass chi101Unit chi101Unit_totallyPositive
    two_notMem_of_notMem_smallKPlaces heven hsq i

#print sig chi110Functional
#print sig chi101Functional
#print sig chi110Functional_largeRamifiedClass
#print sig chi101Functional_largeRamifiedClass
#print axioms chi110Functional
#print axioms chi101Functional
#print axioms chi110Functional_largeRamifiedClass
#print axioms chi101Functional_largeRamifiedClass

end
end Elkies28.K28ActualFunctionals
