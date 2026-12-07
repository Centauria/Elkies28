import K28LargeRamifiedW

open scoped nonZeroDivisors
open Polynomial NumberField IsDedekindDomain

namespace Elkies28

noncomputable section

variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- Descend a quadratic character of invertible fractional ideals to the ideal class group.
The hypothesis `hPhi` is precisely the principal-ideal compatibility needed for the descent. -/
def classGroupChar
    (Phi : (FractionalIdeal R⁰ K)ˣ →* Multiplicative (ZMod 2))
    (hPhi : (toPrincipalIdeal R K).range ≤ Phi.ker) :
    ClassGroup R →* Multiplicative (ZMod 2) :=
  (QuotientGroup.lift _ Phi hPhi).comp (ClassGroup.equiv K).toMonoidHom

@[simp] lemma classGroupChar_mk
    (Phi : (FractionalIdeal R⁰ K)ˣ →* Multiplicative (ZMod 2))
    (hPhi : (toPrincipalIdeal R K).range ≤ Phi.ker) (I : (FractionalIdeal R⁰ K)ˣ) :
    classGroupChar Phi hPhi (ClassGroup.mk K I) = Phi I := by
  simp [classGroupChar]
  exact congrArg Phi (Units.ext rfl)

/-- The additive `ZMod 2`-functional on class group modulo squares induced by `Phi`. -/
def classGroupFunctional
    (Phi : (FractionalIdeal R⁰ K)ˣ →* Multiplicative (ZMod 2))
    (hPhi : (toPrincipalIdeal R K).range ≤ Phi.ker) :
    ((Additive (ClassGroup R)) ⧸
      (TwoRankQuotient.twoMap (Additive (ClassGroup R))).range) →ₗ[ZMod 2] ZMod 2 :=
  AddMonoidHom.toZModLinearMap 2
    (QuotientAddGroup.lift _ (MonoidHom.toAdditiveLeft (classGroupChar Phi hPhi)) (by
      rintro _ ⟨x, rfl⟩
      change (MonoidHom.toAdditiveLeft (classGroupChar Phi hPhi)) ((2 : ℕ) • x) = 0
      rw [map_nsmul]
      exact ZModModule.char_nsmul_eq_zero 2 _))

@[simp] lemma classGroupFunctional_modTwoQuot
    (Phi : (FractionalIdeal R⁰ K)ˣ →* Multiplicative (ZMod 2))
    (hPhi : (toPrincipalIdeal R K).range ≤ Phi.ker) (c : ClassGroup R) :
    classGroupFunctional Phi hPhi
      (ClassRankMatrix.modTwoQuot (Additive (ClassGroup R)) (Additive.ofMul c)) =
        Multiplicative.toAdd (classGroupChar Phi hPhi c) := rfl

end
end Elkies28

namespace Elkies28.LargeRamifiedFactorCover

noncomputable section

open Elkies28.FactorRingTransport

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- The generic functional specialized to the actual small-localized normalized-factor class group.
No concrete ideal character or principal-ideal compatibility theorem is asserted here. -/
def smallLocalizedFunctional
    (Phi : (FractionalIdeal (smallPlaces.integer FactorField)⁰ FactorField)ˣ →*
      Multiplicative (ZMod 2))
    (hPhi : (toPrincipalIdeal (smallPlaces.integer FactorField) FactorField).range ≤ Phi.ker) :
    ((Additive (ClassGroup (smallPlaces.integer FactorField))) ⧸
      (TwoRankQuotient.twoMap
        (Additive (ClassGroup (smallPlaces.integer FactorField)))).range) →ₗ[ZMod 2] ZMod 2 :=
  Elkies28.classGroupFunctional Phi hPhi

/-- Rewrite evaluation on any of the three real large-ramified quotient classes to the descended
class character applied to the corresponding localized prime class. -/
@[simp] lemma smallLocalizedFunctional_largeRamifiedClass
    (Phi : (FractionalIdeal (smallPlaces.integer FactorField)⁰ FactorField)ˣ →*
      Multiplicative (ZMod 2))
    (hPhi : (toPrincipalIdeal (smallPlaces.integer FactorField) FactorField).range ≤ Phi.ker)
    (i : Fin 3) :
    smallLocalizedFunctional Phi hPhi (largeRamifiedClass i) =
      Multiplicative.toAdd (Elkies28.classGroupChar Phi hPhi
        (ClassGroup.extendedHom FactorIntegers (smallPlaces.integer FactorField)
          (vr i).classGroupMk)) := rfl

end
end Elkies28.LargeRamifiedFactorCover

#print sig Elkies28.classGroupChar
#print sig Elkies28.classGroupChar_mk
#print sig Elkies28.classGroupFunctional
#print sig Elkies28.classGroupFunctional_modTwoQuot
#print sig Elkies28.LargeRamifiedFactorCover.smallLocalizedFunctional
#print sig Elkies28.LargeRamifiedFactorCover.smallLocalizedFunctional_largeRamifiedClass

#print axioms Elkies28.classGroupChar
#print axioms Elkies28.classGroupChar_mk
#print axioms Elkies28.classGroupFunctional
#print axioms Elkies28.classGroupFunctional_modTwoQuot
#print axioms Elkies28.LargeRamifiedFactorCover.smallLocalizedFunctional
#print axioms Elkies28.LargeRamifiedFactorCover.smallLocalizedFunctional_largeRamifiedClass
