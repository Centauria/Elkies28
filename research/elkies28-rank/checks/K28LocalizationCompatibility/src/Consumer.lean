import K28LocalizationCompatibility

open Polynomial NumberField IsDedekindDomain
open scoped nonZeroDivisors
open Elkies28.FactorRingTransport
open Elkies28.K28SmallResidueTwo
open Elkies28.K28SmallResidueTwo.Factor

namespace Elkies28.K28SmallLocalization

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : Module.IsTorsionFree (𝓞 ℚ) FactorIntegers :=
  ElkiesDescent.e28Normal.instIsTorsionFreeRingOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

#check @integerExtension_comp_extendedHom
#check @integerExtension_extendedHom
#check @extendedHom_cast_of_set_eq
#check @redundantPrimeClassGroupEquiv_extendedHom
#check @smallResidueSixClassGroupEquiv_extendedHom
#check @smallResidueSixClassGroupEquiv_comp_extendedHom
#check @withoutResidueTwoClassGroupEquiv_extendedHom
#check @withoutResidueTwoClassGroupEquiv_extendedHom_original
#check @smallBadPlaces_withoutResidueTwoClassGroupEquiv_extendedHom
#check @smallBadPlaces_withoutResidueTwoClassGroupEquiv_extendedHom_original

/- Check instantiation on an arbitrary literal normalized-factor prime class;
this introduces no declaration or extra hypothesis. -/
#check fun (v : HeightOneSpectrum FactorIntegers) ↦
  smallBadPlaces_withoutResidueTwoClassGroupEquiv_extendedHom_original v.classGroupMk

#print axioms integerExtension_comp_extendedHom
#print axioms integerExtension_extendedHom
#print axioms extendedHom_cast_of_set_eq
#print axioms redundantPrimeClassGroupEquiv_extendedHom
#print axioms smallResidueSixClassGroupEquiv_extendedHom
#print axioms smallResidueSixClassGroupEquiv_comp_extendedHom
#print axioms withoutResidueTwoClassGroupEquiv_extendedHom
#print axioms withoutResidueTwoClassGroupEquiv_extendedHom_original
#print axioms smallBadPlaces_withoutResidueTwoClassGroupEquiv_extendedHom
#print axioms smallBadPlaces_withoutResidueTwoClassGroupEquiv_extendedHom_original

end Elkies28.K28SmallLocalization
