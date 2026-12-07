import K28SmallRationalEnumeration

open Polynomial NumberField IsDedekindDomain
namespace Elkies28.K28Evenness

open Elkies28.FactorRingTransport
open Elkies28.K28ActualKummerCharacter
open Elkies28.K28RepeatedLiteral
open Elkies28.K28SmallRamifiedScout

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsDomain FactorIntegers := IsDedekindDomain.toIsDomain

local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

end Elkies28.K28Evenness
