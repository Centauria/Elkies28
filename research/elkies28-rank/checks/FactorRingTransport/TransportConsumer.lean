import FactorRingTransport

open Polynomial NumberField IsDedekindDomain
open Elkies28.FactorRingTransport

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

-- Independent importing consumer: these checks elaborate against the produced olean.
#check (factorIntegersRingEquiv_K28 :
  FactorIntegers ≃+* 𝓞 K28Cubic.K)
#check (factorClassGroupEquiv_K28 :
  ClassGroup FactorIntegers ≃* ClassGroup (𝓞 K28Cubic.K))
#check (factorHeightOneSpectrumEquiv_K28 :
  HeightOneSpectrum FactorIntegers ≃ HeightOneSpectrum (𝓞 K28Cubic.K))
#check factor_classTorsionRank2_le_twenty_of_payload

#print axioms Elkies28.FactorRingTransport.factorIntegersEquiv
#print axioms Elkies28.FactorRingTransport.factorIntegersRingEquiv_K28
#print axioms Elkies28.FactorRingTransport.coe_factorIntegersRingEquiv_K28
#print axioms Elkies28.FactorRingTransport.factorClassGroupEquiv_K28
#print axioms Elkies28.FactorRingTransport.factorHeightOneSpectrumEquiv_K28
#print axioms Elkies28.FactorRingTransport.classTorsionRank2_eq_twoRank
#print axioms Elkies28.FactorRingTransport.twoRank_eq_of_ringEquiv
#print axioms Elkies28.FactorRingTransport.classTorsionRank2_eq_of_ringEquiv
#print axioms Elkies28.FactorRingTransport.factor_classTorsionRank2_le_twenty_of_payload
