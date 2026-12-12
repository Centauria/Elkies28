import K28LocalizedMod2Characters
import K28LocalizedDimensionBridge
import K28OrdinaryPresentation
import K28SmallS0Bridge
import K28SmallResidueFactor
import K28RawLookup

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000

/-!
# Ordinary retained primes as genuine small-localized classes

The definitions are transported to the actual normalized-factor integers; no
identification is inferred from a numerical equal-prime test.  Membership in
`smallPlaces` makes the associated extended ideal the unit ideal.
-/

open Polynomial NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace Elkies28.K28LocalizedPrimeTransport
open Elkies28.K28SmallResidueTwo

open Elkies28.FactorRingTransport
open Elkies28.K28OrdinaryPresentation
open Elkies28.LargeRamifiedFactorCover
open Elkies28.K28SmallLocalization
open Elkies28.ClassRankMatrix
open Elkies28.K28LocalizedDimensionBridge

noncomputable section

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

/-- The source class at the literal transported retained prime. -/
noncomputable def ordinarySmallClass (j : Fin 92638) :
    Additive (ClassGroup (smallPlaces.integer FactorField)) :=
  Additive.ofMul ((ClassGroup.extendedHom FactorIntegers
    (smallPlaces.integer FactorField))
      (factorHeightOneSpectrumEquiv_K28.symm (ordinaryPrime j)).classGroupMk)

/-- The ordinary map is precisely extending the transported prime ideal. -/
theorem ordinaryToSmall_eq_extendedHom_transport (j : Fin 92638) :
    ((ClassGroup.extendedHom FactorIntegers (smallPlaces.integer FactorField)).toAdditive.comp
      factorClassGroupEquiv_K28.symm.toAdditive) (ordinaryClass j) = ordinarySmallClass j := by
  change Additive.ofMul (ClassGroup.extendedHom FactorIntegers
    (smallPlaces.integer FactorField)
      (factorClassGroupEquiv_K28.symm (ordinaryPrime j).classGroupMk)) = _
  have hc : factorClassGroupEquiv_K28.symm (ordinaryPrime j).classGroupMk =
      ((HeightOneSpectrum.equivOfRingEquiv factorIntegersRingEquiv_K28).symm
        (ordinaryPrime j)).classGroupMk := by
    apply factorClassGroupEquiv_K28.injective
    rw [Factor.factorClassGroupEquiv_transport (ordinaryPrime j),
      MulEquiv.apply_symm_apply]
  rw [hc]
  rfl

/-- Literal evaluation on the actual square-class quotient. -/
noncomputable def ordinarySmallEvaluation (j : Fin 92638) : V0 :=
  modTwoQuot _ (ordinarySmallClass j)

/-- The two prime evaluation APIs and their underlying quotient spaces are
literally the same construction. -/
theorem localizedModTwo_eq_ordinarySmallEvaluation (j : Fin 92638) :
    Elkies28.K28LocalizedMod2Characters.localizedModTwo j =
      ordinarySmallEvaluation j := by
  change ClassRankMatrix.modTwoQuot _ (((ClassGroup.extendedHom FactorIntegers
      (smallPlaces.integer FactorField)).toAdditive.comp
        factorClassGroupEquiv_K28.symm.toAdditive) (ordinaryClass j)) = _
  change _ = ClassRankMatrix.modTwoQuot _ (ordinarySmallClass j)
  rw [ordinaryToSmall_eq_extendedHom_transport]



/- The generic proofs below do not require a raw-index test. -/

/-- Membership in `smallPlaces` makes a prime's extended ideal the unit ideal. -/
theorem classGroupMk_extendedHom_small (v : HeightOneSpectrum FactorIntegers)
    (hv : v ∈ smallPlaces) :
    (ClassGroup.extendedHom FactorIntegers (smallPlaces.integer FactorField))
      v.classGroupMk = 1 := by
  have h := IsDedekindDomain.SInteger.closure_le_ker_extendedHom FactorField smallPlaces
    (Subgroup.subset_closure ⟨_, hv, rfl⟩)
  exact (MonoidHom.mem_ker).mp h

theorem ordinarySmallClass_eq_zero_of_mem (j : Fin 92638)
    (h : factorHeightOneSpectrumEquiv_K28.symm (ordinaryPrime j) ∈ smallPlaces) :
    ordinarySmallClass j = 0 := by
  rw [ordinarySmallClass, classGroupMk_extendedHom_small _ h]
  rfl

theorem ordinarySmallEvaluation_eq_zero_of_mem (j : Fin 92638)
    (h : factorHeightOneSpectrumEquiv_K28.symm (ordinaryPrime j) ∈ smallPlaces) :
    ordinarySmallEvaluation j = 0 := by
  rw [ordinarySmallEvaluation, ordinarySmallClass_eq_zero_of_mem j h]
  change modTwoQuot _ (0 : Additive (ClassGroup (smallPlaces.integer FactorField))) = 0
  simpa [modTwoQuot_apply] using
    (QuotientAddGroup.eq_zero_iff.mpr (TwoRankQuotient.twoMap
      (Additive (ClassGroup (smallPlaces.integer FactorField)))).range.zero_mem)

theorem characterEvaluation_eq_zero_of_mem (chi : Module.Dual (ZMod 2) V0) (j : Fin 92638)
    (h : factorHeightOneSpectrumEquiv_K28.symm (ordinaryPrime j) ∈ smallPlaces) :
    chi (ordinarySmallEvaluation j) = 0 :=
  by rw [ordinarySmallEvaluation_eq_zero_of_mem j h, map_zero]

#print axioms Elkies28.K28LocalizedPrimeTransport.ordinaryToSmall_eq_extendedHom_transport
#print axioms Elkies28.K28LocalizedPrimeTransport.classGroupMk_extendedHom_small
#print axioms Elkies28.K28LocalizedPrimeTransport.ordinarySmallClass_eq_zero_of_mem
#print axioms Elkies28.K28LocalizedPrimeTransport.ordinarySmallEvaluation_eq_zero_of_mem
#print axioms Elkies28.K28LocalizedPrimeTransport.characterEvaluation_eq_zero_of_mem

theorem ordinarySmallEvaluation_eq_zero_iff_localized (j : Fin 92638)
    (h : factorHeightOneSpectrumEquiv_K28.symm (ordinaryPrime j) ∈ smallPlaces) :
    Elkies28.K28LocalizedMod2Characters.localizedModTwo j = 0 := by
  rw [localizedModTwo_eq_ordinarySmallEvaluation]
  exact ordinarySmallEvaluation_eq_zero_of_mem j h

end
end Elkies28.K28LocalizedPrimeTransport
