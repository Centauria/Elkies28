import K28LocalizedPrimeTransport
import K28LocalizedRawRelations
import K28ValuationAtoms
import K28RawDataLookupCore
import K28Audit.AxiomCheck

/-!
# Principal relations directly in the genuine small-localized mod-two space.

No `ordinaryPi` row relation, ordinary generation, or kernel completeness is
assumed.  A single principal valuation vector is mapped by the actual
localization map and evaluated by an actual character.  The signed c1 correction
is therefore handled inside the principal fractional ideal, not inferred from a
modulus parity test or a declared factor-base generation assertion.
-/
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace Elkies28.K28LocalizedTwoRowRelations
noncomputable section
open Elkies28.FactorRingTransport Elkies28.LargeRamifiedFactorCover
open Elkies28.K28OrdinaryPresentation Elkies28.K28RootDatum
open Elkies28.K28RawPrincipalRelations Elkies28.K28UniversalPrincipalRelations
open Elkies28.K28LocalizedMod2Characters Elkies28.ClassRankMatrix
open Elkies28.K28RawPrimeLookup Elkies28.K28Column

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩
local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor
local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- Raw factor-base primes transported to the actual small-localized quotient,
including those removed by the ordinary retained-column projection. -/
noncomputable def rawLocalizedClass (k : Fin 92945) : ModTwoClassGroup :=
  modTwoQuot _ (ordinaryToSmall (rawClass k))

/-- A single complete principal valuation relation in the genuine localized
square-class space. -/
theorem localized_principal_sum (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    (rawPrincipalExponents a b hab).sum (fun v n =>
      n • (modTwoQuot _ (ordinaryToSmall (Additive.ofMul v.classGroupMk)) :
        ModTwoClassGroup)) = 0 := by
  have h := sum_zsmul_classGroupMk_principalExponents
    (R := 𝓞 K28Cubic.K) (K := K28Cubic.K) (rawUnit a b hab)
  change (rawPrincipalExponents a b hab).sum (fun v n =>
    n • Additive.ofMul v.classGroupMk) = (0 : Additive (ClassGroup (𝓞 K28Cubic.K))) at h
  have hl := congrArg ordinaryToSmall h
  simp only [Finsupp.sum] at hl ⊢
  have hq := congrArg (modTwoQuot
    (Additive (ClassGroup (smallPlaces.integer FactorField)))) hl
  change (∑ x ∈ (rawPrincipalExponents a b hab).support,
    (rawPrincipalExponents a b hab) x •
      (modTwoQuot _ (ordinaryToSmall (Additive.ofMul x.classGroupMk)) :
        ModTwoClassGroup)) = 0
  simpa only [map_sum, map_zsmul, map_zero] using hq

/-- Evaluation of the actual complete principal cancellation by a character. -/
theorem character_principal_sum (χ : Character) (a b : ℤ)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    (rawPrincipalExponents a b hab).sum (fun v n =>
      (n : ZMod 2) • χ (modTwoQuot _ (ordinaryToSmall
        (Additive.ofMul v.classGroupMk)))) = 0 := by
  have h := congrArg χ.toAddMonoidHom (localized_principal_sum a b hab)
  simp only [map_finsuppSum, map_zsmul, map_zero,
    LinearMap.toAddMonoidHom_coe] at h
  rw [← h]
  refine Finsupp.sum_congr ?_
  intro v hv
  simp only [Int.cast_smul_eq_zsmul (ZMod 2)]

/-- Raw-data labels look up an actual maximum-order prime without unfolding
all data. -/
theorem rawPrime_eq_of_getElem (d : Datum) {i : ℕ} (hi : i < rawData.length)
    (h : rawData[i] = ofDatum d) :
    rawPrime ⟨i, by simpa [rawData_length] using hi⟩ = d.primeIdeal := by
  change (rawData.get (Fin.cast rawData_length.symm
    ⟨i, by simpa [rawData_length] using hi⟩)).prime = _
  exact congrArg Column.prime h

/-- Direct raw-index form of the existing checked-root valuation atom. -/
theorem rawValuation_at_raw_coordinate (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (d : Datum) (hd : d.rawColumn < 92945)
    (h : rawPrime ⟨d.rawColumn, hd⟩ = d.primeIdeal)
    (hb : ¬ (d.rationalPrime : ℤ) ∣ b)
    (hr : (a : ZMod d.rationalPrime) + (b : ZMod d.rationalPrime) *
      (d.rawRoot : ZMod d.rationalPrime) = 0) :
    rawPrincipalExponents a b hab (rawPrime ⟨d.rawColumn, hd⟩) =
      ((Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw a b)).natAbs.factorization
        d.rationalPrime : ℕ) := by
  rw [h]
  exact Elkies28.K28ValuationAtoms.rawPrincipalExponents_datum_eq_norm_factorization
    a b hab d hd hb hr

/-- Membership in the real `smallPlaces` kills the localized character. -/
theorem character_eq_zero_of_smallPlace (χ : Character)
    (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : factorHeightOneSpectrumEquiv_K28.symm v ∈ smallPlaces) :
    χ (modTwoQuot _ (ordinaryToSmall (Additive.ofMul v.classGroupMk))) = 0 := by
  change χ (modTwoQuot _ (Additive.ofMul (ClassGroup.extendedHom FactorIntegers
    (smallPlaces.integer FactorField)
    (factorClassGroupEquiv_K28.symm v.classGroupMk)))) = 0
  have hc : factorClassGroupEquiv_K28.symm v.classGroupMk =
      (factorHeightOneSpectrumEquiv_K28.symm v).classGroupMk := by
    have h := congrArg factorClassGroupEquiv_K28.symm
      (Elkies28.K28SmallResidueTwo.Factor.factorClassGroupEquiv_transport v).symm
    rw [MulEquiv.symm_apply_apply] at h
    simpa only [factorHeightOneSpectrumEquiv_K28] using h
  rw [hc, K28SmallLocalization.extendedHom_classGroupMk_eq_one FactorField _ hv]
  simp

end
end Elkies28.K28LocalizedTwoRowRelations

#print sig Elkies28.K28LocalizedTwoRowRelations.localized_principal_sum
#print sig Elkies28.K28LocalizedTwoRowRelations.character_principal_sum
#print sig Elkies28.K28LocalizedTwoRowRelations.rawValuation_at_raw_coordinate
assert_axioms_only Elkies28.K28LocalizedTwoRowRelations.localized_principal_sum
assert_axioms_only Elkies28.K28LocalizedTwoRowRelations.character_principal_sum
assert_axioms_only Elkies28.K28LocalizedTwoRowRelations.rawPrime_eq_of_getElem
assert_axioms_only Elkies28.K28LocalizedTwoRowRelations.rawValuation_at_raw_coordinate
assert_axioms_only Elkies28.K28LocalizedTwoRowRelations.character_eq_zero_of_smallPlace
