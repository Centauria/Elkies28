import K28LocalizedTwoRowRelations
import K28RightKernelCore
import K28Audit.AxiomCheck

/-!
# Direct small-localized modular relations from principal fractional ideals

This is deliberately weaker than asking for an ordinary integral relation:
primes outside a chosen factor base need only vanish after evaluation by the
given character.  Consequently small-localized primes may be discarded, and
an even exponent suffices.  No ordinary-class generation, integral-kernel
completeness, or full `ordinaryPi` row relation is assumed.
-/
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace Elkies28.K28LocalizedPrincipalRelations

noncomputable section
open scoped Classical

open Elkies28.FactorRingTransport Elkies28.LargeRamifiedFactorCover
open Elkies28.K28OrdinaryPresentation Elkies28.K28UniversalPrincipalRelations
open Elkies28.K28RawPrincipalRelations Elkies28.K28LocalizedMod2Characters
open Elkies28.ClassRankMatrix Elkies28.K28TwoLocal

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩
local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor
local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- A character on the square-class quotient pulled back to every ordinary
prime.  This is not a character asserted to descend to a new quotient. -/
noncomputable def primeCharacter (χ : Character) :
    HeightOneSpectrum (𝓞 K28Cubic.K) → ZMod 2 :=
  fun v => χ (modTwoQuot _ (ordinaryToSmall (Additive.ofMul v.classGroupMk)))

/-- Complete principal-ideal factorization becomes a relation for the pulled
back character.  Off-factor-base primes are not omitted at this first step. -/
theorem character_principal_relation (χ : Character) (a b : ℤ)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    (rawPrincipalExponents a b hab).sum (fun v n =>
      (n : ZMod 2) • primeCharacter χ v) = 0 := by
  simpa only [primeCharacter] using
    K28LocalizedTwoRowRelations.character_principal_sum χ a b hab

/-- A finite signed coefficient relation modulo two follows without requiring
an equality of integral factorization vectors.  The only arithmetic hypotheses
are the displayed parity at retained primes and cancellation of every other
supported prime after true localization. -/
theorem row_relation_of_principal_modTwo {ι : Type*} [Fintype ι]
    (χ : Character) (prime : ι → HeightOneSpectrum (𝓞 K28Cubic.K))
    (hinj : Function.Injective prime) (row : ι → ℤ)
    (e : HeightOneSpectrum (𝓞 K28Cubic.K) →₀ ℤ)
    (hprincipal : universalPi e = 0)
    (houtside : ∀ v ∈ e.support, v ∉ Set.range prime →
      (e v : ZMod 2) • primeCharacter χ v = 0)
    (hparity : ∀ j, (e (prime j) : ZMod 2) = (row j : ZMod 2)) :
    ∑ j, ((row j : ZMod 2) • χ (modTwoQuot _
      (ordinaryToSmall (Additive.ofMul (prime j).classGroupMk)))) = 0 := by
  let f : HeightOneSpectrum (𝓞 K28Cubic.K) → ZMod 2 :=
    fun v => (e v : ZMod 2) • primeCharacter χ v
  have hpull : e.sum (fun v n => (n : ZMod 2) • primeCharacter χ v) = 0 := by
    let φ : Additive (ClassGroup (𝓞 K28Cubic.K)) →+ ZMod 2 :=
      χ.toAddMonoidHom.comp
        ((modTwoQuot (Additive (ClassGroup (smallPlaces.integer FactorField)))).comp
          ordinaryToSmall)
    have hq := congrArg φ hprincipal
    simp only [universalPi_apply, Finsupp.sum, map_sum, map_zsmul, map_zero] at hq
    change e.sum (fun v n => n • primeCharacter χ v) = 0 at hq
    simpa only [Int.cast_smul_eq_zsmul (ZMod 2)] using hq
  rw [Finsupp.sum] at hpull
  have hsplit : (∑ v ∈ e.support.filter (fun v => v ∈ Set.range prime), f v) = 0 := by
    rw [← hpull, ← Finset.sum_filter_add_sum_filter_not
      e.support (fun v => v ∈ Set.range prime) f]
    have hz : (∑ v ∈ e.support.filter (fun v => ¬ v ∈ Set.range prime), f v) = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      have hv' := Finset.mem_filter.mp hv
      exact houtside v hv'.1 hv'.2
    rw [hz, add_zero]
  have himage : (Finset.univ.filter (fun j => e (prime j) ≠ 0)).image prime =
      e.support.filter (fun v => v ∈ Set.range prime) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finsupp.mem_support_iff, Set.mem_range]
    aesop
  have hsum : (∑ j, f (prime j)) =
      ∑ v ∈ e.support.filter (fun v => v ∈ Set.range prime), f v := by
    rw [← himage, Finset.sum_image (fun _ _ _ _ h => hinj h)]
    exact (Finset.sum_subset (Finset.subset_univ _) (by
      intro j _ hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hj0 : e (prime j) = 0 := not_ne_iff.mp hj
      simp [f, hj0])).symm
  rw [← hsplit, ← hsum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [f]
  rw [hparity j, primeCharacter]

/-- A raw principal producer supplies exactly a genuine localized modular row
relation, rather than a stronger and unproved ordinary integer kernel relation. -/
theorem Amod_coordinate_of_principal_modTwo (χ : Character) (i : Fin 149155)
    (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (hinj : Function.Injective ordinaryPrime)
    (houtside : ∀ v ∈ (rawPrincipalExponents a b hab).support,
      v ∉ Set.range ordinaryPrime →
        ((rawPrincipalExponents a b hab v : ZMod 2) • primeCharacter χ v) = 0)
    (hparity : ∀ j,
      (rawPrincipalExponents a b hab (ordinaryPrime j) : ZMod 2) =
        (FullData.A i j : ZMod 2)) :
    Amod.mulVec (characterEvaluation χ) i = 0 := by
  change (∑ j, ((FullData.A i j : ZMod 2) • characterEvaluation χ j) = 0)
  exact row_relation_of_principal_modTwo χ ordinaryPrime hinj
    (FullData.A.row i) (rawPrincipalExponents a b hab)
    (rawPrincipalExponents_mem_ker a b hab) houtside hparity

/-- Small primes in the true localized set are legal off-factor-base
cancellations, regardless of whether their raw column was retained or deleted. -/
theorem primeCharacter_eq_zero_of_smallPlace (χ : Character)
    (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : factorHeightOneSpectrumEquiv_K28.symm v ∈ smallPlaces) :
    primeCharacter χ v = 0 := by
  have hc : factorClassGroupEquiv_K28.symm v.classGroupMk =
      (factorHeightOneSpectrumEquiv_K28.symm v).classGroupMk := by
    have h := congrArg factorClassGroupEquiv_K28.symm
      (Elkies28.K28SmallResidueTwo.Factor.factorClassGroupEquiv_transport v).symm
    rw [MulEquiv.symm_apply_apply] at h
    simpa only [factorHeightOneSpectrumEquiv_K28] using h
  change χ (modTwoQuot _
    (Additive.ofMul (ClassGroup.extendedHom FactorIntegers
      (smallPlaces.integer FactorField) (factorClassGroupEquiv_K28.symm v.classGroupMk)))) = 0
  rw [hc, K28SmallLocalization.extendedHom_classGroupMk_eq_one FactorField _ hv]
  simp

end
end Elkies28.K28LocalizedPrincipalRelations

#print sig Elkies28.K28LocalizedPrincipalRelations.character_principal_relation
#print sig Elkies28.K28LocalizedPrincipalRelations.row_relation_of_principal_modTwo
#print sig Elkies28.K28LocalizedPrincipalRelations.Amod_coordinate_of_principal_modTwo
#print sig Elkies28.K28LocalizedPrincipalRelations.primeCharacter_eq_zero_of_smallPlace
assert_axioms_only Elkies28.K28LocalizedPrincipalRelations.character_principal_relation
assert_axioms_only Elkies28.K28LocalizedPrincipalRelations.row_relation_of_principal_modTwo
assert_axioms_only Elkies28.K28LocalizedPrincipalRelations.Amod_coordinate_of_principal_modTwo
assert_axioms_only Elkies28.K28LocalizedPrincipalRelations.primeCharacter_eq_zero_of_smallPlace
