import K28SmallS0Bridge
import K28DyadicRelation

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28SmallDyadicFibre

noncomputable section

open scoped Classical
open Elkies28.FactorRingTransport
open Elkies28.K28PrimeThree
open Elkies28.K28PrimeTwo
open Elkies28.K28DyadicRelation
open Elkies28.K28SmallLocalization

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

local instance span_two_isMaximal : (Ideal.span {(2 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (2 : ℤ))).isMaximal (by simp)

/-- The second dyadic ideal, determined by the residue root `theta + 1 = 0`.
The choice is made inside the genuine maximal order, not in the polynomial order. -/
noncomputable def thetaAddOneIdeal : Ideal (𝓞 K28Cubic.K) :=
  Classical.choose Elkies28.K28PrimeTwo.exists_prime_two_theta_add_one

theorem thetaAddOneIdeal_mem_primesOver_two :
    thetaAddOneIdeal ∈ (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (Classical.choose_spec Elkies28.K28PrimeTwo.exists_prime_two_theta_add_one).1

theorem thetaAddOne_mem_thetaAddOneIdeal : theta + 1 ∈ thetaAddOneIdeal :=
  (Classical.choose_spec Elkies28.K28PrimeTwo.exists_prime_two_theta_add_one).2

/-- The prime corresponding to the second dyadic residue root. -/
noncomputable def thetaAddOnePrime : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := thetaAddOneIdeal
  isPrime := thetaAddOneIdeal_mem_primesOver_two.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) thetaAddOneIdeal_mem_primesOver_two

@[simp] theorem thetaAddOnePrime_asIdeal : thetaAddOnePrime.asIdeal = thetaAddOneIdeal := rfl

/-- The two residue-root conventions really determine different primes. -/
theorem dyadicThetaPrime_ne_thetaAddOnePrime : dyadicThetaPrime ≠ thetaAddOnePrime := by
  intro h
  have hi : dyadicThetaIdeal = thetaAddOneIdeal := congrArg HeightOneSpectrum.asIdeal h
  have ht : theta ∈ thetaAddOneIdeal := by
    rw [← hi]
    exact theta_mem_dyadicThetaIdeal
  have hsub := thetaAddOneIdeal.sub_mem thetaAddOne_mem_thetaAddOneIdeal ht
  have hone : (1 : 𝓞 K28Cubic.K) ∈ thetaAddOneIdeal := by simpa using hsub
  exact thetaAddOnePrime.isPrime.ne_top (thetaAddOneIdeal.eq_top_iff_one.mpr hone)

theorem dyadicThetaIdeal_ne_thetaAddOneIdeal : dyadicThetaIdeal ≠ thetaAddOneIdeal := by
  intro h
  apply dyadicThetaPrime_ne_thetaAddOnePrime
  apply HeightOneSpectrum.ext
  exact h

/-- Exactly the two prime ideals over two: the root-zero and root-one primes.
This is the arithmetic fibre behind retained dyadic labels `j1,j2`; no positional
ordering of GP output is used in the statement. -/
theorem primesOver_two_eq_dyadic_pair :
    ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K28Cubic.K) : Set (Ideal (𝓞 K28Cubic.K))) =
      {dyadicThetaIdeal, thetaAddOneIdeal} := by
  symm
  apply Set.eq_of_subset_of_ncard_le
  · intro P hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl
    · exact dyadicThetaIdeal_mem_primesOver_two
    · exact thetaAddOneIdeal_mem_primesOver_two
  · rw [← Nat.card_coe_set_eq, Elkies28.K28PrimeTwo.card_primesOver_two,
      Set.ncard_pair dyadicThetaIdeal_ne_thetaAddOneIdeal]
  · exact IsDedekindDomain.primesOver_finite (Ideal.span {(2 : ℤ)}) (𝓞 K28Cubic.K)

/-- Root-indexed dyadic prime family: index zero has `theta = 0`, and index one
has `theta + 1 = 0`. -/
noncomputable def dyadicPair : Fin 2 → HeightOneSpectrum (𝓞 K28Cubic.K) :=
  ![dyadicThetaPrime, thetaAddOnePrime]

/-- The corresponding root representatives, making the column/root convention
part of the Lean object rather than an external ordering comment. -/
def dyadicRootRepresentative : Fin 2 → 𝓞 K28Cubic.K := ![theta, theta + 1]

theorem dyadicRootRepresentative_mem (i : Fin 2) :
    dyadicRootRepresentative i ∈ (dyadicPair i).asIdeal := by
  fin_cases i
  · simpa [dyadicRootRepresentative, dyadicPair] using theta_mem_dyadicThetaIdeal
  · simpa [dyadicRootRepresentative, dyadicPair] using thetaAddOne_mem_thetaAddOneIdeal

theorem dyadicPair_injective : Function.Injective dyadicPair := by
  exact Matrix.injective_pair_iff_ne.mpr dyadicThetaPrime_ne_thetaAddOnePrime

/-- Transport to the literal normalized-factor integral closure. -/
noncomputable def smallDyadicPair (i : Fin 2) : HeightOneSpectrum FactorIntegers :=
  factorHeightOneSpectrumEquiv_K28.symm (dyadicPair i)

theorem smallDyadicPair_source (i : Fin 2) :
    factorHeightOneSpectrumEquiv_K28 (smallDyadicPair i) = dyadicPair i := by
  exact factorHeightOneSpectrumEquiv_K28.apply_symm_apply (dyadicPair i)

/-- Literal class-level transport for the normalized-factor dyadic family. -/
theorem factorClassGroupEquiv_smallDyadicPair (i : Fin 2) :
    factorClassGroupEquiv_K28 (smallDyadicPair i).classGroupMk =
      (dyadicPair i).classGroupMk := by
  exact Elkies28.K28SmallResidueTwo.Factor.factorClassGroupEquiv_transport (dyadicPair i)

theorem smallDyadicPair_injective : Function.Injective smallDyadicPair := by
  intro i j h
  exact dyadicPair_injective (factorHeightOneSpectrumEquiv_K28.symm.injective h)

theorem smallDyadicPair_ncard_range : (Set.range smallDyadicPair).ncard = 2 := by
  rw [Set.ncard_range_of_injective smallDyadicPair_injective]
  simp

private lemma two_small : rationalPlace 2 (by norm_num) ∈ smallRationalPrimes := by
  simp [smallRationalPrimes, natGenerator_rationalPlace]

/-- The first normalized-factor dyadic prime is in the literal `smallPlaces`. -/
theorem smallDyadicZero_mem_smallPlaces :
    smallDyadicPair 0 ∈ Elkies28.LargeRamifiedFactorCover.smallPlaces := by
  rw [← smallBadPlaces_eq_smallPlaces]
  exact transported_mem_smallBadPlaces 2 (by norm_num) dyadicThetaPrime
    (by exact dyadicThetaIdeal_mem_primesOver_two.2) two_small

/-- The second normalized-factor dyadic prime is also in `smallPlaces`. -/
theorem smallDyadicOne_mem_smallPlaces :
    smallDyadicPair 1 ∈ Elkies28.LargeRamifiedFactorCover.smallPlaces := by
  rw [← smallBadPlaces_eq_smallPlaces]
  exact transported_mem_smallBadPlaces 2 (by norm_num) thetaAddOnePrime
    (by exact thetaAddOneIdeal_mem_primesOver_two.2) two_small

theorem smallDyadicPair_mem_smallPlaces (i : Fin 2) :
    smallDyadicPair i ∈ Elkies28.LargeRamifiedFactorCover.smallPlaces := by
  fin_cases i
  · exact smallDyadicZero_mem_smallPlaces
  · exact smallDyadicOne_mem_smallPlaces

theorem smallDyadicPair_range_subset_smallPlaces :
    Set.range smallDyadicPair ⊆ Elkies28.LargeRamifiedFactorCover.smallPlaces := by
  rintro v ⟨i, rfl⟩
  exact smallDyadicPair_mem_smallPlaces i

/-- Both actual dyadic classes are killed by the genuine ordinary-to-small
localized class-group map. -/
theorem smallDyadicPair_extendedHom_eq_one (i : Fin 2) :
    ClassGroup.extendedHom FactorIntegers
      (Elkies28.LargeRamifiedFactorCover.smallPlaces.integer FactorField)
      (smallDyadicPair i).classGroupMk = 1 := by
  exact Elkies28.K28SmallLocalization.extendedHom_classGroupMk_eq_one FactorField
    (smallDyadicPair i) (smallDyadicPair_mem_smallPlaces i)

#print sig Elkies28.K28SmallDyadicFibre.primesOver_two_eq_dyadic_pair
#print sig Elkies28.K28SmallDyadicFibre.dyadicRootRepresentative_mem
#print sig Elkies28.K28SmallDyadicFibre.smallDyadicPair_source
#print sig Elkies28.K28SmallDyadicFibre.factorClassGroupEquiv_smallDyadicPair
#print sig Elkies28.K28SmallDyadicFibre.smallDyadicPair_ncard_range
#print sig Elkies28.K28SmallDyadicFibre.smallDyadicPair_range_subset_smallPlaces
#print sig Elkies28.K28SmallDyadicFibre.smallDyadicPair_extendedHom_eq_one
#print axioms Elkies28.K28SmallDyadicFibre.primesOver_two_eq_dyadic_pair
#print axioms Elkies28.K28SmallDyadicFibre.dyadicRootRepresentative_mem
#print axioms Elkies28.K28SmallDyadicFibre.smallDyadicPair_source
#print axioms Elkies28.K28SmallDyadicFibre.factorClassGroupEquiv_smallDyadicPair
#print axioms Elkies28.K28SmallDyadicFibre.smallDyadicPair_ncard_range
#print axioms Elkies28.K28SmallDyadicFibre.smallDyadicPair_range_subset_smallPlaces
#print axioms Elkies28.K28SmallDyadicFibre.smallDyadicPair_extendedHom_eq_one

end
end Elkies28.K28SmallDyadicFibre
