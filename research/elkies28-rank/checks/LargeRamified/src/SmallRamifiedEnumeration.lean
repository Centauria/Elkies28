import K28SmallPlaceOdd

/-!
# Rational support of the actual small K28 places

This file enumerates rational height-one places, not modular roots and not an
asserted list of K28 prime ideals.  The main theorem transports membership in
`K28ActualKummerCharacter.smallKPlaces` through `ofK28` and characterizes it by
the nine rational primes below.
-/

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module
open scoped nonZeroDivisors

namespace Elkies28.K28SmallRamifiedScout

noncomputable section

open Elkies28.FactorRingTransport
open Elkies28.LargeRamifiedFactorCover
open Elkies28.K28ActualKummerCharacter
open Elkies28.K28RepeatedLiteral

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

private lemma eq_place_of_natGenerator_eq (p : ℕ) (hp : p.Prime)
    (q : HeightOneSpectrum (𝓞 ℚ))
    (h : Rat.HeightOneSpectrum.natGenerator q = p) : q = place p hp := by
  apply Rat.HeightOneSpectrum.primesEquiv.injective
  apply Subtype.ext
  change Rat.HeightOneSpectrum.natGenerator q =
    Rat.HeightOneSpectrum.natGenerator (place p hp)
  rw [h, natGenerator_place]

/-- The literal rational support retained by the large-ramified cover is exactly
the nine places above `2,3,5,7,11,13,17,19,48463`. -/
theorem mem_smallRationalPlaces_iff_natGenerator
    (q : HeightOneSpectrum (𝓞 ℚ)) :
    q ∈ smallRationalPlaces ↔
      Rat.HeightOneSpectrum.natGenerator q = 2 ∨
      Rat.HeightOneSpectrum.natGenerator q = 3 ∨
      Rat.HeightOneSpectrum.natGenerator q = 5 ∨
      Rat.HeightOneSpectrum.natGenerator q = 7 ∨
      Rat.HeightOneSpectrum.natGenerator q = 11 ∨
      Rat.HeightOneSpectrum.natGenerator q = 13 ∨
      Rat.HeightOneSpectrum.natGenerator q = 17 ∨
      Rat.HeightOneSpectrum.natGenerator q = 19 ∨
      Rat.HeightOneSpectrum.natGenerator q = 48463 := by
  constructor
  · rintro ⟨hbad, hlarge⟩
    have hp : (⟨Rat.HeightOneSpectrum.natGenerator q,
        Rat.HeightOneSpectrum.prime_natGenerator q⟩ :
        Elkies28.BadPrimePlaces.RationalPrime) ∈
          Elkies28.BadPrimePlaces.badPrimeList := by
      rw [Elkies28.BadPrimePlaces.mem_badPrimeList_iff_dvd]
      exact Elkies28.BadPrimePlaces.mem_badPrimes_iff_natGenerator_dvd.mp hbad
    simp only [Elkies28.BadPrimePlaces.badPrimeList, List.mem_cons,
      List.not_mem_nil, or_false, Subtype.ext_iff] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h20650099 | hP1 | hP2
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
    · exfalso
      apply hlarge
      rw [eq_place_of_natGenerator_eq 20650099 (by norm_num) q h20650099]
      simp [largeRationalPlaces]
    · exfalso
      apply hlarge
      rw [eq_place_of_natGenerator_eq ElkiesBK.P1 Elkies28.Pratt.prime_P1 q hP1]
      simp [largeRationalPlaces]
    · exfalso
      apply hlarge
      rw [eq_place_of_natGenerator_eq ElkiesBK.P2 Elkies28.Pratt.prime_P2 q hP2]
      simp [largeRationalPlaces]
  · intro hq
    have hbad : q ∈ ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ) := by
      rw [Elkies28.BadPrimePlaces.mem_badPrimes_iff_natGenerator_dvd]
      rcases hq with h | h | h | h | h | h | h | h | h <;>
        rw [h] <;> decide
    refine ⟨hbad, ?_⟩
    have hn20650099 : Rat.HeightOneSpectrum.natGenerator q ≠ 20650099 := by
      rcases hq with h | h | h | h | h | h | h | h | h <;>
        rw [h] <;> decide
    have hnP1 : Rat.HeightOneSpectrum.natGenerator q ≠ ElkiesBK.P1 := by
      rcases hq with h | h | h | h | h | h | h | h | h <;>
        rw [h] <;> decide
    have hnP2 : Rat.HeightOneSpectrum.natGenerator q ≠ ElkiesBK.P2 := by
      rcases hq with h | h | h | h | h | h | h | h | h <;>
        rw [h] <;> decide
    intro hlarge
    simp only [largeRationalPlaces, Set.mem_insert_iff, Set.mem_singleton_iff] at hlarge
    rcases hlarge with hlarge | hlarge | hlarge
    · have hn := congrArg Rat.HeightOneSpectrum.natGenerator hlarge
      rw [natGenerator_place] at hn
      exact hn20650099 hn
    · have hn := congrArg Rat.HeightOneSpectrum.natGenerator hlarge
      rw [natGenerator_place] at hn
      exact hnP1 hn
    · have hn := congrArg Rat.HeightOneSpectrum.natGenerator hlarge
      rw [natGenerator_place] at hn
      exact hnP2 hn

/-- Membership in the actual transported small K28 support is decided on the
rational place under `ofK28 v`. -/
theorem mem_smallKPlaces_iff_under
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) :
    v ∈ smallKPlaces ↔ (ofK28 v).under (𝓞 ℚ) ∈ smallRationalPlaces := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [smallPlaces_eq_factorPrimesAbove] at hw
    have hu := (HeightOneSpectrum.mem_primesAbove_iff (𝓞 ℚ) FactorIntegers
      smallRationalPlaces w).mp hw
    change (ofK28 (factorHeightOneSpectrumEquiv_K28 w)).under (𝓞 ℚ) ∈
      smallRationalPlaces
    rw [show ofK28 (factorHeightOneSpectrumEquiv_K28 w) = w from
      factorHeightOneSpectrumEquiv_K28.symm_apply_apply w]
    exact hu
  · intro hv
    refine ⟨ofK28 v, ?_, factorHeightOneSpectrumEquiv_K28.apply_symm_apply v⟩
    rw [smallPlaces_eq_factorPrimesAbove]
    exact (HeightOneSpectrum.mem_primesAbove_iff (𝓞 ℚ) FactorIntegers
      smallRationalPlaces (ofK28 v)).mpr hv

/-- The actual small K28 support has exactly the nine displayed rational prime
fibres; this is a membership criterion, not a fibre-cardinality assertion. -/
theorem mem_smallKPlaces_iff_natGenerator_under
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) :
    v ∈ smallKPlaces ↔
      Rat.HeightOneSpectrum.natGenerator ((ofK28 v).under (𝓞 ℚ)) = 2 ∨
      Rat.HeightOneSpectrum.natGenerator ((ofK28 v).under (𝓞 ℚ)) = 3 ∨
      Rat.HeightOneSpectrum.natGenerator ((ofK28 v).under (𝓞 ℚ)) = 5 ∨
      Rat.HeightOneSpectrum.natGenerator ((ofK28 v).under (𝓞 ℚ)) = 7 ∨
      Rat.HeightOneSpectrum.natGenerator ((ofK28 v).under (𝓞 ℚ)) = 11 ∨
      Rat.HeightOneSpectrum.natGenerator ((ofK28 v).under (𝓞 ℚ)) = 13 ∨
      Rat.HeightOneSpectrum.natGenerator ((ofK28 v).under (𝓞 ℚ)) = 17 ∨
      Rat.HeightOneSpectrum.natGenerator ((ofK28 v).under (𝓞 ℚ)) = 19 ∨
      Rat.HeightOneSpectrum.natGenerator ((ofK28 v).under (𝓞 ℚ)) = 48463 := by
  rw [mem_smallKPlaces_iff_under, mem_smallRationalPlaces_iff_natGenerator]

/-- Each of the nine named rational places is genuinely retained. -/
theorem place_mem_smallRationalPlaces (p : ℕ) (hp : p.Prime)
    (hpnine : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨
      p = 17 ∨ p = 19 ∨ p = 48463) :
    place p hp ∈ smallRationalPlaces := by
  apply (mem_smallRationalPlaces_iff_natGenerator _).mpr
  rw [natGenerator_place]
  exact hpnine

#print sig Elkies28.K28SmallRamifiedScout.mem_smallRationalPlaces_iff_natGenerator
#print sig Elkies28.K28SmallRamifiedScout.mem_smallKPlaces_iff_under
#print sig Elkies28.K28SmallRamifiedScout.mem_smallKPlaces_iff_natGenerator_under
#print sig Elkies28.K28SmallRamifiedScout.place_mem_smallRationalPlaces
#print axioms Elkies28.K28SmallRamifiedScout.mem_smallRationalPlaces_iff_natGenerator
#print axioms Elkies28.K28SmallRamifiedScout.mem_smallKPlaces_iff_under
#print axioms Elkies28.K28SmallRamifiedScout.mem_smallKPlaces_iff_natGenerator_under
#print axioms Elkies28.K28SmallRamifiedScout.place_mem_smallRationalPlaces

end

end Elkies28.K28SmallRamifiedScout
