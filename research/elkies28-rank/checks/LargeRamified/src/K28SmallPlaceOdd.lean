import K28LargeRamifiedFactorCover

open scoped NumberField
open NumberField IsDedekindDomain

namespace Elkies28.K28ActualKummerCharacter

noncomputable section

open Elkies28.FactorRingTransport Elkies28.K28RepeatedLiteral
open Elkies28.LargeRamifiedFactorCover

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- The actual retained bad places, transported to the K28 maximal order. -/
def smallKPlaces : Set (HeightOneSpectrum (𝓞 K28Cubic.K)) :=
  factorHeightOneSpectrumEquiv_K28 '' smallPlaces

/-- Every place outside the retained support is away from the prime two. -/
theorem two_notMem_of_notMem_smallKPlaces
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (hv : v ∉ smallKPlaces) :
    (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal := by
  intro h2
  apply hv
  let q := (v.asIdeal.under ℤ).absNorm
  have hq : q.Prime := Nat.absNorm_under_prime v.asIdeal
  have hprimes : v.asIdeal ∈ (Ideal.span {(q : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
    ⟨v.isPrime, Int.liesOver_span_absNorm v.asIdeal⟩
  have hunder : (ofK28 v).under (𝓞 ℚ) = place q hq :=
    ofK28_under_place q hq v hprimes
  have hqdivZ : (q : ℤ) ∣ (2 : ℤ) := by
    apply (Int.cast_mem_ideal_iff (R := 𝓞 K28Cubic.K) (I := v.asIdeal) (d := 2)).mp
    simpa only [Int.cast_ofNat] using h2
  have hqdiv : q ∣ 2 := by exact_mod_cast hqdivZ
  have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hqdiv
  have hbad : (ofK28 v).under (𝓞 ℚ) ∈ ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ) := by
    rw [hunder]
    apply Elkies28.BadPrimePlaces.mem_badPrimes_iff_natGenerator_dvd.mpr
    rw [natGenerator_place, hq2]
    exact dvd_mul_of_dvd_left (by decide) _
  have hlarge : (ofK28 v).under (𝓞 ℚ) ∉ largeRationalPlaces := by
    rw [hunder]
    intro hmem
    rcases hmem with h | h | h
    · have hn := congrArg Rat.HeightOneSpectrum.natGenerator h
      norm_num [natGenerator_place] at hn
      omega
    · have hn := congrArg Rat.HeightOneSpectrum.natGenerator h
      norm_num [natGenerator_place, ElkiesBK.P1] at hn
      omega
    · have hn := congrArg Rat.HeightOneSpectrum.natGenerator h
      norm_num [natGenerator_place, ElkiesBK.P2] at hn
      omega
  have hsmall : ofK28 v ∈ smallPlaces := by
    rw [smallPlaces_eq_factorPrimesAbove]
    apply (HeightOneSpectrum.mem_primesAbove_iff (𝓞 ℚ) FactorIntegers
      smallRationalPlaces (ofK28 v)).mpr
    exact ⟨hbad, hlarge⟩
  refine ⟨ofK28 v, hsmall, ?_⟩
  change factorHeightOneSpectrumEquiv_K28 (factorHeightOneSpectrumEquiv_K28.symm v) = v
  exact factorHeightOneSpectrumEquiv_K28.apply_symm_apply v

#print sig two_notMem_of_notMem_smallKPlaces
#print axioms two_notMem_of_notMem_smallKPlaces

end

end Elkies28.K28ActualKummerCharacter
