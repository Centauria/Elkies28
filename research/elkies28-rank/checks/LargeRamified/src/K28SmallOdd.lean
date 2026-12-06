import K28SmallRationalEnumeration

open scoped NumberField
open NumberField IsDedekindDomain

namespace Elkies28.K28ActualKummerCharacter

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

/-- A real field prime away from the rational prime two is odd. -/
theorem two_notMem_of_under_ne_two
    (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hne : Rat.HeightOneSpectrum.natGenerator ((ofK28 v).under (𝓞 ℚ)) ≠ 2) :
    (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal := by
  intro h2
  apply hne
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
  simpa [hunder, hq2, natGenerator_place]

#print sig two_notMem_of_under_ne_two
#print axioms two_notMem_of_under_ne_two

end Elkies28.K28ActualKummerCharacter
