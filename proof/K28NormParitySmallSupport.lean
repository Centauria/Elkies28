import K28NormParitySoundness
import K28SmallRationalEnumeration

/-! Identification of the arithmetic checker's support with the actual finite
places removed in the normalized-factor localization. -/

open NumberField IsDedekindDomain

namespace Elkies28.K28NormParity

open K28ActualKummerCharacter K28SmallRamifiedScout
open LargeRamifiedFactorCover FactorRingTransport K28RepeatedLiteral
open K28KummerWitnessData

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- The natural prime computed from the actual ideal agrees with the
rational place obtained by normalized-factor transport. -/
theorem natGenerator_under_ofK28 (v : HeightOneSpectrum O) :
    Rat.HeightOneSpectrum.natGenerator ((ofK28 v).under (𝓞 ℚ)) = below v := by
  have hunder : (ofK28 v).under (𝓞 ℚ) = place (below v) (below_prime v) :=
    ofK28_under_place _ _ v ⟨v.isPrime, Int.liesOver_span_absNorm v.asIdeal⟩
  rw [hunder, natGenerator_place]

/-- A real K28 place is removed exactly when its rational prime divides the
literal small-base integer checked by the certificate. -/
theorem mem_smallKPlaces_iff_dvd_smallBase (v : HeightOneSpectrum O) :
    v ∈ smallKPlaces ↔ below v ∣ smallBase := by
  have hp := below_prime v
  rw [mem_smallKPlaces_iff_natGenerator_under, natGenerator_under_ofK28]
  simp only [smallBase, hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp (show (2 : ℕ).Prime by norm_num),
    Nat.prime_dvd_prime_iff_eq hp (show (3 : ℕ).Prime by norm_num),
    Nat.prime_dvd_prime_iff_eq hp (show (5 : ℕ).Prime by norm_num),
    Nat.prime_dvd_prime_iff_eq hp (show (7 : ℕ).Prime by norm_num),
    Nat.prime_dvd_prime_iff_eq hp (show (11 : ℕ).Prime by norm_num),
    Nat.prime_dvd_prime_iff_eq hp (show (13 : ℕ).Prime by norm_num),
    Nat.prime_dvd_prime_iff_eq hp (show (17 : ℕ).Prime by norm_num),
    Nat.prime_dvd_prime_iff_eq hp (show (19 : ℕ).Prime by norm_num),
    Nat.prime_dvd_prime_iff_eq hp (show (48463 : ℕ).Prime by norm_num), or_assoc]

/-- The result of a fully checked parity stream covers *all* places where the
actual localized Kummer character needs even valuations. -/
theorem even_valuation_off_small_of_checked_rows (rs : List Row)
    (ok : rs.all rowTest = true)
    (hzero : ∀ w : Key → ZMod 2, weightSum w (rowKeys rs) = 0)
    (v : HeightOneSpectrum O) (hv : v ∉ smallKPlaces) :
    Even ((v.valuation K28Cubic.K)
      (algebraMap O K28Cubic.K (integralProduct (rs.map Row.data)))).log :=
  even_valuation_of_checked_rows rs ok hzero v
    (fun h => hv ((mem_smallKPlaces_iff_dvd_smallBase v).mpr h))

#print sig natGenerator_under_ofK28
#print sig mem_smallKPlaces_iff_dvd_smallBase
#print sig even_valuation_off_small_of_checked_rows
#print axioms natGenerator_under_ofK28
#print axioms mem_smallKPlaces_iff_dvd_smallBase
#print axioms even_valuation_off_small_of_checked_rows

end Elkies28.K28NormParity
