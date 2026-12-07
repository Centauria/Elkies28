/-
The literal normalized Elkies bad-prime set has exactly twelve rational places.

The only non-routine inputs are the two Lucas certificates in
`PrattCertificates.lean`.  No PARI primality assertion, GRH, class-group fact,
or field-splitting computation is used.  This is a statement about places of
`𝓞 ℚ`, not about the twenty-six primes above them in the cubic factor.
-/
import PrattCertificates
import BadPrimesE28
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

open WeierstrassCurve NumberField

namespace Elkies28.BadPrimePlaces

noncomputable section

open IsDedekindDomain
open Rat.HeightOneSpectrum

abbrev RationalPrime := {p : ℕ // p.Prime}

/-- On a natural integer, the height-one valuation is one exactly when its
canonical rational prime does not divide that integer. -/
theorem valuation_eq_one_iff {v : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ} :
    v.valuation ℚ (n : ℚ) = 1 ↔ ¬ natGenerator v ∣ n := by
  let _ : Fact (natGenerator v).Prime := ⟨prime_natGenerator v⟩
  rw [(valuation_equiv_padicValuation v).eq_one_iff_eq_one]
  change Rat.padicValuation (natGenerator v) (n : ℚ) = 1 ↔ _
  rw [← Int.cast_natCast, Rat.padicValuation_cast,
    Int.padicValuation_eq_one_iff, Int.natCast_dvd_natCast]

/-- Divisibility form of a non-unit valuation on a natural integer. -/
theorem valuation_ne_one_iff_dvd {v : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ} :
    v.valuation ℚ (n : ℚ) ≠ 1 ↔ natGenerator v ∣ n := by
  rw [ne_eq, valuation_eq_one_iff, Classical.not_not]

/-- A place is in the literal normalized bad set iff its rational prime
 divides `2 * |Δ|`. -/
theorem mem_badPrimes_iff_natGenerator_dvd {v : HeightOneSpectrum (𝓞 ℚ)} :
    v ∈ ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ) ↔
      natGenerator v ∣ 2 * ElkiesBK.ΔZ := by
  have h2 : v.valuation ℚ (2 : ℚ) ≠ 1 ↔ natGenerator v ∣ 2 := by
    simpa only [Nat.cast_ofNat] using (valuation_ne_one_iff_dvd (v := v) (n := 2))
  have hD : v.valuation ℚ (ElkiesBK.ΔZ : ℚ) ≠ 1 ↔
      natGenerator v ∣ ElkiesBK.ΔZ := valuation_ne_one_iff_dvd
  rw [ElkiesBadPrimes.mem_badPrimes_iff, h2, hD]
  exact (prime_natGenerator v).dvd_mul.symm

/-- The twelve rational primes, as terms of `Nat.Primes`. -/
def badPrimeList : List RationalPrime :=
  [⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨5, by norm_num⟩, ⟨7, by norm_num⟩,
   ⟨11, by norm_num⟩, ⟨13, by norm_num⟩, ⟨17, by norm_num⟩, ⟨19, by norm_num⟩,
   ⟨48463, by norm_num⟩, ⟨20650099, by norm_num⟩,
   ⟨ElkiesBK.P1, Elkies28.Pratt.prime_P1⟩,
   ⟨ElkiesBK.P2, Elkies28.Pratt.prime_P2⟩]

/-- The twelve entries are distinct. -/
theorem badPrimeList_nodup : badPrimeList.Nodup := by decide

/-- The explicit list is exactly the list of prime divisors of `2 * |Δ|`. -/
theorem mem_badPrimeList_iff_dvd {p : RationalPrime} :
    p ∈ badPrimeList ↔ p.1 ∣ 2 * ElkiesBK.ΔZ := by
  have hp : (p.1 = 2 ∨ p.1 = 3 ∨ p.1 = 5 ∨ p.1 = 7 ∨ p.1 = 11 ∨
      p.1 = 13 ∨ p.1 = 17 ∨ p.1 = 19 ∨ p.1 = 48463 ∨ p.1 = 20650099 ∨
      p.1 = ElkiesBK.P1 ∨ p.1 = ElkiesBK.P2) ↔ p.1 ∣ 2 * ElkiesBK.ΔZ := by
    constructor
    · intro h
      rcases h with h | h | h | h | h | h | h | h | h | h | h | h
      all_goals rw [h]
      all_goals decide
    · intro hdiv
      rcases (Nat.Prime.dvd_mul p.2).mp hdiv with h2 | hD
      · have heq : p.1 = 2 := (Nat.prime_dvd_prime_iff_eq p.2 Nat.prime_two).mp h2
        simp [heq]
      · have hmem := Elkies28.Pratt.prime_dvd_ΔZ p.2 hD
        simpa only [ElkiesBK.smallPrimes, ElkiesBK.smallPairs, List.map_cons,
          List.map_nil, List.mem_cons, List.not_mem_nil, or_false, or_assoc] using hmem
  unfold badPrimeList RationalPrime
  simp only [List.mem_cons, List.not_mem_nil, or_false, Subtype.ext_iff]
  exact hp

/-- The set of rational primes dividing `2 * |Δ|` has cardinality twelve. -/
theorem ncard_badRationalPrimes :
    Set.ncard {p : RationalPrime | p.1 ∣ 2 * ElkiesBK.ΔZ} = 12 := by
  have heq : {p : RationalPrime | p.1 ∣ 2 * ElkiesBK.ΔZ} =
      (badPrimeList.toFinset : Set RationalPrime) := by
    ext p
    simp only [Set.mem_ofPred_eq, List.mem_toFinset, Finset.mem_coe]
    exact mem_badPrimeList_iff_dvd.symm
  rw [heq, Set.ncard_coe_finset, badPrimeList.toFinset_card_of_nodup badPrimeList_nodup]
  decide

/-- Transport from rational height-one places to rational primes. -/
noncomputable def badPrimesEquiv :
    ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ) ≃
      {p : RationalPrime // p.1 ∣ 2 * ElkiesBK.ΔZ} :=
  Equiv.subtypeEquiv (show HeightOneSpectrum (𝓞 ℚ) ≃ RationalPrime from
    Rat.HeightOneSpectrum.primesEquiv) (fun v => by
    change v ∈ ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ) ↔
      natGenerator v ∣ 2 * ElkiesBK.ΔZ
    exact mem_badPrimes_iff_natGenerator_dvd)

/-- The actual literal `e28Normal.badPrimes (𝓞 ℚ)` has twelve elements. -/
theorem ncard_badPrimes :
    Set.ncard (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) = 12 := by
  calc
    Set.ncard (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) =
        Set.ncard {p : RationalPrime | p.1 ∣ 2 * ElkiesBK.ΔZ} :=
      Set.ncard_congr' badPrimesEquiv
    _ = 12 := ncard_badRationalPrimes

/-- In particular the normalized bad set is finite, without an auxiliary finiteness input. -/
theorem finite_badPrimes :
    (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)).Finite := by
  apply Set.finite_of_ncard_pos
  rw [ncard_badPrimes]
  decide

#print axioms Elkies28.BadPrimePlaces.valuation_eq_one_iff
#print axioms Elkies28.BadPrimePlaces.valuation_ne_one_iff_dvd
#print axioms Elkies28.BadPrimePlaces.mem_badPrimes_iff_natGenerator_dvd
#print axioms Elkies28.BadPrimePlaces.badPrimeList_nodup
#print axioms Elkies28.BadPrimePlaces.mem_badPrimeList_iff_dvd
#print axioms Elkies28.BadPrimePlaces.ncard_badRationalPrimes
#print axioms Elkies28.BadPrimePlaces.badPrimesEquiv
#print axioms Elkies28.BadPrimePlaces.ncard_badPrimes
#print axioms Elkies28.BadPrimePlaces.finite_badPrimes

end
end Elkies28.BadPrimePlaces
