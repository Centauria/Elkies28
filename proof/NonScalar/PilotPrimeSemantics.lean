import NonScalar.GeneratedLookup.SpecialRows
import NonScalar.PrimeDistinct
import NonScalar.Row16TwoThree
import K28SmallResidueTwo
import K28SmallResidueEleven
import K28SmallResidueThirteen

/-! Absolute norms of the first fifteen retained columns, using their actual
Kummer--Dedekind definitions.  This module is independent of a whole-row
factorization and of the packed matrix. -/

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.PilotPrimeSemantics

open Elkies28 Elkies28.K28OrdinaryPresentation Elkies28.K28Special

local instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩

lemma globalPrime_absNorm (p : ℕ) [Fact p.Prime] (t : ℤ)
    (he : ¬p ∣ NumberField.RingOfIntegers.exponent K28PrimeThree.theta)
    (ht : K28GlobalPrime.hEval p (t : ZMod p) = 0) :
    (K28GlobalPrime.prime p t he ht).asIdeal.absNorm = p := by
  letI : (K28GlobalPrime.prime p t he ht).asIdeal.LiesOver
      (Ideal.span {(p : ℤ)}) := (K28GlobalPrime.primeOver p t he ht).2.2
  have h := Ideal.pow_inertiaDeg p (K28GlobalPrime.prime p t he ht).asIdeal
  rw [K28GlobalPrime.prime_inertia, pow_one] at h
  exact h.symm

lemma qadd_absNorm (θ : 𝓞 K28Cubic.K) (p : ℕ) [Fact p.Prime] (k : ℕ)
    (he : ¬p ∣ NumberField.RingOfIntegers.exponent θ)
    (hQ : (Qadd k).map (Int.castRingHom (ZMod p)) ∈
      NumberField.RingOfIntegers.monicFactorsMod θ p) :
    (GeneralKummer.primeQ θ p (Qadd k) he hQ).asIdeal.absNorm = p := by
  apply GeneralKummer.primeQ_absNorm_of_degree_one θ p (Qadd k) he hQ
  rw [Qadd_map, natDegree_X_add_C]

theorem retained_00000_absNorm : (ordinaryPrime ⟨0, by decide⟩).asIdeal.absNorm = 2 := by
  rw [GeneratedLookup.SpecialRows.ordinaryPrime_00000]
  exact K28NonScalar.Row16TwoThree.thetaAddOnePrime_absNorm

theorem retained_00001_absNorm : (ordinaryPrime ⟨1, by decide⟩).asIdeal.absNorm = 2 := by
  rw [GeneratedLookup.SpecialRows.ordinaryPrime_00001]
  exact Elkies28.K28DyadicRelation.absNorm_dyadicThetaIdeal

theorem retained_00002_absNorm : (ordinaryPrime ⟨2, by decide⟩).asIdeal.absNorm = 3 := by
  rw [GeneratedLookup.SpecialRows.ordinaryPrime_00002]
  exact globalPrime_absNorm 3 2 _ _

theorem retained_00003_absNorm : (ordinaryPrime ⟨3, by decide⟩).asIdeal.absNorm = 3 := by
  rw [GeneratedLookup.SpecialRows.ordinaryPrime_00003]
  exact globalPrime_absNorm 3 1 _ _

theorem retained_00004_absNorm : (ordinaryPrime ⟨4, by decide⟩).asIdeal.absNorm = 3 := by
  rw [GeneratedLookup.SpecialRows.ordinaryPrime_00004]
  exact globalPrime_absNorm 3 0 _ _

theorem retained_00005_absNorm : (ordinaryPrime ⟨5, by decide⟩).asIdeal.absNorm = 5 := by
  rw [GeneratedLookup.SpecialRows.ordinaryPrime_00005]
  exact qadd_absNorm _ _ _ _ _

theorem retained_00006_absNorm : (ordinaryPrime ⟨6, by decide⟩).asIdeal.absNorm = 5 := by
  rw [GeneratedLookup.SpecialRows.ordinaryPrime_00006]
  exact qadd_absNorm _ _ _ _ _

theorem retained_00007_absNorm : (ordinaryPrime ⟨7, by decide⟩).asIdeal.absNorm = 5 := by
  rw [GeneratedLookup.SpecialRows.ordinaryPrime_00007]
  exact qadd_absNorm _ _ _ _ _

theorem retained_00008_absNorm : (ordinaryPrime ⟨8, by decide⟩).asIdeal.absNorm = 7 := by
  rw [GeneratedLookup.SpecialRows.ordinaryPrime_00008]
  exact qadd_absNorm _ _ _ _ _

theorem retained_00009_absNorm : (ordinaryPrime ⟨9, by decide⟩).asIdeal.absNorm = 11 := by
  rw [GeneratedLookup.SpecialRows.ordinaryPrime_00009]
  exact qadd_absNorm _ _ _ _ _

theorem retained_00010_absNorm : (ordinaryPrime ⟨10, by decide⟩).asIdeal.absNorm = 13 := by
  rw [GeneratedLookup.SpecialRows.ordinaryPrime_00010]
  exact qadd_absNorm _ _ _ _ _

theorem retained_00011_absNorm : (ordinaryPrime ⟨11, by decide⟩).asIdeal.absNorm = 17 := by
  rw [GeneratedLookup.SpecialRows.ordinaryPrime_00011]
  exact qadd_absNorm _ _ _ _ _

theorem retained_00012_absNorm : (ordinaryPrime ⟨12, by decide⟩).asIdeal.absNorm = 17 := by
  rw [GeneratedLookup.SpecialRows.ordinaryPrime_00012]
  exact qadd_absNorm _ _ _ _ _

theorem retained_00013_absNorm : (ordinaryPrime ⟨13, by decide⟩).asIdeal.absNorm = 19 := by
  rw [GeneratedLookup.SpecialRows.ordinaryPrime_00013]
  exact qadd_absNorm _ _ _ _ _

theorem retained_00014_absNorm : (ordinaryPrime ⟨14, by decide⟩).asIdeal.absNorm = 19 := by
  rw [GeneratedLookup.SpecialRows.ordinaryPrime_00014]
  exact qadd_absNorm _ _ _ _ _

lemma absNorm_of_inertia (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (p f : ℕ)
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hf : v.asIdeal.inertiaDeg ℤ = f) : v.asIdeal.absNorm = p ^ f := by
  have h := Ideal.pow_inertiaDeg p v.asIdeal
  rw [hf] at h
  exact h.symm

theorem auxiliary_seven_absNorm :
    Elkies28.K28SmallResidueTwo.Seven.vTwo.asIdeal.absNorm = 49 := by
  letI : Elkies28.K28SmallResidueTwo.Seven.vTwo.asIdeal.LiesOver
      (Ideal.span {(7 : ℤ)}) := Elkies28.K28SmallResidueTwo.Seven.primeTwo.2.2
  have h := absNorm_of_inertia Elkies28.K28SmallResidueTwo.Seven.vTwo 7 2
    Elkies28.K28SmallResidueTwo.Seven.vTwo_inertia
  norm_num at h ⊢
  exact h

theorem auxiliary_eleven_absNorm :
    Elkies28.K28SmallResidueTwo.Eleven.vTwo.asIdeal.absNorm = 121 := by
  letI : Elkies28.K28SmallResidueTwo.Eleven.vTwo.asIdeal.LiesOver
      (Ideal.span {(11 : ℤ)}) := Elkies28.K28SmallResidueTwo.Eleven.primeTwo.2.2
  have h := absNorm_of_inertia Elkies28.K28SmallResidueTwo.Eleven.vTwo 11 2
    Elkies28.K28SmallResidueTwo.Eleven.vTwo_inertia
  norm_num at h ⊢
  exact h

theorem auxiliary_thirteen_absNorm :
    Elkies28.K28SmallResidueTwo.Thirteen.vTwo.asIdeal.absNorm = 169 := by
  letI : Elkies28.K28SmallResidueTwo.Thirteen.vTwo.asIdeal.LiesOver
      (Ideal.span {(13 : ℤ)}) := Elkies28.K28SmallResidueTwo.Thirteen.primeTwo.2.2
  have h := absNorm_of_inertia Elkies28.K28SmallResidueTwo.Thirteen.vTwo 13 2
    Elkies28.K28SmallResidueTwo.Thirteen.vTwo_inertia
  norm_num at h ⊢
  exact h

end Elkies28.NonScalar.PilotPrimeSemantics
