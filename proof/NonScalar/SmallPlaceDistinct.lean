import NonScalar.PilotPrimeSemantics
import K28GeneralKummer

/-!
# Distinctness of the small retained and auxiliary places

This is deliberately a bounded family: the first fifteen retained columns and
three degree-two auxiliary places.  The proofs use the actual Kummer--Dedekind
columns.  Ordinary-to-small separation takes a root certificate and its prime
as explicit inputs; it does not assert an unsupported global root family.
-/

open Polynomial NumberField IsDedekindDomain

set_option maxHeartbeats 800000

namespace Elkies28.NonScalar.SmallPlaceDistinct

open Elkies28 Elkies28.K28GlobalPrime Elkies28.K28Special
open Elkies28.K28PrimeTwo Elkies28.K28PrimeThree Elkies28.K28DyadicRelation
open Elkies28.K28OrdinaryPresentation Elkies28.K28CompactRoot
open Elkies28.K28SmallResidueTwo
open Elkies28.NonScalar.PrimeDistinct

local instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-- The actual retained small places in their original zero-based order. -/
noncomputable def smallPlace (i : Fin 15) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  ordinaryPrime (Fin.castLE (by omega) i)

/-- The corresponding audited columns, rather than new prime constructors. -/
noncomputable def smallColumn : Fin 15 → Elkies28.K28Column.Column :=
  ![column000, column001, column002, column003, column004, column005, column006,
    column007, column008, column009, column010, column011, column012, column013,
    column014]

/-- The prime numbers are separate lightweight data, making all finite
case distinctions computable without unfolding any ideal proof. -/
def smallRationalPrime : Fin 15 → ℕ := ![2, 2, 3, 3, 3, 5, 5, 5, 7, 11, 13, 17, 17, 19, 19]

@[simp] theorem smallColumn_rationalPrime (i : Fin 15) :
    (smallColumn i).rationalPrime = smallRationalPrime i := by
  fin_cases i <;> rfl

/-- The three actual degree-two auxiliary places. -/
noncomputable def auxiliaryPlace : Fin 3 → HeightOneSpectrum (𝓞 K28Cubic.K) :=
  ![Seven.vTwo, Eleven.vTwo, Thirteen.vTwo]

theorem smallPlace_eq_column (i : Fin 15) :
    smallPlace i = (smallColumn i).prime := by
  fin_cases i
  · exact GeneratedLookup.SpecialRows.ordinaryPrime_00000
  · exact GeneratedLookup.SpecialRows.ordinaryPrime_00001
  · exact GeneratedLookup.SpecialRows.ordinaryPrime_00002
  · exact GeneratedLookup.SpecialRows.ordinaryPrime_00003
  · exact GeneratedLookup.SpecialRows.ordinaryPrime_00004
  · exact GeneratedLookup.SpecialRows.ordinaryPrime_00005
  · exact GeneratedLookup.SpecialRows.ordinaryPrime_00006
  · exact GeneratedLookup.SpecialRows.ordinaryPrime_00007
  · exact GeneratedLookup.SpecialRows.ordinaryPrime_00008
  · exact GeneratedLookup.SpecialRows.ordinaryPrime_00009
  · exact GeneratedLookup.SpecialRows.ordinaryPrime_00010
  · exact GeneratedLookup.SpecialRows.ordinaryPrime_00011
  · exact GeneratedLookup.SpecialRows.ordinaryPrime_00012
  · exact GeneratedLookup.SpecialRows.ordinaryPrime_00013
  · exact GeneratedLookup.SpecialRows.ordinaryPrime_00014

/-- Different normalized factors give different actual height-one primes.
This is the direct Kummer--Dedekind equivalence, without importing the full
scalar factorization modules. -/
private theorem primeQ_ne_of_map_ne {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (Q R : ℤ[X])
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ)
    (hQ : Q.map (Int.castRingHom (ZMod p)) ∈
      NumberField.RingOfIntegers.monicFactorsMod θ p)
    (hR : R.map (Int.castRingHom (ZMod p)) ∈
      NumberField.RingOfIntegers.monicFactorsMod θ p)
    (hne : Q.map (Int.castRingHom (ZMod p)) ≠ R.map (Int.castRingHom (ZMod p))) :
    Elkies28.GeneralKummer.primeQ θ p Q hexp hQ ≠
      Elkies28.GeneralKummer.primeQ θ p R hexp hR := by
  intro heq
  apply hne
  have hs : Elkies28.GeneralKummer.primeOverQ θ p Q hexp hQ =
      Elkies28.GeneralKummer.primeOverQ θ p R hexp hR := by
    apply Subtype.ext
    exact congrArg HeightOneSpectrum.asIdeal heq
  have he' := congrArg (fun z : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp z : (ZMod p)[X])) hs
  simpa only [Elkies28.GeneralKummer.primeOverQ, Equiv.apply_symm_apply] using he'

/-- Different normalized factors give different actual height-one primes. -/
private theorem qadd_prime_ne {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime]
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ) (r s : ℕ)
    (hr : (Qadd r).map (Int.castRingHom (ZMod p)) ∈
      NumberField.RingOfIntegers.monicFactorsMod θ p)
    (hs : (Qadd s).map (Int.castRingHom (ZMod p)) ∈
      NumberField.RingOfIntegers.monicFactorsMod θ p)
    (hrs : (r : ZMod p) ≠ (s : ZMod p)) :
    Elkies28.GeneralKummer.primeQ θ p (Qadd r) hexp hr ≠
      Elkies28.GeneralKummer.primeQ θ p (Qadd s) hexp hs := by
  apply primeQ_ne_of_map_ne
  rw [Qadd_map, Qadd_map]
  intro h
  have h0 := congrArg (Polynomial.eval 0) h
  exact hrs (by simpa using h0)

/-- Different translated roots over three give distinct retained primes. -/
private theorem theta_prime_ne_three (r s : ℤ)
    (hr : hEval 3 (r : ZMod 3) = 0) (hs : hEval 3 (s : ZMod 3) = 0)
    (hrs : (r : ZMod 3) ≠ (s : ZMod 3)) :
    prime 3 r Elkies28.K28PrimeThree.not_three_dvd_exponent hr ≠
      prime 3 s Elkies28.K28PrimeThree.not_three_dvd_exponent hs := by
  change Elkies28.GeneralKummer.primeQ theta 3 (linearLift r)
      Elkies28.K28PrimeThree.not_three_dvd_exponent (linearLift_mem 3 r hr) ≠
    Elkies28.GeneralKummer.primeQ theta 3 (linearLift s)
      Elkies28.K28PrimeThree.not_three_dvd_exponent (linearLift_mem 3 s hs)
  apply primeQ_ne_of_map_ne
  rw [linearLift_map, linearLift_map]
  intro h
  have h0 := congrArg (Polynomial.eval 0) h
  exact hrs (by
    have hn : (-(r : ZMod 3)) = -(s : ZMod 3) := by simpa using h0
    exact neg_inj.mp hn)

theorem column000_ne_column001 : column000.prime ≠ column001.prime := by
  intro h
  have hi : dyadicThetaIdeal = Two.thetaAddOneIdeal :=
    congrArg HeightOneSpectrum.asIdeal h.symm
  have ht : theta ∈ Two.thetaAddOneIdeal := by
    rw [← hi]
    exact theta_mem_dyadicThetaIdeal
  have hsub := Two.thetaAddOneIdeal.sub_mem Two.thetaAddOne_mem ht
  have hone : (1 : 𝓞 K28Cubic.K) ∈ Two.thetaAddOneIdeal := by simpa using hsub
  exact Two.thetaAddOnePrime.isPrime.ne_top (Two.thetaAddOneIdeal.eq_top_iff_one.mpr hone)

theorem column001_ne_column000 : column001.prime ≠ column000.prime :=
  column000_ne_column001.symm

theorem column002_ne_column003 : column002.prime ≠ column003.prime :=
  theta_prime_ne_three 2 1 (by decide) (by decide) (by decide)

theorem column002_ne_column004 : column002.prime ≠ column004.prime :=
  theta_prime_ne_three 2 0 (by decide) (by decide) (by decide)

theorem column003_ne_column004 : column003.prime ≠ column004.prime :=
  theta_prime_ne_three 1 0 (by decide) (by decide) (by decide)

theorem column005_ne_column006 : column005.prime ≠ column006.prime :=
  qadd_prime_ne Elkies28.K28PrimeFive.eta 5
    Elkies28.K28PrimeFive.not_five_dvd_exponent_eta 4 2 Five.mem4 Five.mem2 (by decide)

theorem column005_ne_column007 : column005.prime ≠ column007.prime :=
  qadd_prime_ne Elkies28.K28PrimeFive.eta 5
    Elkies28.K28PrimeFive.not_five_dvd_exponent_eta 4 3 Five.mem4 Five.mem3 (by decide)

theorem column006_ne_column007 : column006.prime ≠ column007.prime :=
  qadd_prime_ne Elkies28.K28PrimeFive.eta 5
    Elkies28.K28PrimeFive.not_five_dvd_exponent_eta 2 3 Five.mem2 Five.mem3 (by decide)

theorem column011_ne_column012 : column011.prime ≠ column012.prime :=
  qadd_prime_ne Elkies28.IntermediatePrimes.delta 17
    Elkies28.IntermediatePrimes.not_seventeen_dvd_exponent_delta 4 9
    Seventeen.mem4 Seventeen.mem9 (by decide)

theorem column013_ne_column014 : column013.prime ≠ column014.prime :=
  qadd_prime_ne Elkies28.IntermediatePrimes.delta 19
    Elkies28.IntermediatePrimes.not_nineteen_dvd_exponent_delta 4 18
    Nineteen.mem4 Nineteen.mem18 (by decide)

/-- Columns over different rational primes are different maximal-order primes. -/
theorem smallPlace_ne_of_rationalPrime_ne {i j : Fin 15}
    (hp : (smallColumn i).rationalPrime ≠ (smallColumn j).rationalPrime) :
    smallPlace i ≠ smallPlace j := by
  letI : Fact (smallColumn i).rationalPrime.Prime := ⟨by
    rw [smallColumn_rationalPrime]
    fin_cases i <;> decide⟩
  rw [smallPlace_eq_column, smallPlace_eq_column]
  exact ne_of_primesOver_ne (p := (smallColumn i).rationalPrime)
    (q := (smallColumn j).rationalPrime) Fact.out (by fin_cases j <;> decide)
    (smallColumn i).mem_primesOver (smallColumn j).mem_primesOver hp

/-- Pairwise distinctness of precisely the first fifteen retained places. -/
theorem smallPlace_pairwise_ne {i j : Fin 15} (hij : i ≠ j) : smallPlace i ≠ smallPlace j := by
  by_cases hp : (smallColumn i).rationalPrime = (smallColumn j).rationalPrime
  · rw [smallColumn_rationalPrime, smallColumn_rationalPrime] at hp
    fin_cases i <;> fin_cases j <;> simp_all [smallPlace_eq_column, smallColumn, smallRationalPrime]
    · exact column000_ne_column001
    · exact column001_ne_column000
    · exact column002_ne_column003
    · exact column002_ne_column004
    · exact column002_ne_column003.symm
    · exact column003_ne_column004
    · exact column002_ne_column004.symm
    · exact column003_ne_column004.symm
    · exact column005_ne_column006
    · exact column005_ne_column007
    · exact column005_ne_column006.symm
    · exact column006_ne_column007
    · exact column005_ne_column007.symm
    · exact column006_ne_column007.symm
    · exact column011_ne_column012
    · exact column011_ne_column012.symm
    · exact column013_ne_column014
    · exact column013_ne_column014.symm
  · exact smallPlace_ne_of_rationalPrime_ne hp

theorem smallPlace_injective : Function.Injective smallPlace := by
  intro i j h
  by_contra hij
  exact smallPlace_pairwise_ne hij h

/-- A certified ordinary prime over a different rational prime is not small. -/
theorem primeOfCert_ne_smallPlace (c : RootCert) (i : Fin 15)
    (hp : c.p ≠ (smallColumn i).rationalPrime) :
    primeOfCert c ≠ smallPlace i := by
  letI : Fact (smallColumn i).rationalPrime.Prime := ⟨by
    rw [smallColumn_rationalPrime]
    fin_cases i <;> decide⟩
  rw [smallPlace_eq_column]
  exact ne_of_primesOver_ne (p := c.p) (q := (smallColumn i).rationalPrime)
    c.hp (by rw [smallColumn_rationalPrime]; fin_cases i <;> decide)
    (primeOfCert_mem_primesOver c) (smallColumn i).mem_primesOver hp

/-- In particular, every genuinely certified `p ≥ 29` is separate from all
fifteen small places. -/
theorem primeOfCert_ne_smallPlace_of_p_ge_29 (c : RootCert) (i : Fin 15)
    (hp : 29 ≤ c.p) : primeOfCert c ≠ smallPlace i := by
  apply primeOfCert_ne_smallPlace
  fin_cases i <;> norm_num [smallRationalPrime] <;> omega

/-- Transport the preceding statement to an actual retained ordinary prime. -/
theorem ordinaryPrime_ne_smallPlace_of_cert (j : Fin 92638) (c : RootCert)
    (hc : ordinaryPrime j = primeOfCert c) (i : Fin 15) (hp : 29 ≤ c.p) :
    ordinaryPrime j ≠ smallPlace i := by
  rw [hc]
  exact primeOfCert_ne_smallPlace_of_p_ge_29 c i hp

/-- Actual small-place membership also handles the three degree-two primes. -/
theorem primeOfCert_ne_auxiliarySeven (c : RootCert) (hp : c.p ≠ 7) :
    primeOfCert c ≠ Seven.vTwo := by
  exact ne_of_primesOver_ne (p := c.p) (q := 7) c.hp (by decide)
    (primeOfCert_mem_primesOver c) Seven.primeTwo.2 hp

theorem primeOfCert_ne_auxiliaryEleven (c : RootCert) (hp : c.p ≠ 11) :
    primeOfCert c ≠ Eleven.vTwo := by
  exact ne_of_primesOver_ne (p := c.p) (q := 11) c.hp (by decide)
    (primeOfCert_mem_primesOver c) Eleven.primeTwo.2 hp

theorem primeOfCert_ne_auxiliaryThirteen (c : RootCert) (hp : c.p ≠ 13) :
    primeOfCert c ≠ Thirteen.vTwo := by
  exact ne_of_primesOver_ne (p := c.p) (q := 13) c.hp (by decide)
    (primeOfCert_mem_primesOver c) Thirteen.primeTwo.2 hp

theorem ordinaryPrime_ne_auxiliaryPlace_of_cert (j : Fin 92638) (c : RootCert)
    (hc : ordinaryPrime j = primeOfCert c) (i : Fin 3) (hp : 29 ≤ c.p) :
    ordinaryPrime j ≠ auxiliaryPlace i := by
  rw [hc]
  fin_cases i
  · exact primeOfCert_ne_auxiliarySeven c (by omega)
  · exact primeOfCert_ne_auxiliaryEleven c (by omega)
  · exact primeOfCert_ne_auxiliaryThirteen c (by omega)

/-- Two genuinely certified ordinary columns over different rational primes are
also pairwise distinct.  This covers the larger ordinary supports without any
small-place enumeration. -/
theorem ordinaryPrime_ne_ordinaryPrime_of_cert (j k : Fin 92638) (c d : RootCert)
    (hc : ordinaryPrime j = primeOfCert c) (hd : ordinaryPrime k = primeOfCert d)
    (hp : c.p ≠ d.p) : ordinaryPrime j ≠ ordinaryPrime k := by
  rw [hc, hd]
  exact primeOfCert_ne_of_p_ne c d hp

private theorem ne_of_absNorm_ne {v w : HeightOneSpectrum (𝓞 K28Cubic.K)}
    (h : v.asIdeal.absNorm ≠ w.asIdeal.absNorm) : v ≠ w := by
  intro heq
  subst w
  exact h rfl

@[simp] theorem smallPlace_absNorm (i : Fin 15) :
    (smallPlace i).asIdeal.absNorm = (smallColumn i).rationalPrime := by
  rw [smallPlace_eq_column]
  fin_cases i
  · exact PilotPrimeSemantics.retained_00000_absNorm
  · exact PilotPrimeSemantics.retained_00001_absNorm
  · exact PilotPrimeSemantics.retained_00002_absNorm
  · exact PilotPrimeSemantics.retained_00003_absNorm
  · exact PilotPrimeSemantics.retained_00004_absNorm
  · exact PilotPrimeSemantics.retained_00005_absNorm
  · exact PilotPrimeSemantics.retained_00006_absNorm
  · exact PilotPrimeSemantics.retained_00007_absNorm
  · exact PilotPrimeSemantics.retained_00008_absNorm
  · exact PilotPrimeSemantics.retained_00009_absNorm
  · exact PilotPrimeSemantics.retained_00010_absNorm
  · exact PilotPrimeSemantics.retained_00011_absNorm
  · exact PilotPrimeSemantics.retained_00012_absNorm
  · exact PilotPrimeSemantics.retained_00013_absNorm
  · exact PilotPrimeSemantics.retained_00014_absNorm

/-- The norm squares distinguish every small place from every auxiliary place,
including the small and auxiliary places over the same rational prime. -/
theorem smallPlace_ne_auxiliaryPlace (i : Fin 15) (j : Fin 3) :
    smallPlace i ≠ auxiliaryPlace j := by
  apply ne_of_absNorm_ne
  rw [smallPlace_absNorm, smallColumn_rationalPrime]
  fin_cases j
  · change smallRationalPrime i ≠ Seven.vTwo.asIdeal.absNorm
    rw [PilotPrimeSemantics.auxiliary_seven_absNorm]
    fin_cases i <;> norm_num [smallRationalPrime]
  · change smallRationalPrime i ≠ Eleven.vTwo.asIdeal.absNorm
    rw [PilotPrimeSemantics.auxiliary_eleven_absNorm]
    fin_cases i <;> norm_num [smallRationalPrime]
  · change smallRationalPrime i ≠ Thirteen.vTwo.asIdeal.absNorm
    rw [PilotPrimeSemantics.auxiliary_thirteen_absNorm]
    fin_cases i <;> norm_num [smallRationalPrime]

 theorem auxiliaryPlace_pairwise_ne {i j : Fin 3} (hij : i ≠ j) :
    auxiliaryPlace i ≠ auxiliaryPlace j := by
  fin_cases i <;> fin_cases j <;> simp_all
  · exact ne_of_primesOver_ne (p := 7) (q := 11) (by decide) (by decide) Seven.primeTwo.2 Eleven.primeTwo.2 (by decide)
  · exact ne_of_primesOver_ne (p := 7) (q := 13) (by decide) (by decide) Seven.primeTwo.2 Thirteen.primeTwo.2 (by decide)
  · exact (ne_of_primesOver_ne (p := 7) (q := 11) (by decide) (by decide) Seven.primeTwo.2 Eleven.primeTwo.2 (by decide)).symm
  · exact ne_of_primesOver_ne (p := 11) (q := 13) (by decide) (by decide) Eleven.primeTwo.2 Thirteen.primeTwo.2 (by decide)
  · exact (ne_of_primesOver_ne (p := 7) (q := 13) (by decide) (by decide) Seven.primeTwo.2 Thirteen.primeTwo.2 (by decide)).symm
  · exact (ne_of_primesOver_ne (p := 11) (q := 13) (by decide) (by decide) Eleven.primeTwo.2 Thirteen.primeTwo.2 (by decide)).symm

#print axioms Elkies28.NonScalar.SmallPlaceDistinct.smallPlace_pairwise_ne
#print axioms Elkies28.NonScalar.SmallPlaceDistinct.primeOfCert_ne_smallPlace_of_p_ge_29
#print axioms Elkies28.NonScalar.SmallPlaceDistinct.smallPlace_ne_auxiliaryPlace
#print axioms Elkies28.NonScalar.SmallPlaceDistinct.auxiliaryPlace_pairwise_ne

end Elkies28.NonScalar.SmallPlaceDistinct
