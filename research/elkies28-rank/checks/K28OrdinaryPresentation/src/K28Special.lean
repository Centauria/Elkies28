import K28Column
import K28PrimeFive
import K28PrimeSeven
import K28PrimeElevenThirteen
import IntermediateFibres
import K28RepeatedRoots
import K28DyadicRelation

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28Special

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28GlobalPrime Elkies28.K28RootDatum
open Elkies28.K28Column Elkies28.GeneralKummer

set_option maxHeartbeats 1000000

local instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 48463) := ⟨by norm_num⟩

/-- The linear polynomial `X + n` over the integers. -/
def Qadd (n : ℕ) : ℤ[X] := X + C (n : ℤ)

lemma Qadd_map (p n : ℕ) : (Qadd n).map (Int.castRingHom (ZMod p)) =
    X + C (n : ZMod p) := by
  simp [Qadd, C_ofNat]

/-- Package a checked Kummer--Dedekind factor as a raw K28 column. -/
noncomputable def qColumn (raw p : ℕ) [Fact p.Prime] (θ : 𝓞 K28Cubic.K) (Q : ℤ[X])
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ)
    (hQ : Q.map (Int.castRingHom (ZMod p)) ∈
      NumberField.RingOfIntegers.monicFactorsMod θ p) : Column :=
  ofPrime raw p (primeQ θ p Q hexp hQ) (primeQ_mem θ p Q hexp hQ)

/-- Package a root of the canonical monic model as a raw K28 column. -/
noncomputable def thetaColumn (raw p : ℕ) [Fact p.Prime] (t : ℤ)
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent theta)
    (ht : hEval p (t : ZMod p) = 0) : Column :=
  ofPrime raw p (Elkies28.K28GlobalPrime.prime p t hexp ht)
    (primeOver p t hexp ht).2

namespace Two

open Elkies28.K28PrimeTwo Elkies28.K28DyadicRelation

/-- The second dyadic ideal is chosen by its shifted-root membership property. -/
noncomputable def thetaAddOneIdeal : Ideal (𝓞 K28Cubic.K) :=
  Classical.choose exists_prime_two_theta_add_one

theorem thetaAddOneIdeal_mem : thetaAddOneIdeal ∈
    (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (Classical.choose_spec exists_prime_two_theta_add_one).1

theorem thetaAddOne_mem : theta + 1 ∈ thetaAddOneIdeal :=
  (Classical.choose_spec exists_prime_two_theta_add_one).2

noncomputable def thetaAddOnePrime : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := thetaAddOneIdeal
  isPrime := thetaAddOneIdeal_mem.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) thetaAddOneIdeal_mem

end Two

/-- Raw column 0 (`2 j1`): shifted residue root `theta + 1 = 0`. -/
noncomputable def column000 : Column :=
  ofPrime 0 2 Two.thetaAddOnePrime Two.thetaAddOneIdeal_mem

/-- Raw column 1 (`2 j2`): residue root `theta = 0`, with explicit norm two. -/
noncomputable def column001 : Column :=
  ofPrime 1 2 Elkies28.K28DyadicRelation.dyadicThetaPrime
    Elkies28.K28DyadicRelation.dyadicThetaIdeal_mem_primesOver_two

namespace Three
local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
end Three

/-- Raw columns 2,3,4: translated roots `2,1,0`, respectively. -/
noncomputable def column002 : Column :=
  thetaColumn 2 3 2 not_three_dvd_exponent (by decide)
noncomputable def column003 : Column :=
  thetaColumn 3 3 1 not_three_dvd_exponent (by decide)
noncomputable def column004 : Column :=
  thetaColumn 4 3 0 not_three_dvd_exponent (by decide)

namespace Five

open Elkies28.K28PrimeFive

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

lemma mem4 : (Qadd 4).map (Int.castRingHom (ZMod 5)) ∈
    NumberField.RingOfIntegers.monicFactorsMod eta 5 := by
  change (Qadd 4).map (Int.castRingHom (ZMod 5)) ∈
    (normalizedFactors ((minpoly ℤ eta).map (Int.castRingHom (ZMod 5)))).toFinset
  rw [minpoly_eta, normalizedFactors_q_map_five, Qadd_map]
  simp [fiveFactors]

lemma mem2 : (Qadd 2).map (Int.castRingHom (ZMod 5)) ∈
    NumberField.RingOfIntegers.monicFactorsMod eta 5 := by
  change (Qadd 2).map (Int.castRingHom (ZMod 5)) ∈
    (normalizedFactors ((minpoly ℤ eta).map (Int.castRingHom (ZMod 5)))).toFinset
  rw [minpoly_eta, normalizedFactors_q_map_five, Qadd_map]
  simp [fiveFactors]

lemma mem3 : (Qadd 3).map (Int.castRingHom (ZMod 5)) ∈
    NumberField.RingOfIntegers.monicFactorsMod eta 5 := by
  change (Qadd 3).map (Int.castRingHom (ZMod 5)) ∈
    (normalizedFactors ((minpoly ℤ eta).map (Int.castRingHom (ZMod 5)))).toFinset
  rw [minpoly_eta, normalizedFactors_q_map_five, Qadd_map]
  simp [fiveFactors]

end Five

/-- Raw columns 5,6,7 have auxiliary-generator factors `X+4,X+2,X+3`.
This is their certified residue-generator order, not a numerical sort. -/
noncomputable def column005 : Column := qColumn 5 5 Elkies28.K28PrimeFive.eta (Qadd 4)
  Elkies28.K28PrimeFive.not_five_dvd_exponent_eta Five.mem4
noncomputable def column006 : Column := qColumn 6 5 Elkies28.K28PrimeFive.eta (Qadd 2)
  Elkies28.K28PrimeFive.not_five_dvd_exponent_eta Five.mem2
noncomputable def column007 : Column := qColumn 7 5 Elkies28.K28PrimeFive.eta (Qadd 3)
  Elkies28.K28PrimeFive.not_five_dvd_exponent_eta Five.mem3

namespace Seven

open Elkies28.K28PrimeSeven

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

lemma mem4 : (Qadd 4).map (Int.castRingHom (ZMod 7)) ∈
    NumberField.RingOfIntegers.monicFactorsMod eta 7 := by
  change (Qadd 4).map (Int.castRingHom (ZMod 7)) ∈
    (normalizedFactors ((minpoly ℤ eta).map (Int.castRingHom (ZMod 7)))).toFinset
  rw [minpoly_eta, normalizedFactors_q_map_seven, Qadd_map]
  simp [sevenFactors]

end Seven

/-- The unique retained degree-one prime above 7. -/
noncomputable def column008 : Column := qColumn 8 7 Elkies28.K28PrimeSeven.eta (Qadd 4)
  Elkies28.K28PrimeSeven.not_seven_dvd_exponent_eta Seven.mem4

namespace Eleven

open Elkies28.K28EtaGenerator Elkies28.K28PrimeElevenThirteen.Eleven

local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

lemma mem3 : (Qadd 3).map (Int.castRingHom (ZMod 11)) ∈
    NumberField.RingOfIntegers.monicFactorsMod eta 11 := by
  change (Qadd 3).map (Int.castRingHom (ZMod 11)) ∈
    (normalizedFactors ((minpoly ℤ eta).map (Int.castRingHom (ZMod 11)))).toFinset
  rw [minpoly_eta, normalizedFactors_q, Qadd_map]
  simp [Elkies28.K28PrimeElevenThirteen.Eleven.factors]

end Eleven

/-- The unique retained degree-one prime above 11. -/
noncomputable def column009 : Column := qColumn 9 11 Elkies28.K28EtaGenerator.eta (Qadd 3)
  Elkies28.K28PrimeElevenThirteen.Eleven.not_dvd_exponent Eleven.mem3

namespace Thirteen

open Elkies28.K28EtaGenerator Elkies28.K28PrimeElevenThirteen.Thirteen

local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

lemma mem9 : (Qadd 9).map (Int.castRingHom (ZMod 13)) ∈
    NumberField.RingOfIntegers.monicFactorsMod eta 13 := by
  change (Qadd 9).map (Int.castRingHom (ZMod 13)) ∈
    (normalizedFactors ((minpoly ℤ eta).map (Int.castRingHom (ZMod 13)))).toFinset
  rw [minpoly_eta, normalizedFactors_q, Qadd_map]
  simp [Elkies28.K28PrimeElevenThirteen.Thirteen.factors]

end Thirteen

/-- The unique retained degree-one prime above 13. -/
noncomputable def column010 : Column := qColumn 10 13 Elkies28.K28EtaGenerator.eta (Qadd 9)
  Elkies28.K28PrimeElevenThirteen.Thirteen.not_dvd_exponent Thirteen.mem9

namespace Seventeen

open Elkies28.IntermediatePrimes

local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

lemma mem4 : (Qadd 4).map (Int.castRingHom (ZMod 17)) ∈
    NumberField.RingOfIntegers.monicFactorsMod delta 17 := by
  change (Qadd 4).map (Int.castRingHom (ZMod 17)) ∈
    (normalizedFactors ((minpoly ℤ delta).map (Int.castRingHom (ZMod 17)))).toFinset
  rw [minpoly_delta, normalizedFactors_deltaPoly_seventeen, Qadd_map]
  simp [seventeenFactors]

lemma mem9 : (Qadd 9).map (Int.castRingHom (ZMod 17)) ∈
    NumberField.RingOfIntegers.monicFactorsMod delta 17 := by
  change (Qadd 9).map (Int.castRingHom (ZMod 17)) ∈
    (normalizedFactors ((minpoly ℤ delta).map (Int.castRingHom (ZMod 17)))).toFinset
  rw [minpoly_delta, normalizedFactors_deltaPoly_seventeen, Qadd_map]
  simp [seventeenFactors]

end Seventeen

/-- Raw 17 `j1` is the repeated (ramification two) factor; `j2` is simple. -/
noncomputable def column011 : Column := qColumn 11 17 IntermediatePrimes.delta (Qadd 4)
  IntermediatePrimes.not_seventeen_dvd_exponent_delta Seventeen.mem4
noncomputable def column012 : Column := qColumn 12 17 IntermediatePrimes.delta (Qadd 9)
  IntermediatePrimes.not_seventeen_dvd_exponent_delta Seventeen.mem9

namespace Nineteen

open Elkies28.IntermediatePrimes

local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩

lemma mem4 : (Qadd 4).map (Int.castRingHom (ZMod 19)) ∈
    NumberField.RingOfIntegers.monicFactorsMod delta 19 := by
  change (Qadd 4).map (Int.castRingHom (ZMod 19)) ∈
    (normalizedFactors ((minpoly ℤ delta).map (Int.castRingHom (ZMod 19)))).toFinset
  rw [minpoly_delta, normalizedFactors_deltaPoly_nineteen, Qadd_map]
  simp [nineteenFactors]

lemma mem18 : (Qadd 18).map (Int.castRingHom (ZMod 19)) ∈
    NumberField.RingOfIntegers.monicFactorsMod delta 19 := by
  change (Qadd 18).map (Int.castRingHom (ZMod 19)) ∈
    (normalizedFactors ((minpoly ℤ delta).map (Int.castRingHom (ZMod 19)))).toFinset
  rw [minpoly_delta, normalizedFactors_deltaPoly_nineteen, Qadd_map]
  simp [nineteenFactors]

end Nineteen

/-- Raw 19 `j1` is the simple factor; `j2` is repeated (ramification two). -/
noncomputable def column013 : Column := qColumn 13 19 IntermediatePrimes.delta (Qadd 4)
  IntermediatePrimes.not_nineteen_dvd_exponent_delta Nineteen.mem4
noncomputable def column014 : Column := qColumn 14 19 IntermediatePrimes.delta (Qadd 18)
  IntermediatePrimes.not_nineteen_dvd_exponent_delta Nineteen.mem18

namespace Big48463

open Elkies28.K28RepeatedRoots.Big48463
local instance : Fact (Nat.Prime 48463) := ⟨by norm_num⟩
end Big48463

/-- Raw 48463 `j1` is the repeated root 5956; `j2` is the simple root 36551. -/
noncomputable def column4899 : Column :=
  thetaColumn 4899 48463 5956 Elkies28.K28RepeatedRoots.Big48463.not_dvd_exponent (by decide)
noncomputable def column4900 : Column :=
  thetaColumn 4900 48463 36551 Elkies28.K28RepeatedRoots.Big48463.not_dvd_exponent (by decide)

/-- All exceptional columns, in their original zero-based raw order. -/
noncomputable def specialData : List Column :=
  [column000, column001, column002, column003, column004, column005, column006,
   column007, column008, column009, column010, column011, column012, column013,
   column014, column4899, column4900]

theorem specialData_length : specialData.length = 17 := by decide

theorem specialData_rawColumns : specialData.map Column.rawColumn =
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4899, 4900] := by
  decide

#print axioms Elkies28.K28Special.specialData_rawColumns
#print axioms Elkies28.K28Special.specialData

end
end Elkies28.K28Special
