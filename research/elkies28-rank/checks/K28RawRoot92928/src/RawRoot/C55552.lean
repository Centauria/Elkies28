import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block55552
theorem hp689389 : Nat.Prime 689389 := by norm_num
theorem hc1689389 : (K28Cubic.c1 : ZMod 689389) ≠ 0 := by decide
theorem hpExp689389 : ¬ 689389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689411 : Nat.Prime 689411 := by norm_num
theorem hc1689411 : (K28Cubic.c1 : ZMod 689411) ≠ 0 := by decide
theorem hpExp689411 : ¬ 689411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689441 : Nat.Prime 689441 := by norm_num
theorem hc1689441 : (K28Cubic.c1 : ZMod 689441) ≠ 0 := by decide
theorem hpExp689441 : ¬ 689441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689461 : Nat.Prime 689461 := by norm_num
theorem hc1689461 : (K28Cubic.c1 : ZMod 689461) ≠ 0 := by decide
theorem hpExp689461 : ¬ 689461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689509 : Nat.Prime 689509 := by norm_num
theorem hc1689509 : (K28Cubic.c1 : ZMod 689509) ≠ 0 := by decide
theorem hpExp689509 : ¬ 689509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689551 : Nat.Prime 689551 := by norm_num
theorem hc1689551 : (K28Cubic.c1 : ZMod 689551) ≠ 0 := by decide
theorem hpExp689551 : ¬ 689551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689561 : Nat.Prime 689561 := by norm_num
theorem hc1689561 : (K28Cubic.c1 : ZMod 689561) ≠ 0 := by decide
theorem hpExp689561 : ¬ 689561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689581 : Nat.Prime 689581 := by norm_num
theorem hc1689581 : (K28Cubic.c1 : ZMod 689581) ≠ 0 := by decide
theorem hpExp689581 : ¬ 689581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689587 : Nat.Prime 689587 := by norm_num
theorem hc1689587 : (K28Cubic.c1 : ZMod 689587) ≠ 0 := by decide
theorem hpExp689587 : ¬ 689587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689597 : Nat.Prime 689597 := by norm_num
theorem hc1689597 : (K28Cubic.c1 : ZMod 689597) ≠ 0 := by decide
theorem hpExp689597 : ¬ 689597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689599 : Nat.Prime 689599 := by norm_num
theorem hc1689599 : (K28Cubic.c1 : ZMod 689599) ≠ 0 := by decide
theorem hpExp689599 : ¬ 689599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689603 : Nat.Prime 689603 := by norm_num
theorem hc1689603 : (K28Cubic.c1 : ZMod 689603) ≠ 0 := by decide
theorem hpExp689603 : ¬ 689603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689621 : Nat.Prime 689621 := by norm_num
theorem hc1689621 : (K28Cubic.c1 : ZMod 689621) ≠ 0 := by decide
theorem hpExp689621 : ¬ 689621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689641 : Nat.Prime 689641 := by norm_num
theorem hc1689641 : (K28Cubic.c1 : ZMod 689641) ≠ 0 := by decide
theorem hpExp689641 : ¬ 689641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689693 : Nat.Prime 689693 := by norm_num
theorem hc1689693 : (K28Cubic.c1 : ZMod 689693) ≠ 0 := by decide
theorem hpExp689693 : ¬ 689693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689699 : Nat.Prime 689699 := by norm_num
theorem hc1689699 : (K28Cubic.c1 : ZMod 689699) ≠ 0 := by decide
theorem hpExp689699 : ¬ 689699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689713 : Nat.Prime 689713 := by norm_num
theorem hc1689713 : (K28Cubic.c1 : ZMod 689713) ≠ 0 := by decide
theorem hpExp689713 : ¬ 689713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689723 : Nat.Prime 689723 := by norm_num
theorem hc1689723 : (K28Cubic.c1 : ZMod 689723) ≠ 0 := by decide
theorem hpExp689723 : ¬ 689723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689761 : Nat.Prime 689761 := by norm_num
theorem hc1689761 : (K28Cubic.c1 : ZMod 689761) ≠ 0 := by decide
theorem hpExp689761 : ¬ 689761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689771 : Nat.Prime 689771 := by norm_num
theorem hc1689771 : (K28Cubic.c1 : ZMod 689771) ≠ 0 := by decide
theorem hpExp689771 : ¬ 689771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689779 : Nat.Prime 689779 := by norm_num
theorem hc1689779 : (K28Cubic.c1 : ZMod 689779) ≠ 0 := by decide
theorem hpExp689779 : ¬ 689779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689803 : Nat.Prime 689803 := by norm_num
theorem hc1689803 : (K28Cubic.c1 : ZMod 689803) ≠ 0 := by decide
theorem hpExp689803 : ¬ 689803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689827 : Nat.Prime 689827 := by norm_num
theorem hc1689827 : (K28Cubic.c1 : ZMod 689827) ≠ 0 := by decide
theorem hpExp689827 : ¬ 689827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689831 : Nat.Prime 689831 := by norm_num
theorem hc1689831 : (K28Cubic.c1 : ZMod 689831) ≠ 0 := by decide
theorem hpExp689831 : ¬ 689831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689851 : Nat.Prime 689851 := by norm_num
theorem hc1689851 : (K28Cubic.c1 : ZMod 689851) ≠ 0 := by decide
theorem hpExp689851 : ¬ 689851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689867 : Nat.Prime 689867 := by norm_num
theorem hc1689867 : (K28Cubic.c1 : ZMod 689867) ≠ 0 := by decide
theorem hpExp689867 : ¬ 689867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689869 : Nat.Prime 689869 := by norm_num
theorem hc1689869 : (K28Cubic.c1 : ZMod 689869) ≠ 0 := by decide
theorem hpExp689869 : ¬ 689869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689873 : Nat.Prime 689873 := by norm_num
theorem hc1689873 : (K28Cubic.c1 : ZMod 689873) ≠ 0 := by decide
theorem hpExp689873 : ¬ 689873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689891 : Nat.Prime 689891 := by norm_num
theorem hc1689891 : (K28Cubic.c1 : ZMod 689891) ≠ 0 := by decide
theorem hpExp689891 : ¬ 689891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689893 : Nat.Prime 689893 := by norm_num
theorem hc1689893 : (K28Cubic.c1 : ZMod 689893) ≠ 0 := by decide
theorem hpExp689893 : ¬ 689893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689903 : Nat.Prime 689903 := by norm_num
theorem hc1689903 : (K28Cubic.c1 : ZMod 689903) ≠ 0 := by decide
theorem hpExp689903 : ¬ 689903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689929 : Nat.Prime 689929 := by norm_num
theorem hc1689929 : (K28Cubic.c1 : ZMod 689929) ≠ 0 := by decide
theorem hpExp689929 : ¬ 689929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689951 : Nat.Prime 689951 := by norm_num
theorem hc1689951 : (K28Cubic.c1 : ZMod 689951) ≠ 0 := by decide
theorem hpExp689951 : ¬ 689951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689957 : Nat.Prime 689957 := by norm_num
theorem hc1689957 : (K28Cubic.c1 : ZMod 689957) ≠ 0 := by decide
theorem hpExp689957 : ¬ 689957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689959 : Nat.Prime 689959 := by norm_num
theorem hc1689959 : (K28Cubic.c1 : ZMod 689959) ≠ 0 := by decide
theorem hpExp689959 : ¬ 689959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689963 : Nat.Prime 689963 := by norm_num
theorem hc1689963 : (K28Cubic.c1 : ZMod 689963) ≠ 0 := by decide
theorem hpExp689963 : ¬ 689963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689981 : Nat.Prime 689981 := by norm_num
theorem hc1689981 : (K28Cubic.c1 : ZMod 689981) ≠ 0 := by decide
theorem hpExp689981 : ¬ 689981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp689987 : Nat.Prime 689987 := by norm_num
theorem hc1689987 : (K28Cubic.c1 : ZMod 689987) ≠ 0 := by decide
theorem hpExp689987 : ¬ 689987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 689987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690037 : Nat.Prime 690037 := by norm_num
theorem hc1690037 : (K28Cubic.c1 : ZMod 690037) ≠ 0 := by decide
theorem hpExp690037 : ¬ 690037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690073 : Nat.Prime 690073 := by norm_num
theorem hc1690073 : (K28Cubic.c1 : ZMod 690073) ≠ 0 := by decide
theorem hpExp690073 : ¬ 690073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690103 : Nat.Prime 690103 := by norm_num
theorem hc1690103 : (K28Cubic.c1 : ZMod 690103) ≠ 0 := by decide
theorem hpExp690103 : ¬ 690103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690127 : Nat.Prime 690127 := by norm_num
theorem hc1690127 : (K28Cubic.c1 : ZMod 690127) ≠ 0 := by decide
theorem hpExp690127 : ¬ 690127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690139 : Nat.Prime 690139 := by norm_num
theorem hc1690139 : (K28Cubic.c1 : ZMod 690139) ≠ 0 := by decide
theorem hpExp690139 : ¬ 690139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690143 : Nat.Prime 690143 := by norm_num
theorem hc1690143 : (K28Cubic.c1 : ZMod 690143) ≠ 0 := by decide
theorem hpExp690143 : ¬ 690143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690163 : Nat.Prime 690163 := by norm_num
theorem hc1690163 : (K28Cubic.c1 : ZMod 690163) ≠ 0 := by decide
theorem hpExp690163 : ¬ 690163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690233 : Nat.Prime 690233 := by norm_num
theorem hc1690233 : (K28Cubic.c1 : ZMod 690233) ≠ 0 := by decide
theorem hpExp690233 : ¬ 690233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690259 : Nat.Prime 690259 := by norm_num
theorem hc1690259 : (K28Cubic.c1 : ZMod 690259) ≠ 0 := by decide
theorem hpExp690259 : ¬ 690259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690269 : Nat.Prime 690269 := by norm_num
theorem hc1690269 : (K28Cubic.c1 : ZMod 690269) ≠ 0 := by decide
theorem hpExp690269 : ¬ 690269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690271 : Nat.Prime 690271 := by norm_num
theorem hc1690271 : (K28Cubic.c1 : ZMod 690271) ≠ 0 := by decide
theorem hpExp690271 : ¬ 690271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690281 : Nat.Prime 690281 := by norm_num
theorem hc1690281 : (K28Cubic.c1 : ZMod 690281) ≠ 0 := by decide
theorem hpExp690281 : ¬ 690281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690323 : Nat.Prime 690323 := by norm_num
theorem hc1690323 : (K28Cubic.c1 : ZMod 690323) ≠ 0 := by decide
theorem hpExp690323 : ¬ 690323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690367 : Nat.Prime 690367 := by norm_num
theorem hc1690367 : (K28Cubic.c1 : ZMod 690367) ≠ 0 := by decide
theorem hpExp690367 : ¬ 690367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690377 : Nat.Prime 690377 := by norm_num
theorem hc1690377 : (K28Cubic.c1 : ZMod 690377) ≠ 0 := by decide
theorem hpExp690377 : ¬ 690377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690397 : Nat.Prime 690397 := by norm_num
theorem hc1690397 : (K28Cubic.c1 : ZMod 690397) ≠ 0 := by decide
theorem hpExp690397 : ¬ 690397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690407 : Nat.Prime 690407 := by norm_num
theorem hc1690407 : (K28Cubic.c1 : ZMod 690407) ≠ 0 := by decide
theorem hpExp690407 : ¬ 690407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690419 : Nat.Prime 690419 := by norm_num
theorem hc1690419 : (K28Cubic.c1 : ZMod 690419) ≠ 0 := by decide
theorem hpExp690419 : ¬ 690419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690427 : Nat.Prime 690427 := by norm_num
theorem hc1690427 : (K28Cubic.c1 : ZMod 690427) ≠ 0 := by decide
theorem hpExp690427 : ¬ 690427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690439 : Nat.Prime 690439 := by norm_num
theorem hc1690439 : (K28Cubic.c1 : ZMod 690439) ≠ 0 := by decide
theorem hpExp690439 : ¬ 690439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690467 : Nat.Prime 690467 := by norm_num
theorem hc1690467 : (K28Cubic.c1 : ZMod 690467) ≠ 0 := by decide
theorem hpExp690467 : ¬ 690467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690509 : Nat.Prime 690509 := by norm_num
theorem hc1690509 : (K28Cubic.c1 : ZMod 690509) ≠ 0 := by decide
theorem hpExp690509 : ¬ 690509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690511 : Nat.Prime 690511 := by norm_num
theorem hc1690511 : (K28Cubic.c1 : ZMod 690511) ≠ 0 := by decide
theorem hpExp690511 : ¬ 690511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690533 : Nat.Prime 690533 := by norm_num
theorem hc1690533 : (K28Cubic.c1 : ZMod 690533) ≠ 0 := by decide
theorem hpExp690533 : ¬ 690533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690541 : Nat.Prime 690541 := by norm_num
theorem hc1690541 : (K28Cubic.c1 : ZMod 690541) ≠ 0 := by decide
theorem hpExp690541 : ¬ 690541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690553 : Nat.Prime 690553 := by norm_num
theorem hc1690553 : (K28Cubic.c1 : ZMod 690553) ≠ 0 := by decide
theorem hpExp690553 : ¬ 690553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690583 : Nat.Prime 690583 := by norm_num
theorem hc1690583 : (K28Cubic.c1 : ZMod 690583) ≠ 0 := by decide
theorem hpExp690583 : ¬ 690583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690589 : Nat.Prime 690589 := by norm_num
theorem hc1690589 : (K28Cubic.c1 : ZMod 690589) ≠ 0 := by decide
theorem hpExp690589 : ¬ 690589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690607 : Nat.Prime 690607 := by norm_num
theorem hc1690607 : (K28Cubic.c1 : ZMod 690607) ≠ 0 := by decide
theorem hpExp690607 : ¬ 690607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690611 : Nat.Prime 690611 := by norm_num
theorem hc1690611 : (K28Cubic.c1 : ZMod 690611) ≠ 0 := by decide
theorem hpExp690611 : ¬ 690611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690629 : Nat.Prime 690629 := by norm_num
theorem hc1690629 : (K28Cubic.c1 : ZMod 690629) ≠ 0 := by decide
theorem hpExp690629 : ¬ 690629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690661 : Nat.Prime 690661 := by norm_num
theorem hc1690661 : (K28Cubic.c1 : ZMod 690661) ≠ 0 := by decide
theorem hpExp690661 : ¬ 690661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690673 : Nat.Prime 690673 := by norm_num
theorem hc1690673 : (K28Cubic.c1 : ZMod 690673) ≠ 0 := by decide
theorem hpExp690673 : ¬ 690673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690689 : Nat.Prime 690689 := by norm_num
theorem hc1690689 : (K28Cubic.c1 : ZMod 690689) ≠ 0 := by decide
theorem hpExp690689 : ¬ 690689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690719 : Nat.Prime 690719 := by norm_num
theorem hc1690719 : (K28Cubic.c1 : ZMod 690719) ≠ 0 := by decide
theorem hpExp690719 : ¬ 690719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690757 : Nat.Prime 690757 := by norm_num
theorem hc1690757 : (K28Cubic.c1 : ZMod 690757) ≠ 0 := by decide
theorem hpExp690757 : ¬ 690757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690817 : Nat.Prime 690817 := by norm_num
theorem hc1690817 : (K28Cubic.c1 : ZMod 690817) ≠ 0 := by decide
theorem hpExp690817 : ¬ 690817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690839 : Nat.Prime 690839 := by norm_num
theorem hc1690839 : (K28Cubic.c1 : ZMod 690839) ≠ 0 := by decide
theorem hpExp690839 : ¬ 690839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690841 : Nat.Prime 690841 := by norm_num
theorem hc1690841 : (K28Cubic.c1 : ZMod 690841) ≠ 0 := by decide
theorem hpExp690841 : ¬ 690841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690869 : Nat.Prime 690869 := by norm_num
theorem hc1690869 : (K28Cubic.c1 : ZMod 690869) ≠ 0 := by decide
theorem hpExp690869 : ¬ 690869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690871 : Nat.Prime 690871 := by norm_num
theorem hc1690871 : (K28Cubic.c1 : ZMod 690871) ≠ 0 := by decide
theorem hpExp690871 : ¬ 690871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690887 : Nat.Prime 690887 := by norm_num
theorem hc1690887 : (K28Cubic.c1 : ZMod 690887) ≠ 0 := by decide
theorem hpExp690887 : ¬ 690887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690889 : Nat.Prime 690889 := by norm_num
theorem hc1690889 : (K28Cubic.c1 : ZMod 690889) ≠ 0 := by decide
theorem hpExp690889 : ¬ 690889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690919 : Nat.Prime 690919 := by norm_num
theorem hc1690919 : (K28Cubic.c1 : ZMod 690919) ≠ 0 := by decide
theorem hpExp690919 : ¬ 690919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690929 : Nat.Prime 690929 := by norm_num
theorem hc1690929 : (K28Cubic.c1 : ZMod 690929) ≠ 0 := by decide
theorem hpExp690929 : ¬ 690929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690953 : Nat.Prime 690953 := by norm_num
theorem hc1690953 : (K28Cubic.c1 : ZMod 690953) ≠ 0 := by decide
theorem hpExp690953 : ¬ 690953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp690997 : Nat.Prime 690997 := by norm_num
theorem hc1690997 : (K28Cubic.c1 : ZMod 690997) ≠ 0 := by decide
theorem hpExp690997 : ¬ 690997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 690997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691001 : Nat.Prime 691001 := by norm_num
theorem hc1691001 : (K28Cubic.c1 : ZMod 691001) ≠ 0 := by decide
theorem hpExp691001 : ¬ 691001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691037 : Nat.Prime 691037 := by norm_num
theorem hc1691037 : (K28Cubic.c1 : ZMod 691037) ≠ 0 := by decide
theorem hpExp691037 : ¬ 691037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691051 : Nat.Prime 691051 := by norm_num
theorem hc1691051 : (K28Cubic.c1 : ZMod 691051) ≠ 0 := by decide
theorem hpExp691051 : ¬ 691051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691063 : Nat.Prime 691063 := by norm_num
theorem hc1691063 : (K28Cubic.c1 : ZMod 691063) ≠ 0 := by decide
theorem hpExp691063 : ¬ 691063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691109 : Nat.Prime 691109 := by norm_num
theorem hc1691109 : (K28Cubic.c1 : ZMod 691109) ≠ 0 := by decide
theorem hpExp691109 : ¬ 691109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691111 : Nat.Prime 691111 := by norm_num
theorem hc1691111 : (K28Cubic.c1 : ZMod 691111) ≠ 0 := by decide
theorem hpExp691111 : ¬ 691111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691121 : Nat.Prime 691121 := by norm_num
theorem hc1691121 : (K28Cubic.c1 : ZMod 691121) ≠ 0 := by decide
theorem hpExp691121 : ¬ 691121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691147 : Nat.Prime 691147 := by norm_num
theorem hc1691147 : (K28Cubic.c1 : ZMod 691147) ≠ 0 := by decide
theorem hpExp691147 : ¬ 691147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691151 : Nat.Prime 691151 := by norm_num
theorem hc1691151 : (K28Cubic.c1 : ZMod 691151) ≠ 0 := by decide
theorem hpExp691151 : ¬ 691151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691153 : Nat.Prime 691153 := by norm_num
theorem hc1691153 : (K28Cubic.c1 : ZMod 691153) ≠ 0 := by decide
theorem hpExp691153 : ¬ 691153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691183 : Nat.Prime 691183 := by norm_num
theorem hc1691183 : (K28Cubic.c1 : ZMod 691183) ≠ 0 := by decide
theorem hpExp691183 : ¬ 691183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691189 : Nat.Prime 691189 := by norm_num
theorem hc1691189 : (K28Cubic.c1 : ZMod 691189) ≠ 0 := by decide
theorem hpExp691189 : ¬ 691189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691267 : Nat.Prime 691267 := by norm_num
theorem hc1691267 : (K28Cubic.c1 : ZMod 691267) ≠ 0 := by decide
theorem hpExp691267 : ¬ 691267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691289 : Nat.Prime 691289 := by norm_num
theorem hc1691289 : (K28Cubic.c1 : ZMod 691289) ≠ 0 := by decide
theorem hpExp691289 : ¬ 691289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691297 : Nat.Prime 691297 := by norm_num
theorem hc1691297 : (K28Cubic.c1 : ZMod 691297) ≠ 0 := by decide
theorem hpExp691297 : ¬ 691297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691309 : Nat.Prime 691309 := by norm_num
theorem hc1691309 : (K28Cubic.c1 : ZMod 691309) ≠ 0 := by decide
theorem hpExp691309 : ¬ 691309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691337 : Nat.Prime 691337 := by norm_num
theorem hc1691337 : (K28Cubic.c1 : ZMod 691337) ≠ 0 := by decide
theorem hpExp691337 : ¬ 691337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691343 : Nat.Prime 691343 := by norm_num
theorem hc1691343 : (K28Cubic.c1 : ZMod 691343) ≠ 0 := by decide
theorem hpExp691343 : ¬ 691343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691349 : Nat.Prime 691349 := by norm_num
theorem hc1691349 : (K28Cubic.c1 : ZMod 691349) ≠ 0 := by decide
theorem hpExp691349 : ¬ 691349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691363 : Nat.Prime 691363 := by norm_num
theorem hc1691363 : (K28Cubic.c1 : ZMod 691363) ≠ 0 := by decide
theorem hpExp691363 : ¬ 691363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691399 : Nat.Prime 691399 := by norm_num
theorem hc1691399 : (K28Cubic.c1 : ZMod 691399) ≠ 0 := by decide
theorem hpExp691399 : ¬ 691399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691409 : Nat.Prime 691409 := by norm_num
theorem hc1691409 : (K28Cubic.c1 : ZMod 691409) ≠ 0 := by decide
theorem hpExp691409 : ¬ 691409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691451 : Nat.Prime 691451 := by norm_num
theorem hc1691451 : (K28Cubic.c1 : ZMod 691451) ≠ 0 := by decide
theorem hpExp691451 : ¬ 691451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691489 : Nat.Prime 691489 := by norm_num
theorem hc1691489 : (K28Cubic.c1 : ZMod 691489) ≠ 0 := by decide
theorem hpExp691489 : ¬ 691489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691499 : Nat.Prime 691499 := by norm_num
theorem hc1691499 : (K28Cubic.c1 : ZMod 691499) ≠ 0 := by decide
theorem hpExp691499 : ¬ 691499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691531 : Nat.Prime 691531 := by norm_num
theorem hc1691531 : (K28Cubic.c1 : ZMod 691531) ≠ 0 := by decide
theorem hpExp691531 : ¬ 691531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691573 : Nat.Prime 691573 := by norm_num
theorem hc1691573 : (K28Cubic.c1 : ZMod 691573) ≠ 0 := by decide
theorem hpExp691573 : ¬ 691573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691583 : Nat.Prime 691583 := by norm_num
theorem hc1691583 : (K28Cubic.c1 : ZMod 691583) ≠ 0 := by decide
theorem hpExp691583 : ¬ 691583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691589 : Nat.Prime 691589 := by norm_num
theorem hc1691589 : (K28Cubic.c1 : ZMod 691589) ≠ 0 := by decide
theorem hpExp691589 : ¬ 691589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691591 : Nat.Prime 691591 := by norm_num
theorem hc1691591 : (K28Cubic.c1 : ZMod 691591) ≠ 0 := by decide
theorem hpExp691591 : ¬ 691591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691651 : Nat.Prime 691651 := by norm_num
theorem hc1691651 : (K28Cubic.c1 : ZMod 691651) ≠ 0 := by decide
theorem hpExp691651 : ¬ 691651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691687 : Nat.Prime 691687 := by norm_num
theorem hc1691687 : (K28Cubic.c1 : ZMod 691687) ≠ 0 := by decide
theorem hpExp691687 : ¬ 691687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691697 : Nat.Prime 691697 := by norm_num
theorem hc1691697 : (K28Cubic.c1 : ZMod 691697) ≠ 0 := by decide
theorem hpExp691697 : ¬ 691697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691709 : Nat.Prime 691709 := by norm_num
theorem hc1691709 : (K28Cubic.c1 : ZMod 691709) ≠ 0 := by decide
theorem hpExp691709 : ¬ 691709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691721 : Nat.Prime 691721 := by norm_num
theorem hc1691721 : (K28Cubic.c1 : ZMod 691721) ≠ 0 := by decide
theorem hpExp691721 : ¬ 691721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691723 : Nat.Prime 691723 := by norm_num
theorem hc1691723 : (K28Cubic.c1 : ZMod 691723) ≠ 0 := by decide
theorem hpExp691723 : ¬ 691723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691739 : Nat.Prime 691739 := by norm_num
theorem hc1691739 : (K28Cubic.c1 : ZMod 691739) ≠ 0 := by decide
theorem hpExp691739 : ¬ 691739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691763 : Nat.Prime 691763 := by norm_num
theorem hc1691763 : (K28Cubic.c1 : ZMod 691763) ≠ 0 := by decide
theorem hpExp691763 : ¬ 691763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691799 : Nat.Prime 691799 := by norm_num
theorem hc1691799 : (K28Cubic.c1 : ZMod 691799) ≠ 0 := by decide
theorem hpExp691799 : ¬ 691799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691813 : Nat.Prime 691813 := by norm_num
theorem hc1691813 : (K28Cubic.c1 : ZMod 691813) ≠ 0 := by decide
theorem hpExp691813 : ¬ 691813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691837 : Nat.Prime 691837 := by norm_num
theorem hc1691837 : (K28Cubic.c1 : ZMod 691837) ≠ 0 := by decide
theorem hpExp691837 : ¬ 691837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691841 : Nat.Prime 691841 := by norm_num
theorem hc1691841 : (K28Cubic.c1 : ZMod 691841) ≠ 0 := by decide
theorem hpExp691841 : ¬ 691841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691843 : Nat.Prime 691843 := by norm_num
theorem hc1691843 : (K28Cubic.c1 : ZMod 691843) ≠ 0 := by decide
theorem hpExp691843 : ¬ 691843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691871 : Nat.Prime 691871 := by norm_num
theorem hc1691871 : (K28Cubic.c1 : ZMod 691871) ≠ 0 := by decide
theorem hpExp691871 : ¬ 691871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691877 : Nat.Prime 691877 := by norm_num
theorem hc1691877 : (K28Cubic.c1 : ZMod 691877) ≠ 0 := by decide
theorem hpExp691877 : ¬ 691877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691891 : Nat.Prime 691891 := by norm_num
theorem hc1691891 : (K28Cubic.c1 : ZMod 691891) ≠ 0 := by decide
theorem hpExp691891 : ¬ 691891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691897 : Nat.Prime 691897 := by norm_num
theorem hc1691897 : (K28Cubic.c1 : ZMod 691897) ≠ 0 := by decide
theorem hpExp691897 : ¬ 691897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691903 : Nat.Prime 691903 := by norm_num
theorem hc1691903 : (K28Cubic.c1 : ZMod 691903) ≠ 0 := by decide
theorem hpExp691903 : ¬ 691903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691919 : Nat.Prime 691919 := by norm_num
theorem hc1691919 : (K28Cubic.c1 : ZMod 691919) ≠ 0 := by decide
theorem hpExp691919 : ¬ 691919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691979 : Nat.Prime 691979 := by norm_num
theorem hc1691979 : (K28Cubic.c1 : ZMod 691979) ≠ 0 := by decide
theorem hpExp691979 : ¬ 691979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691991 : Nat.Prime 691991 := by norm_num
theorem hc1691991 : (K28Cubic.c1 : ZMod 691991) ≠ 0 := by decide
theorem hpExp691991 : ¬ 691991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp691997 : Nat.Prime 691997 := by norm_num
theorem hc1691997 : (K28Cubic.c1 : ZMod 691997) ≠ 0 := by decide
theorem hpExp691997 : ¬ 691997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 691997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692017 : Nat.Prime 692017 := by norm_num
theorem hc1692017 : (K28Cubic.c1 : ZMod 692017) ≠ 0 := by decide
theorem hpExp692017 : ¬ 692017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692051 : Nat.Prime 692051 := by norm_num
theorem hc1692051 : (K28Cubic.c1 : ZMod 692051) ≠ 0 := by decide
theorem hpExp692051 : ¬ 692051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692059 : Nat.Prime 692059 := by norm_num
theorem hc1692059 : (K28Cubic.c1 : ZMod 692059) ≠ 0 := by decide
theorem hpExp692059 : ¬ 692059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692089 : Nat.Prime 692089 := by norm_num
theorem hc1692089 : (K28Cubic.c1 : ZMod 692089) ≠ 0 := by decide
theorem hpExp692089 : ¬ 692089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692099 : Nat.Prime 692099 := by norm_num
theorem hc1692099 : (K28Cubic.c1 : ZMod 692099) ≠ 0 := by decide
theorem hpExp692099 : ¬ 692099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692117 : Nat.Prime 692117 := by norm_num
theorem hc1692117 : (K28Cubic.c1 : ZMod 692117) ≠ 0 := by decide
theorem hpExp692117 : ¬ 692117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692149 : Nat.Prime 692149 := by norm_num
theorem hc1692149 : (K28Cubic.c1 : ZMod 692149) ≠ 0 := by decide
theorem hpExp692149 : ¬ 692149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692191 : Nat.Prime 692191 := by norm_num
theorem hc1692191 : (K28Cubic.c1 : ZMod 692191) ≠ 0 := by decide
theorem hpExp692191 : ¬ 692191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692221 : Nat.Prime 692221 := by norm_num
theorem hc1692221 : (K28Cubic.c1 : ZMod 692221) ≠ 0 := by decide
theorem hpExp692221 : ¬ 692221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692239 : Nat.Prime 692239 := by norm_num
theorem hc1692239 : (K28Cubic.c1 : ZMod 692239) ≠ 0 := by decide
theorem hpExp692239 : ¬ 692239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692269 : Nat.Prime 692269 := by norm_num
theorem hc1692269 : (K28Cubic.c1 : ZMod 692269) ≠ 0 := by decide
theorem hpExp692269 : ¬ 692269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692273 : Nat.Prime 692273 := by norm_num
theorem hc1692273 : (K28Cubic.c1 : ZMod 692273) ≠ 0 := by decide
theorem hpExp692273 : ¬ 692273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692287 : Nat.Prime 692287 := by norm_num
theorem hc1692287 : (K28Cubic.c1 : ZMod 692287) ≠ 0 := by decide
theorem hpExp692287 : ¬ 692287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692297 : Nat.Prime 692297 := by norm_num
theorem hc1692297 : (K28Cubic.c1 : ZMod 692297) ≠ 0 := by decide
theorem hpExp692297 : ¬ 692297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692299 : Nat.Prime 692299 := by norm_num
theorem hc1692299 : (K28Cubic.c1 : ZMod 692299) ≠ 0 := by decide
theorem hpExp692299 : ¬ 692299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692309 : Nat.Prime 692309 := by norm_num
theorem hc1692309 : (K28Cubic.c1 : ZMod 692309) ≠ 0 := by decide
theorem hpExp692309 : ¬ 692309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692327 : Nat.Prime 692327 := by norm_num
theorem hc1692327 : (K28Cubic.c1 : ZMod 692327) ≠ 0 := by decide
theorem hpExp692327 : ¬ 692327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692333 : Nat.Prime 692333 := by norm_num
theorem hc1692333 : (K28Cubic.c1 : ZMod 692333) ≠ 0 := by decide
theorem hpExp692333 : ¬ 692333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692347 : Nat.Prime 692347 := by norm_num
theorem hc1692347 : (K28Cubic.c1 : ZMod 692347) ≠ 0 := by decide
theorem hpExp692347 : ¬ 692347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692353 : Nat.Prime 692353 := by norm_num
theorem hc1692353 : (K28Cubic.c1 : ZMod 692353) ≠ 0 := by decide
theorem hpExp692353 : ¬ 692353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692387 : Nat.Prime 692387 := by norm_num
theorem hc1692387 : (K28Cubic.c1 : ZMod 692387) ≠ 0 := by decide
theorem hpExp692387 : ¬ 692387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692389 : Nat.Prime 692389 := by norm_num
theorem hc1692389 : (K28Cubic.c1 : ZMod 692389) ≠ 0 := by decide
theorem hpExp692389 : ¬ 692389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692399 : Nat.Prime 692399 := by norm_num
theorem hc1692399 : (K28Cubic.c1 : ZMod 692399) ≠ 0 := by decide
theorem hpExp692399 : ¬ 692399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692401 : Nat.Prime 692401 := by norm_num
theorem hc1692401 : (K28Cubic.c1 : ZMod 692401) ≠ 0 := by decide
theorem hpExp692401 : ¬ 692401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692407 : Nat.Prime 692407 := by norm_num
theorem hc1692407 : (K28Cubic.c1 : ZMod 692407) ≠ 0 := by decide
theorem hpExp692407 : ¬ 692407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692423 : Nat.Prime 692423 := by norm_num
theorem hc1692423 : (K28Cubic.c1 : ZMod 692423) ≠ 0 := by decide
theorem hpExp692423 : ¬ 692423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692431 : Nat.Prime 692431 := by norm_num
theorem hc1692431 : (K28Cubic.c1 : ZMod 692431) ≠ 0 := by decide
theorem hpExp692431 : ¬ 692431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692441 : Nat.Prime 692441 := by norm_num
theorem hc1692441 : (K28Cubic.c1 : ZMod 692441) ≠ 0 := by decide
theorem hpExp692441 : ¬ 692441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692453 : Nat.Prime 692453 := by norm_num
theorem hc1692453 : (K28Cubic.c1 : ZMod 692453) ≠ 0 := by decide
theorem hpExp692453 : ¬ 692453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692459 : Nat.Prime 692459 := by norm_num
theorem hc1692459 : (K28Cubic.c1 : ZMod 692459) ≠ 0 := by decide
theorem hpExp692459 : ¬ 692459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692467 : Nat.Prime 692467 := by norm_num
theorem hc1692467 : (K28Cubic.c1 : ZMod 692467) ≠ 0 := by decide
theorem hpExp692467 : ¬ 692467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692539 : Nat.Prime 692539 := by norm_num
theorem hc1692539 : (K28Cubic.c1 : ZMod 692539) ≠ 0 := by decide
theorem hpExp692539 : ¬ 692539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692567 : Nat.Prime 692567 := by norm_num
theorem hc1692567 : (K28Cubic.c1 : ZMod 692567) ≠ 0 := by decide
theorem hpExp692567 : ¬ 692567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692581 : Nat.Prime 692581 := by norm_num
theorem hc1692581 : (K28Cubic.c1 : ZMod 692581) ≠ 0 := by decide
theorem hpExp692581 : ¬ 692581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692647 : Nat.Prime 692647 := by norm_num
theorem hc1692647 : (K28Cubic.c1 : ZMod 692647) ≠ 0 := by decide
theorem hpExp692647 : ¬ 692647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692651 : Nat.Prime 692651 := by norm_num
theorem hc1692651 : (K28Cubic.c1 : ZMod 692651) ≠ 0 := by decide
theorem hpExp692651 : ¬ 692651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp692707 : Nat.Prime 692707 := by norm_num
theorem hc1692707 : (K28Cubic.c1 : ZMod 692707) ≠ 0 := by decide
theorem hpExp692707 : ¬ 692707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 692707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block55552

/-- Raw-root certificates 55552 through 55807; original columns are stored explicitly. -/
def cert55552 : Fin 256 → RootCert := ![
  { original := ⟨55569, by norm_num⟩, p := 689389, hp := Block55552.hp689389, r := 221319, t := 312859, hrt := by decide, hc1 := Block55552.hc1689389, hpExp := Block55552.hpExp689389, ht := by decide },
  { original := ⟨55570, by norm_num⟩, p := 689411, hp := Block55552.hp689411, r := 121638, t := 664853, hrt := by decide, hc1 := Block55552.hc1689411, hpExp := Block55552.hpExp689411, ht := by decide },
  { original := ⟨55571, by norm_num⟩, p := 689441, hp := Block55552.hp689441, r := 681953, t := 141045, hrt := by decide, hc1 := Block55552.hc1689441, hpExp := Block55552.hpExp689441, ht := by decide },
  { original := ⟨55572, by norm_num⟩, p := 689461, hp := Block55552.hp689461, r := 91713, t := 146886, hrt := by decide, hc1 := Block55552.hc1689461, hpExp := Block55552.hpExp689461, ht := by decide },
  { original := ⟨55573, by norm_num⟩, p := 689461, hp := Block55552.hp689461, r := 441112, t := 386727, hrt := by decide, hc1 := Block55552.hc1689461, hpExp := Block55552.hpExp689461, ht := by decide },
  { original := ⟨55574, by norm_num⟩, p := 689461, hp := Block55552.hp689461, r := 480892, t := 155848, hrt := by decide, hc1 := Block55552.hc1689461, hpExp := Block55552.hpExp689461, ht := by decide },
  { original := ⟨55575, by norm_num⟩, p := 689509, hp := Block55552.hp689509, r := 154664, t := 212714, hrt := by decide, hc1 := Block55552.hc1689509, hpExp := Block55552.hpExp689509, ht := by decide },
  { original := ⟨55576, by norm_num⟩, p := 689551, hp := Block55552.hp689551, r := 504414, t := 536327, hrt := by decide, hc1 := Block55552.hc1689551, hpExp := Block55552.hpExp689551, ht := by decide },
  { original := ⟨55577, by norm_num⟩, p := 689561, hp := Block55552.hp689561, r := 167661, t := 565751, hrt := by decide, hc1 := Block55552.hc1689561, hpExp := Block55552.hpExp689561, ht := by decide },
  { original := ⟨55578, by norm_num⟩, p := 689581, hp := Block55552.hp689581, r := 510956, t := 100907, hrt := by decide, hc1 := Block55552.hc1689581, hpExp := Block55552.hpExp689581, ht := by decide },
  { original := ⟨55579, by norm_num⟩, p := 689587, hp := Block55552.hp689587, r := 429460, t := 87559, hrt := by decide, hc1 := Block55552.hc1689587, hpExp := Block55552.hpExp689587, ht := by decide },
  { original := ⟨55580, by norm_num⟩, p := 689597, hp := Block55552.hp689597, r := 435999, t := 57135, hrt := by decide, hc1 := Block55552.hc1689597, hpExp := Block55552.hpExp689597, ht := by decide },
  { original := ⟨55581, by norm_num⟩, p := 689599, hp := Block55552.hp689599, r := 161728, t := 600431, hrt := by decide, hc1 := Block55552.hc1689599, hpExp := Block55552.hpExp689599, ht := by decide },
  { original := ⟨55582, by norm_num⟩, p := 689603, hp := Block55552.hp689603, r := 170885, t := 528834, hrt := by decide, hc1 := Block55552.hc1689603, hpExp := Block55552.hpExp689603, ht := by decide },
  { original := ⟨55583, by norm_num⟩, p := 689621, hp := Block55552.hp689621, r := 383872, t := 301647, hrt := by decide, hc1 := Block55552.hc1689621, hpExp := Block55552.hpExp689621, ht := by decide },
  { original := ⟨55584, by norm_num⟩, p := 689641, hp := Block55552.hp689641, r := 600378, t := 630916, hrt := by decide, hc1 := Block55552.hc1689641, hpExp := Block55552.hpExp689641, ht := by decide },
  { original := ⟨55585, by norm_num⟩, p := 689693, hp := Block55552.hp689693, r := 22620, t := 443944, hrt := by decide, hc1 := Block55552.hc1689693, hpExp := Block55552.hpExp689693, ht := by decide },
  { original := ⟨55586, by norm_num⟩, p := 689693, hp := Block55552.hp689693, r := 271505, t := 48588, hrt := by decide, hc1 := Block55552.hc1689693, hpExp := Block55552.hpExp689693, ht := by decide },
  { original := ⟨55587, by norm_num⟩, p := 689693, hp := Block55552.hp689693, r := 506652, t := 197161, hrt := by decide, hc1 := Block55552.hc1689693, hpExp := Block55552.hpExp689693, ht := by decide },
  { original := ⟨55588, by norm_num⟩, p := 689699, hp := Block55552.hp689699, r := 132058, t := 110488, hrt := by decide, hc1 := Block55552.hc1689699, hpExp := Block55552.hpExp689699, ht := by decide },
  { original := ⟨55589, by norm_num⟩, p := 689699, hp := Block55552.hp689699, r := 149431, t := 15004, hrt := by decide, hc1 := Block55552.hc1689699, hpExp := Block55552.hpExp689699, ht := by decide },
  { original := ⟨55590, by norm_num⟩, p := 689699, hp := Block55552.hp689699, r := 226394, t := 564207, hrt := by decide, hc1 := Block55552.hc1689699, hpExp := Block55552.hpExp689699, ht := by decide },
  { original := ⟨55591, by norm_num⟩, p := 689713, hp := Block55552.hp689713, r := 77124, t := 22557, hrt := by decide, hc1 := Block55552.hc1689713, hpExp := Block55552.hpExp689713, ht := by decide },
  { original := ⟨55592, by norm_num⟩, p := 689713, hp := Block55552.hp689713, r := 511506, t := 320328, hrt := by decide, hc1 := Block55552.hc1689713, hpExp := Block55552.hpExp689713, ht := by decide },
  { original := ⟨55593, by norm_num⟩, p := 689713, hp := Block55552.hp689713, r := 516483, t := 346828, hrt := by decide, hc1 := Block55552.hc1689713, hpExp := Block55552.hpExp689713, ht := by decide },
  { original := ⟨55594, by norm_num⟩, p := 689723, hp := Block55552.hp689723, r := 37605, t := 115606, hrt := by decide, hc1 := Block55552.hc1689723, hpExp := Block55552.hpExp689723, ht := by decide },
  { original := ⟨55595, by norm_num⟩, p := 689761, hp := Block55552.hp689761, r := 52019, t := 654551, hrt := by decide, hc1 := Block55552.hc1689761, hpExp := Block55552.hpExp689761, ht := by decide },
  { original := ⟨55596, by norm_num⟩, p := 689771, hp := Block55552.hp689771, r := 217293, t := 344927, hrt := by decide, hc1 := Block55552.hc1689771, hpExp := Block55552.hpExp689771, ht := by decide },
  { original := ⟨55597, by norm_num⟩, p := 689779, hp := Block55552.hp689779, r := 300723, t := 543491, hrt := by decide, hc1 := Block55552.hc1689779, hpExp := Block55552.hpExp689779, ht := by decide },
  { original := ⟨55598, by norm_num⟩, p := 689803, hp := Block55552.hp689803, r := 210005, t := 123431, hrt := by decide, hc1 := Block55552.hc1689803, hpExp := Block55552.hpExp689803, ht := by decide },
  { original := ⟨55599, by norm_num⟩, p := 689827, hp := Block55552.hp689827, r := 635239, t := 477949, hrt := by decide, hc1 := Block55552.hc1689827, hpExp := Block55552.hpExp689827, ht := by decide },
  { original := ⟨55600, by norm_num⟩, p := 689831, hp := Block55552.hp689831, r := 197473, t := 522476, hrt := by decide, hc1 := Block55552.hc1689831, hpExp := Block55552.hpExp689831, ht := by decide },
  { original := ⟨55601, by norm_num⟩, p := 689851, hp := Block55552.hp689851, r := 40995, t := 325986, hrt := by decide, hc1 := Block55552.hc1689851, hpExp := Block55552.hpExp689851, ht := by decide },
  { original := ⟨55602, by norm_num⟩, p := 689867, hp := Block55552.hp689867, r := 644935, t := 293922, hrt := by decide, hc1 := Block55552.hc1689867, hpExp := Block55552.hpExp689867, ht := by decide },
  { original := ⟨55603, by norm_num⟩, p := 689869, hp := Block55552.hp689869, r := 436102, t := 39071, hrt := by decide, hc1 := Block55552.hc1689869, hpExp := Block55552.hpExp689869, ht := by decide },
  { original := ⟨55604, by norm_num⟩, p := 689869, hp := Block55552.hp689869, r := 472093, t := 153897, hrt := by decide, hc1 := Block55552.hc1689869, hpExp := Block55552.hpExp689869, ht := by decide },
  { original := ⟨55605, by norm_num⟩, p := 689869, hp := Block55552.hp689869, r := 538053, t := 496901, hrt := by decide, hc1 := Block55552.hc1689869, hpExp := Block55552.hpExp689869, ht := by decide },
  { original := ⟨55606, by norm_num⟩, p := 689873, hp := Block55552.hp689873, r := 60321, t := 580718, hrt := by decide, hc1 := Block55552.hc1689873, hpExp := Block55552.hpExp689873, ht := by decide },
  { original := ⟨55607, by norm_num⟩, p := 689891, hp := Block55552.hp689891, r := 37097, t := 390094, hrt := by decide, hc1 := Block55552.hc1689891, hpExp := Block55552.hpExp689891, ht := by decide },
  { original := ⟨55608, by norm_num⟩, p := 689893, hp := Block55552.hp689893, r := 391220, t := 513632, hrt := by decide, hc1 := Block55552.hc1689893, hpExp := Block55552.hpExp689893, ht := by decide },
  { original := ⟨55609, by norm_num⟩, p := 689903, hp := Block55552.hp689903, r := 390557, t := 624891, hrt := by decide, hc1 := Block55552.hc1689903, hpExp := Block55552.hpExp689903, ht := by decide },
  { original := ⟨55610, by norm_num⟩, p := 689929, hp := Block55552.hp689929, r := 555567, t := 296660, hrt := by decide, hc1 := Block55552.hc1689929, hpExp := Block55552.hpExp689929, ht := by decide },
  { original := ⟨55611, by norm_num⟩, p := 689951, hp := Block55552.hp689951, r := 260246, t := 557412, hrt := by decide, hc1 := Block55552.hc1689951, hpExp := Block55552.hpExp689951, ht := by decide },
  { original := ⟨55612, by norm_num⟩, p := 689957, hp := Block55552.hp689957, r := 358652, t := 140249, hrt := by decide, hc1 := Block55552.hc1689957, hpExp := Block55552.hpExp689957, ht := by decide },
  { original := ⟨55613, by norm_num⟩, p := 689957, hp := Block55552.hp689957, r := 387974, t := 61958, hrt := by decide, hc1 := Block55552.hc1689957, hpExp := Block55552.hpExp689957, ht := by decide },
  { original := ⟨55614, by norm_num⟩, p := 689957, hp := Block55552.hp689957, r := 570984, t := 487750, hrt := by decide, hc1 := Block55552.hc1689957, hpExp := Block55552.hpExp689957, ht := by decide },
  { original := ⟨55615, by norm_num⟩, p := 689959, hp := Block55552.hp689959, r := 155162, t := 614807, hrt := by decide, hc1 := Block55552.hc1689959, hpExp := Block55552.hpExp689959, ht := by decide },
  { original := ⟨55616, by norm_num⟩, p := 689963, hp := Block55552.hp689963, r := 541687, t := 529873, hrt := by decide, hc1 := Block55552.hc1689963, hpExp := Block55552.hpExp689963, ht := by decide },
  { original := ⟨55617, by norm_num⟩, p := 689981, hp := Block55552.hp689981, r := 250476, t := 115182, hrt := by decide, hc1 := Block55552.hc1689981, hpExp := Block55552.hpExp689981, ht := by decide },
  { original := ⟨55618, by norm_num⟩, p := 689981, hp := Block55552.hp689981, r := 261252, t := 469460, hrt := by decide, hc1 := Block55552.hc1689981, hpExp := Block55552.hpExp689981, ht := by decide },
  { original := ⟨55619, by norm_num⟩, p := 689981, hp := Block55552.hp689981, r := 302426, t := 105339, hrt := by decide, hc1 := Block55552.hc1689981, hpExp := Block55552.hpExp689981, ht := by decide },
  { original := ⟨55620, by norm_num⟩, p := 689987, hp := Block55552.hp689987, r := 525484, t := 606669, hrt := by decide, hc1 := Block55552.hc1689987, hpExp := Block55552.hpExp689987, ht := by decide },
  { original := ⟨55621, by norm_num⟩, p := 690037, hp := Block55552.hp690037, r := 343739, t := 381034, hrt := by decide, hc1 := Block55552.hc1690037, hpExp := Block55552.hpExp690037, ht := by decide },
  { original := ⟨55622, by norm_num⟩, p := 690037, hp := Block55552.hp690037, r := 345897, t := 507358, hrt := by decide, hc1 := Block55552.hc1690037, hpExp := Block55552.hpExp690037, ht := by decide },
  { original := ⟨55623, by norm_num⟩, p := 690037, hp := Block55552.hp690037, r := 456036, t := 491682, hrt := by decide, hc1 := Block55552.hc1690037, hpExp := Block55552.hpExp690037, ht := by decide },
  { original := ⟨55624, by norm_num⟩, p := 690073, hp := Block55552.hp690073, r := 542252, t := 354698, hrt := by decide, hc1 := Block55552.hc1690073, hpExp := Block55552.hpExp690073, ht := by decide },
  { original := ⟨55625, by norm_num⟩, p := 690103, hp := Block55552.hp690103, r := 389069, t := 371161, hrt := by decide, hc1 := Block55552.hc1690103, hpExp := Block55552.hpExp690103, ht := by decide },
  { original := ⟨55626, by norm_num⟩, p := 690127, hp := Block55552.hp690127, r := 590413, t := 656525, hrt := by decide, hc1 := Block55552.hc1690127, hpExp := Block55552.hpExp690127, ht := by decide },
  { original := ⟨55627, by norm_num⟩, p := 690139, hp := Block55552.hp690139, r := 445471, t := 252741, hrt := by decide, hc1 := Block55552.hc1690139, hpExp := Block55552.hpExp690139, ht := by decide },
  { original := ⟨55628, by norm_num⟩, p := 690143, hp := Block55552.hp690143, r := 242746, t := 180192, hrt := by decide, hc1 := Block55552.hc1690143, hpExp := Block55552.hpExp690143, ht := by decide },
  { original := ⟨55629, by norm_num⟩, p := 690163, hp := Block55552.hp690163, r := 352773, t := 142766, hrt := by decide, hc1 := Block55552.hc1690163, hpExp := Block55552.hpExp690163, ht := by decide },
  { original := ⟨55630, by norm_num⟩, p := 690233, hp := Block55552.hp690233, r := 19584, t := 350587, hrt := by decide, hc1 := Block55552.hc1690233, hpExp := Block55552.hpExp690233, ht := by decide },
  { original := ⟨55631, by norm_num⟩, p := 690233, hp := Block55552.hp690233, r := 182131, t := 391677, hrt := by decide, hc1 := Block55552.hc1690233, hpExp := Block55552.hpExp690233, ht := by decide },
  { original := ⟨55632, by norm_num⟩, p := 690233, hp := Block55552.hp690233, r := 525326, t := 638202, hrt := by decide, hc1 := Block55552.hc1690233, hpExp := Block55552.hpExp690233, ht := by decide },
  { original := ⟨55633, by norm_num⟩, p := 690259, hp := Block55552.hp690259, r := 16915, t := 393236, hrt := by decide, hc1 := Block55552.hc1690259, hpExp := Block55552.hpExp690259, ht := by decide },
  { original := ⟨55634, by norm_num⟩, p := 690269, hp := Block55552.hp690269, r := 645105, t := 515903, hrt := by decide, hc1 := Block55552.hc1690269, hpExp := Block55552.hpExp690269, ht := by decide },
  { original := ⟨55635, by norm_num⟩, p := 690271, hp := Block55552.hp690271, r := 569448, t := 112674, hrt := by decide, hc1 := Block55552.hc1690271, hpExp := Block55552.hpExp690271, ht := by decide },
  { original := ⟨55636, by norm_num⟩, p := 690281, hp := Block55552.hp690281, r := 558042, t := 83308, hrt := by decide, hc1 := Block55552.hc1690281, hpExp := Block55552.hpExp690281, ht := by decide },
  { original := ⟨55637, by norm_num⟩, p := 690323, hp := Block55552.hp690323, r := 500196, t := 222755, hrt := by decide, hc1 := Block55552.hc1690323, hpExp := Block55552.hpExp690323, ht := by decide },
  { original := ⟨55638, by norm_num⟩, p := 690367, hp := Block55552.hp690367, r := 335064, t := 154876, hrt := by decide, hc1 := Block55552.hc1690367, hpExp := Block55552.hpExp690367, ht := by decide },
  { original := ⟨55639, by norm_num⟩, p := 690367, hp := Block55552.hp690367, r := 410688, t := 39186, hrt := by decide, hc1 := Block55552.hc1690367, hpExp := Block55552.hpExp690367, ht := by decide },
  { original := ⟨55640, by norm_num⟩, p := 690367, hp := Block55552.hp690367, r := 660330, t := 496305, hrt := by decide, hc1 := Block55552.hc1690367, hpExp := Block55552.hpExp690367, ht := by decide },
  { original := ⟨55641, by norm_num⟩, p := 690377, hp := Block55552.hp690377, r := 524056, t := 656345, hrt := by decide, hc1 := Block55552.hc1690377, hpExp := Block55552.hpExp690377, ht := by decide },
  { original := ⟨55642, by norm_num⟩, p := 690397, hp := Block55552.hp690397, r := 79165, t := 687183, hrt := by decide, hc1 := Block55552.hc1690397, hpExp := Block55552.hpExp690397, ht := by decide },
  { original := ⟨55643, by norm_num⟩, p := 690407, hp := Block55552.hp690407, r := 582469, t := 121027, hrt := by decide, hc1 := Block55552.hc1690407, hpExp := Block55552.hpExp690407, ht := by decide },
  { original := ⟨55644, by norm_num⟩, p := 690419, hp := Block55552.hp690419, r := 88920, t := 681357, hrt := by decide, hc1 := Block55552.hc1690419, hpExp := Block55552.hpExp690419, ht := by decide },
  { original := ⟨55645, by norm_num⟩, p := 690427, hp := Block55552.hp690427, r := 197799, t := 570681, hrt := by decide, hc1 := Block55552.hc1690427, hpExp := Block55552.hpExp690427, ht := by decide },
  { original := ⟨55646, by norm_num⟩, p := 690427, hp := Block55552.hp690427, r := 239890, t := 369885, hrt := by decide, hc1 := Block55552.hc1690427, hpExp := Block55552.hpExp690427, ht := by decide },
  { original := ⟨55647, by norm_num⟩, p := 690427, hp := Block55552.hp690427, r := 240024, t := 440288, hrt := by decide, hc1 := Block55552.hc1690427, hpExp := Block55552.hpExp690427, ht := by decide },
  { original := ⟨55648, by norm_num⟩, p := 690439, hp := Block55552.hp690439, r := 474586, t := 530022, hrt := by decide, hc1 := Block55552.hc1690439, hpExp := Block55552.hpExp690439, ht := by decide },
  { original := ⟨55649, by norm_num⟩, p := 690439, hp := Block55552.hp690439, r := 584535, t := 462876, hrt := by decide, hc1 := Block55552.hc1690439, hpExp := Block55552.hpExp690439, ht := by decide },
  { original := ⟨55650, by norm_num⟩, p := 690439, hp := Block55552.hp690439, r := 620471, t := 387980, hrt := by decide, hc1 := Block55552.hc1690439, hpExp := Block55552.hpExp690439, ht := by decide },
  { original := ⟨55651, by norm_num⟩, p := 690467, hp := Block55552.hp690467, r := 158340, t := 355896, hrt := by decide, hc1 := Block55552.hc1690467, hpExp := Block55552.hpExp690467, ht := by decide },
  { original := ⟨55652, by norm_num⟩, p := 690509, hp := Block55552.hp690509, r := 550765, t := 64709, hrt := by decide, hc1 := Block55552.hc1690509, hpExp := Block55552.hpExp690509, ht := by decide },
  { original := ⟨55653, by norm_num⟩, p := 690511, hp := Block55552.hp690511, r := 306297, t := 346745, hrt := by decide, hc1 := Block55552.hc1690511, hpExp := Block55552.hpExp690511, ht := by decide },
  { original := ⟨55654, by norm_num⟩, p := 690533, hp := Block55552.hp690533, r := 428504, t := 343014, hrt := by decide, hc1 := Block55552.hc1690533, hpExp := Block55552.hpExp690533, ht := by decide },
  { original := ⟨55655, by norm_num⟩, p := 690541, hp := Block55552.hp690541, r := 156158, t := 153234, hrt := by decide, hc1 := Block55552.hc1690541, hpExp := Block55552.hpExp690541, ht := by decide },
  { original := ⟨55656, by norm_num⟩, p := 690553, hp := Block55552.hp690553, r := 634720, t := 437585, hrt := by decide, hc1 := Block55552.hc1690553, hpExp := Block55552.hpExp690553, ht := by decide },
  { original := ⟨55657, by norm_num⟩, p := 690583, hp := Block55552.hp690583, r := 145846, t := 370157, hrt := by decide, hc1 := Block55552.hc1690583, hpExp := Block55552.hpExp690583, ht := by decide },
  { original := ⟨55658, by norm_num⟩, p := 690583, hp := Block55552.hp690583, r := 380447, t := 154861, hrt := by decide, hc1 := Block55552.hc1690583, hpExp := Block55552.hpExp690583, ht := by decide },
  { original := ⟨55659, by norm_num⟩, p := 690583, hp := Block55552.hp690583, r := 413279, t := 165565, hrt := by decide, hc1 := Block55552.hc1690583, hpExp := Block55552.hpExp690583, ht := by decide },
  { original := ⟨55660, by norm_num⟩, p := 690589, hp := Block55552.hp690589, r := 258214, t := 11287, hrt := by decide, hc1 := Block55552.hc1690589, hpExp := Block55552.hpExp690589, ht := by decide },
  { original := ⟨55661, by norm_num⟩, p := 690589, hp := Block55552.hp690589, r := 416363, t := 108380, hrt := by decide, hc1 := Block55552.hc1690589, hpExp := Block55552.hpExp690589, ht := by decide },
  { original := ⟨55662, by norm_num⟩, p := 690589, hp := Block55552.hp690589, r := 628241, t := 570922, hrt := by decide, hc1 := Block55552.hc1690589, hpExp := Block55552.hpExp690589, ht := by decide },
  { original := ⟨55663, by norm_num⟩, p := 690607, hp := Block55552.hp690607, r := 662305, t := 248988, hrt := by decide, hc1 := Block55552.hc1690607, hpExp := Block55552.hpExp690607, ht := by decide },
  { original := ⟨55664, by norm_num⟩, p := 690611, hp := Block55552.hp690611, r := 240316, t := 559697, hrt := by decide, hc1 := Block55552.hc1690611, hpExp := Block55552.hpExp690611, ht := by decide },
  { original := ⟨55665, by norm_num⟩, p := 690629, hp := Block55552.hp690629, r := 311570, t := 688234, hrt := by decide, hc1 := Block55552.hc1690629, hpExp := Block55552.hpExp690629, ht := by decide },
  { original := ⟨55666, by norm_num⟩, p := 690661, hp := Block55552.hp690661, r := 235224, t := 260835, hrt := by decide, hc1 := Block55552.hc1690661, hpExp := Block55552.hpExp690661, ht := by decide },
  { original := ⟨55667, by norm_num⟩, p := 690661, hp := Block55552.hp690661, r := 350565, t := 605053, hrt := by decide, hc1 := Block55552.hc1690661, hpExp := Block55552.hpExp690661, ht := by decide },
  { original := ⟨55668, by norm_num⟩, p := 690661, hp := Block55552.hp690661, r := 398649, t := 515434, hrt := by decide, hc1 := Block55552.hc1690661, hpExp := Block55552.hpExp690661, ht := by decide },
  { original := ⟨55669, by norm_num⟩, p := 690673, hp := Block55552.hp690673, r := 476201, t := 444343, hrt := by decide, hc1 := Block55552.hc1690673, hpExp := Block55552.hpExp690673, ht := by decide },
  { original := ⟨55670, by norm_num⟩, p := 690689, hp := Block55552.hp690689, r := 301827, t := 297910, hrt := by decide, hc1 := Block55552.hc1690689, hpExp := Block55552.hpExp690689, ht := by decide },
  { original := ⟨55671, by norm_num⟩, p := 690719, hp := Block55552.hp690719, r := 352565, t := 609796, hrt := by decide, hc1 := Block55552.hc1690719, hpExp := Block55552.hpExp690719, ht := by decide },
  { original := ⟨55672, by norm_num⟩, p := 690757, hp := Block55552.hp690757, r := 638833, t := 593000, hrt := by decide, hc1 := Block55552.hc1690757, hpExp := Block55552.hpExp690757, ht := by decide },
  { original := ⟨55673, by norm_num⟩, p := 690817, hp := Block55552.hp690817, r := 579906, t := 179034, hrt := by decide, hc1 := Block55552.hc1690817, hpExp := Block55552.hpExp690817, ht := by decide },
  { original := ⟨55674, by norm_num⟩, p := 690839, hp := Block55552.hp690839, r := 554143, t := 464347, hrt := by decide, hc1 := Block55552.hc1690839, hpExp := Block55552.hpExp690839, ht := by decide },
  { original := ⟨55675, by norm_num⟩, p := 690841, hp := Block55552.hp690841, r := 553705, t := 359380, hrt := by decide, hc1 := Block55552.hc1690841, hpExp := Block55552.hpExp690841, ht := by decide },
  { original := ⟨55676, by norm_num⟩, p := 690869, hp := Block55552.hp690869, r := 245229, t := 66708, hrt := by decide, hc1 := Block55552.hc1690869, hpExp := Block55552.hpExp690869, ht := by decide },
  { original := ⟨55677, by norm_num⟩, p := 690871, hp := Block55552.hp690871, r := 265736, t := 478139, hrt := by decide, hc1 := Block55552.hc1690871, hpExp := Block55552.hpExp690871, ht := by decide },
  { original := ⟨55678, by norm_num⟩, p := 690871, hp := Block55552.hp690871, r := 273617, t := 294495, hrt := by decide, hc1 := Block55552.hc1690871, hpExp := Block55552.hpExp690871, ht := by decide },
  { original := ⟨55679, by norm_num⟩, p := 690871, hp := Block55552.hp690871, r := 424918, t := 609108, hrt := by decide, hc1 := Block55552.hc1690871, hpExp := Block55552.hpExp690871, ht := by decide },
  { original := ⟨55680, by norm_num⟩, p := 690887, hp := Block55552.hp690887, r := 277447, t := 517850, hrt := by decide, hc1 := Block55552.hc1690887, hpExp := Block55552.hpExp690887, ht := by decide },
  { original := ⟨55681, by norm_num⟩, p := 690887, hp := Block55552.hp690887, r := 492757, t := 9903, hrt := by decide, hc1 := Block55552.hc1690887, hpExp := Block55552.hpExp690887, ht := by decide },
  { original := ⟨55682, by norm_num⟩, p := 690887, hp := Block55552.hp690887, r := 643304, t := 163134, hrt := by decide, hc1 := Block55552.hc1690887, hpExp := Block55552.hpExp690887, ht := by decide },
  { original := ⟨55683, by norm_num⟩, p := 690889, hp := Block55552.hp690889, r := 326435, t := 170397, hrt := by decide, hc1 := Block55552.hc1690889, hpExp := Block55552.hpExp690889, ht := by decide },
  { original := ⟨55684, by norm_num⟩, p := 690919, hp := Block55552.hp690919, r := 70444, t := 471559, hrt := by decide, hc1 := Block55552.hc1690919, hpExp := Block55552.hpExp690919, ht := by decide },
  { original := ⟨55685, by norm_num⟩, p := 690919, hp := Block55552.hp690919, r := 115255, t := 126898, hrt := by decide, hc1 := Block55552.hc1690919, hpExp := Block55552.hpExp690919, ht := by decide },
  { original := ⟨55686, by norm_num⟩, p := 690919, hp := Block55552.hp690919, r := 130900, t := 92462, hrt := by decide, hc1 := Block55552.hc1690919, hpExp := Block55552.hpExp690919, ht := by decide },
  { original := ⟨55687, by norm_num⟩, p := 690929, hp := Block55552.hp690929, r := 522484, t := 581528, hrt := by decide, hc1 := Block55552.hc1690929, hpExp := Block55552.hpExp690929, ht := by decide },
  { original := ⟨55688, by norm_num⟩, p := 690953, hp := Block55552.hp690953, r := 9153, t := 16936, hrt := by decide, hc1 := Block55552.hc1690953, hpExp := Block55552.hpExp690953, ht := by decide },
  { original := ⟨55689, by norm_num⟩, p := 690953, hp := Block55552.hp690953, r := 370989, t := 251460, hrt := by decide, hc1 := Block55552.hc1690953, hpExp := Block55552.hpExp690953, ht := by decide },
  { original := ⟨55690, by norm_num⟩, p := 690953, hp := Block55552.hp690953, r := 586425, t := 422557, hrt := by decide, hc1 := Block55552.hc1690953, hpExp := Block55552.hpExp690953, ht := by decide },
  { original := ⟨55691, by norm_num⟩, p := 690997, hp := Block55552.hp690997, r := 600138, t := 174060, hrt := by decide, hc1 := Block55552.hc1690997, hpExp := Block55552.hpExp690997, ht := by decide },
  { original := ⟨55692, by norm_num⟩, p := 691001, hp := Block55552.hp691001, r := 389126, t := 170779, hrt := by decide, hc1 := Block55552.hc1691001, hpExp := Block55552.hpExp691001, ht := by decide },
  { original := ⟨55693, by norm_num⟩, p := 691037, hp := Block55552.hp691037, r := 612405, t := 88452, hrt := by decide, hc1 := Block55552.hc1691037, hpExp := Block55552.hpExp691037, ht := by decide },
  { original := ⟨55694, by norm_num⟩, p := 691051, hp := Block55552.hp691051, r := 576356, t := 587539, hrt := by decide, hc1 := Block55552.hc1691051, hpExp := Block55552.hpExp691051, ht := by decide },
  { original := ⟨55695, by norm_num⟩, p := 691063, hp := Block55552.hp691063, r := 431990, t := 263129, hrt := by decide, hc1 := Block55552.hc1691063, hpExp := Block55552.hpExp691063, ht := by decide },
  { original := ⟨55696, by norm_num⟩, p := 691109, hp := Block55552.hp691109, r := 101814, t := 211321, hrt := by decide, hc1 := Block55552.hc1691109, hpExp := Block55552.hpExp691109, ht := by decide },
  { original := ⟨55697, by norm_num⟩, p := 691111, hp := Block55552.hp691111, r := 40467, t := 75556, hrt := by decide, hc1 := Block55552.hc1691111, hpExp := Block55552.hpExp691111, ht := by decide },
  { original := ⟨55698, by norm_num⟩, p := 691121, hp := Block55552.hp691121, r := 323464, t := 99777, hrt := by decide, hc1 := Block55552.hc1691121, hpExp := Block55552.hpExp691121, ht := by decide },
  { original := ⟨55699, by norm_num⟩, p := 691147, hp := Block55552.hp691147, r := 399323, t := 74789, hrt := by decide, hc1 := Block55552.hc1691147, hpExp := Block55552.hpExp691147, ht := by decide },
  { original := ⟨55700, by norm_num⟩, p := 691151, hp := Block55552.hp691151, r := 339362, t := 499768, hrt := by decide, hc1 := Block55552.hc1691151, hpExp := Block55552.hpExp691151, ht := by decide },
  { original := ⟨55701, by norm_num⟩, p := 691151, hp := Block55552.hp691151, r := 407013, t := 312023, hrt := by decide, hc1 := Block55552.hc1691151, hpExp := Block55552.hpExp691151, ht := by decide },
  { original := ⟨55702, by norm_num⟩, p := 691151, hp := Block55552.hp691151, r := 568004, t := 570511, hrt := by decide, hc1 := Block55552.hc1691151, hpExp := Block55552.hpExp691151, ht := by decide },
  { original := ⟨55703, by norm_num⟩, p := 691153, hp := Block55552.hp691153, r := 44556, t := 284210, hrt := by decide, hc1 := Block55552.hc1691153, hpExp := Block55552.hpExp691153, ht := by decide },
  { original := ⟨55704, by norm_num⟩, p := 691183, hp := Block55552.hp691183, r := 319556, t := 166659, hrt := by decide, hc1 := Block55552.hc1691183, hpExp := Block55552.hpExp691183, ht := by decide },
  { original := ⟨55705, by norm_num⟩, p := 691183, hp := Block55552.hp691183, r := 516082, t := 607690, hrt := by decide, hc1 := Block55552.hc1691183, hpExp := Block55552.hpExp691183, ht := by decide },
  { original := ⟨55706, by norm_num⟩, p := 691183, hp := Block55552.hp691183, r := 588521, t := 608017, hrt := by decide, hc1 := Block55552.hc1691183, hpExp := Block55552.hpExp691183, ht := by decide },
  { original := ⟨55707, by norm_num⟩, p := 691189, hp := Block55552.hp691189, r := 246525, t := 149570, hrt := by decide, hc1 := Block55552.hc1691189, hpExp := Block55552.hpExp691189, ht := by decide },
  { original := ⟨55708, by norm_num⟩, p := 691267, hp := Block55552.hp691267, r := 136094, t := 93067, hrt := by decide, hc1 := Block55552.hc1691267, hpExp := Block55552.hpExp691267, ht := by decide },
  { original := ⟨55709, by norm_num⟩, p := 691289, hp := Block55552.hp691289, r := 170051, t := 310312, hrt := by decide, hc1 := Block55552.hc1691289, hpExp := Block55552.hpExp691289, ht := by decide },
  { original := ⟨55710, by norm_num⟩, p := 691297, hp := Block55552.hp691297, r := 131209, t := 558880, hrt := by decide, hc1 := Block55552.hc1691297, hpExp := Block55552.hpExp691297, ht := by decide },
  { original := ⟨55711, by norm_num⟩, p := 691309, hp := Block55552.hp691309, r := 187142, t := 642522, hrt := by decide, hc1 := Block55552.hc1691309, hpExp := Block55552.hpExp691309, ht := by decide },
  { original := ⟨55712, by norm_num⟩, p := 691309, hp := Block55552.hp691309, r := 361278, t := 510201, hrt := by decide, hc1 := Block55552.hc1691309, hpExp := Block55552.hpExp691309, ht := by decide },
  { original := ⟨55713, by norm_num⟩, p := 691309, hp := Block55552.hp691309, r := 442739, t := 229895, hrt := by decide, hc1 := Block55552.hc1691309, hpExp := Block55552.hpExp691309, ht := by decide },
  { original := ⟨55714, by norm_num⟩, p := 691337, hp := Block55552.hp691337, r := 357587, t := 1873, hrt := by decide, hc1 := Block55552.hc1691337, hpExp := Block55552.hpExp691337, ht := by decide },
  { original := ⟨55715, by norm_num⟩, p := 691343, hp := Block55552.hp691343, r := 232756, t := 408532, hrt := by decide, hc1 := Block55552.hc1691343, hpExp := Block55552.hpExp691343, ht := by decide },
  { original := ⟨55716, by norm_num⟩, p := 691343, hp := Block55552.hp691343, r := 291814, t := 145236, hrt := by decide, hc1 := Block55552.hc1691343, hpExp := Block55552.hpExp691343, ht := by decide },
  { original := ⟨55717, by norm_num⟩, p := 691343, hp := Block55552.hp691343, r := 548233, t := 137575, hrt := by decide, hc1 := Block55552.hc1691343, hpExp := Block55552.hpExp691343, ht := by decide },
  { original := ⟨55718, by norm_num⟩, p := 691349, hp := Block55552.hp691349, r := 298266, t := 70832, hrt := by decide, hc1 := Block55552.hc1691349, hpExp := Block55552.hpExp691349, ht := by decide },
  { original := ⟨55719, by norm_num⟩, p := 691363, hp := Block55552.hp691363, r := 337480, t := 279610, hrt := by decide, hc1 := Block55552.hc1691363, hpExp := Block55552.hpExp691363, ht := by decide },
  { original := ⟨55720, by norm_num⟩, p := 691399, hp := Block55552.hp691399, r := 552602, t := 234568, hrt := by decide, hc1 := Block55552.hc1691399, hpExp := Block55552.hpExp691399, ht := by decide },
  { original := ⟨55721, by norm_num⟩, p := 691409, hp := Block55552.hp691409, r := 27580, t := 94621, hrt := by decide, hc1 := Block55552.hc1691409, hpExp := Block55552.hpExp691409, ht := by decide },
  { original := ⟨55722, by norm_num⟩, p := 691409, hp := Block55552.hp691409, r := 146251, t := 172849, hrt := by decide, hc1 := Block55552.hc1691409, hpExp := Block55552.hpExp691409, ht := by decide },
  { original := ⟨55723, by norm_num⟩, p := 691409, hp := Block55552.hp691409, r := 228326, t := 423939, hrt := by decide, hc1 := Block55552.hc1691409, hpExp := Block55552.hpExp691409, ht := by decide },
  { original := ⟨55724, by norm_num⟩, p := 691451, hp := Block55552.hp691451, r := 493461, t := 581681, hrt := by decide, hc1 := Block55552.hc1691451, hpExp := Block55552.hpExp691451, ht := by decide },
  { original := ⟨55725, by norm_num⟩, p := 691489, hp := Block55552.hp691489, r := 143447, t := 623725, hrt := by decide, hc1 := Block55552.hc1691489, hpExp := Block55552.hpExp691489, ht := by decide },
  { original := ⟨55726, by norm_num⟩, p := 691489, hp := Block55552.hp691489, r := 376674, t := 160225, hrt := by decide, hc1 := Block55552.hc1691489, hpExp := Block55552.hpExp691489, ht := by decide },
  { original := ⟨55727, by norm_num⟩, p := 691489, hp := Block55552.hp691489, r := 616015, t := 599028, hrt := by decide, hc1 := Block55552.hc1691489, hpExp := Block55552.hpExp691489, ht := by decide },
  { original := ⟨55728, by norm_num⟩, p := 691499, hp := Block55552.hp691499, r := 253048, t := 329365, hrt := by decide, hc1 := Block55552.hc1691499, hpExp := Block55552.hpExp691499, ht := by decide },
  { original := ⟨55729, by norm_num⟩, p := 691499, hp := Block55552.hp691499, r := 441264, t := 422137, hrt := by decide, hc1 := Block55552.hc1691499, hpExp := Block55552.hpExp691499, ht := by decide },
  { original := ⟨55730, by norm_num⟩, p := 691499, hp := Block55552.hp691499, r := 560617, t := 631496, hrt := by decide, hc1 := Block55552.hc1691499, hpExp := Block55552.hpExp691499, ht := by decide },
  { original := ⟨55731, by norm_num⟩, p := 691531, hp := Block55552.hp691531, r := 313557, t := 81860, hrt := by decide, hc1 := Block55552.hc1691531, hpExp := Block55552.hpExp691531, ht := by decide },
  { original := ⟨55732, by norm_num⟩, p := 691573, hp := Block55552.hp691573, r := 258899, t := 201973, hrt := by decide, hc1 := Block55552.hc1691573, hpExp := Block55552.hpExp691573, ht := by decide },
  { original := ⟨55733, by norm_num⟩, p := 691583, hp := Block55552.hp691583, r := 383352, t := 178372, hrt := by decide, hc1 := Block55552.hc1691583, hpExp := Block55552.hpExp691583, ht := by decide },
  { original := ⟨55734, by norm_num⟩, p := 691589, hp := Block55552.hp691589, r := 349460, t := 652416, hrt := by decide, hc1 := Block55552.hc1691589, hpExp := Block55552.hpExp691589, ht := by decide },
  { original := ⟨55735, by norm_num⟩, p := 691591, hp := Block55552.hp691591, r := 323063, t := 260611, hrt := by decide, hc1 := Block55552.hc1691591, hpExp := Block55552.hpExp691591, ht := by decide },
  { original := ⟨55736, by norm_num⟩, p := 691651, hp := Block55552.hp691651, r := 440328, t := 333590, hrt := by decide, hc1 := Block55552.hc1691651, hpExp := Block55552.hpExp691651, ht := by decide },
  { original := ⟨55737, by norm_num⟩, p := 691687, hp := Block55552.hp691687, r := 121001, t := 590569, hrt := by decide, hc1 := Block55552.hc1691687, hpExp := Block55552.hpExp691687, ht := by decide },
  { original := ⟨55738, by norm_num⟩, p := 691687, hp := Block55552.hp691687, r := 161255, t := 138458, hrt := by decide, hc1 := Block55552.hc1691687, hpExp := Block55552.hpExp691687, ht := by decide },
  { original := ⟨55739, by norm_num⟩, p := 691687, hp := Block55552.hp691687, r := 224879, t := 654347, hrt := by decide, hc1 := Block55552.hc1691687, hpExp := Block55552.hpExp691687, ht := by decide },
  { original := ⟨55740, by norm_num⟩, p := 691697, hp := Block55552.hp691697, r := 418809, t := 137423, hrt := by decide, hc1 := Block55552.hc1691697, hpExp := Block55552.hpExp691697, ht := by decide },
  { original := ⟨55741, by norm_num⟩, p := 691697, hp := Block55552.hp691697, r := 469940, t := 239791, hrt := by decide, hc1 := Block55552.hc1691697, hpExp := Block55552.hpExp691697, ht := by decide },
  { original := ⟨55742, by norm_num⟩, p := 691697, hp := Block55552.hp691697, r := 608791, t := 314483, hrt := by decide, hc1 := Block55552.hc1691697, hpExp := Block55552.hpExp691697, ht := by decide },
  { original := ⟨55743, by norm_num⟩, p := 691709, hp := Block55552.hp691709, r := 394984, t := 252997, hrt := by decide, hc1 := Block55552.hc1691709, hpExp := Block55552.hpExp691709, ht := by decide },
  { original := ⟨55744, by norm_num⟩, p := 691709, hp := Block55552.hp691709, r := 407804, t := 216553, hrt := by decide, hc1 := Block55552.hc1691709, hpExp := Block55552.hpExp691709, ht := by decide },
  { original := ⟨55745, by norm_num⟩, p := 691709, hp := Block55552.hp691709, r := 596088, t := 222159, hrt := by decide, hc1 := Block55552.hc1691709, hpExp := Block55552.hpExp691709, ht := by decide },
  { original := ⟨55746, by norm_num⟩, p := 691721, hp := Block55552.hp691721, r := 131074, t := 274469, hrt := by decide, hc1 := Block55552.hc1691721, hpExp := Block55552.hpExp691721, ht := by decide },
  { original := ⟨55747, by norm_num⟩, p := 691723, hp := Block55552.hp691723, r := 295345, t := 255267, hrt := by decide, hc1 := Block55552.hc1691723, hpExp := Block55552.hpExp691723, ht := by decide },
  { original := ⟨55748, by norm_num⟩, p := 691739, hp := Block55552.hp691739, r := 211767, t := 337317, hrt := by decide, hc1 := Block55552.hc1691739, hpExp := Block55552.hpExp691739, ht := by decide },
  { original := ⟨55749, by norm_num⟩, p := 691763, hp := Block55552.hp691763, r := 85188, t := 622980, hrt := by decide, hc1 := Block55552.hc1691763, hpExp := Block55552.hpExp691763, ht := by decide },
  { original := ⟨55750, by norm_num⟩, p := 691799, hp := Block55552.hp691799, r := 508480, t := 449583, hrt := by decide, hc1 := Block55552.hc1691799, hpExp := Block55552.hpExp691799, ht := by decide },
  { original := ⟨55751, by norm_num⟩, p := 691813, hp := Block55552.hp691813, r := 429932, t := 339462, hrt := by decide, hc1 := Block55552.hc1691813, hpExp := Block55552.hpExp691813, ht := by decide },
  { original := ⟨55752, by norm_num⟩, p := 691837, hp := Block55552.hp691837, r := 85728, t := 21957, hrt := by decide, hc1 := Block55552.hc1691837, hpExp := Block55552.hpExp691837, ht := by decide },
  { original := ⟨55753, by norm_num⟩, p := 691841, hp := Block55552.hp691841, r := 231691, t := 251300, hrt := by decide, hc1 := Block55552.hc1691841, hpExp := Block55552.hpExp691841, ht := by decide },
  { original := ⟨55754, by norm_num⟩, p := 691843, hp := Block55552.hp691843, r := 69634, t := 212087, hrt := by decide, hc1 := Block55552.hc1691843, hpExp := Block55552.hpExp691843, ht := by decide },
  { original := ⟨55755, by norm_num⟩, p := 691871, hp := Block55552.hp691871, r := 497601, t := 683208, hrt := by decide, hc1 := Block55552.hc1691871, hpExp := Block55552.hpExp691871, ht := by decide },
  { original := ⟨55756, by norm_num⟩, p := 691877, hp := Block55552.hp691877, r := 10490, t := 244092, hrt := by decide, hc1 := Block55552.hc1691877, hpExp := Block55552.hpExp691877, ht := by decide },
  { original := ⟨55757, by norm_num⟩, p := 691891, hp := Block55552.hp691891, r := 209115, t := 143143, hrt := by decide, hc1 := Block55552.hc1691891, hpExp := Block55552.hpExp691891, ht := by decide },
  { original := ⟨55758, by norm_num⟩, p := 691891, hp := Block55552.hp691891, r := 500225, t := 442501, hrt := by decide, hc1 := Block55552.hc1691891, hpExp := Block55552.hpExp691891, ht := by decide },
  { original := ⟨55759, by norm_num⟩, p := 691891, hp := Block55552.hp691891, r := 609752, t := 106247, hrt := by decide, hc1 := Block55552.hc1691891, hpExp := Block55552.hpExp691891, ht := by decide },
  { original := ⟨55760, by norm_num⟩, p := 691897, hp := Block55552.hp691897, r := 283361, t := 359484, hrt := by decide, hc1 := Block55552.hc1691897, hpExp := Block55552.hpExp691897, ht := by decide },
  { original := ⟨55761, by norm_num⟩, p := 691897, hp := Block55552.hp691897, r := 450568, t := 533196, hrt := by decide, hc1 := Block55552.hc1691897, hpExp := Block55552.hpExp691897, ht := by decide },
  { original := ⟨55762, by norm_num⟩, p := 691897, hp := Block55552.hp691897, r := 544138, t := 491114, hrt := by decide, hc1 := Block55552.hc1691897, hpExp := Block55552.hpExp691897, ht := by decide },
  { original := ⟨55763, by norm_num⟩, p := 691903, hp := Block55552.hp691903, r := 250306, t := 452207, hrt := by decide, hc1 := Block55552.hc1691903, hpExp := Block55552.hpExp691903, ht := by decide },
  { original := ⟨55764, by norm_num⟩, p := 691919, hp := Block55552.hp691919, r := 99557, t := 257648, hrt := by decide, hc1 := Block55552.hc1691919, hpExp := Block55552.hpExp691919, ht := by decide },
  { original := ⟨55765, by norm_num⟩, p := 691919, hp := Block55552.hp691919, r := 545312, t := 237058, hrt := by decide, hc1 := Block55552.hc1691919, hpExp := Block55552.hpExp691919, ht := by decide },
  { original := ⟨55766, by norm_num⟩, p := 691919, hp := Block55552.hp691919, r := 618044, t := 197213, hrt := by decide, hc1 := Block55552.hc1691919, hpExp := Block55552.hpExp691919, ht := by decide },
  { original := ⟨55767, by norm_num⟩, p := 691979, hp := Block55552.hp691979, r := 48379, t := 355929, hrt := by decide, hc1 := Block55552.hc1691979, hpExp := Block55552.hpExp691979, ht := by decide },
  { original := ⟨55768, by norm_num⟩, p := 691991, hp := Block55552.hp691991, r := 32142, t := 252735, hrt := by decide, hc1 := Block55552.hc1691991, hpExp := Block55552.hpExp691991, ht := by decide },
  { original := ⟨55769, by norm_num⟩, p := 691997, hp := Block55552.hp691997, r := 35324, t := 3990, hrt := by decide, hc1 := Block55552.hc1691997, hpExp := Block55552.hpExp691997, ht := by decide },
  { original := ⟨55770, by norm_num⟩, p := 691997, hp := Block55552.hp691997, r := 164019, t := 586737, hrt := by decide, hc1 := Block55552.hc1691997, hpExp := Block55552.hpExp691997, ht := by decide },
  { original := ⟨55771, by norm_num⟩, p := 691997, hp := Block55552.hp691997, r := 456275, t := 101270, hrt := by decide, hc1 := Block55552.hc1691997, hpExp := Block55552.hpExp691997, ht := by decide },
  { original := ⟨55772, by norm_num⟩, p := 692017, hp := Block55552.hp692017, r := 132864, t := 410306, hrt := by decide, hc1 := Block55552.hc1692017, hpExp := Block55552.hpExp692017, ht := by decide },
  { original := ⟨55773, by norm_num⟩, p := 692051, hp := Block55552.hp692051, r := 10597, t := 549045, hrt := by decide, hc1 := Block55552.hc1692051, hpExp := Block55552.hpExp692051, ht := by decide },
  { original := ⟨55774, by norm_num⟩, p := 692051, hp := Block55552.hp692051, r := 305611, t := 298203, hrt := by decide, hc1 := Block55552.hc1692051, hpExp := Block55552.hpExp692051, ht := by decide },
  { original := ⟨55775, by norm_num⟩, p := 692051, hp := Block55552.hp692051, r := 652510, t := 536854, hrt := by decide, hc1 := Block55552.hc1692051, hpExp := Block55552.hpExp692051, ht := by decide },
  { original := ⟨55776, by norm_num⟩, p := 692059, hp := Block55552.hp692059, r := 416925, t := 460777, hrt := by decide, hc1 := Block55552.hc1692059, hpExp := Block55552.hpExp692059, ht := by decide },
  { original := ⟨55777, by norm_num⟩, p := 692089, hp := Block55552.hp692089, r := 324423, t := 58506, hrt := by decide, hc1 := Block55552.hc1692089, hpExp := Block55552.hpExp692089, ht := by decide },
  { original := ⟨55778, by norm_num⟩, p := 692089, hp := Block55552.hp692089, r := 615960, t := 627846, hrt := by decide, hc1 := Block55552.hc1692089, hpExp := Block55552.hpExp692089, ht := by decide },
  { original := ⟨55779, by norm_num⟩, p := 692089, hp := Block55552.hp692089, r := 616566, t := 5737, hrt := by decide, hc1 := Block55552.hc1692089, hpExp := Block55552.hpExp692089, ht := by decide },
  { original := ⟨55780, by norm_num⟩, p := 692099, hp := Block55552.hp692099, r := 424105, t := 247674, hrt := by decide, hc1 := Block55552.hc1692099, hpExp := Block55552.hpExp692099, ht := by decide },
  { original := ⟨55781, by norm_num⟩, p := 692117, hp := Block55552.hp692117, r := 100545, t := 191287, hrt := by decide, hc1 := Block55552.hc1692117, hpExp := Block55552.hpExp692117, ht := by decide },
  { original := ⟨55782, by norm_num⟩, p := 692149, hp := Block55552.hp692149, r := 284385, t := 600885, hrt := by decide, hc1 := Block55552.hc1692149, hpExp := Block55552.hpExp692149, ht := by decide },
  { original := ⟨55783, by norm_num⟩, p := 692191, hp := Block55552.hp692191, r := 207885, t := 392678, hrt := by decide, hc1 := Block55552.hc1692191, hpExp := Block55552.hpExp692191, ht := by decide },
  { original := ⟨55784, by norm_num⟩, p := 692221, hp := Block55552.hp692221, r := 443063, t := 435879, hrt := by decide, hc1 := Block55552.hc1692221, hpExp := Block55552.hpExp692221, ht := by decide },
  { original := ⟨55785, by norm_num⟩, p := 692239, hp := Block55552.hp692239, r := 569402, t := 520747, hrt := by decide, hc1 := Block55552.hc1692239, hpExp := Block55552.hpExp692239, ht := by decide },
  { original := ⟨55786, by norm_num⟩, p := 692269, hp := Block55552.hp692269, r := 628375, t := 15149, hrt := by decide, hc1 := Block55552.hc1692269, hpExp := Block55552.hpExp692269, ht := by decide },
  { original := ⟨55787, by norm_num⟩, p := 692273, hp := Block55552.hp692273, r := 670218, t := 101120, hrt := by decide, hc1 := Block55552.hc1692273, hpExp := Block55552.hpExp692273, ht := by decide },
  { original := ⟨55788, by norm_num⟩, p := 692287, hp := Block55552.hp692287, r := 39297, t := 477301, hrt := by decide, hc1 := Block55552.hc1692287, hpExp := Block55552.hpExp692287, ht := by decide },
  { original := ⟨55789, by norm_num⟩, p := 692297, hp := Block55552.hp692297, r := 104279, t := 281964, hrt := by decide, hc1 := Block55552.hc1692297, hpExp := Block55552.hpExp692297, ht := by decide },
  { original := ⟨55790, by norm_num⟩, p := 692299, hp := Block55552.hp692299, r := 148619, t := 12263, hrt := by decide, hc1 := Block55552.hc1692299, hpExp := Block55552.hpExp692299, ht := by decide },
  { original := ⟨55791, by norm_num⟩, p := 692299, hp := Block55552.hp692299, r := 194699, t := 39004, hrt := by decide, hc1 := Block55552.hc1692299, hpExp := Block55552.hpExp692299, ht := by decide },
  { original := ⟨55792, by norm_num⟩, p := 692299, hp := Block55552.hp692299, r := 369152, t := 641032, hrt := by decide, hc1 := Block55552.hc1692299, hpExp := Block55552.hpExp692299, ht := by decide },
  { original := ⟨55793, by norm_num⟩, p := 692309, hp := Block55552.hp692309, r := 384336, t := 585269, hrt := by decide, hc1 := Block55552.hc1692309, hpExp := Block55552.hpExp692309, ht := by decide },
  { original := ⟨55794, by norm_num⟩, p := 692327, hp := Block55552.hp692327, r := 165149, t := 35303, hrt := by decide, hc1 := Block55552.hc1692327, hpExp := Block55552.hpExp692327, ht := by decide },
  { original := ⟨55795, by norm_num⟩, p := 692333, hp := Block55552.hp692333, r := 191991, t := 467323, hrt := by decide, hc1 := Block55552.hc1692333, hpExp := Block55552.hpExp692333, ht := by decide },
  { original := ⟨55796, by norm_num⟩, p := 692347, hp := Block55552.hp692347, r := 178650, t := 190047, hrt := by decide, hc1 := Block55552.hc1692347, hpExp := Block55552.hpExp692347, ht := by decide },
  { original := ⟨55797, by norm_num⟩, p := 692353, hp := Block55552.hp692353, r := 684863, t := 310176, hrt := by decide, hc1 := Block55552.hc1692353, hpExp := Block55552.hpExp692353, ht := by decide },
  { original := ⟨55798, by norm_num⟩, p := 692387, hp := Block55552.hp692387, r := 524223, t := 51720, hrt := by decide, hc1 := Block55552.hc1692387, hpExp := Block55552.hpExp692387, ht := by decide },
  { original := ⟨55799, by norm_num⟩, p := 692389, hp := Block55552.hp692389, r := 7292, t := 59837, hrt := by decide, hc1 := Block55552.hc1692389, hpExp := Block55552.hpExp692389, ht := by decide },
  { original := ⟨55800, by norm_num⟩, p := 692389, hp := Block55552.hp692389, r := 231870, t := 419985, hrt := by decide, hc1 := Block55552.hc1692389, hpExp := Block55552.hpExp692389, ht := by decide },
  { original := ⟨55801, by norm_num⟩, p := 692389, hp := Block55552.hp692389, r := 641095, t := 212567, hrt := by decide, hc1 := Block55552.hc1692389, hpExp := Block55552.hpExp692389, ht := by decide },
  { original := ⟨55802, by norm_num⟩, p := 692399, hp := Block55552.hp692399, r := 262941, t := 452665, hrt := by decide, hc1 := Block55552.hc1692399, hpExp := Block55552.hpExp692399, ht := by decide },
  { original := ⟨55803, by norm_num⟩, p := 692401, hp := Block55552.hp692401, r := 119119, t := 395088, hrt := by decide, hc1 := Block55552.hc1692401, hpExp := Block55552.hpExp692401, ht := by decide },
  { original := ⟨55804, by norm_num⟩, p := 692401, hp := Block55552.hp692401, r := 173863, t := 506625, hrt := by decide, hc1 := Block55552.hc1692401, hpExp := Block55552.hpExp692401, ht := by decide },
  { original := ⟨55805, by norm_num⟩, p := 692401, hp := Block55552.hp692401, r := 324540, t := 483089, hrt := by decide, hc1 := Block55552.hc1692401, hpExp := Block55552.hpExp692401, ht := by decide },
  { original := ⟨55806, by norm_num⟩, p := 692407, hp := Block55552.hp692407, r := 128319, t := 624488, hrt := by decide, hc1 := Block55552.hc1692407, hpExp := Block55552.hpExp692407, ht := by decide },
  { original := ⟨55807, by norm_num⟩, p := 692407, hp := Block55552.hp692407, r := 396444, t := 488948, hrt := by decide, hc1 := Block55552.hc1692407, hpExp := Block55552.hpExp692407, ht := by decide },
  { original := ⟨55808, by norm_num⟩, p := 692407, hp := Block55552.hp692407, r := 565847, t := 271378, hrt := by decide, hc1 := Block55552.hc1692407, hpExp := Block55552.hpExp692407, ht := by decide },
  { original := ⟨55809, by norm_num⟩, p := 692423, hp := Block55552.hp692423, r := 106198, t := 43043, hrt := by decide, hc1 := Block55552.hc1692423, hpExp := Block55552.hpExp692423, ht := by decide },
  { original := ⟨55810, by norm_num⟩, p := 692431, hp := Block55552.hp692431, r := 358883, t := 274056, hrt := by decide, hc1 := Block55552.hc1692431, hpExp := Block55552.hpExp692431, ht := by decide },
  { original := ⟨55811, by norm_num⟩, p := 692441, hp := Block55552.hp692441, r := 9262, t := 354756, hrt := by decide, hc1 := Block55552.hc1692441, hpExp := Block55552.hpExp692441, ht := by decide },
  { original := ⟨55812, by norm_num⟩, p := 692453, hp := Block55552.hp692453, r := 197977, t := 185517, hrt := by decide, hc1 := Block55552.hc1692453, hpExp := Block55552.hpExp692453, ht := by decide },
  { original := ⟨55813, by norm_num⟩, p := 692459, hp := Block55552.hp692459, r := 203591, t := 143252, hrt := by decide, hc1 := Block55552.hc1692459, hpExp := Block55552.hpExp692459, ht := by decide },
  { original := ⟨55814, by norm_num⟩, p := 692467, hp := Block55552.hp692467, r := 47419, t := 18844, hrt := by decide, hc1 := Block55552.hc1692467, hpExp := Block55552.hpExp692467, ht := by decide },
  { original := ⟨55815, by norm_num⟩, p := 692539, hp := Block55552.hp692539, r := 264702, t := 37350, hrt := by decide, hc1 := Block55552.hc1692539, hpExp := Block55552.hpExp692539, ht := by decide },
  { original := ⟨55816, by norm_num⟩, p := 692539, hp := Block55552.hp692539, r := 434078, t := 497360, hrt := by decide, hc1 := Block55552.hc1692539, hpExp := Block55552.hpExp692539, ht := by decide },
  { original := ⟨55817, by norm_num⟩, p := 692539, hp := Block55552.hp692539, r := 637099, t := 157829, hrt := by decide, hc1 := Block55552.hc1692539, hpExp := Block55552.hpExp692539, ht := by decide },
  { original := ⟨55818, by norm_num⟩, p := 692567, hp := Block55552.hp692567, r := 215621, t := 407216, hrt := by decide, hc1 := Block55552.hc1692567, hpExp := Block55552.hpExp692567, ht := by decide },
  { original := ⟨55819, by norm_num⟩, p := 692581, hp := Block55552.hp692581, r := 358658, t := 262193, hrt := by decide, hc1 := Block55552.hc1692581, hpExp := Block55552.hpExp692581, ht := by decide },
  { original := ⟨55820, by norm_num⟩, p := 692581, hp := Block55552.hp692581, r := 510864, t := 687195, hrt := by decide, hc1 := Block55552.hc1692581, hpExp := Block55552.hpExp692581, ht := by decide },
  { original := ⟨55821, by norm_num⟩, p := 692581, hp := Block55552.hp692581, r := 523738, t := 435774, hrt := by decide, hc1 := Block55552.hc1692581, hpExp := Block55552.hpExp692581, ht := by decide },
  { original := ⟨55822, by norm_num⟩, p := 692647, hp := Block55552.hp692647, r := 149599, t := 573112, hrt := by decide, hc1 := Block55552.hc1692647, hpExp := Block55552.hpExp692647, ht := by decide },
  { original := ⟨55823, by norm_num⟩, p := 692651, hp := Block55552.hp692651, r := 689821, t := 249107, hrt := by decide, hc1 := Block55552.hc1692651, hpExp := Block55552.hpExp692651, ht := by decide },
  { original := ⟨55824, by norm_num⟩, p := 692707, hp := Block55552.hp692707, r := 30980, t := 381681, hrt := by decide, hc1 := Block55552.hc1692707, hpExp := Block55552.hpExp692707, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime55552 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert55552 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert55552_original : CertSeq 55552 cert55552 := by intro i; fin_cases i <;> rfl

theorem cert55552_rawRoot (i : Fin 256) : rawEval (cert55552 i).p (cert55552 i).r = 0 := by
  exact cert_rawRoot (cert55552 i)

@[simp] theorem prime55552_absNorm (i : Fin 256) :
    (prime55552 i).asIdeal.absNorm = (cert55552 i).p := by
  simp [prime55552]

@[simp] theorem prime55552_inertiaDeg (i : Fin 256) :
    (prime55552 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime55552]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert55552_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert55552_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime55552_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime55552_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
