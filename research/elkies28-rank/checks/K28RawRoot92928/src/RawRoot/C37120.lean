import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block37120
theorem hp443293 : Nat.Prime 443293 := by norm_num
theorem hc1443293 : (K28Cubic.c1 : ZMod 443293) ≠ 0 := by decide
theorem hpExp443293 : ¬ 443293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443341 : Nat.Prime 443341 := by norm_num
theorem hc1443341 : (K28Cubic.c1 : ZMod 443341) ≠ 0 := by decide
theorem hpExp443341 : ¬ 443341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443347 : Nat.Prime 443347 := by norm_num
theorem hc1443347 : (K28Cubic.c1 : ZMod 443347) ≠ 0 := by decide
theorem hpExp443347 : ¬ 443347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443353 : Nat.Prime 443353 := by norm_num
theorem hc1443353 : (K28Cubic.c1 : ZMod 443353) ≠ 0 := by decide
theorem hpExp443353 : ¬ 443353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443363 : Nat.Prime 443363 := by norm_num
theorem hc1443363 : (K28Cubic.c1 : ZMod 443363) ≠ 0 := by decide
theorem hpExp443363 : ¬ 443363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443369 : Nat.Prime 443369 := by norm_num
theorem hc1443369 : (K28Cubic.c1 : ZMod 443369) ≠ 0 := by decide
theorem hpExp443369 : ¬ 443369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443389 : Nat.Prime 443389 := by norm_num
theorem hc1443389 : (K28Cubic.c1 : ZMod 443389) ≠ 0 := by decide
theorem hpExp443389 : ¬ 443389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443407 : Nat.Prime 443407 := by norm_num
theorem hc1443407 : (K28Cubic.c1 : ZMod 443407) ≠ 0 := by decide
theorem hpExp443407 : ¬ 443407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443413 : Nat.Prime 443413 := by norm_num
theorem hc1443413 : (K28Cubic.c1 : ZMod 443413) ≠ 0 := by decide
theorem hpExp443413 : ¬ 443413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443419 : Nat.Prime 443419 := by norm_num
theorem hc1443419 : (K28Cubic.c1 : ZMod 443419) ≠ 0 := by decide
theorem hpExp443419 : ¬ 443419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443423 : Nat.Prime 443423 := by norm_num
theorem hc1443423 : (K28Cubic.c1 : ZMod 443423) ≠ 0 := by decide
theorem hpExp443423 : ¬ 443423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443431 : Nat.Prime 443431 := by norm_num
theorem hc1443431 : (K28Cubic.c1 : ZMod 443431) ≠ 0 := by decide
theorem hpExp443431 : ¬ 443431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443437 : Nat.Prime 443437 := by norm_num
theorem hc1443437 : (K28Cubic.c1 : ZMod 443437) ≠ 0 := by decide
theorem hpExp443437 : ¬ 443437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443467 : Nat.Prime 443467 := by norm_num
theorem hc1443467 : (K28Cubic.c1 : ZMod 443467) ≠ 0 := by decide
theorem hpExp443467 : ¬ 443467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443489 : Nat.Prime 443489 := by norm_num
theorem hc1443489 : (K28Cubic.c1 : ZMod 443489) ≠ 0 := by decide
theorem hpExp443489 : ¬ 443489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443501 : Nat.Prime 443501 := by norm_num
theorem hc1443501 : (K28Cubic.c1 : ZMod 443501) ≠ 0 := by decide
theorem hpExp443501 : ¬ 443501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443533 : Nat.Prime 443533 := by norm_num
theorem hc1443533 : (K28Cubic.c1 : ZMod 443533) ≠ 0 := by decide
theorem hpExp443533 : ¬ 443533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443551 : Nat.Prime 443551 := by norm_num
theorem hc1443551 : (K28Cubic.c1 : ZMod 443551) ≠ 0 := by decide
theorem hpExp443551 : ¬ 443551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443561 : Nat.Prime 443561 := by norm_num
theorem hc1443561 : (K28Cubic.c1 : ZMod 443561) ≠ 0 := by decide
theorem hpExp443561 : ¬ 443561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443567 : Nat.Prime 443567 := by norm_num
theorem hc1443567 : (K28Cubic.c1 : ZMod 443567) ≠ 0 := by decide
theorem hpExp443567 : ¬ 443567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443587 : Nat.Prime 443587 := by norm_num
theorem hc1443587 : (K28Cubic.c1 : ZMod 443587) ≠ 0 := by decide
theorem hpExp443587 : ¬ 443587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443591 : Nat.Prime 443591 := by norm_num
theorem hc1443591 : (K28Cubic.c1 : ZMod 443591) ≠ 0 := by decide
theorem hpExp443591 : ¬ 443591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443609 : Nat.Prime 443609 := by norm_num
theorem hc1443609 : (K28Cubic.c1 : ZMod 443609) ≠ 0 := by decide
theorem hpExp443609 : ¬ 443609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443629 : Nat.Prime 443629 := by norm_num
theorem hc1443629 : (K28Cubic.c1 : ZMod 443629) ≠ 0 := by decide
theorem hpExp443629 : ¬ 443629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443659 : Nat.Prime 443659 := by norm_num
theorem hc1443659 : (K28Cubic.c1 : ZMod 443659) ≠ 0 := by decide
theorem hpExp443659 : ¬ 443659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443689 : Nat.Prime 443689 := by norm_num
theorem hc1443689 : (K28Cubic.c1 : ZMod 443689) ≠ 0 := by decide
theorem hpExp443689 : ¬ 443689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443701 : Nat.Prime 443701 := by norm_num
theorem hc1443701 : (K28Cubic.c1 : ZMod 443701) ≠ 0 := by decide
theorem hpExp443701 : ¬ 443701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443731 : Nat.Prime 443731 := by norm_num
theorem hc1443731 : (K28Cubic.c1 : ZMod 443731) ≠ 0 := by decide
theorem hpExp443731 : ¬ 443731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443749 : Nat.Prime 443749 := by norm_num
theorem hc1443749 : (K28Cubic.c1 : ZMod 443749) ≠ 0 := by decide
theorem hpExp443749 : ¬ 443749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443759 : Nat.Prime 443759 := by norm_num
theorem hc1443759 : (K28Cubic.c1 : ZMod 443759) ≠ 0 := by decide
theorem hpExp443759 : ¬ 443759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443771 : Nat.Prime 443771 := by norm_num
theorem hc1443771 : (K28Cubic.c1 : ZMod 443771) ≠ 0 := by decide
theorem hpExp443771 : ¬ 443771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443791 : Nat.Prime 443791 := by norm_num
theorem hc1443791 : (K28Cubic.c1 : ZMod 443791) ≠ 0 := by decide
theorem hpExp443791 : ¬ 443791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443851 : Nat.Prime 443851 := by norm_num
theorem hc1443851 : (K28Cubic.c1 : ZMod 443851) ≠ 0 := by decide
theorem hpExp443851 : ¬ 443851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443867 : Nat.Prime 443867 := by norm_num
theorem hc1443867 : (K28Cubic.c1 : ZMod 443867) ≠ 0 := by decide
theorem hpExp443867 : ¬ 443867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443869 : Nat.Prime 443869 := by norm_num
theorem hc1443869 : (K28Cubic.c1 : ZMod 443869) ≠ 0 := by decide
theorem hpExp443869 : ¬ 443869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443873 : Nat.Prime 443873 := by norm_num
theorem hc1443873 : (K28Cubic.c1 : ZMod 443873) ≠ 0 := by decide
theorem hpExp443873 : ¬ 443873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443879 : Nat.Prime 443879 := by norm_num
theorem hc1443879 : (K28Cubic.c1 : ZMod 443879) ≠ 0 := by decide
theorem hpExp443879 : ¬ 443879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443881 : Nat.Prime 443881 := by norm_num
theorem hc1443881 : (K28Cubic.c1 : ZMod 443881) ≠ 0 := by decide
theorem hpExp443881 : ¬ 443881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443983 : Nat.Prime 443983 := by norm_num
theorem hc1443983 : (K28Cubic.c1 : ZMod 443983) ≠ 0 := by decide
theorem hpExp443983 : ¬ 443983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443987 : Nat.Prime 443987 := by norm_num
theorem hc1443987 : (K28Cubic.c1 : ZMod 443987) ≠ 0 := by decide
theorem hpExp443987 : ¬ 443987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443999 : Nat.Prime 443999 := by norm_num
theorem hc1443999 : (K28Cubic.c1 : ZMod 443999) ≠ 0 := by decide
theorem hpExp443999 : ¬ 443999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444047 : Nat.Prime 444047 := by norm_num
theorem hc1444047 : (K28Cubic.c1 : ZMod 444047) ≠ 0 := by decide
theorem hpExp444047 : ¬ 444047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444079 : Nat.Prime 444079 := by norm_num
theorem hc1444079 : (K28Cubic.c1 : ZMod 444079) ≠ 0 := by decide
theorem hpExp444079 : ¬ 444079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444089 : Nat.Prime 444089 := by norm_num
theorem hc1444089 : (K28Cubic.c1 : ZMod 444089) ≠ 0 := by decide
theorem hpExp444089 : ¬ 444089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444109 : Nat.Prime 444109 := by norm_num
theorem hc1444109 : (K28Cubic.c1 : ZMod 444109) ≠ 0 := by decide
theorem hpExp444109 : ¬ 444109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444113 : Nat.Prime 444113 := by norm_num
theorem hc1444113 : (K28Cubic.c1 : ZMod 444113) ≠ 0 := by decide
theorem hpExp444113 : ¬ 444113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444121 : Nat.Prime 444121 := by norm_num
theorem hc1444121 : (K28Cubic.c1 : ZMod 444121) ≠ 0 := by decide
theorem hpExp444121 : ¬ 444121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444131 : Nat.Prime 444131 := by norm_num
theorem hc1444131 : (K28Cubic.c1 : ZMod 444131) ≠ 0 := by decide
theorem hpExp444131 : ¬ 444131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444151 : Nat.Prime 444151 := by norm_num
theorem hc1444151 : (K28Cubic.c1 : ZMod 444151) ≠ 0 := by decide
theorem hpExp444151 : ¬ 444151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444167 : Nat.Prime 444167 := by norm_num
theorem hc1444167 : (K28Cubic.c1 : ZMod 444167) ≠ 0 := by decide
theorem hpExp444167 : ¬ 444167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444179 : Nat.Prime 444179 := by norm_num
theorem hc1444179 : (K28Cubic.c1 : ZMod 444179) ≠ 0 := by decide
theorem hpExp444179 : ¬ 444179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444187 : Nat.Prime 444187 := by norm_num
theorem hc1444187 : (K28Cubic.c1 : ZMod 444187) ≠ 0 := by decide
theorem hpExp444187 : ¬ 444187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444209 : Nat.Prime 444209 := by norm_num
theorem hc1444209 : (K28Cubic.c1 : ZMod 444209) ≠ 0 := by decide
theorem hpExp444209 : ¬ 444209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444253 : Nat.Prime 444253 := by norm_num
theorem hc1444253 : (K28Cubic.c1 : ZMod 444253) ≠ 0 := by decide
theorem hpExp444253 : ¬ 444253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444271 : Nat.Prime 444271 := by norm_num
theorem hc1444271 : (K28Cubic.c1 : ZMod 444271) ≠ 0 := by decide
theorem hpExp444271 : ¬ 444271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444281 : Nat.Prime 444281 := by norm_num
theorem hc1444281 : (K28Cubic.c1 : ZMod 444281) ≠ 0 := by decide
theorem hpExp444281 : ¬ 444281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444287 : Nat.Prime 444287 := by norm_num
theorem hc1444287 : (K28Cubic.c1 : ZMod 444287) ≠ 0 := by decide
theorem hpExp444287 : ¬ 444287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444289 : Nat.Prime 444289 := by norm_num
theorem hc1444289 : (K28Cubic.c1 : ZMod 444289) ≠ 0 := by decide
theorem hpExp444289 : ¬ 444289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444293 : Nat.Prime 444293 := by norm_num
theorem hc1444293 : (K28Cubic.c1 : ZMod 444293) ≠ 0 := by decide
theorem hpExp444293 : ¬ 444293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444307 : Nat.Prime 444307 := by norm_num
theorem hc1444307 : (K28Cubic.c1 : ZMod 444307) ≠ 0 := by decide
theorem hpExp444307 : ¬ 444307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444341 : Nat.Prime 444341 := by norm_num
theorem hc1444341 : (K28Cubic.c1 : ZMod 444341) ≠ 0 := by decide
theorem hpExp444341 : ¬ 444341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444347 : Nat.Prime 444347 := by norm_num
theorem hc1444347 : (K28Cubic.c1 : ZMod 444347) ≠ 0 := by decide
theorem hpExp444347 : ¬ 444347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444403 : Nat.Prime 444403 := by norm_num
theorem hc1444403 : (K28Cubic.c1 : ZMod 444403) ≠ 0 := by decide
theorem hpExp444403 : ¬ 444403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444421 : Nat.Prime 444421 := by norm_num
theorem hc1444421 : (K28Cubic.c1 : ZMod 444421) ≠ 0 := by decide
theorem hpExp444421 : ¬ 444421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444443 : Nat.Prime 444443 := by norm_num
theorem hc1444443 : (K28Cubic.c1 : ZMod 444443) ≠ 0 := by decide
theorem hpExp444443 : ¬ 444443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444449 : Nat.Prime 444449 := by norm_num
theorem hc1444449 : (K28Cubic.c1 : ZMod 444449) ≠ 0 := by decide
theorem hpExp444449 : ¬ 444449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444469 : Nat.Prime 444469 := by norm_num
theorem hc1444469 : (K28Cubic.c1 : ZMod 444469) ≠ 0 := by decide
theorem hpExp444469 : ¬ 444469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444523 : Nat.Prime 444523 := by norm_num
theorem hc1444523 : (K28Cubic.c1 : ZMod 444523) ≠ 0 := by decide
theorem hpExp444523 : ¬ 444523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444529 : Nat.Prime 444529 := by norm_num
theorem hc1444529 : (K28Cubic.c1 : ZMod 444529) ≠ 0 := by decide
theorem hpExp444529 : ¬ 444529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444539 : Nat.Prime 444539 := by norm_num
theorem hc1444539 : (K28Cubic.c1 : ZMod 444539) ≠ 0 := by decide
theorem hpExp444539 : ¬ 444539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444553 : Nat.Prime 444553 := by norm_num
theorem hc1444553 : (K28Cubic.c1 : ZMod 444553) ≠ 0 := by decide
theorem hpExp444553 : ¬ 444553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444557 : Nat.Prime 444557 := by norm_num
theorem hc1444557 : (K28Cubic.c1 : ZMod 444557) ≠ 0 := by decide
theorem hpExp444557 : ¬ 444557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444589 : Nat.Prime 444589 := by norm_num
theorem hc1444589 : (K28Cubic.c1 : ZMod 444589) ≠ 0 := by decide
theorem hpExp444589 : ¬ 444589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444637 : Nat.Prime 444637 := by norm_num
theorem hc1444637 : (K28Cubic.c1 : ZMod 444637) ≠ 0 := by decide
theorem hpExp444637 : ¬ 444637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444649 : Nat.Prime 444649 := by norm_num
theorem hc1444649 : (K28Cubic.c1 : ZMod 444649) ≠ 0 := by decide
theorem hpExp444649 : ¬ 444649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444739 : Nat.Prime 444739 := by norm_num
theorem hc1444739 : (K28Cubic.c1 : ZMod 444739) ≠ 0 := by decide
theorem hpExp444739 : ¬ 444739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444767 : Nat.Prime 444767 := by norm_num
theorem hc1444767 : (K28Cubic.c1 : ZMod 444767) ≠ 0 := by decide
theorem hpExp444767 : ¬ 444767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444791 : Nat.Prime 444791 := by norm_num
theorem hc1444791 : (K28Cubic.c1 : ZMod 444791) ≠ 0 := by decide
theorem hpExp444791 : ¬ 444791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444793 : Nat.Prime 444793 := by norm_num
theorem hc1444793 : (K28Cubic.c1 : ZMod 444793) ≠ 0 := by decide
theorem hpExp444793 : ¬ 444793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444811 : Nat.Prime 444811 := by norm_num
theorem hc1444811 : (K28Cubic.c1 : ZMod 444811) ≠ 0 := by decide
theorem hpExp444811 : ¬ 444811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444817 : Nat.Prime 444817 := by norm_num
theorem hc1444817 : (K28Cubic.c1 : ZMod 444817) ≠ 0 := by decide
theorem hpExp444817 : ¬ 444817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444833 : Nat.Prime 444833 := by norm_num
theorem hc1444833 : (K28Cubic.c1 : ZMod 444833) ≠ 0 := by decide
theorem hpExp444833 : ¬ 444833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444859 : Nat.Prime 444859 := by norm_num
theorem hc1444859 : (K28Cubic.c1 : ZMod 444859) ≠ 0 := by decide
theorem hpExp444859 : ¬ 444859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444869 : Nat.Prime 444869 := by norm_num
theorem hc1444869 : (K28Cubic.c1 : ZMod 444869) ≠ 0 := by decide
theorem hpExp444869 : ¬ 444869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444877 : Nat.Prime 444877 := by norm_num
theorem hc1444877 : (K28Cubic.c1 : ZMod 444877) ≠ 0 := by decide
theorem hpExp444877 : ¬ 444877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444883 : Nat.Prime 444883 := by norm_num
theorem hc1444883 : (K28Cubic.c1 : ZMod 444883) ≠ 0 := by decide
theorem hpExp444883 : ¬ 444883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444887 : Nat.Prime 444887 := by norm_num
theorem hc1444887 : (K28Cubic.c1 : ZMod 444887) ≠ 0 := by decide
theorem hpExp444887 : ¬ 444887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444893 : Nat.Prime 444893 := by norm_num
theorem hc1444893 : (K28Cubic.c1 : ZMod 444893) ≠ 0 := by decide
theorem hpExp444893 : ¬ 444893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444901 : Nat.Prime 444901 := by norm_num
theorem hc1444901 : (K28Cubic.c1 : ZMod 444901) ≠ 0 := by decide
theorem hpExp444901 : ¬ 444901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444929 : Nat.Prime 444929 := by norm_num
theorem hc1444929 : (K28Cubic.c1 : ZMod 444929) ≠ 0 := by decide
theorem hpExp444929 : ¬ 444929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444937 : Nat.Prime 444937 := by norm_num
theorem hc1444937 : (K28Cubic.c1 : ZMod 444937) ≠ 0 := by decide
theorem hpExp444937 : ¬ 444937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444953 : Nat.Prime 444953 := by norm_num
theorem hc1444953 : (K28Cubic.c1 : ZMod 444953) ≠ 0 := by decide
theorem hpExp444953 : ¬ 444953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444967 : Nat.Prime 444967 := by norm_num
theorem hc1444967 : (K28Cubic.c1 : ZMod 444967) ≠ 0 := by decide
theorem hpExp444967 : ¬ 444967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444971 : Nat.Prime 444971 := by norm_num
theorem hc1444971 : (K28Cubic.c1 : ZMod 444971) ≠ 0 := by decide
theorem hpExp444971 : ¬ 444971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp444979 : Nat.Prime 444979 := by norm_num
theorem hc1444979 : (K28Cubic.c1 : ZMod 444979) ≠ 0 := by decide
theorem hpExp444979 : ¬ 444979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 444979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445019 : Nat.Prime 445019 := by norm_num
theorem hc1445019 : (K28Cubic.c1 : ZMod 445019) ≠ 0 := by decide
theorem hpExp445019 : ¬ 445019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445031 : Nat.Prime 445031 := by norm_num
theorem hc1445031 : (K28Cubic.c1 : ZMod 445031) ≠ 0 := by decide
theorem hpExp445031 : ¬ 445031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445033 : Nat.Prime 445033 := by norm_num
theorem hc1445033 : (K28Cubic.c1 : ZMod 445033) ≠ 0 := by decide
theorem hpExp445033 : ¬ 445033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445069 : Nat.Prime 445069 := by norm_num
theorem hc1445069 : (K28Cubic.c1 : ZMod 445069) ≠ 0 := by decide
theorem hpExp445069 : ¬ 445069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445087 : Nat.Prime 445087 := by norm_num
theorem hc1445087 : (K28Cubic.c1 : ZMod 445087) ≠ 0 := by decide
theorem hpExp445087 : ¬ 445087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445091 : Nat.Prime 445091 := by norm_num
theorem hc1445091 : (K28Cubic.c1 : ZMod 445091) ≠ 0 := by decide
theorem hpExp445091 : ¬ 445091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445097 : Nat.Prime 445097 := by norm_num
theorem hc1445097 : (K28Cubic.c1 : ZMod 445097) ≠ 0 := by decide
theorem hpExp445097 : ¬ 445097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445103 : Nat.Prime 445103 := by norm_num
theorem hc1445103 : (K28Cubic.c1 : ZMod 445103) ≠ 0 := by decide
theorem hpExp445103 : ¬ 445103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445141 : Nat.Prime 445141 := by norm_num
theorem hc1445141 : (K28Cubic.c1 : ZMod 445141) ≠ 0 := by decide
theorem hpExp445141 : ¬ 445141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445157 : Nat.Prime 445157 := by norm_num
theorem hc1445157 : (K28Cubic.c1 : ZMod 445157) ≠ 0 := by decide
theorem hpExp445157 : ¬ 445157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445169 : Nat.Prime 445169 := by norm_num
theorem hc1445169 : (K28Cubic.c1 : ZMod 445169) ≠ 0 := by decide
theorem hpExp445169 : ¬ 445169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445199 : Nat.Prime 445199 := by norm_num
theorem hc1445199 : (K28Cubic.c1 : ZMod 445199) ≠ 0 := by decide
theorem hpExp445199 : ¬ 445199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445229 : Nat.Prime 445229 := by norm_num
theorem hc1445229 : (K28Cubic.c1 : ZMod 445229) ≠ 0 := by decide
theorem hpExp445229 : ¬ 445229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445261 : Nat.Prime 445261 := by norm_num
theorem hc1445261 : (K28Cubic.c1 : ZMod 445261) ≠ 0 := by decide
theorem hpExp445261 : ¬ 445261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445271 : Nat.Prime 445271 := by norm_num
theorem hc1445271 : (K28Cubic.c1 : ZMod 445271) ≠ 0 := by decide
theorem hpExp445271 : ¬ 445271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445283 : Nat.Prime 445283 := by norm_num
theorem hc1445283 : (K28Cubic.c1 : ZMod 445283) ≠ 0 := by decide
theorem hpExp445283 : ¬ 445283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445297 : Nat.Prime 445297 := by norm_num
theorem hc1445297 : (K28Cubic.c1 : ZMod 445297) ≠ 0 := by decide
theorem hpExp445297 : ¬ 445297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445321 : Nat.Prime 445321 := by norm_num
theorem hc1445321 : (K28Cubic.c1 : ZMod 445321) ≠ 0 := by decide
theorem hpExp445321 : ¬ 445321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445363 : Nat.Prime 445363 := by norm_num
theorem hc1445363 : (K28Cubic.c1 : ZMod 445363) ≠ 0 := by decide
theorem hpExp445363 : ¬ 445363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445427 : Nat.Prime 445427 := by norm_num
theorem hc1445427 : (K28Cubic.c1 : ZMod 445427) ≠ 0 := by decide
theorem hpExp445427 : ¬ 445427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445433 : Nat.Prime 445433 := by norm_num
theorem hc1445433 : (K28Cubic.c1 : ZMod 445433) ≠ 0 := by decide
theorem hpExp445433 : ¬ 445433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445499 : Nat.Prime 445499 := by norm_num
theorem hc1445499 : (K28Cubic.c1 : ZMod 445499) ≠ 0 := by decide
theorem hpExp445499 : ¬ 445499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445537 : Nat.Prime 445537 := by norm_num
theorem hc1445537 : (K28Cubic.c1 : ZMod 445537) ≠ 0 := by decide
theorem hpExp445537 : ¬ 445537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445541 : Nat.Prime 445541 := by norm_num
theorem hc1445541 : (K28Cubic.c1 : ZMod 445541) ≠ 0 := by decide
theorem hpExp445541 : ¬ 445541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445567 : Nat.Prime 445567 := by norm_num
theorem hc1445567 : (K28Cubic.c1 : ZMod 445567) ≠ 0 := by decide
theorem hpExp445567 : ¬ 445567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445573 : Nat.Prime 445573 := by norm_num
theorem hc1445573 : (K28Cubic.c1 : ZMod 445573) ≠ 0 := by decide
theorem hpExp445573 : ¬ 445573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445589 : Nat.Prime 445589 := by norm_num
theorem hc1445589 : (K28Cubic.c1 : ZMod 445589) ≠ 0 := by decide
theorem hpExp445589 : ¬ 445589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445597 : Nat.Prime 445597 := by norm_num
theorem hc1445597 : (K28Cubic.c1 : ZMod 445597) ≠ 0 := by decide
theorem hpExp445597 : ¬ 445597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445633 : Nat.Prime 445633 := by norm_num
theorem hc1445633 : (K28Cubic.c1 : ZMod 445633) ≠ 0 := by decide
theorem hpExp445633 : ¬ 445633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445703 : Nat.Prime 445703 := by norm_num
theorem hc1445703 : (K28Cubic.c1 : ZMod 445703) ≠ 0 := by decide
theorem hpExp445703 : ¬ 445703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445741 : Nat.Prime 445741 := by norm_num
theorem hc1445741 : (K28Cubic.c1 : ZMod 445741) ≠ 0 := by decide
theorem hpExp445741 : ¬ 445741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445747 : Nat.Prime 445747 := by norm_num
theorem hc1445747 : (K28Cubic.c1 : ZMod 445747) ≠ 0 := by decide
theorem hpExp445747 : ¬ 445747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445789 : Nat.Prime 445789 := by norm_num
theorem hc1445789 : (K28Cubic.c1 : ZMod 445789) ≠ 0 := by decide
theorem hpExp445789 : ¬ 445789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445799 : Nat.Prime 445799 := by norm_num
theorem hc1445799 : (K28Cubic.c1 : ZMod 445799) ≠ 0 := by decide
theorem hpExp445799 : ¬ 445799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445807 : Nat.Prime 445807 := by norm_num
theorem hc1445807 : (K28Cubic.c1 : ZMod 445807) ≠ 0 := by decide
theorem hpExp445807 : ¬ 445807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445853 : Nat.Prime 445853 := by norm_num
theorem hc1445853 : (K28Cubic.c1 : ZMod 445853) ≠ 0 := by decide
theorem hpExp445853 : ¬ 445853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445871 : Nat.Prime 445871 := by norm_num
theorem hc1445871 : (K28Cubic.c1 : ZMod 445871) ≠ 0 := by decide
theorem hpExp445871 : ¬ 445871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445877 : Nat.Prime 445877 := by norm_num
theorem hc1445877 : (K28Cubic.c1 : ZMod 445877) ≠ 0 := by decide
theorem hpExp445877 : ¬ 445877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445883 : Nat.Prime 445883 := by norm_num
theorem hc1445883 : (K28Cubic.c1 : ZMod 445883) ≠ 0 := by decide
theorem hpExp445883 : ¬ 445883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445891 : Nat.Prime 445891 := by norm_num
theorem hc1445891 : (K28Cubic.c1 : ZMod 445891) ≠ 0 := by decide
theorem hpExp445891 : ¬ 445891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445937 : Nat.Prime 445937 := by norm_num
theorem hc1445937 : (K28Cubic.c1 : ZMod 445937) ≠ 0 := by decide
theorem hpExp445937 : ¬ 445937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp445967 : Nat.Prime 445967 := by norm_num
theorem hc1445967 : (K28Cubic.c1 : ZMod 445967) ≠ 0 := by decide
theorem hpExp445967 : ¬ 445967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 445967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446009 : Nat.Prime 446009 := by norm_num
theorem hc1446009 : (K28Cubic.c1 : ZMod 446009) ≠ 0 := by decide
theorem hpExp446009 : ¬ 446009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446041 : Nat.Prime 446041 := by norm_num
theorem hc1446041 : (K28Cubic.c1 : ZMod 446041) ≠ 0 := by decide
theorem hpExp446041 : ¬ 446041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446053 : Nat.Prime 446053 := by norm_num
theorem hc1446053 : (K28Cubic.c1 : ZMod 446053) ≠ 0 := by decide
theorem hpExp446053 : ¬ 446053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446081 : Nat.Prime 446081 := by norm_num
theorem hc1446081 : (K28Cubic.c1 : ZMod 446081) ≠ 0 := by decide
theorem hpExp446081 : ¬ 446081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446087 : Nat.Prime 446087 := by norm_num
theorem hc1446087 : (K28Cubic.c1 : ZMod 446087) ≠ 0 := by decide
theorem hpExp446087 : ¬ 446087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446123 : Nat.Prime 446123 := by norm_num
theorem hc1446123 : (K28Cubic.c1 : ZMod 446123) ≠ 0 := by decide
theorem hpExp446123 : ¬ 446123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446141 : Nat.Prime 446141 := by norm_num
theorem hc1446141 : (K28Cubic.c1 : ZMod 446141) ≠ 0 := by decide
theorem hpExp446141 : ¬ 446141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446179 : Nat.Prime 446179 := by norm_num
theorem hc1446179 : (K28Cubic.c1 : ZMod 446179) ≠ 0 := by decide
theorem hpExp446179 : ¬ 446179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446189 : Nat.Prime 446189 := by norm_num
theorem hc1446189 : (K28Cubic.c1 : ZMod 446189) ≠ 0 := by decide
theorem hpExp446189 : ¬ 446189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446191 : Nat.Prime 446191 := by norm_num
theorem hc1446191 : (K28Cubic.c1 : ZMod 446191) ≠ 0 := by decide
theorem hpExp446191 : ¬ 446191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446197 : Nat.Prime 446197 := by norm_num
theorem hc1446197 : (K28Cubic.c1 : ZMod 446197) ≠ 0 := by decide
theorem hpExp446197 : ¬ 446197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446221 : Nat.Prime 446221 := by norm_num
theorem hc1446221 : (K28Cubic.c1 : ZMod 446221) ≠ 0 := by decide
theorem hpExp446221 : ¬ 446221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446231 : Nat.Prime 446231 := by norm_num
theorem hc1446231 : (K28Cubic.c1 : ZMod 446231) ≠ 0 := by decide
theorem hpExp446231 : ¬ 446231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446273 : Nat.Prime 446273 := by norm_num
theorem hc1446273 : (K28Cubic.c1 : ZMod 446273) ≠ 0 := by decide
theorem hpExp446273 : ¬ 446273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446293 : Nat.Prime 446293 := by norm_num
theorem hc1446293 : (K28Cubic.c1 : ZMod 446293) ≠ 0 := by decide
theorem hpExp446293 : ¬ 446293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446309 : Nat.Prime 446309 := by norm_num
theorem hc1446309 : (K28Cubic.c1 : ZMod 446309) ≠ 0 := by decide
theorem hpExp446309 : ¬ 446309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446333 : Nat.Prime 446333 := by norm_num
theorem hc1446333 : (K28Cubic.c1 : ZMod 446333) ≠ 0 := by decide
theorem hpExp446333 : ¬ 446333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446353 : Nat.Prime 446353 := by norm_num
theorem hc1446353 : (K28Cubic.c1 : ZMod 446353) ≠ 0 := by decide
theorem hpExp446353 : ¬ 446353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446363 : Nat.Prime 446363 := by norm_num
theorem hc1446363 : (K28Cubic.c1 : ZMod 446363) ≠ 0 := by decide
theorem hpExp446363 : ¬ 446363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446389 : Nat.Prime 446389 := by norm_num
theorem hc1446389 : (K28Cubic.c1 : ZMod 446389) ≠ 0 := by decide
theorem hpExp446389 : ¬ 446389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446399 : Nat.Prime 446399 := by norm_num
theorem hc1446399 : (K28Cubic.c1 : ZMod 446399) ≠ 0 := by decide
theorem hpExp446399 : ¬ 446399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446417 : Nat.Prime 446417 := by norm_num
theorem hc1446417 : (K28Cubic.c1 : ZMod 446417) ≠ 0 := by decide
theorem hpExp446417 : ¬ 446417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446441 : Nat.Prime 446441 := by norm_num
theorem hc1446441 : (K28Cubic.c1 : ZMod 446441) ≠ 0 := by decide
theorem hpExp446441 : ¬ 446441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446477 : Nat.Prime 446477 := by norm_num
theorem hc1446477 : (K28Cubic.c1 : ZMod 446477) ≠ 0 := by decide
theorem hpExp446477 : ¬ 446477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446503 : Nat.Prime 446503 := by norm_num
theorem hc1446503 : (K28Cubic.c1 : ZMod 446503) ≠ 0 := by decide
theorem hpExp446503 : ¬ 446503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446533 : Nat.Prime 446533 := by norm_num
theorem hc1446533 : (K28Cubic.c1 : ZMod 446533) ≠ 0 := by decide
theorem hpExp446533 : ¬ 446533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446561 : Nat.Prime 446561 := by norm_num
theorem hc1446561 : (K28Cubic.c1 : ZMod 446561) ≠ 0 := by decide
theorem hpExp446561 : ¬ 446561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446569 : Nat.Prime 446569 := by norm_num
theorem hc1446569 : (K28Cubic.c1 : ZMod 446569) ≠ 0 := by decide
theorem hpExp446569 : ¬ 446569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446597 : Nat.Prime 446597 := by norm_num
theorem hc1446597 : (K28Cubic.c1 : ZMod 446597) ≠ 0 := by decide
theorem hpExp446597 : ¬ 446597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446603 : Nat.Prime 446603 := by norm_num
theorem hc1446603 : (K28Cubic.c1 : ZMod 446603) ≠ 0 := by decide
theorem hpExp446603 : ¬ 446603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446609 : Nat.Prime 446609 := by norm_num
theorem hc1446609 : (K28Cubic.c1 : ZMod 446609) ≠ 0 := by decide
theorem hpExp446609 : ¬ 446609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446647 : Nat.Prime 446647 := by norm_num
theorem hc1446647 : (K28Cubic.c1 : ZMod 446647) ≠ 0 := by decide
theorem hpExp446647 : ¬ 446647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446657 : Nat.Prime 446657 := by norm_num
theorem hc1446657 : (K28Cubic.c1 : ZMod 446657) ≠ 0 := by decide
theorem hpExp446657 : ¬ 446657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446713 : Nat.Prime 446713 := by norm_num
theorem hc1446713 : (K28Cubic.c1 : ZMod 446713) ≠ 0 := by decide
theorem hpExp446713 : ¬ 446713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446717 : Nat.Prime 446717 := by norm_num
theorem hc1446717 : (K28Cubic.c1 : ZMod 446717) ≠ 0 := by decide
theorem hpExp446717 : ¬ 446717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446731 : Nat.Prime 446731 := by norm_num
theorem hc1446731 : (K28Cubic.c1 : ZMod 446731) ≠ 0 := by decide
theorem hpExp446731 : ¬ 446731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446753 : Nat.Prime 446753 := by norm_num
theorem hc1446753 : (K28Cubic.c1 : ZMod 446753) ≠ 0 := by decide
theorem hpExp446753 : ¬ 446753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block37120

/-- Raw-root certificates 37120 through 37375; original columns are stored explicitly. -/
def cert37120 : Fin 256 → RootCert := ![
  { original := ⟨37137, by norm_num⟩, p := 443293, hp := Block37120.hp443293, r := 403130, t := 2152, hrt := by decide, hc1 := Block37120.hc1443293, hpExp := Block37120.hpExp443293, ht := by decide },
  { original := ⟨37138, by norm_num⟩, p := 443341, hp := Block37120.hp443341, r := 20855, t := 359733, hrt := by decide, hc1 := Block37120.hc1443341, hpExp := Block37120.hpExp443341, ht := by decide },
  { original := ⟨37139, by norm_num⟩, p := 443341, hp := Block37120.hp443341, r := 131620, t := 391447, hrt := by decide, hc1 := Block37120.hc1443341, hpExp := Block37120.hpExp443341, ht := by decide },
  { original := ⟨37140, by norm_num⟩, p := 443341, hp := Block37120.hp443341, r := 189345, t := 135502, hrt := by decide, hc1 := Block37120.hc1443341, hpExp := Block37120.hpExp443341, ht := by decide },
  { original := ⟨37141, by norm_num⟩, p := 443347, hp := Block37120.hp443347, r := 126317, t := 114840, hrt := by decide, hc1 := Block37120.hc1443347, hpExp := Block37120.hpExp443347, ht := by decide },
  { original := ⟨37142, by norm_num⟩, p := 443353, hp := Block37120.hp443353, r := 343607, t := 405804, hrt := by decide, hc1 := Block37120.hc1443353, hpExp := Block37120.hpExp443353, ht := by decide },
  { original := ⟨37143, by norm_num⟩, p := 443363, hp := Block37120.hp443363, r := 233626, t := 346651, hrt := by decide, hc1 := Block37120.hc1443363, hpExp := Block37120.hpExp443363, ht := by decide },
  { original := ⟨37144, by norm_num⟩, p := 443363, hp := Block37120.hp443363, r := 257072, t := 410310, hrt := by decide, hc1 := Block37120.hc1443363, hpExp := Block37120.hpExp443363, ht := by decide },
  { original := ⟨37145, by norm_num⟩, p := 443363, hp := Block37120.hp443363, r := 282529, t := 129765, hrt := by decide, hc1 := Block37120.hc1443363, hpExp := Block37120.hpExp443363, ht := by decide },
  { original := ⟨37146, by norm_num⟩, p := 443369, hp := Block37120.hp443369, r := 405953, t := 286533, hrt := by decide, hc1 := Block37120.hc1443369, hpExp := Block37120.hpExp443369, ht := by decide },
  { original := ⟨37147, by norm_num⟩, p := 443389, hp := Block37120.hp443389, r := 106965, t := 341267, hrt := by decide, hc1 := Block37120.hc1443389, hpExp := Block37120.hpExp443389, ht := by decide },
  { original := ⟨37148, by norm_num⟩, p := 443407, hp := Block37120.hp443407, r := 184813, t := 10932, hrt := by decide, hc1 := Block37120.hc1443407, hpExp := Block37120.hpExp443407, ht := by decide },
  { original := ⟨37149, by norm_num⟩, p := 443407, hp := Block37120.hp443407, r := 403290, t := 401100, hrt := by decide, hc1 := Block37120.hc1443407, hpExp := Block37120.hpExp443407, ht := by decide },
  { original := ⟨37150, by norm_num⟩, p := 443407, hp := Block37120.hp443407, r := 430859, t := 31375, hrt := by decide, hc1 := Block37120.hc1443407, hpExp := Block37120.hpExp443407, ht := by decide },
  { original := ⟨37151, by norm_num⟩, p := 443413, hp := Block37120.hp443413, r := 139662, t := 173939, hrt := by decide, hc1 := Block37120.hc1443413, hpExp := Block37120.hpExp443413, ht := by decide },
  { original := ⟨37152, by norm_num⟩, p := 443419, hp := Block37120.hp443419, r := 242549, t := 347469, hrt := by decide, hc1 := Block37120.hc1443419, hpExp := Block37120.hpExp443419, ht := by decide },
  { original := ⟨37153, by norm_num⟩, p := 443423, hp := Block37120.hp443423, r := 2505, t := 188978, hrt := by decide, hc1 := Block37120.hc1443423, hpExp := Block37120.hpExp443423, ht := by decide },
  { original := ⟨37154, by norm_num⟩, p := 443431, hp := Block37120.hp443431, r := 405633, t := 318701, hrt := by decide, hc1 := Block37120.hc1443431, hpExp := Block37120.hpExp443431, ht := by decide },
  { original := ⟨37155, by norm_num⟩, p := 443437, hp := Block37120.hp443437, r := 78104, t := 183052, hrt := by decide, hc1 := Block37120.hc1443437, hpExp := Block37120.hpExp443437, ht := by decide },
  { original := ⟨37156, by norm_num⟩, p := 443467, hp := Block37120.hp443467, r := 64904, t := 442018, hrt := by decide, hc1 := Block37120.hc1443467, hpExp := Block37120.hpExp443467, ht := by decide },
  { original := ⟨37157, by norm_num⟩, p := 443489, hp := Block37120.hp443489, r := 4618, t := 169821, hrt := by decide, hc1 := Block37120.hc1443489, hpExp := Block37120.hpExp443489, ht := by decide },
  { original := ⟨37158, by norm_num⟩, p := 443501, hp := Block37120.hp443501, r := 230462, t := 299764, hrt := by decide, hc1 := Block37120.hc1443501, hpExp := Block37120.hpExp443501, ht := by decide },
  { original := ⟨37159, by norm_num⟩, p := 443533, hp := Block37120.hp443533, r := 332636, t := 98581, hrt := by decide, hc1 := Block37120.hc1443533, hpExp := Block37120.hpExp443533, ht := by decide },
  { original := ⟨37160, by norm_num⟩, p := 443551, hp := Block37120.hp443551, r := 40381, t := 245005, hrt := by decide, hc1 := Block37120.hc1443551, hpExp := Block37120.hpExp443551, ht := by decide },
  { original := ⟨37161, by norm_num⟩, p := 443561, hp := Block37120.hp443561, r := 156437, t := 153421, hrt := by decide, hc1 := Block37120.hc1443561, hpExp := Block37120.hpExp443561, ht := by decide },
  { original := ⟨37162, by norm_num⟩, p := 443561, hp := Block37120.hp443561, r := 163962, t := 129315, hrt := by decide, hc1 := Block37120.hc1443561, hpExp := Block37120.hpExp443561, ht := by decide },
  { original := ⟨37163, by norm_num⟩, p := 443561, hp := Block37120.hp443561, r := 198250, t := 160825, hrt := by decide, hc1 := Block37120.hc1443561, hpExp := Block37120.hpExp443561, ht := by decide },
  { original := ⟨37164, by norm_num⟩, p := 443567, hp := Block37120.hp443567, r := 214697, t := 229556, hrt := by decide, hc1 := Block37120.hc1443567, hpExp := Block37120.hpExp443567, ht := by decide },
  { original := ⟨37165, by norm_num⟩, p := 443587, hp := Block37120.hp443587, r := 242499, t := 442903, hrt := by decide, hc1 := Block37120.hc1443587, hpExp := Block37120.hpExp443587, ht := by decide },
  { original := ⟨37166, by norm_num⟩, p := 443591, hp := Block37120.hp443591, r := 423391, t := 56418, hrt := by decide, hc1 := Block37120.hc1443591, hpExp := Block37120.hpExp443591, ht := by decide },
  { original := ⟨37167, by norm_num⟩, p := 443609, hp := Block37120.hp443609, r := 415798, t := 383055, hrt := by decide, hc1 := Block37120.hc1443609, hpExp := Block37120.hpExp443609, ht := by decide },
  { original := ⟨37168, by norm_num⟩, p := 443629, hp := Block37120.hp443629, r := 229087, t := 314440, hrt := by decide, hc1 := Block37120.hc1443629, hpExp := Block37120.hpExp443629, ht := by decide },
  { original := ⟨37169, by norm_num⟩, p := 443659, hp := Block37120.hp443659, r := 217118, t := 228443, hrt := by decide, hc1 := Block37120.hc1443659, hpExp := Block37120.hpExp443659, ht := by decide },
  { original := ⟨37170, by norm_num⟩, p := 443689, hp := Block37120.hp443689, r := 236195, t := 334730, hrt := by decide, hc1 := Block37120.hc1443689, hpExp := Block37120.hpExp443689, ht := by decide },
  { original := ⟨37171, by norm_num⟩, p := 443701, hp := Block37120.hp443701, r := 26825, t := 355981, hrt := by decide, hc1 := Block37120.hc1443701, hpExp := Block37120.hpExp443701, ht := by decide },
  { original := ⟨37172, by norm_num⟩, p := 443701, hp := Block37120.hp443701, r := 41914, t := 73106, hrt := by decide, hc1 := Block37120.hc1443701, hpExp := Block37120.hpExp443701, ht := by decide },
  { original := ⟨37173, by norm_num⟩, p := 443701, hp := Block37120.hp443701, r := 134146, t := 14614, hrt := by decide, hc1 := Block37120.hc1443701, hpExp := Block37120.hpExp443701, ht := by decide },
  { original := ⟨37174, by norm_num⟩, p := 443731, hp := Block37120.hp443731, r := 420529, t := 59685, hrt := by decide, hc1 := Block37120.hc1443731, hpExp := Block37120.hpExp443731, ht := by decide },
  { original := ⟨37175, by norm_num⟩, p := 443749, hp := Block37120.hp443749, r := 279492, t := 380931, hrt := by decide, hc1 := Block37120.hc1443749, hpExp := Block37120.hpExp443749, ht := by decide },
  { original := ⟨37176, by norm_num⟩, p := 443759, hp := Block37120.hp443759, r := 42366, t := 154765, hrt := by decide, hc1 := Block37120.hc1443759, hpExp := Block37120.hpExp443759, ht := by decide },
  { original := ⟨37177, by norm_num⟩, p := 443759, hp := Block37120.hp443759, r := 78033, t := 24625, hrt := by decide, hc1 := Block37120.hc1443759, hpExp := Block37120.hpExp443759, ht := by decide },
  { original := ⟨37178, by norm_num⟩, p := 443759, hp := Block37120.hp443759, r := 131645, t := 264369, hrt := by decide, hc1 := Block37120.hc1443759, hpExp := Block37120.hpExp443759, ht := by decide },
  { original := ⟨37179, by norm_num⟩, p := 443771, hp := Block37120.hp443771, r := 32234, t := 63798, hrt := by decide, hc1 := Block37120.hc1443771, hpExp := Block37120.hpExp443771, ht := by decide },
  { original := ⟨37180, by norm_num⟩, p := 443791, hp := Block37120.hp443791, r := 295013, t := 178942, hrt := by decide, hc1 := Block37120.hc1443791, hpExp := Block37120.hpExp443791, ht := by decide },
  { original := ⟨37181, by norm_num⟩, p := 443851, hp := Block37120.hp443851, r := 281821, t := 275645, hrt := by decide, hc1 := Block37120.hc1443851, hpExp := Block37120.hpExp443851, ht := by decide },
  { original := ⟨37182, by norm_num⟩, p := 443851, hp := Block37120.hp443851, r := 357464, t := 363727, hrt := by decide, hc1 := Block37120.hc1443851, hpExp := Block37120.hpExp443851, ht := by decide },
  { original := ⟨37183, by norm_num⟩, p := 443851, hp := Block37120.hp443851, r := 378782, t := 248330, hrt := by decide, hc1 := Block37120.hc1443851, hpExp := Block37120.hpExp443851, ht := by decide },
  { original := ⟨37184, by norm_num⟩, p := 443867, hp := Block37120.hp443867, r := 85789, t := 218101, hrt := by decide, hc1 := Block37120.hc1443867, hpExp := Block37120.hpExp443867, ht := by decide },
  { original := ⟨37185, by norm_num⟩, p := 443867, hp := Block37120.hp443867, r := 146896, t := 115561, hrt := by decide, hc1 := Block37120.hc1443867, hpExp := Block37120.hpExp443867, ht := by decide },
  { original := ⟨37186, by norm_num⟩, p := 443867, hp := Block37120.hp443867, r := 254081, t := 110205, hrt := by decide, hc1 := Block37120.hc1443867, hpExp := Block37120.hpExp443867, ht := by decide },
  { original := ⟨37187, by norm_num⟩, p := 443869, hp := Block37120.hp443869, r := 360175, t := 259240, hrt := by decide, hc1 := Block37120.hc1443869, hpExp := Block37120.hpExp443869, ht := by decide },
  { original := ⟨37188, by norm_num⟩, p := 443873, hp := Block37120.hp443873, r := 255410, t := 115024, hrt := by decide, hc1 := Block37120.hc1443873, hpExp := Block37120.hpExp443873, ht := by decide },
  { original := ⟨37189, by norm_num⟩, p := 443879, hp := Block37120.hp443879, r := 56907, t := 235127, hrt := by decide, hc1 := Block37120.hc1443879, hpExp := Block37120.hpExp443879, ht := by decide },
  { original := ⟨37190, by norm_num⟩, p := 443881, hp := Block37120.hp443881, r := 285196, t := 168973, hrt := by decide, hc1 := Block37120.hc1443881, hpExp := Block37120.hpExp443881, ht := by decide },
  { original := ⟨37191, by norm_num⟩, p := 443983, hp := Block37120.hp443983, r := 386850, t := 13778, hrt := by decide, hc1 := Block37120.hc1443983, hpExp := Block37120.hpExp443983, ht := by decide },
  { original := ⟨37192, by norm_num⟩, p := 443987, hp := Block37120.hp443987, r := 55148, t := 83129, hrt := by decide, hc1 := Block37120.hc1443987, hpExp := Block37120.hpExp443987, ht := by decide },
  { original := ⟨37193, by norm_num⟩, p := 443999, hp := Block37120.hp443999, r := 6691, t := 173859, hrt := by decide, hc1 := Block37120.hc1443999, hpExp := Block37120.hpExp443999, ht := by decide },
  { original := ⟨37194, by norm_num⟩, p := 444047, hp := Block37120.hp444047, r := 231792, t := 118877, hrt := by decide, hc1 := Block37120.hc1444047, hpExp := Block37120.hpExp444047, ht := by decide },
  { original := ⟨37195, by norm_num⟩, p := 444079, hp := Block37120.hp444079, r := 322410, t := 348862, hrt := by decide, hc1 := Block37120.hc1444079, hpExp := Block37120.hpExp444079, ht := by decide },
  { original := ⟨37196, by norm_num⟩, p := 444089, hp := Block37120.hp444089, r := 437759, t := 143763, hrt := by decide, hc1 := Block37120.hc1444089, hpExp := Block37120.hpExp444089, ht := by decide },
  { original := ⟨37197, by norm_num⟩, p := 444109, hp := Block37120.hp444109, r := 232464, t := 166001, hrt := by decide, hc1 := Block37120.hc1444109, hpExp := Block37120.hpExp444109, ht := by decide },
  { original := ⟨37198, by norm_num⟩, p := 444113, hp := Block37120.hp444113, r := 204095, t := 392188, hrt := by decide, hc1 := Block37120.hc1444113, hpExp := Block37120.hpExp444113, ht := by decide },
  { original := ⟨37199, by norm_num⟩, p := 444121, hp := Block37120.hp444121, r := 265602, t := 211117, hrt := by decide, hc1 := Block37120.hc1444121, hpExp := Block37120.hpExp444121, ht := by decide },
  { original := ⟨37200, by norm_num⟩, p := 444121, hp := Block37120.hp444121, r := 349317, t := 418168, hrt := by decide, hc1 := Block37120.hc1444121, hpExp := Block37120.hpExp444121, ht := by decide },
  { original := ⟨37201, by norm_num⟩, p := 444121, hp := Block37120.hp444121, r := 421134, t := 258957, hrt := by decide, hc1 := Block37120.hc1444121, hpExp := Block37120.hpExp444121, ht := by decide },
  { original := ⟨37202, by norm_num⟩, p := 444131, hp := Block37120.hp444131, r := 277187, t := 397964, hrt := by decide, hc1 := Block37120.hc1444131, hpExp := Block37120.hpExp444131, ht := by decide },
  { original := ⟨37203, by norm_num⟩, p := 444151, hp := Block37120.hp444151, r := 2650, t := 29793, hrt := by decide, hc1 := Block37120.hc1444151, hpExp := Block37120.hpExp444151, ht := by decide },
  { original := ⟨37204, by norm_num⟩, p := 444151, hp := Block37120.hp444151, r := 69214, t := 381267, hrt := by decide, hc1 := Block37120.hc1444151, hpExp := Block37120.hpExp444151, ht := by decide },
  { original := ⟨37205, by norm_num⟩, p := 444151, hp := Block37120.hp444151, r := 201857, t := 33091, hrt := by decide, hc1 := Block37120.hc1444151, hpExp := Block37120.hpExp444151, ht := by decide },
  { original := ⟨37206, by norm_num⟩, p := 444167, hp := Block37120.hp444167, r := 332323, t := 32858, hrt := by decide, hc1 := Block37120.hc1444167, hpExp := Block37120.hpExp444167, ht := by decide },
  { original := ⟨37207, by norm_num⟩, p := 444167, hp := Block37120.hp444167, r := 383440, t := 354973, hrt := by decide, hc1 := Block37120.hc1444167, hpExp := Block37120.hpExp444167, ht := by decide },
  { original := ⟨37208, by norm_num⟩, p := 444167, hp := Block37120.hp444167, r := 421075, t := 56336, hrt := by decide, hc1 := Block37120.hc1444167, hpExp := Block37120.hpExp444167, ht := by decide },
  { original := ⟨37209, by norm_num⟩, p := 444179, hp := Block37120.hp444179, r := 330675, t := 203735, hrt := by decide, hc1 := Block37120.hc1444179, hpExp := Block37120.hpExp444179, ht := by decide },
  { original := ⟨37210, by norm_num⟩, p := 444187, hp := Block37120.hp444187, r := 166630, t := 221730, hrt := by decide, hc1 := Block37120.hc1444187, hpExp := Block37120.hpExp444187, ht := by decide },
  { original := ⟨37211, by norm_num⟩, p := 444209, hp := Block37120.hp444209, r := 28679, t := 178139, hrt := by decide, hc1 := Block37120.hc1444209, hpExp := Block37120.hpExp444209, ht := by decide },
  { original := ⟨37212, by norm_num⟩, p := 444253, hp := Block37120.hp444253, r := 17743, t := 184236, hrt := by decide, hc1 := Block37120.hc1444253, hpExp := Block37120.hpExp444253, ht := by decide },
  { original := ⟨37213, by norm_num⟩, p := 444271, hp := Block37120.hp444271, r := 231804, t := 55091, hrt := by decide, hc1 := Block37120.hc1444271, hpExp := Block37120.hpExp444271, ht := by decide },
  { original := ⟨37214, by norm_num⟩, p := 444281, hp := Block37120.hp444281, r := 16597, t := 407074, hrt := by decide, hc1 := Block37120.hc1444281, hpExp := Block37120.hpExp444281, ht := by decide },
  { original := ⟨37215, by norm_num⟩, p := 444287, hp := Block37120.hp444287, r := 73792, t := 96576, hrt := by decide, hc1 := Block37120.hc1444287, hpExp := Block37120.hpExp444287, ht := by decide },
  { original := ⟨37216, by norm_num⟩, p := 444289, hp := Block37120.hp444289, r := 1835, t := 422290, hrt := by decide, hc1 := Block37120.hc1444289, hpExp := Block37120.hpExp444289, ht := by decide },
  { original := ⟨37217, by norm_num⟩, p := 444289, hp := Block37120.hp444289, r := 202520, t := 329626, hrt := by decide, hc1 := Block37120.hc1444289, hpExp := Block37120.hpExp444289, ht := by decide },
  { original := ⟨37218, by norm_num⟩, p := 444289, hp := Block37120.hp444289, r := 219923, t := 136662, hrt := by decide, hc1 := Block37120.hc1444289, hpExp := Block37120.hpExp444289, ht := by decide },
  { original := ⟨37219, by norm_num⟩, p := 444293, hp := Block37120.hp444293, r := 125085, t := 315737, hrt := by decide, hc1 := Block37120.hc1444293, hpExp := Block37120.hpExp444293, ht := by decide },
  { original := ⟨37220, by norm_num⟩, p := 444293, hp := Block37120.hp444293, r := 254029, t := 20619, hrt := by decide, hc1 := Block37120.hc1444293, hpExp := Block37120.hpExp444293, ht := by decide },
  { original := ⟨37221, by norm_num⟩, p := 444293, hp := Block37120.hp444293, r := 349850, t := 107937, hrt := by decide, hc1 := Block37120.hc1444293, hpExp := Block37120.hpExp444293, ht := by decide },
  { original := ⟨37222, by norm_num⟩, p := 444307, hp := Block37120.hp444307, r := 292319, t := 369225, hrt := by decide, hc1 := Block37120.hc1444307, hpExp := Block37120.hpExp444307, ht := by decide },
  { original := ⟨37223, by norm_num⟩, p := 444341, hp := Block37120.hp444341, r := 156642, t := 135623, hrt := by decide, hc1 := Block37120.hc1444341, hpExp := Block37120.hpExp444341, ht := by decide },
  { original := ⟨37224, by norm_num⟩, p := 444347, hp := Block37120.hp444347, r := 259388, t := 255263, hrt := by decide, hc1 := Block37120.hc1444347, hpExp := Block37120.hpExp444347, ht := by decide },
  { original := ⟨37225, by norm_num⟩, p := 444403, hp := Block37120.hp444403, r := 55848, t := 400217, hrt := by decide, hc1 := Block37120.hc1444403, hpExp := Block37120.hpExp444403, ht := by decide },
  { original := ⟨37226, by norm_num⟩, p := 444421, hp := Block37120.hp444421, r := 296271, t := 161079, hrt := by decide, hc1 := Block37120.hc1444421, hpExp := Block37120.hpExp444421, ht := by decide },
  { original := ⟨37227, by norm_num⟩, p := 444421, hp := Block37120.hp444421, r := 368924, t := 367524, hrt := by decide, hc1 := Block37120.hc1444421, hpExp := Block37120.hpExp444421, ht := by decide },
  { original := ⟨37228, by norm_num⟩, p := 444421, hp := Block37120.hp444421, r := 414420, t := 360239, hrt := by decide, hc1 := Block37120.hc1444421, hpExp := Block37120.hpExp444421, ht := by decide },
  { original := ⟨37229, by norm_num⟩, p := 444443, hp := Block37120.hp444443, r := 308224, t := 303443, hrt := by decide, hc1 := Block37120.hc1444443, hpExp := Block37120.hpExp444443, ht := by decide },
  { original := ⟨37230, by norm_num⟩, p := 444449, hp := Block37120.hp444449, r := 129968, t := 344712, hrt := by decide, hc1 := Block37120.hc1444449, hpExp := Block37120.hpExp444449, ht := by decide },
  { original := ⟨37231, by norm_num⟩, p := 444449, hp := Block37120.hp444449, r := 159008, t := 101795, hrt := by decide, hc1 := Block37120.hc1444449, hpExp := Block37120.hpExp444449, ht := by decide },
  { original := ⟨37232, by norm_num⟩, p := 444449, hp := Block37120.hp444449, r := 173145, t := 442391, hrt := by decide, hc1 := Block37120.hc1444449, hpExp := Block37120.hpExp444449, ht := by decide },
  { original := ⟨37233, by norm_num⟩, p := 444469, hp := Block37120.hp444469, r := 275351, t := 204528, hrt := by decide, hc1 := Block37120.hc1444469, hpExp := Block37120.hpExp444469, ht := by decide },
  { original := ⟨37234, by norm_num⟩, p := 444523, hp := Block37120.hp444523, r := 125214, t := 41582, hrt := by decide, hc1 := Block37120.hc1444523, hpExp := Block37120.hpExp444523, ht := by decide },
  { original := ⟨37235, by norm_num⟩, p := 444523, hp := Block37120.hp444523, r := 230734, t := 198731, hrt := by decide, hc1 := Block37120.hc1444523, hpExp := Block37120.hpExp444523, ht := by decide },
  { original := ⟨37236, by norm_num⟩, p := 444523, hp := Block37120.hp444523, r := 233273, t := 204210, hrt := by decide, hc1 := Block37120.hc1444523, hpExp := Block37120.hpExp444523, ht := by decide },
  { original := ⟨37237, by norm_num⟩, p := 444529, hp := Block37120.hp444529, r := 212771, t := 439275, hrt := by decide, hc1 := Block37120.hc1444529, hpExp := Block37120.hpExp444529, ht := by decide },
  { original := ⟨37238, by norm_num⟩, p := 444539, hp := Block37120.hp444539, r := 16627, t := 39233, hrt := by decide, hc1 := Block37120.hc1444539, hpExp := Block37120.hpExp444539, ht := by decide },
  { original := ⟨37239, by norm_num⟩, p := 444539, hp := Block37120.hp444539, r := 39282, t := 330036, hrt := by decide, hc1 := Block37120.hc1444539, hpExp := Block37120.hpExp444539, ht := by decide },
  { original := ⟨37240, by norm_num⟩, p := 444539, hp := Block37120.hp444539, r := 346927, t := 75270, hrt := by decide, hc1 := Block37120.hc1444539, hpExp := Block37120.hpExp444539, ht := by decide },
  { original := ⟨37241, by norm_num⟩, p := 444553, hp := Block37120.hp444553, r := 176017, t := 212331, hrt := by decide, hc1 := Block37120.hc1444553, hpExp := Block37120.hpExp444553, ht := by decide },
  { original := ⟨37242, by norm_num⟩, p := 444557, hp := Block37120.hp444557, r := 267736, t := 276045, hrt := by decide, hc1 := Block37120.hc1444557, hpExp := Block37120.hpExp444557, ht := by decide },
  { original := ⟨37243, by norm_num⟩, p := 444589, hp := Block37120.hp444589, r := 200756, t := 59325, hrt := by decide, hc1 := Block37120.hc1444589, hpExp := Block37120.hpExp444589, ht := by decide },
  { original := ⟨37244, by norm_num⟩, p := 444637, hp := Block37120.hp444637, r := 252883, t := 90441, hrt := by decide, hc1 := Block37120.hc1444637, hpExp := Block37120.hpExp444637, ht := by decide },
  { original := ⟨37245, by norm_num⟩, p := 444649, hp := Block37120.hp444649, r := 430669, t := 143598, hrt := by decide, hc1 := Block37120.hc1444649, hpExp := Block37120.hpExp444649, ht := by decide },
  { original := ⟨37246, by norm_num⟩, p := 444739, hp := Block37120.hp444739, r := 286148, t := 415171, hrt := by decide, hc1 := Block37120.hc1444739, hpExp := Block37120.hpExp444739, ht := by decide },
  { original := ⟨37247, by norm_num⟩, p := 444767, hp := Block37120.hp444767, r := 17728, t := 56574, hrt := by decide, hc1 := Block37120.hc1444767, hpExp := Block37120.hpExp444767, ht := by decide },
  { original := ⟨37248, by norm_num⟩, p := 444767, hp := Block37120.hp444767, r := 228443, t := 430710, hrt := by decide, hc1 := Block37120.hc1444767, hpExp := Block37120.hpExp444767, ht := by decide },
  { original := ⟨37249, by norm_num⟩, p := 444767, hp := Block37120.hp444767, r := 245315, t := 402250, hrt := by decide, hc1 := Block37120.hc1444767, hpExp := Block37120.hpExp444767, ht := by decide },
  { original := ⟨37250, by norm_num⟩, p := 444791, hp := Block37120.hp444791, r := 432275, t := 360393, hrt := by decide, hc1 := Block37120.hc1444791, hpExp := Block37120.hpExp444791, ht := by decide },
  { original := ⟨37251, by norm_num⟩, p := 444793, hp := Block37120.hp444793, r := 73294, t := 166692, hrt := by decide, hc1 := Block37120.hc1444793, hpExp := Block37120.hpExp444793, ht := by decide },
  { original := ⟨37252, by norm_num⟩, p := 444793, hp := Block37120.hp444793, r := 389117, t := 430091, hrt := by decide, hc1 := Block37120.hc1444793, hpExp := Block37120.hpExp444793, ht := by decide },
  { original := ⟨37253, by norm_num⟩, p := 444793, hp := Block37120.hp444793, r := 397387, t := 292803, hrt := by decide, hc1 := Block37120.hc1444793, hpExp := Block37120.hpExp444793, ht := by decide },
  { original := ⟨37254, by norm_num⟩, p := 444811, hp := Block37120.hp444811, r := 28609, t := 295188, hrt := by decide, hc1 := Block37120.hc1444811, hpExp := Block37120.hpExp444811, ht := by decide },
  { original := ⟨37255, by norm_num⟩, p := 444817, hp := Block37120.hp444817, r := 130765, t := 314330, hrt := by decide, hc1 := Block37120.hc1444817, hpExp := Block37120.hpExp444817, ht := by decide },
  { original := ⟨37256, by norm_num⟩, p := 444833, hp := Block37120.hp444833, r := 246349, t := 421120, hrt := by decide, hc1 := Block37120.hc1444833, hpExp := Block37120.hpExp444833, ht := by decide },
  { original := ⟨37257, by norm_num⟩, p := 444859, hp := Block37120.hp444859, r := 95066, t := 346641, hrt := by decide, hc1 := Block37120.hc1444859, hpExp := Block37120.hpExp444859, ht := by decide },
  { original := ⟨37258, by norm_num⟩, p := 444869, hp := Block37120.hp444869, r := 48064, t := 367331, hrt := by decide, hc1 := Block37120.hc1444869, hpExp := Block37120.hpExp444869, ht := by decide },
  { original := ⟨37259, by norm_num⟩, p := 444877, hp := Block37120.hp444877, r := 49999, t := 313661, hrt := by decide, hc1 := Block37120.hc1444877, hpExp := Block37120.hpExp444877, ht := by decide },
  { original := ⟨37260, by norm_num⟩, p := 444877, hp := Block37120.hp444877, r := 137587, t := 58211, hrt := by decide, hc1 := Block37120.hc1444877, hpExp := Block37120.hpExp444877, ht := by decide },
  { original := ⟨37261, by norm_num⟩, p := 444877, hp := Block37120.hp444877, r := 331113, t := 73005, hrt := by decide, hc1 := Block37120.hc1444877, hpExp := Block37120.hpExp444877, ht := by decide },
  { original := ⟨37262, by norm_num⟩, p := 444883, hp := Block37120.hp444883, r := 186455, t := 107993, hrt := by decide, hc1 := Block37120.hc1444883, hpExp := Block37120.hpExp444883, ht := by decide },
  { original := ⟨37263, by norm_num⟩, p := 444887, hp := Block37120.hp444887, r := 319664, t := 16999, hrt := by decide, hc1 := Block37120.hc1444887, hpExp := Block37120.hpExp444887, ht := by decide },
  { original := ⟨37264, by norm_num⟩, p := 444893, hp := Block37120.hp444893, r := 114409, t := 315398, hrt := by decide, hc1 := Block37120.hc1444893, hpExp := Block37120.hpExp444893, ht := by decide },
  { original := ⟨37265, by norm_num⟩, p := 444901, hp := Block37120.hp444901, r := 123043, t := 263264, hrt := by decide, hc1 := Block37120.hc1444901, hpExp := Block37120.hpExp444901, ht := by decide },
  { original := ⟨37266, by norm_num⟩, p := 444929, hp := Block37120.hp444929, r := 363724, t := 429371, hrt := by decide, hc1 := Block37120.hc1444929, hpExp := Block37120.hpExp444929, ht := by decide },
  { original := ⟨37267, by norm_num⟩, p := 444937, hp := Block37120.hp444937, r := 386461, t := 294509, hrt := by decide, hc1 := Block37120.hc1444937, hpExp := Block37120.hpExp444937, ht := by decide },
  { original := ⟨37268, by norm_num⟩, p := 444953, hp := Block37120.hp444953, r := 353854, t := 355353, hrt := by decide, hc1 := Block37120.hc1444953, hpExp := Block37120.hpExp444953, ht := by decide },
  { original := ⟨37269, by norm_num⟩, p := 444967, hp := Block37120.hp444967, r := 132551, t := 118177, hrt := by decide, hc1 := Block37120.hc1444967, hpExp := Block37120.hpExp444967, ht := by decide },
  { original := ⟨37270, by norm_num⟩, p := 444971, hp := Block37120.hp444971, r := 86144, t := 259962, hrt := by decide, hc1 := Block37120.hc1444971, hpExp := Block37120.hpExp444971, ht := by decide },
  { original := ⟨37271, by norm_num⟩, p := 444971, hp := Block37120.hp444971, r := 185521, t := 386471, hrt := by decide, hc1 := Block37120.hc1444971, hpExp := Block37120.hpExp444971, ht := by decide },
  { original := ⟨37272, by norm_num⟩, p := 444971, hp := Block37120.hp444971, r := 386879, t := 243509, hrt := by decide, hc1 := Block37120.hc1444971, hpExp := Block37120.hpExp444971, ht := by decide },
  { original := ⟨37273, by norm_num⟩, p := 444979, hp := Block37120.hp444979, r := 10687, t := 46013, hrt := by decide, hc1 := Block37120.hc1444979, hpExp := Block37120.hpExp444979, ht := by decide },
  { original := ⟨37274, by norm_num⟩, p := 444979, hp := Block37120.hp444979, r := 145422, t := 14251, hrt := by decide, hc1 := Block37120.hc1444979, hpExp := Block37120.hpExp444979, ht := by decide },
  { original := ⟨37275, by norm_num⟩, p := 444979, hp := Block37120.hp444979, r := 415690, t := 384715, hrt := by decide, hc1 := Block37120.hc1444979, hpExp := Block37120.hpExp444979, ht := by decide },
  { original := ⟨37276, by norm_num⟩, p := 445019, hp := Block37120.hp445019, r := 419275, t := 114727, hrt := by decide, hc1 := Block37120.hc1445019, hpExp := Block37120.hpExp445019, ht := by decide },
  { original := ⟨37277, by norm_num⟩, p := 445031, hp := Block37120.hp445031, r := 113916, t := 375545, hrt := by decide, hc1 := Block37120.hc1445031, hpExp := Block37120.hpExp445031, ht := by decide },
  { original := ⟨37278, by norm_num⟩, p := 445033, hp := Block37120.hp445033, r := 235473, t := 250412, hrt := by decide, hc1 := Block37120.hc1445033, hpExp := Block37120.hpExp445033, ht := by decide },
  { original := ⟨37279, by norm_num⟩, p := 445069, hp := Block37120.hp445069, r := 165166, t := 317841, hrt := by decide, hc1 := Block37120.hc1445069, hpExp := Block37120.hpExp445069, ht := by decide },
  { original := ⟨37280, by norm_num⟩, p := 445069, hp := Block37120.hp445069, r := 196934, t := 86995, hrt := by decide, hc1 := Block37120.hc1445069, hpExp := Block37120.hpExp445069, ht := by decide },
  { original := ⟨37281, by norm_num⟩, p := 445069, hp := Block37120.hp445069, r := 224365, t := 40233, hrt := by decide, hc1 := Block37120.hc1445069, hpExp := Block37120.hpExp445069, ht := by decide },
  { original := ⟨37282, by norm_num⟩, p := 445087, hp := Block37120.hp445087, r := 349511, t := 246259, hrt := by decide, hc1 := Block37120.hc1445087, hpExp := Block37120.hpExp445087, ht := by decide },
  { original := ⟨37283, by norm_num⟩, p := 445091, hp := Block37120.hp445091, r := 425070, t := 173275, hrt := by decide, hc1 := Block37120.hc1445091, hpExp := Block37120.hpExp445091, ht := by decide },
  { original := ⟨37284, by norm_num⟩, p := 445097, hp := Block37120.hp445097, r := 281556, t := 401345, hrt := by decide, hc1 := Block37120.hc1445097, hpExp := Block37120.hpExp445097, ht := by decide },
  { original := ⟨37285, by norm_num⟩, p := 445103, hp := Block37120.hp445103, r := 165462, t := 295292, hrt := by decide, hc1 := Block37120.hc1445103, hpExp := Block37120.hpExp445103, ht := by decide },
  { original := ⟨37286, by norm_num⟩, p := 445141, hp := Block37120.hp445141, r := 423353, t := 259319, hrt := by decide, hc1 := Block37120.hc1445141, hpExp := Block37120.hpExp445141, ht := by decide },
  { original := ⟨37287, by norm_num⟩, p := 445157, hp := Block37120.hp445157, r := 21287, t := 106219, hrt := by decide, hc1 := Block37120.hc1445157, hpExp := Block37120.hpExp445157, ht := by decide },
  { original := ⟨37288, by norm_num⟩, p := 445169, hp := Block37120.hp445169, r := 210097, t := 291128, hrt := by decide, hc1 := Block37120.hc1445169, hpExp := Block37120.hpExp445169, ht := by decide },
  { original := ⟨37289, by norm_num⟩, p := 445169, hp := Block37120.hp445169, r := 278420, t := 156916, hrt := by decide, hc1 := Block37120.hc1445169, hpExp := Block37120.hpExp445169, ht := by decide },
  { original := ⟨37290, by norm_num⟩, p := 445169, hp := Block37120.hp445169, r := 414583, t := 442294, hrt := by decide, hc1 := Block37120.hc1445169, hpExp := Block37120.hpExp445169, ht := by decide },
  { original := ⟨37291, by norm_num⟩, p := 445199, hp := Block37120.hp445199, r := 184184, t := 408975, hrt := by decide, hc1 := Block37120.hc1445199, hpExp := Block37120.hpExp445199, ht := by decide },
  { original := ⟨37292, by norm_num⟩, p := 445199, hp := Block37120.hp445199, r := 347334, t := 427716, hrt := by decide, hc1 := Block37120.hc1445199, hpExp := Block37120.hpExp445199, ht := by decide },
  { original := ⟨37293, by norm_num⟩, p := 445199, hp := Block37120.hp445199, r := 375785, t := 53707, hrt := by decide, hc1 := Block37120.hc1445199, hpExp := Block37120.hpExp445199, ht := by decide },
  { original := ⟨37294, by norm_num⟩, p := 445229, hp := Block37120.hp445229, r := 370080, t := 284134, hrt := by decide, hc1 := Block37120.hc1445229, hpExp := Block37120.hpExp445229, ht := by decide },
  { original := ⟨37295, by norm_num⟩, p := 445261, hp := Block37120.hp445261, r := 294870, t := 398716, hrt := by decide, hc1 := Block37120.hc1445261, hpExp := Block37120.hpExp445261, ht := by decide },
  { original := ⟨37296, by norm_num⟩, p := 445271, hp := Block37120.hp445271, r := 132309, t := 49630, hrt := by decide, hc1 := Block37120.hc1445271, hpExp := Block37120.hpExp445271, ht := by decide },
  { original := ⟨37297, by norm_num⟩, p := 445283, hp := Block37120.hp445283, r := 209414, t := 233860, hrt := by decide, hc1 := Block37120.hc1445283, hpExp := Block37120.hpExp445283, ht := by decide },
  { original := ⟨37298, by norm_num⟩, p := 445297, hp := Block37120.hp445297, r := 50241, t := 405470, hrt := by decide, hc1 := Block37120.hc1445297, hpExp := Block37120.hpExp445297, ht := by decide },
  { original := ⟨37299, by norm_num⟩, p := 445321, hp := Block37120.hp445321, r := 131163, t := 164195, hrt := by decide, hc1 := Block37120.hc1445321, hpExp := Block37120.hpExp445321, ht := by decide },
  { original := ⟨37300, by norm_num⟩, p := 445363, hp := Block37120.hp445363, r := 338512, t := 55861, hrt := by decide, hc1 := Block37120.hc1445363, hpExp := Block37120.hpExp445363, ht := by decide },
  { original := ⟨37301, by norm_num⟩, p := 445427, hp := Block37120.hp445427, r := 424437, t := 142689, hrt := by decide, hc1 := Block37120.hc1445427, hpExp := Block37120.hpExp445427, ht := by decide },
  { original := ⟨37302, by norm_num⟩, p := 445433, hp := Block37120.hp445433, r := 173431, t := 158717, hrt := by decide, hc1 := Block37120.hc1445433, hpExp := Block37120.hpExp445433, ht := by decide },
  { original := ⟨37303, by norm_num⟩, p := 445499, hp := Block37120.hp445499, r := 277460, t := 235442, hrt := by decide, hc1 := Block37120.hc1445499, hpExp := Block37120.hpExp445499, ht := by decide },
  { original := ⟨37304, by norm_num⟩, p := 445537, hp := Block37120.hp445537, r := 88093, t := 346588, hrt := by decide, hc1 := Block37120.hc1445537, hpExp := Block37120.hpExp445537, ht := by decide },
  { original := ⟨37305, by norm_num⟩, p := 445541, hp := Block37120.hp445541, r := 273504, t := 73564, hrt := by decide, hc1 := Block37120.hc1445541, hpExp := Block37120.hpExp445541, ht := by decide },
  { original := ⟨37306, by norm_num⟩, p := 445567, hp := Block37120.hp445567, r := 6057, t := 52448, hrt := by decide, hc1 := Block37120.hc1445567, hpExp := Block37120.hpExp445567, ht := by decide },
  { original := ⟨37307, by norm_num⟩, p := 445567, hp := Block37120.hp445567, r := 136046, t := 286064, hrt := by decide, hc1 := Block37120.hc1445567, hpExp := Block37120.hpExp445567, ht := by decide },
  { original := ⟨37308, by norm_num⟩, p := 445567, hp := Block37120.hp445567, r := 318127, t := 107055, hrt := by decide, hc1 := Block37120.hc1445567, hpExp := Block37120.hpExp445567, ht := by decide },
  { original := ⟨37309, by norm_num⟩, p := 445573, hp := Block37120.hp445573, r := 249308, t := 80113, hrt := by decide, hc1 := Block37120.hc1445573, hpExp := Block37120.hpExp445573, ht := by decide },
  { original := ⟨37310, by norm_num⟩, p := 445589, hp := Block37120.hp445589, r := 55604, t := 84932, hrt := by decide, hc1 := Block37120.hc1445589, hpExp := Block37120.hpExp445589, ht := by decide },
  { original := ⟨37311, by norm_num⟩, p := 445589, hp := Block37120.hp445589, r := 184109, t := 311698, hrt := by decide, hc1 := Block37120.hc1445589, hpExp := Block37120.hpExp445589, ht := by decide },
  { original := ⟨37312, by norm_num⟩, p := 445589, hp := Block37120.hp445589, r := 309350, t := 48959, hrt := by decide, hc1 := Block37120.hc1445589, hpExp := Block37120.hpExp445589, ht := by decide },
  { original := ⟨37313, by norm_num⟩, p := 445597, hp := Block37120.hp445597, r := 145317, t := 189304, hrt := by decide, hc1 := Block37120.hc1445597, hpExp := Block37120.hpExp445597, ht := by decide },
  { original := ⟨37314, by norm_num⟩, p := 445633, hp := Block37120.hp445633, r := 394882, t := 299638, hrt := by decide, hc1 := Block37120.hc1445633, hpExp := Block37120.hpExp445633, ht := by decide },
  { original := ⟨37315, by norm_num⟩, p := 445703, hp := Block37120.hp445703, r := 41319, t := 191081, hrt := by decide, hc1 := Block37120.hc1445703, hpExp := Block37120.hpExp445703, ht := by decide },
  { original := ⟨37316, by norm_num⟩, p := 445741, hp := Block37120.hp445741, r := 357962, t := 343151, hrt := by decide, hc1 := Block37120.hc1445741, hpExp := Block37120.hpExp445741, ht := by decide },
  { original := ⟨37317, by norm_num⟩, p := 445747, hp := Block37120.hp445747, r := 33005, t := 22331, hrt := by decide, hc1 := Block37120.hc1445747, hpExp := Block37120.hpExp445747, ht := by decide },
  { original := ⟨37318, by norm_num⟩, p := 445789, hp := Block37120.hp445789, r := 68721, t := 224033, hrt := by decide, hc1 := Block37120.hc1445789, hpExp := Block37120.hpExp445789, ht := by decide },
  { original := ⟨37319, by norm_num⟩, p := 445799, hp := Block37120.hp445799, r := 136226, t := 24243, hrt := by decide, hc1 := Block37120.hc1445799, hpExp := Block37120.hpExp445799, ht := by decide },
  { original := ⟨37320, by norm_num⟩, p := 445807, hp := Block37120.hp445807, r := 278236, t := 426824, hrt := by decide, hc1 := Block37120.hc1445807, hpExp := Block37120.hpExp445807, ht := by decide },
  { original := ⟨37321, by norm_num⟩, p := 445853, hp := Block37120.hp445853, r := 48688, t := 311426, hrt := by decide, hc1 := Block37120.hc1445853, hpExp := Block37120.hpExp445853, ht := by decide },
  { original := ⟨37322, by norm_num⟩, p := 445853, hp := Block37120.hp445853, r := 218463, t := 272352, hrt := by decide, hc1 := Block37120.hc1445853, hpExp := Block37120.hpExp445853, ht := by decide },
  { original := ⟨37323, by norm_num⟩, p := 445853, hp := Block37120.hp445853, r := 440615, t := 307928, hrt := by decide, hc1 := Block37120.hc1445853, hpExp := Block37120.hpExp445853, ht := by decide },
  { original := ⟨37324, by norm_num⟩, p := 445871, hp := Block37120.hp445871, r := 301618, t := 299221, hrt := by decide, hc1 := Block37120.hc1445871, hpExp := Block37120.hpExp445871, ht := by decide },
  { original := ⟨37325, by norm_num⟩, p := 445877, hp := Block37120.hp445877, r := 65321, t := 270326, hrt := by decide, hc1 := Block37120.hc1445877, hpExp := Block37120.hpExp445877, ht := by decide },
  { original := ⟨37326, by norm_num⟩, p := 445877, hp := Block37120.hp445877, r := 142177, t := 240728, hrt := by decide, hc1 := Block37120.hc1445877, hpExp := Block37120.hpExp445877, ht := by decide },
  { original := ⟨37327, by norm_num⟩, p := 445877, hp := Block37120.hp445877, r := 168705, t := 380700, hrt := by decide, hc1 := Block37120.hc1445877, hpExp := Block37120.hpExp445877, ht := by decide },
  { original := ⟨37328, by norm_num⟩, p := 445883, hp := Block37120.hp445883, r := 26255, t := 9001, hrt := by decide, hc1 := Block37120.hc1445883, hpExp := Block37120.hpExp445883, ht := by decide },
  { original := ⟨37329, by norm_num⟩, p := 445883, hp := Block37120.hp445883, r := 213090, t := 261101, hrt := by decide, hc1 := Block37120.hc1445883, hpExp := Block37120.hpExp445883, ht := by decide },
  { original := ⟨37330, by norm_num⟩, p := 445883, hp := Block37120.hp445883, r := 435676, t := 175781, hrt := by decide, hc1 := Block37120.hc1445883, hpExp := Block37120.hpExp445883, ht := by decide },
  { original := ⟨37331, by norm_num⟩, p := 445891, hp := Block37120.hp445891, r := 11532, t := 110298, hrt := by decide, hc1 := Block37120.hc1445891, hpExp := Block37120.hpExp445891, ht := by decide },
  { original := ⟨37332, by norm_num⟩, p := 445937, hp := Block37120.hp445937, r := 38433, t := 25604, hrt := by decide, hc1 := Block37120.hc1445937, hpExp := Block37120.hpExp445937, ht := by decide },
  { original := ⟨37333, by norm_num⟩, p := 445967, hp := Block37120.hp445967, r := 152778, t := 404545, hrt := by decide, hc1 := Block37120.hc1445967, hpExp := Block37120.hpExp445967, ht := by decide },
  { original := ⟨37334, by norm_num⟩, p := 446009, hp := Block37120.hp446009, r := 199763, t := 272231, hrt := by decide, hc1 := Block37120.hc1446009, hpExp := Block37120.hpExp446009, ht := by decide },
  { original := ⟨37335, by norm_num⟩, p := 446041, hp := Block37120.hp446041, r := 253939, t := 193403, hrt := by decide, hc1 := Block37120.hc1446041, hpExp := Block37120.hpExp446041, ht := by decide },
  { original := ⟨37336, by norm_num⟩, p := 446053, hp := Block37120.hp446053, r := 130951, t := 354351, hrt := by decide, hc1 := Block37120.hc1446053, hpExp := Block37120.hpExp446053, ht := by decide },
  { original := ⟨37337, by norm_num⟩, p := 446081, hp := Block37120.hp446081, r := 175397, t := 60054, hrt := by decide, hc1 := Block37120.hc1446081, hpExp := Block37120.hpExp446081, ht := by decide },
  { original := ⟨37338, by norm_num⟩, p := 446087, hp := Block37120.hp446087, r := 206475, t := 231690, hrt := by decide, hc1 := Block37120.hc1446087, hpExp := Block37120.hpExp446087, ht := by decide },
  { original := ⟨37339, by norm_num⟩, p := 446087, hp := Block37120.hp446087, r := 209433, t := 282493, hrt := by decide, hc1 := Block37120.hc1446087, hpExp := Block37120.hpExp446087, ht := by decide },
  { original := ⟨37340, by norm_num⟩, p := 446087, hp := Block37120.hp446087, r := 237112, t := 377991, hrt := by decide, hc1 := Block37120.hc1446087, hpExp := Block37120.hpExp446087, ht := by decide },
  { original := ⟨37341, by norm_num⟩, p := 446123, hp := Block37120.hp446123, r := 313658, t := 384832, hrt := by decide, hc1 := Block37120.hc1446123, hpExp := Block37120.hpExp446123, ht := by decide },
  { original := ⟨37342, by norm_num⟩, p := 446141, hp := Block37120.hp446141, r := 248063, t := 137103, hrt := by decide, hc1 := Block37120.hc1446141, hpExp := Block37120.hpExp446141, ht := by decide },
  { original := ⟨37343, by norm_num⟩, p := 446179, hp := Block37120.hp446179, r := 129520, t := 414347, hrt := by decide, hc1 := Block37120.hc1446179, hpExp := Block37120.hpExp446179, ht := by decide },
  { original := ⟨37344, by norm_num⟩, p := 446189, hp := Block37120.hp446189, r := 79552, t := 29788, hrt := by decide, hc1 := Block37120.hc1446189, hpExp := Block37120.hpExp446189, ht := by decide },
  { original := ⟨37345, by norm_num⟩, p := 446191, hp := Block37120.hp446191, r := 57651, t := 385510, hrt := by decide, hc1 := Block37120.hc1446191, hpExp := Block37120.hpExp446191, ht := by decide },
  { original := ⟨37346, by norm_num⟩, p := 446191, hp := Block37120.hp446191, r := 87106, t := 148865, hrt := by decide, hc1 := Block37120.hc1446191, hpExp := Block37120.hpExp446191, ht := by decide },
  { original := ⟨37347, by norm_num⟩, p := 446191, hp := Block37120.hp446191, r := 221944, t := 358007, hrt := by decide, hc1 := Block37120.hc1446191, hpExp := Block37120.hpExp446191, ht := by decide },
  { original := ⟨37348, by norm_num⟩, p := 446197, hp := Block37120.hp446197, r := 360789, t := 19623, hrt := by decide, hc1 := Block37120.hc1446197, hpExp := Block37120.hpExp446197, ht := by decide },
  { original := ⟨37349, by norm_num⟩, p := 446221, hp := Block37120.hp446221, r := 221820, t := 35641, hrt := by decide, hc1 := Block37120.hc1446221, hpExp := Block37120.hpExp446221, ht := by decide },
  { original := ⟨37350, by norm_num⟩, p := 446231, hp := Block37120.hp446231, r := 291139, t := 324686, hrt := by decide, hc1 := Block37120.hc1446231, hpExp := Block37120.hpExp446231, ht := by decide },
  { original := ⟨37351, by norm_num⟩, p := 446273, hp := Block37120.hp446273, r := 327575, t := 149329, hrt := by decide, hc1 := Block37120.hc1446273, hpExp := Block37120.hpExp446273, ht := by decide },
  { original := ⟨37352, by norm_num⟩, p := 446293, hp := Block37120.hp446293, r := 229115, t := 393338, hrt := by decide, hc1 := Block37120.hc1446293, hpExp := Block37120.hpExp446293, ht := by decide },
  { original := ⟨37353, by norm_num⟩, p := 446293, hp := Block37120.hp446293, r := 336267, t := 1033, hrt := by decide, hc1 := Block37120.hc1446293, hpExp := Block37120.hpExp446293, ht := by decide },
  { original := ⟨37354, by norm_num⟩, p := 446293, hp := Block37120.hp446293, r := 408600, t := 51922, hrt := by decide, hc1 := Block37120.hc1446293, hpExp := Block37120.hpExp446293, ht := by decide },
  { original := ⟨37355, by norm_num⟩, p := 446309, hp := Block37120.hp446309, r := 234141, t := 186501, hrt := by decide, hc1 := Block37120.hc1446309, hpExp := Block37120.hpExp446309, ht := by decide },
  { original := ⟨37356, by norm_num⟩, p := 446309, hp := Block37120.hp446309, r := 393758, t := 136935, hrt := by decide, hc1 := Block37120.hc1446309, hpExp := Block37120.hpExp446309, ht := by decide },
  { original := ⟨37357, by norm_num⟩, p := 446309, hp := Block37120.hp446309, r := 408427, t := 122873, hrt := by decide, hc1 := Block37120.hc1446309, hpExp := Block37120.hpExp446309, ht := by decide },
  { original := ⟨37358, by norm_num⟩, p := 446333, hp := Block37120.hp446333, r := 108729, t := 208734, hrt := by decide, hc1 := Block37120.hc1446333, hpExp := Block37120.hpExp446333, ht := by decide },
  { original := ⟨37359, by norm_num⟩, p := 446333, hp := Block37120.hp446333, r := 258753, t := 158821, hrt := by decide, hc1 := Block37120.hc1446333, hpExp := Block37120.hpExp446333, ht := by decide },
  { original := ⟨37360, by norm_num⟩, p := 446333, hp := Block37120.hp446333, r := 370893, t := 78778, hrt := by decide, hc1 := Block37120.hc1446333, hpExp := Block37120.hpExp446333, ht := by decide },
  { original := ⟨37361, by norm_num⟩, p := 446353, hp := Block37120.hp446353, r := 255174, t := 77084, hrt := by decide, hc1 := Block37120.hc1446353, hpExp := Block37120.hpExp446353, ht := by decide },
  { original := ⟨37362, by norm_num⟩, p := 446363, hp := Block37120.hp446363, r := 146547, t := 33354, hrt := by decide, hc1 := Block37120.hc1446363, hpExp := Block37120.hpExp446363, ht := by decide },
  { original := ⟨37363, by norm_num⟩, p := 446389, hp := Block37120.hp446389, r := 149629, t := 274670, hrt := by decide, hc1 := Block37120.hc1446389, hpExp := Block37120.hpExp446389, ht := by decide },
  { original := ⟨37364, by norm_num⟩, p := 446399, hp := Block37120.hp446399, r := 63753, t := 224784, hrt := by decide, hc1 := Block37120.hc1446399, hpExp := Block37120.hpExp446399, ht := by decide },
  { original := ⟨37365, by norm_num⟩, p := 446417, hp := Block37120.hp446417, r := 2621, t := 249, hrt := by decide, hc1 := Block37120.hc1446417, hpExp := Block37120.hpExp446417, ht := by decide },
  { original := ⟨37366, by norm_num⟩, p := 446417, hp := Block37120.hp446417, r := 85604, t := 358121, hrt := by decide, hc1 := Block37120.hc1446417, hpExp := Block37120.hpExp446417, ht := by decide },
  { original := ⟨37367, by norm_num⟩, p := 446417, hp := Block37120.hp446417, r := 247403, t := 88047, hrt := by decide, hc1 := Block37120.hc1446417, hpExp := Block37120.hpExp446417, ht := by decide },
  { original := ⟨37368, by norm_num⟩, p := 446441, hp := Block37120.hp446441, r := 291714, t := 438566, hrt := by decide, hc1 := Block37120.hc1446441, hpExp := Block37120.hpExp446441, ht := by decide },
  { original := ⟨37369, by norm_num⟩, p := 446477, hp := Block37120.hp446477, r := 10906, t := 60597, hrt := by decide, hc1 := Block37120.hc1446477, hpExp := Block37120.hpExp446477, ht := by decide },
  { original := ⟨37370, by norm_num⟩, p := 446477, hp := Block37120.hp446477, r := 369024, t := 16457, hrt := by decide, hc1 := Block37120.hc1446477, hpExp := Block37120.hpExp446477, ht := by decide },
  { original := ⟨37371, by norm_num⟩, p := 446477, hp := Block37120.hp446477, r := 433466, t := 369423, hrt := by decide, hc1 := Block37120.hc1446477, hpExp := Block37120.hpExp446477, ht := by decide },
  { original := ⟨37372, by norm_num⟩, p := 446503, hp := Block37120.hp446503, r := 22284, t := 285523, hrt := by decide, hc1 := Block37120.hc1446503, hpExp := Block37120.hpExp446503, ht := by decide },
  { original := ⟨37373, by norm_num⟩, p := 446533, hp := Block37120.hp446533, r := 69346, t := 116436, hrt := by decide, hc1 := Block37120.hc1446533, hpExp := Block37120.hpExp446533, ht := by decide },
  { original := ⟨37374, by norm_num⟩, p := 446533, hp := Block37120.hp446533, r := 108934, t := 319309, hrt := by decide, hc1 := Block37120.hc1446533, hpExp := Block37120.hpExp446533, ht := by decide },
  { original := ⟨37375, by norm_num⟩, p := 446533, hp := Block37120.hp446533, r := 393971, t := 10788, hrt := by decide, hc1 := Block37120.hc1446533, hpExp := Block37120.hpExp446533, ht := by decide },
  { original := ⟨37376, by norm_num⟩, p := 446561, hp := Block37120.hp446561, r := 57511, t := 149231, hrt := by decide, hc1 := Block37120.hc1446561, hpExp := Block37120.hpExp446561, ht := by decide },
  { original := ⟨37377, by norm_num⟩, p := 446561, hp := Block37120.hp446561, r := 213118, t := 75122, hrt := by decide, hc1 := Block37120.hc1446561, hpExp := Block37120.hpExp446561, ht := by decide },
  { original := ⟨37378, by norm_num⟩, p := 446561, hp := Block37120.hp446561, r := 232852, t := 222208, hrt := by decide, hc1 := Block37120.hc1446561, hpExp := Block37120.hpExp446561, ht := by decide },
  { original := ⟨37379, by norm_num⟩, p := 446569, hp := Block37120.hp446569, r := 273894, t := 427256, hrt := by decide, hc1 := Block37120.hc1446569, hpExp := Block37120.hpExp446569, ht := by decide },
  { original := ⟨37380, by norm_num⟩, p := 446597, hp := Block37120.hp446597, r := 246832, t := 210139, hrt := by decide, hc1 := Block37120.hc1446597, hpExp := Block37120.hpExp446597, ht := by decide },
  { original := ⟨37381, by norm_num⟩, p := 446597, hp := Block37120.hp446597, r := 350064, t := 178065, hrt := by decide, hc1 := Block37120.hc1446597, hpExp := Block37120.hpExp446597, ht := by decide },
  { original := ⟨37382, by norm_num⟩, p := 446597, hp := Block37120.hp446597, r := 443027, t := 58393, hrt := by decide, hc1 := Block37120.hc1446597, hpExp := Block37120.hpExp446597, ht := by decide },
  { original := ⟨37383, by norm_num⟩, p := 446603, hp := Block37120.hp446603, r := 261255, t := 133650, hrt := by decide, hc1 := Block37120.hc1446603, hpExp := Block37120.hpExp446603, ht := by decide },
  { original := ⟨37384, by norm_num⟩, p := 446609, hp := Block37120.hp446609, r := 433440, t := 16019, hrt := by decide, hc1 := Block37120.hc1446609, hpExp := Block37120.hpExp446609, ht := by decide },
  { original := ⟨37385, by norm_num⟩, p := 446647, hp := Block37120.hp446647, r := 269081, t := 396353, hrt := by decide, hc1 := Block37120.hc1446647, hpExp := Block37120.hpExp446647, ht := by decide },
  { original := ⟨37386, by norm_num⟩, p := 446657, hp := Block37120.hp446657, r := 28932, t := 373636, hrt := by decide, hc1 := Block37120.hc1446657, hpExp := Block37120.hpExp446657, ht := by decide },
  { original := ⟨37387, by norm_num⟩, p := 446713, hp := Block37120.hp446713, r := 94431, t := 209243, hrt := by decide, hc1 := Block37120.hc1446713, hpExp := Block37120.hpExp446713, ht := by decide },
  { original := ⟨37388, by norm_num⟩, p := 446717, hp := Block37120.hp446717, r := 231003, t := 238223, hrt := by decide, hc1 := Block37120.hc1446717, hpExp := Block37120.hpExp446717, ht := by decide },
  { original := ⟨37389, by norm_num⟩, p := 446717, hp := Block37120.hp446717, r := 354507, t := 355030, hrt := by decide, hc1 := Block37120.hc1446717, hpExp := Block37120.hpExp446717, ht := by decide },
  { original := ⟨37390, by norm_num⟩, p := 446717, hp := Block37120.hp446717, r := 428677, t := 300181, hrt := by decide, hc1 := Block37120.hc1446717, hpExp := Block37120.hpExp446717, ht := by decide },
  { original := ⟨37391, by norm_num⟩, p := 446731, hp := Block37120.hp446731, r := 28093, t := 352578, hrt := by decide, hc1 := Block37120.hc1446731, hpExp := Block37120.hpExp446731, ht := by decide },
  { original := ⟨37392, by norm_num⟩, p := 446753, hp := Block37120.hp446753, r := 247201, t := 129063, hrt := by decide, hc1 := Block37120.hc1446753, hpExp := Block37120.hpExp446753, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime37120 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert37120 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert37120_original : CertSeq 37120 cert37120 := by intro i; fin_cases i <;> rfl

theorem cert37120_rawRoot (i : Fin 256) : rawEval (cert37120 i).p (cert37120 i).r = 0 := by
  exact cert_rawRoot (cert37120 i)

@[simp] theorem prime37120_absNorm (i : Fin 256) :
    (prime37120 i).asIdeal.absNorm = (cert37120 i).p := by
  simp [prime37120]

@[simp] theorem prime37120_inertiaDeg (i : Fin 256) :
    (prime37120 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime37120]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert37120_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert37120_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime37120_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime37120_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
