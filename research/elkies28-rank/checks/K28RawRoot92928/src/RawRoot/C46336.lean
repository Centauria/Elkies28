import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block46336
theorem hp565189 : Nat.Prime 565189 := by norm_num
theorem hc1565189 : (K28Cubic.c1 : ZMod 565189) ≠ 0 := by decide
theorem hpExp565189 : ¬ 565189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565207 : Nat.Prime 565207 := by norm_num
theorem hc1565207 : (K28Cubic.c1 : ZMod 565207) ≠ 0 := by decide
theorem hpExp565207 : ¬ 565207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565241 : Nat.Prime 565241 := by norm_num
theorem hc1565241 : (K28Cubic.c1 : ZMod 565241) ≠ 0 := by decide
theorem hpExp565241 : ¬ 565241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565259 : Nat.Prime 565259 := by norm_num
theorem hc1565259 : (K28Cubic.c1 : ZMod 565259) ≠ 0 := by decide
theorem hpExp565259 : ¬ 565259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565283 : Nat.Prime 565283 := by norm_num
theorem hc1565283 : (K28Cubic.c1 : ZMod 565283) ≠ 0 := by decide
theorem hpExp565283 : ¬ 565283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565289 : Nat.Prime 565289 := by norm_num
theorem hc1565289 : (K28Cubic.c1 : ZMod 565289) ≠ 0 := by decide
theorem hpExp565289 : ¬ 565289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565333 : Nat.Prime 565333 := by norm_num
theorem hc1565333 : (K28Cubic.c1 : ZMod 565333) ≠ 0 := by decide
theorem hpExp565333 : ¬ 565333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565337 : Nat.Prime 565337 := by norm_num
theorem hc1565337 : (K28Cubic.c1 : ZMod 565337) ≠ 0 := by decide
theorem hpExp565337 : ¬ 565337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565343 : Nat.Prime 565343 := by norm_num
theorem hc1565343 : (K28Cubic.c1 : ZMod 565343) ≠ 0 := by decide
theorem hpExp565343 : ¬ 565343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565361 : Nat.Prime 565361 := by norm_num
theorem hc1565361 : (K28Cubic.c1 : ZMod 565361) ≠ 0 := by decide
theorem hpExp565361 : ¬ 565361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565379 : Nat.Prime 565379 := by norm_num
theorem hc1565379 : (K28Cubic.c1 : ZMod 565379) ≠ 0 := by decide
theorem hpExp565379 : ¬ 565379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565393 : Nat.Prime 565393 := by norm_num
theorem hc1565393 : (K28Cubic.c1 : ZMod 565393) ≠ 0 := by decide
theorem hpExp565393 : ¬ 565393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565427 : Nat.Prime 565427 := by norm_num
theorem hc1565427 : (K28Cubic.c1 : ZMod 565427) ≠ 0 := by decide
theorem hpExp565427 : ¬ 565427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565429 : Nat.Prime 565429 := by norm_num
theorem hc1565429 : (K28Cubic.c1 : ZMod 565429) ≠ 0 := by decide
theorem hpExp565429 : ¬ 565429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565441 : Nat.Prime 565441 := by norm_num
theorem hc1565441 : (K28Cubic.c1 : ZMod 565441) ≠ 0 := by decide
theorem hpExp565441 : ¬ 565441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565511 : Nat.Prime 565511 := by norm_num
theorem hc1565511 : (K28Cubic.c1 : ZMod 565511) ≠ 0 := by decide
theorem hpExp565511 : ¬ 565511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565517 : Nat.Prime 565517 := by norm_num
theorem hc1565517 : (K28Cubic.c1 : ZMod 565517) ≠ 0 := by decide
theorem hpExp565517 : ¬ 565517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565559 : Nat.Prime 565559 := by norm_num
theorem hc1565559 : (K28Cubic.c1 : ZMod 565559) ≠ 0 := by decide
theorem hpExp565559 : ¬ 565559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565567 : Nat.Prime 565567 := by norm_num
theorem hc1565567 : (K28Cubic.c1 : ZMod 565567) ≠ 0 := by decide
theorem hpExp565567 : ¬ 565567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565583 : Nat.Prime 565583 := by norm_num
theorem hc1565583 : (K28Cubic.c1 : ZMod 565583) ≠ 0 := by decide
theorem hpExp565583 : ¬ 565583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565589 : Nat.Prime 565589 := by norm_num
theorem hc1565589 : (K28Cubic.c1 : ZMod 565589) ≠ 0 := by decide
theorem hpExp565589 : ¬ 565589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565597 : Nat.Prime 565597 := by norm_num
theorem hc1565597 : (K28Cubic.c1 : ZMod 565597) ≠ 0 := by decide
theorem hpExp565597 : ¬ 565597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565603 : Nat.Prime 565603 := by norm_num
theorem hc1565603 : (K28Cubic.c1 : ZMod 565603) ≠ 0 := by decide
theorem hpExp565603 : ¬ 565603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565613 : Nat.Prime 565613 := by norm_num
theorem hc1565613 : (K28Cubic.c1 : ZMod 565613) ≠ 0 := by decide
theorem hpExp565613 : ¬ 565613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565637 : Nat.Prime 565637 := by norm_num
theorem hc1565637 : (K28Cubic.c1 : ZMod 565637) ≠ 0 := by decide
theorem hpExp565637 : ¬ 565637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565651 : Nat.Prime 565651 := by norm_num
theorem hc1565651 : (K28Cubic.c1 : ZMod 565651) ≠ 0 := by decide
theorem hpExp565651 : ¬ 565651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565661 : Nat.Prime 565661 := by norm_num
theorem hc1565661 : (K28Cubic.c1 : ZMod 565661) ≠ 0 := by decide
theorem hpExp565661 : ¬ 565661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565667 : Nat.Prime 565667 := by norm_num
theorem hc1565667 : (K28Cubic.c1 : ZMod 565667) ≠ 0 := by decide
theorem hpExp565667 : ¬ 565667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565723 : Nat.Prime 565723 := by norm_num
theorem hc1565723 : (K28Cubic.c1 : ZMod 565723) ≠ 0 := by decide
theorem hpExp565723 : ¬ 565723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565727 : Nat.Prime 565727 := by norm_num
theorem hc1565727 : (K28Cubic.c1 : ZMod 565727) ≠ 0 := by decide
theorem hpExp565727 : ¬ 565727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565769 : Nat.Prime 565769 := by norm_num
theorem hc1565769 : (K28Cubic.c1 : ZMod 565769) ≠ 0 := by decide
theorem hpExp565769 : ¬ 565769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565771 : Nat.Prime 565771 := by norm_num
theorem hc1565771 : (K28Cubic.c1 : ZMod 565771) ≠ 0 := by decide
theorem hpExp565771 : ¬ 565771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565787 : Nat.Prime 565787 := by norm_num
theorem hc1565787 : (K28Cubic.c1 : ZMod 565787) ≠ 0 := by decide
theorem hpExp565787 : ¬ 565787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565793 : Nat.Prime 565793 := by norm_num
theorem hc1565793 : (K28Cubic.c1 : ZMod 565793) ≠ 0 := by decide
theorem hpExp565793 : ¬ 565793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565849 : Nat.Prime 565849 := by norm_num
theorem hc1565849 : (K28Cubic.c1 : ZMod 565849) ≠ 0 := by decide
theorem hpExp565849 : ¬ 565849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565867 : Nat.Prime 565867 := by norm_num
theorem hc1565867 : (K28Cubic.c1 : ZMod 565867) ≠ 0 := by decide
theorem hpExp565867 : ¬ 565867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565889 : Nat.Prime 565889 := by norm_num
theorem hc1565889 : (K28Cubic.c1 : ZMod 565889) ≠ 0 := by decide
theorem hpExp565889 : ¬ 565889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565919 : Nat.Prime 565919 := by norm_num
theorem hc1565919 : (K28Cubic.c1 : ZMod 565919) ≠ 0 := by decide
theorem hpExp565919 : ¬ 565919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565937 : Nat.Prime 565937 := by norm_num
theorem hc1565937 : (K28Cubic.c1 : ZMod 565937) ≠ 0 := by decide
theorem hpExp565937 : ¬ 565937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565973 : Nat.Prime 565973 := by norm_num
theorem hc1565973 : (K28Cubic.c1 : ZMod 565973) ≠ 0 := by decide
theorem hpExp565973 : ¬ 565973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565979 : Nat.Prime 565979 := by norm_num
theorem hc1565979 : (K28Cubic.c1 : ZMod 565979) ≠ 0 := by decide
theorem hpExp565979 : ¬ 565979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565997 : Nat.Prime 565997 := by norm_num
theorem hc1565997 : (K28Cubic.c1 : ZMod 565997) ≠ 0 := by decide
theorem hpExp565997 : ¬ 565997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566023 : Nat.Prime 566023 := by norm_num
theorem hc1566023 : (K28Cubic.c1 : ZMod 566023) ≠ 0 := by decide
theorem hpExp566023 : ¬ 566023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566057 : Nat.Prime 566057 := by norm_num
theorem hc1566057 : (K28Cubic.c1 : ZMod 566057) ≠ 0 := by decide
theorem hpExp566057 : ¬ 566057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566089 : Nat.Prime 566089 := by norm_num
theorem hc1566089 : (K28Cubic.c1 : ZMod 566089) ≠ 0 := by decide
theorem hpExp566089 : ¬ 566089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566101 : Nat.Prime 566101 := by norm_num
theorem hc1566101 : (K28Cubic.c1 : ZMod 566101) ≠ 0 := by decide
theorem hpExp566101 : ¬ 566101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566107 : Nat.Prime 566107 := by norm_num
theorem hc1566107 : (K28Cubic.c1 : ZMod 566107) ≠ 0 := by decide
theorem hpExp566107 : ¬ 566107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566149 : Nat.Prime 566149 := by norm_num
theorem hc1566149 : (K28Cubic.c1 : ZMod 566149) ≠ 0 := by decide
theorem hpExp566149 : ¬ 566149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566161 : Nat.Prime 566161 := by norm_num
theorem hc1566161 : (K28Cubic.c1 : ZMod 566161) ≠ 0 := by decide
theorem hpExp566161 : ¬ 566161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566179 : Nat.Prime 566179 := by norm_num
theorem hc1566179 : (K28Cubic.c1 : ZMod 566179) ≠ 0 := by decide
theorem hpExp566179 : ¬ 566179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566183 : Nat.Prime 566183 := by norm_num
theorem hc1566183 : (K28Cubic.c1 : ZMod 566183) ≠ 0 := by decide
theorem hpExp566183 : ¬ 566183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566233 : Nat.Prime 566233 := by norm_num
theorem hc1566233 : (K28Cubic.c1 : ZMod 566233) ≠ 0 := by decide
theorem hpExp566233 : ¬ 566233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566273 : Nat.Prime 566273 := by norm_num
theorem hc1566273 : (K28Cubic.c1 : ZMod 566273) ≠ 0 := by decide
theorem hpExp566273 : ¬ 566273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566387 : Nat.Prime 566387 := by norm_num
theorem hc1566387 : (K28Cubic.c1 : ZMod 566387) ≠ 0 := by decide
theorem hpExp566387 : ¬ 566387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566393 : Nat.Prime 566393 := by norm_num
theorem hc1566393 : (K28Cubic.c1 : ZMod 566393) ≠ 0 := by decide
theorem hpExp566393 : ¬ 566393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566413 : Nat.Prime 566413 := by norm_num
theorem hc1566413 : (K28Cubic.c1 : ZMod 566413) ≠ 0 := by decide
theorem hpExp566413 : ¬ 566413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566417 : Nat.Prime 566417 := by norm_num
theorem hc1566417 : (K28Cubic.c1 : ZMod 566417) ≠ 0 := by decide
theorem hpExp566417 : ¬ 566417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566429 : Nat.Prime 566429 := by norm_num
theorem hc1566429 : (K28Cubic.c1 : ZMod 566429) ≠ 0 := by decide
theorem hpExp566429 : ¬ 566429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566431 : Nat.Prime 566431 := by norm_num
theorem hc1566431 : (K28Cubic.c1 : ZMod 566431) ≠ 0 := by decide
theorem hpExp566431 : ¬ 566431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566453 : Nat.Prime 566453 := by norm_num
theorem hc1566453 : (K28Cubic.c1 : ZMod 566453) ≠ 0 := by decide
theorem hpExp566453 : ¬ 566453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566521 : Nat.Prime 566521 := by norm_num
theorem hc1566521 : (K28Cubic.c1 : ZMod 566521) ≠ 0 := by decide
theorem hpExp566521 : ¬ 566521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566537 : Nat.Prime 566537 := by norm_num
theorem hc1566537 : (K28Cubic.c1 : ZMod 566537) ≠ 0 := by decide
theorem hpExp566537 : ¬ 566537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566539 : Nat.Prime 566539 := by norm_num
theorem hc1566539 : (K28Cubic.c1 : ZMod 566539) ≠ 0 := by decide
theorem hpExp566539 : ¬ 566539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566543 : Nat.Prime 566543 := by norm_num
theorem hc1566543 : (K28Cubic.c1 : ZMod 566543) ≠ 0 := by decide
theorem hpExp566543 : ¬ 566543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566549 : Nat.Prime 566549 := by norm_num
theorem hc1566549 : (K28Cubic.c1 : ZMod 566549) ≠ 0 := by decide
theorem hpExp566549 : ¬ 566549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566551 : Nat.Prime 566551 := by norm_num
theorem hc1566551 : (K28Cubic.c1 : ZMod 566551) ≠ 0 := by decide
theorem hpExp566551 : ¬ 566551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566557 : Nat.Prime 566557 := by norm_num
theorem hc1566557 : (K28Cubic.c1 : ZMod 566557) ≠ 0 := by decide
theorem hpExp566557 : ¬ 566557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566567 : Nat.Prime 566567 := by norm_num
theorem hc1566567 : (K28Cubic.c1 : ZMod 566567) ≠ 0 := by decide
theorem hpExp566567 : ¬ 566567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566617 : Nat.Prime 566617 := by norm_num
theorem hc1566617 : (K28Cubic.c1 : ZMod 566617) ≠ 0 := by decide
theorem hpExp566617 : ¬ 566617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566633 : Nat.Prime 566633 := by norm_num
theorem hc1566633 : (K28Cubic.c1 : ZMod 566633) ≠ 0 := by decide
theorem hpExp566633 : ¬ 566633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566653 : Nat.Prime 566653 := by norm_num
theorem hc1566653 : (K28Cubic.c1 : ZMod 566653) ≠ 0 := by decide
theorem hpExp566653 : ¬ 566653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566677 : Nat.Prime 566677 := by norm_num
theorem hc1566677 : (K28Cubic.c1 : ZMod 566677) ≠ 0 := by decide
theorem hpExp566677 : ¬ 566677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566681 : Nat.Prime 566681 := by norm_num
theorem hc1566681 : (K28Cubic.c1 : ZMod 566681) ≠ 0 := by decide
theorem hpExp566681 : ¬ 566681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566693 : Nat.Prime 566693 := by norm_num
theorem hc1566693 : (K28Cubic.c1 : ZMod 566693) ≠ 0 := by decide
theorem hpExp566693 : ¬ 566693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566701 : Nat.Prime 566701 := by norm_num
theorem hc1566701 : (K28Cubic.c1 : ZMod 566701) ≠ 0 := by decide
theorem hpExp566701 : ¬ 566701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566707 : Nat.Prime 566707 := by norm_num
theorem hc1566707 : (K28Cubic.c1 : ZMod 566707) ≠ 0 := by decide
theorem hpExp566707 : ¬ 566707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566717 : Nat.Prime 566717 := by norm_num
theorem hc1566717 : (K28Cubic.c1 : ZMod 566717) ≠ 0 := by decide
theorem hpExp566717 : ¬ 566717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566719 : Nat.Prime 566719 := by norm_num
theorem hc1566719 : (K28Cubic.c1 : ZMod 566719) ≠ 0 := by decide
theorem hpExp566719 : ¬ 566719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566723 : Nat.Prime 566723 := by norm_num
theorem hc1566723 : (K28Cubic.c1 : ZMod 566723) ≠ 0 := by decide
theorem hpExp566723 : ¬ 566723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566737 : Nat.Prime 566737 := by norm_num
theorem hc1566737 : (K28Cubic.c1 : ZMod 566737) ≠ 0 := by decide
theorem hpExp566737 : ¬ 566737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566767 : Nat.Prime 566767 := by norm_num
theorem hc1566767 : (K28Cubic.c1 : ZMod 566767) ≠ 0 := by decide
theorem hpExp566767 : ¬ 566767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566791 : Nat.Prime 566791 := by norm_num
theorem hc1566791 : (K28Cubic.c1 : ZMod 566791) ≠ 0 := by decide
theorem hpExp566791 : ¬ 566791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566821 : Nat.Prime 566821 := by norm_num
theorem hc1566821 : (K28Cubic.c1 : ZMod 566821) ≠ 0 := by decide
theorem hpExp566821 : ¬ 566821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566833 : Nat.Prime 566833 := by norm_num
theorem hc1566833 : (K28Cubic.c1 : ZMod 566833) ≠ 0 := by decide
theorem hpExp566833 : ¬ 566833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566851 : Nat.Prime 566851 := by norm_num
theorem hc1566851 : (K28Cubic.c1 : ZMod 566851) ≠ 0 := by decide
theorem hpExp566851 : ¬ 566851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566857 : Nat.Prime 566857 := by norm_num
theorem hc1566857 : (K28Cubic.c1 : ZMod 566857) ≠ 0 := by decide
theorem hpExp566857 : ¬ 566857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566879 : Nat.Prime 566879 := by norm_num
theorem hc1566879 : (K28Cubic.c1 : ZMod 566879) ≠ 0 := by decide
theorem hpExp566879 : ¬ 566879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566911 : Nat.Prime 566911 := by norm_num
theorem hc1566911 : (K28Cubic.c1 : ZMod 566911) ≠ 0 := by decide
theorem hpExp566911 : ¬ 566911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566939 : Nat.Prime 566939 := by norm_num
theorem hc1566939 : (K28Cubic.c1 : ZMod 566939) ≠ 0 := by decide
theorem hpExp566939 : ¬ 566939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566963 : Nat.Prime 566963 := by norm_num
theorem hc1566963 : (K28Cubic.c1 : ZMod 566963) ≠ 0 := by decide
theorem hpExp566963 : ¬ 566963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566987 : Nat.Prime 566987 := by norm_num
theorem hc1566987 : (K28Cubic.c1 : ZMod 566987) ≠ 0 := by decide
theorem hpExp566987 : ¬ 566987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp566999 : Nat.Prime 566999 := by norm_num
theorem hc1566999 : (K28Cubic.c1 : ZMod 566999) ≠ 0 := by decide
theorem hpExp566999 : ¬ 566999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 566999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567011 : Nat.Prime 567011 := by norm_num
theorem hc1567011 : (K28Cubic.c1 : ZMod 567011) ≠ 0 := by decide
theorem hpExp567011 : ¬ 567011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567013 : Nat.Prime 567013 := by norm_num
theorem hc1567013 : (K28Cubic.c1 : ZMod 567013) ≠ 0 := by decide
theorem hpExp567013 : ¬ 567013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567031 : Nat.Prime 567031 := by norm_num
theorem hc1567031 : (K28Cubic.c1 : ZMod 567031) ≠ 0 := by decide
theorem hpExp567031 : ¬ 567031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567053 : Nat.Prime 567053 := by norm_num
theorem hc1567053 : (K28Cubic.c1 : ZMod 567053) ≠ 0 := by decide
theorem hpExp567053 : ¬ 567053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567059 : Nat.Prime 567059 := by norm_num
theorem hc1567059 : (K28Cubic.c1 : ZMod 567059) ≠ 0 := by decide
theorem hpExp567059 : ¬ 567059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567067 : Nat.Prime 567067 := by norm_num
theorem hc1567067 : (K28Cubic.c1 : ZMod 567067) ≠ 0 := by decide
theorem hpExp567067 : ¬ 567067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567097 : Nat.Prime 567097 := by norm_num
theorem hc1567097 : (K28Cubic.c1 : ZMod 567097) ≠ 0 := by decide
theorem hpExp567097 : ¬ 567097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567101 : Nat.Prime 567101 := by norm_num
theorem hc1567101 : (K28Cubic.c1 : ZMod 567101) ≠ 0 := by decide
theorem hpExp567101 : ¬ 567101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567107 : Nat.Prime 567107 := by norm_num
theorem hc1567107 : (K28Cubic.c1 : ZMod 567107) ≠ 0 := by decide
theorem hpExp567107 : ¬ 567107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567121 : Nat.Prime 567121 := by norm_num
theorem hc1567121 : (K28Cubic.c1 : ZMod 567121) ≠ 0 := by decide
theorem hpExp567121 : ¬ 567121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567143 : Nat.Prime 567143 := by norm_num
theorem hc1567143 : (K28Cubic.c1 : ZMod 567143) ≠ 0 := by decide
theorem hpExp567143 : ¬ 567143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567179 : Nat.Prime 567179 := by norm_num
theorem hc1567179 : (K28Cubic.c1 : ZMod 567179) ≠ 0 := by decide
theorem hpExp567179 : ¬ 567179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567187 : Nat.Prime 567187 := by norm_num
theorem hc1567187 : (K28Cubic.c1 : ZMod 567187) ≠ 0 := by decide
theorem hpExp567187 : ¬ 567187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567257 : Nat.Prime 567257 := by norm_num
theorem hc1567257 : (K28Cubic.c1 : ZMod 567257) ≠ 0 := by decide
theorem hpExp567257 : ¬ 567257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567263 : Nat.Prime 567263 := by norm_num
theorem hc1567263 : (K28Cubic.c1 : ZMod 567263) ≠ 0 := by decide
theorem hpExp567263 : ¬ 567263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567319 : Nat.Prime 567319 := by norm_num
theorem hc1567319 : (K28Cubic.c1 : ZMod 567319) ≠ 0 := by decide
theorem hpExp567319 : ¬ 567319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567377 : Nat.Prime 567377 := by norm_num
theorem hc1567377 : (K28Cubic.c1 : ZMod 567377) ≠ 0 := by decide
theorem hpExp567377 : ¬ 567377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567383 : Nat.Prime 567383 := by norm_num
theorem hc1567383 : (K28Cubic.c1 : ZMod 567383) ≠ 0 := by decide
theorem hpExp567383 : ¬ 567383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567401 : Nat.Prime 567401 := by norm_num
theorem hc1567401 : (K28Cubic.c1 : ZMod 567401) ≠ 0 := by decide
theorem hpExp567401 : ¬ 567401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567407 : Nat.Prime 567407 := by norm_num
theorem hc1567407 : (K28Cubic.c1 : ZMod 567407) ≠ 0 := by decide
theorem hpExp567407 : ¬ 567407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567439 : Nat.Prime 567439 := by norm_num
theorem hc1567439 : (K28Cubic.c1 : ZMod 567439) ≠ 0 := by decide
theorem hpExp567439 : ¬ 567439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567449 : Nat.Prime 567449 := by norm_num
theorem hc1567449 : (K28Cubic.c1 : ZMod 567449) ≠ 0 := by decide
theorem hpExp567449 : ¬ 567449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567467 : Nat.Prime 567467 := by norm_num
theorem hc1567467 : (K28Cubic.c1 : ZMod 567467) ≠ 0 := by decide
theorem hpExp567467 : ¬ 567467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567487 : Nat.Prime 567487 := by norm_num
theorem hc1567487 : (K28Cubic.c1 : ZMod 567487) ≠ 0 := by decide
theorem hpExp567487 : ¬ 567487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567493 : Nat.Prime 567493 := by norm_num
theorem hc1567493 : (K28Cubic.c1 : ZMod 567493) ≠ 0 := by decide
theorem hpExp567493 : ¬ 567493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567527 : Nat.Prime 567527 := by norm_num
theorem hc1567527 : (K28Cubic.c1 : ZMod 567527) ≠ 0 := by decide
theorem hpExp567527 : ¬ 567527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567529 : Nat.Prime 567529 := by norm_num
theorem hc1567529 : (K28Cubic.c1 : ZMod 567529) ≠ 0 := by decide
theorem hpExp567529 : ¬ 567529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567533 : Nat.Prime 567533 := by norm_num
theorem hc1567533 : (K28Cubic.c1 : ZMod 567533) ≠ 0 := by decide
theorem hpExp567533 : ¬ 567533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567569 : Nat.Prime 567569 := by norm_num
theorem hc1567569 : (K28Cubic.c1 : ZMod 567569) ≠ 0 := by decide
theorem hpExp567569 : ¬ 567569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567601 : Nat.Prime 567601 := by norm_num
theorem hc1567601 : (K28Cubic.c1 : ZMod 567601) ≠ 0 := by decide
theorem hpExp567601 : ¬ 567601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567607 : Nat.Prime 567607 := by norm_num
theorem hc1567607 : (K28Cubic.c1 : ZMod 567607) ≠ 0 := by decide
theorem hpExp567607 : ¬ 567607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567631 : Nat.Prime 567631 := by norm_num
theorem hc1567631 : (K28Cubic.c1 : ZMod 567631) ≠ 0 := by decide
theorem hpExp567631 : ¬ 567631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567649 : Nat.Prime 567649 := by norm_num
theorem hc1567649 : (K28Cubic.c1 : ZMod 567649) ≠ 0 := by decide
theorem hpExp567649 : ¬ 567649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567659 : Nat.Prime 567659 := by norm_num
theorem hc1567659 : (K28Cubic.c1 : ZMod 567659) ≠ 0 := by decide
theorem hpExp567659 : ¬ 567659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567661 : Nat.Prime 567661 := by norm_num
theorem hc1567661 : (K28Cubic.c1 : ZMod 567661) ≠ 0 := by decide
theorem hpExp567661 : ¬ 567661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567689 : Nat.Prime 567689 := by norm_num
theorem hc1567689 : (K28Cubic.c1 : ZMod 567689) ≠ 0 := by decide
theorem hpExp567689 : ¬ 567689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567761 : Nat.Prime 567761 := by norm_num
theorem hc1567761 : (K28Cubic.c1 : ZMod 567761) ≠ 0 := by decide
theorem hpExp567761 : ¬ 567761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567767 : Nat.Prime 567767 := by norm_num
theorem hc1567767 : (K28Cubic.c1 : ZMod 567767) ≠ 0 := by decide
theorem hpExp567767 : ¬ 567767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567779 : Nat.Prime 567779 := by norm_num
theorem hc1567779 : (K28Cubic.c1 : ZMod 567779) ≠ 0 := by decide
theorem hpExp567779 : ¬ 567779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567793 : Nat.Prime 567793 := by norm_num
theorem hc1567793 : (K28Cubic.c1 : ZMod 567793) ≠ 0 := by decide
theorem hpExp567793 : ¬ 567793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567811 : Nat.Prime 567811 := by norm_num
theorem hc1567811 : (K28Cubic.c1 : ZMod 567811) ≠ 0 := by decide
theorem hpExp567811 : ¬ 567811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567841 : Nat.Prime 567841 := by norm_num
theorem hc1567841 : (K28Cubic.c1 : ZMod 567841) ≠ 0 := by decide
theorem hpExp567841 : ¬ 567841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567857 : Nat.Prime 567857 := by norm_num
theorem hc1567857 : (K28Cubic.c1 : ZMod 567857) ≠ 0 := by decide
theorem hpExp567857 : ¬ 567857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567863 : Nat.Prime 567863 := by norm_num
theorem hc1567863 : (K28Cubic.c1 : ZMod 567863) ≠ 0 := by decide
theorem hpExp567863 : ¬ 567863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567871 : Nat.Prime 567871 := by norm_num
theorem hc1567871 : (K28Cubic.c1 : ZMod 567871) ≠ 0 := by decide
theorem hpExp567871 : ¬ 567871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567877 : Nat.Prime 567877 := by norm_num
theorem hc1567877 : (K28Cubic.c1 : ZMod 567877) ≠ 0 := by decide
theorem hpExp567877 : ¬ 567877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567881 : Nat.Prime 567881 := by norm_num
theorem hc1567881 : (K28Cubic.c1 : ZMod 567881) ≠ 0 := by decide
theorem hpExp567881 : ¬ 567881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567883 : Nat.Prime 567883 := by norm_num
theorem hc1567883 : (K28Cubic.c1 : ZMod 567883) ≠ 0 := by decide
theorem hpExp567883 : ¬ 567883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567899 : Nat.Prime 567899 := by norm_num
theorem hc1567899 : (K28Cubic.c1 : ZMod 567899) ≠ 0 := by decide
theorem hpExp567899 : ¬ 567899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567937 : Nat.Prime 567937 := by norm_num
theorem hc1567937 : (K28Cubic.c1 : ZMod 567937) ≠ 0 := by decide
theorem hpExp567937 : ¬ 567937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567943 : Nat.Prime 567943 := by norm_num
theorem hc1567943 : (K28Cubic.c1 : ZMod 567943) ≠ 0 := by decide
theorem hpExp567943 : ¬ 567943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567947 : Nat.Prime 567947 := by norm_num
theorem hc1567947 : (K28Cubic.c1 : ZMod 567947) ≠ 0 := by decide
theorem hpExp567947 : ¬ 567947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567949 : Nat.Prime 567949 := by norm_num
theorem hc1567949 : (K28Cubic.c1 : ZMod 567949) ≠ 0 := by decide
theorem hpExp567949 : ¬ 567949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567961 : Nat.Prime 567961 := by norm_num
theorem hc1567961 : (K28Cubic.c1 : ZMod 567961) ≠ 0 := by decide
theorem hpExp567961 : ¬ 567961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp567991 : Nat.Prime 567991 := by norm_num
theorem hc1567991 : (K28Cubic.c1 : ZMod 567991) ≠ 0 := by decide
theorem hpExp567991 : ¬ 567991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 567991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568049 : Nat.Prime 568049 := by norm_num
theorem hc1568049 : (K28Cubic.c1 : ZMod 568049) ≠ 0 := by decide
theorem hpExp568049 : ¬ 568049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568133 : Nat.Prime 568133 := by norm_num
theorem hc1568133 : (K28Cubic.c1 : ZMod 568133) ≠ 0 := by decide
theorem hpExp568133 : ¬ 568133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568151 : Nat.Prime 568151 := by norm_num
theorem hc1568151 : (K28Cubic.c1 : ZMod 568151) ≠ 0 := by decide
theorem hpExp568151 : ¬ 568151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568153 : Nat.Prime 568153 := by norm_num
theorem hc1568153 : (K28Cubic.c1 : ZMod 568153) ≠ 0 := by decide
theorem hpExp568153 : ¬ 568153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568163 : Nat.Prime 568163 := by norm_num
theorem hc1568163 : (K28Cubic.c1 : ZMod 568163) ≠ 0 := by decide
theorem hpExp568163 : ¬ 568163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568171 : Nat.Prime 568171 := by norm_num
theorem hc1568171 : (K28Cubic.c1 : ZMod 568171) ≠ 0 := by decide
theorem hpExp568171 : ¬ 568171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568189 : Nat.Prime 568189 := by norm_num
theorem hc1568189 : (K28Cubic.c1 : ZMod 568189) ≠ 0 := by decide
theorem hpExp568189 : ¬ 568189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568193 : Nat.Prime 568193 := by norm_num
theorem hc1568193 : (K28Cubic.c1 : ZMod 568193) ≠ 0 := by decide
theorem hpExp568193 : ¬ 568193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568201 : Nat.Prime 568201 := by norm_num
theorem hc1568201 : (K28Cubic.c1 : ZMod 568201) ≠ 0 := by decide
theorem hpExp568201 : ¬ 568201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568207 : Nat.Prime 568207 := by norm_num
theorem hc1568207 : (K28Cubic.c1 : ZMod 568207) ≠ 0 := by decide
theorem hpExp568207 : ¬ 568207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568237 : Nat.Prime 568237 := by norm_num
theorem hc1568237 : (K28Cubic.c1 : ZMod 568237) ≠ 0 := by decide
theorem hpExp568237 : ¬ 568237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568273 : Nat.Prime 568273 := by norm_num
theorem hc1568273 : (K28Cubic.c1 : ZMod 568273) ≠ 0 := by decide
theorem hpExp568273 : ¬ 568273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568279 : Nat.Prime 568279 := by norm_num
theorem hc1568279 : (K28Cubic.c1 : ZMod 568279) ≠ 0 := by decide
theorem hpExp568279 : ¬ 568279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568289 : Nat.Prime 568289 := by norm_num
theorem hc1568289 : (K28Cubic.c1 : ZMod 568289) ≠ 0 := by decide
theorem hpExp568289 : ¬ 568289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568349 : Nat.Prime 568349 := by norm_num
theorem hc1568349 : (K28Cubic.c1 : ZMod 568349) ≠ 0 := by decide
theorem hpExp568349 : ¬ 568349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568363 : Nat.Prime 568363 := by norm_num
theorem hc1568363 : (K28Cubic.c1 : ZMod 568363) ≠ 0 := by decide
theorem hpExp568363 : ¬ 568363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568367 : Nat.Prime 568367 := by norm_num
theorem hc1568367 : (K28Cubic.c1 : ZMod 568367) ≠ 0 := by decide
theorem hpExp568367 : ¬ 568367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568387 : Nat.Prime 568387 := by norm_num
theorem hc1568387 : (K28Cubic.c1 : ZMod 568387) ≠ 0 := by decide
theorem hpExp568387 : ¬ 568387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568391 : Nat.Prime 568391 := by norm_num
theorem hc1568391 : (K28Cubic.c1 : ZMod 568391) ≠ 0 := by decide
theorem hpExp568391 : ¬ 568391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568433 : Nat.Prime 568433 := by norm_num
theorem hc1568433 : (K28Cubic.c1 : ZMod 568433) ≠ 0 := by decide
theorem hpExp568433 : ¬ 568433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568439 : Nat.Prime 568439 := by norm_num
theorem hc1568439 : (K28Cubic.c1 : ZMod 568439) ≠ 0 := by decide
theorem hpExp568439 : ¬ 568439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568441 : Nat.Prime 568441 := by norm_num
theorem hc1568441 : (K28Cubic.c1 : ZMod 568441) ≠ 0 := by decide
theorem hpExp568441 : ¬ 568441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568453 : Nat.Prime 568453 := by norm_num
theorem hc1568453 : (K28Cubic.c1 : ZMod 568453) ≠ 0 := by decide
theorem hpExp568453 : ¬ 568453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568471 : Nat.Prime 568471 := by norm_num
theorem hc1568471 : (K28Cubic.c1 : ZMod 568471) ≠ 0 := by decide
theorem hpExp568471 : ¬ 568471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568481 : Nat.Prime 568481 := by norm_num
theorem hc1568481 : (K28Cubic.c1 : ZMod 568481) ≠ 0 := by decide
theorem hpExp568481 : ¬ 568481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568493 : Nat.Prime 568493 := by norm_num
theorem hc1568493 : (K28Cubic.c1 : ZMod 568493) ≠ 0 := by decide
theorem hpExp568493 : ¬ 568493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568523 : Nat.Prime 568523 := by norm_num
theorem hc1568523 : (K28Cubic.c1 : ZMod 568523) ≠ 0 := by decide
theorem hpExp568523 : ¬ 568523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block46336

/-- Raw-root certificates 46336 through 46591; original columns are stored explicitly. -/
def cert46336 : Fin 256 → RootCert := ![
  { original := ⟨46353, by norm_num⟩, p := 565189, hp := Block46336.hp565189, r := 267561, t := 304745, hrt := by decide, hc1 := Block46336.hc1565189, hpExp := Block46336.hpExp565189, ht := by decide },
  { original := ⟨46354, by norm_num⟩, p := 565207, hp := Block46336.hp565207, r := 4002, t := 526051, hrt := by decide, hc1 := Block46336.hc1565207, hpExp := Block46336.hpExp565207, ht := by decide },
  { original := ⟨46355, by norm_num⟩, p := 565241, hp := Block46336.hp565241, r := 112972, t := 539246, hrt := by decide, hc1 := Block46336.hc1565241, hpExp := Block46336.hpExp565241, ht := by decide },
  { original := ⟨46356, by norm_num⟩, p := 565259, hp := Block46336.hp565259, r := 21183, t := 253736, hrt := by decide, hc1 := Block46336.hc1565259, hpExp := Block46336.hpExp565259, ht := by decide },
  { original := ⟨46357, by norm_num⟩, p := 565259, hp := Block46336.hp565259, r := 405394, t := 441557, hrt := by decide, hc1 := Block46336.hc1565259, hpExp := Block46336.hpExp565259, ht := by decide },
  { original := ⟨46358, by norm_num⟩, p := 565259, hp := Block46336.hp565259, r := 552604, t := 435225, hrt := by decide, hc1 := Block46336.hc1565259, hpExp := Block46336.hpExp565259, ht := by decide },
  { original := ⟨46359, by norm_num⟩, p := 565283, hp := Block46336.hp565283, r := 72212, t := 395967, hrt := by decide, hc1 := Block46336.hc1565283, hpExp := Block46336.hpExp565283, ht := by decide },
  { original := ⟨46360, by norm_num⟩, p := 565289, hp := Block46336.hp565289, r := 17097, t := 494809, hrt := by decide, hc1 := Block46336.hc1565289, hpExp := Block46336.hpExp565289, ht := by decide },
  { original := ⟨46361, by norm_num⟩, p := 565333, hp := Block46336.hp565333, r := 235502, t := 409607, hrt := by decide, hc1 := Block46336.hc1565333, hpExp := Block46336.hpExp565333, ht := by decide },
  { original := ⟨46362, by norm_num⟩, p := 565337, hp := Block46336.hp565337, r := 325575, t := 10307, hrt := by decide, hc1 := Block46336.hc1565337, hpExp := Block46336.hpExp565337, ht := by decide },
  { original := ⟨46363, by norm_num⟩, p := 565343, hp := Block46336.hp565343, r := 290152, t := 524345, hrt := by decide, hc1 := Block46336.hc1565343, hpExp := Block46336.hpExp565343, ht := by decide },
  { original := ⟨46364, by norm_num⟩, p := 565361, hp := Block46336.hp565361, r := 53778, t := 201950, hrt := by decide, hc1 := Block46336.hc1565361, hpExp := Block46336.hpExp565361, ht := by decide },
  { original := ⟨46365, by norm_num⟩, p := 565379, hp := Block46336.hp565379, r := 374371, t := 248777, hrt := by decide, hc1 := Block46336.hc1565379, hpExp := Block46336.hpExp565379, ht := by decide },
  { original := ⟨46366, by norm_num⟩, p := 565393, hp := Block46336.hp565393, r := 518011, t := 452426, hrt := by decide, hc1 := Block46336.hc1565393, hpExp := Block46336.hpExp565393, ht := by decide },
  { original := ⟨46367, by norm_num⟩, p := 565427, hp := Block46336.hp565427, r := 57491, t := 62502, hrt := by decide, hc1 := Block46336.hc1565427, hpExp := Block46336.hpExp565427, ht := by decide },
  { original := ⟨46368, by norm_num⟩, p := 565429, hp := Block46336.hp565429, r := 316709, t := 208534, hrt := by decide, hc1 := Block46336.hc1565429, hpExp := Block46336.hpExp565429, ht := by decide },
  { original := ⟨46369, by norm_num⟩, p := 565441, hp := Block46336.hp565441, r := 468299, t := 517768, hrt := by decide, hc1 := Block46336.hc1565441, hpExp := Block46336.hpExp565441, ht := by decide },
  { original := ⟨46370, by norm_num⟩, p := 565511, hp := Block46336.hp565511, r := 179708, t := 497550, hrt := by decide, hc1 := Block46336.hc1565511, hpExp := Block46336.hpExp565511, ht := by decide },
  { original := ⟨46371, by norm_num⟩, p := 565517, hp := Block46336.hp565517, r := 449383, t := 520102, hrt := by decide, hc1 := Block46336.hc1565517, hpExp := Block46336.hpExp565517, ht := by decide },
  { original := ⟨46372, by norm_num⟩, p := 565559, hp := Block46336.hp565559, r := 434671, t := 163813, hrt := by decide, hc1 := Block46336.hc1565559, hpExp := Block46336.hpExp565559, ht := by decide },
  { original := ⟨46373, by norm_num⟩, p := 565567, hp := Block46336.hp565567, r := 47742, t := 33992, hrt := by decide, hc1 := Block46336.hc1565567, hpExp := Block46336.hpExp565567, ht := by decide },
  { original := ⟨46374, by norm_num⟩, p := 565583, hp := Block46336.hp565583, r := 341133, t := 418470, hrt := by decide, hc1 := Block46336.hc1565583, hpExp := Block46336.hpExp565583, ht := by decide },
  { original := ⟨46375, by norm_num⟩, p := 565589, hp := Block46336.hp565589, r := 19108, t := 264298, hrt := by decide, hc1 := Block46336.hc1565589, hpExp := Block46336.hpExp565589, ht := by decide },
  { original := ⟨46376, by norm_num⟩, p := 565589, hp := Block46336.hp565589, r := 87330, t := 58702, hrt := by decide, hc1 := Block46336.hc1565589, hpExp := Block46336.hpExp565589, ht := by decide },
  { original := ⟨46377, by norm_num⟩, p := 565589, hp := Block46336.hp565589, r := 441736, t := 242589, hrt := by decide, hc1 := Block46336.hc1565589, hpExp := Block46336.hpExp565589, ht := by decide },
  { original := ⟨46378, by norm_num⟩, p := 565597, hp := Block46336.hp565597, r := 111715, t := 308434, hrt := by decide, hc1 := Block46336.hc1565597, hpExp := Block46336.hpExp565597, ht := by decide },
  { original := ⟨46379, by norm_num⟩, p := 565597, hp := Block46336.hp565597, r := 357601, t := 458135, hrt := by decide, hc1 := Block46336.hc1565597, hpExp := Block46336.hpExp565597, ht := by decide },
  { original := ⟨46380, by norm_num⟩, p := 565597, hp := Block46336.hp565597, r := 382842, t := 364625, hrt := by decide, hc1 := Block46336.hc1565597, hpExp := Block46336.hpExp565597, ht := by decide },
  { original := ⟨46381, by norm_num⟩, p := 565603, hp := Block46336.hp565603, r := 466261, t := 371502, hrt := by decide, hc1 := Block46336.hc1565603, hpExp := Block46336.hpExp565603, ht := by decide },
  { original := ⟨46382, by norm_num⟩, p := 565613, hp := Block46336.hp565613, r := 204683, t := 434065, hrt := by decide, hc1 := Block46336.hc1565613, hpExp := Block46336.hpExp565613, ht := by decide },
  { original := ⟨46383, by norm_num⟩, p := 565637, hp := Block46336.hp565637, r := 934, t := 75910, hrt := by decide, hc1 := Block46336.hc1565637, hpExp := Block46336.hpExp565637, ht := by decide },
  { original := ⟨46384, by norm_num⟩, p := 565651, hp := Block46336.hp565651, r := 263991, t := 379860, hrt := by decide, hc1 := Block46336.hc1565651, hpExp := Block46336.hpExp565651, ht := by decide },
  { original := ⟨46385, by norm_num⟩, p := 565661, hp := Block46336.hp565661, r := 172215, t := 314547, hrt := by decide, hc1 := Block46336.hc1565661, hpExp := Block46336.hpExp565661, ht := by decide },
  { original := ⟨46386, by norm_num⟩, p := 565661, hp := Block46336.hp565661, r := 364075, t := 456769, hrt := by decide, hc1 := Block46336.hc1565661, hpExp := Block46336.hpExp565661, ht := by decide },
  { original := ⟨46387, by norm_num⟩, p := 565661, hp := Block46336.hp565661, r := 427235, t := 360006, hrt := by decide, hc1 := Block46336.hc1565661, hpExp := Block46336.hpExp565661, ht := by decide },
  { original := ⟨46388, by norm_num⟩, p := 565667, hp := Block46336.hp565667, r := 302339, t := 386341, hrt := by decide, hc1 := Block46336.hc1565667, hpExp := Block46336.hpExp565667, ht := by decide },
  { original := ⟨46389, by norm_num⟩, p := 565723, hp := Block46336.hp565723, r := 290976, t := 37503, hrt := by decide, hc1 := Block46336.hc1565723, hpExp := Block46336.hpExp565723, ht := by decide },
  { original := ⟨46390, by norm_num⟩, p := 565727, hp := Block46336.hp565727, r := 110793, t := 165567, hrt := by decide, hc1 := Block46336.hc1565727, hpExp := Block46336.hpExp565727, ht := by decide },
  { original := ⟨46391, by norm_num⟩, p := 565769, hp := Block46336.hp565769, r := 386893, t := 340240, hrt := by decide, hc1 := Block46336.hc1565769, hpExp := Block46336.hpExp565769, ht := by decide },
  { original := ⟨46392, by norm_num⟩, p := 565771, hp := Block46336.hp565771, r := 325366, t := 511752, hrt := by decide, hc1 := Block46336.hc1565771, hpExp := Block46336.hpExp565771, ht := by decide },
  { original := ⟨46393, by norm_num⟩, p := 565787, hp := Block46336.hp565787, r := 54703, t := 295702, hrt := by decide, hc1 := Block46336.hc1565787, hpExp := Block46336.hpExp565787, ht := by decide },
  { original := ⟨46394, by norm_num⟩, p := 565793, hp := Block46336.hp565793, r := 255654, t := 267191, hrt := by decide, hc1 := Block46336.hc1565793, hpExp := Block46336.hpExp565793, ht := by decide },
  { original := ⟨46395, by norm_num⟩, p := 565849, hp := Block46336.hp565849, r := 310721, t := 82638, hrt := by decide, hc1 := Block46336.hc1565849, hpExp := Block46336.hpExp565849, ht := by decide },
  { original := ⟨46396, by norm_num⟩, p := 565867, hp := Block46336.hp565867, r := 314389, t := 251424, hrt := by decide, hc1 := Block46336.hc1565867, hpExp := Block46336.hpExp565867, ht := by decide },
  { original := ⟨46397, by norm_num⟩, p := 565889, hp := Block46336.hp565889, r := 58474, t := 10155, hrt := by decide, hc1 := Block46336.hc1565889, hpExp := Block46336.hpExp565889, ht := by decide },
  { original := ⟨46398, by norm_num⟩, p := 565919, hp := Block46336.hp565919, r := 452946, t := 157180, hrt := by decide, hc1 := Block46336.hc1565919, hpExp := Block46336.hpExp565919, ht := by decide },
  { original := ⟨46399, by norm_num⟩, p := 565937, hp := Block46336.hp565937, r := 552858, t := 160294, hrt := by decide, hc1 := Block46336.hc1565937, hpExp := Block46336.hpExp565937, ht := by decide },
  { original := ⟨46400, by norm_num⟩, p := 565973, hp := Block46336.hp565973, r := 486916, t := 184334, hrt := by decide, hc1 := Block46336.hc1565973, hpExp := Block46336.hpExp565973, ht := by decide },
  { original := ⟨46401, by norm_num⟩, p := 565979, hp := Block46336.hp565979, r := 293145, t := 61659, hrt := by decide, hc1 := Block46336.hc1565979, hpExp := Block46336.hpExp565979, ht := by decide },
  { original := ⟨46402, by norm_num⟩, p := 565997, hp := Block46336.hp565997, r := 107133, t := 170415, hrt := by decide, hc1 := Block46336.hc1565997, hpExp := Block46336.hpExp565997, ht := by decide },
  { original := ⟨46403, by norm_num⟩, p := 565997, hp := Block46336.hp565997, r := 143636, t := 545744, hrt := by decide, hc1 := Block46336.hc1565997, hpExp := Block46336.hpExp565997, ht := by decide },
  { original := ⟨46404, by norm_num⟩, p := 565997, hp := Block46336.hp565997, r := 260545, t := 415835, hrt := by decide, hc1 := Block46336.hc1565997, hpExp := Block46336.hpExp565997, ht := by decide },
  { original := ⟨46405, by norm_num⟩, p := 566023, hp := Block46336.hp566023, r := 289615, t := 406162, hrt := by decide, hc1 := Block46336.hc1566023, hpExp := Block46336.hpExp566023, ht := by decide },
  { original := ⟨46406, by norm_num⟩, p := 566057, hp := Block46336.hp566057, r := 33423, t := 63553, hrt := by decide, hc1 := Block46336.hc1566057, hpExp := Block46336.hpExp566057, ht := by decide },
  { original := ⟨46407, by norm_num⟩, p := 566089, hp := Block46336.hp566089, r := 131977, t := 422529, hrt := by decide, hc1 := Block46336.hc1566089, hpExp := Block46336.hpExp566089, ht := by decide },
  { original := ⟨46408, by norm_num⟩, p := 566089, hp := Block46336.hp566089, r := 369883, t := 402505, hrt := by decide, hc1 := Block46336.hc1566089, hpExp := Block46336.hpExp566089, ht := by decide },
  { original := ⟨46409, by norm_num⟩, p := 566089, hp := Block46336.hp566089, r := 423559, t := 307144, hrt := by decide, hc1 := Block46336.hc1566089, hpExp := Block46336.hpExp566089, ht := by decide },
  { original := ⟨46410, by norm_num⟩, p := 566101, hp := Block46336.hp566101, r := 339229, t := 541563, hrt := by decide, hc1 := Block46336.hc1566101, hpExp := Block46336.hpExp566101, ht := by decide },
  { original := ⟨46411, by norm_num⟩, p := 566107, hp := Block46336.hp566107, r := 336165, t := 290222, hrt := by decide, hc1 := Block46336.hc1566107, hpExp := Block46336.hpExp566107, ht := by decide },
  { original := ⟨46412, by norm_num⟩, p := 566107, hp := Block46336.hp566107, r := 457141, t := 323116, hrt := by decide, hc1 := Block46336.hc1566107, hpExp := Block46336.hpExp566107, ht := by decide },
  { original := ⟨46413, by norm_num⟩, p := 566107, hp := Block46336.hp566107, r := 501122, t := 518876, hrt := by decide, hc1 := Block46336.hc1566107, hpExp := Block46336.hpExp566107, ht := by decide },
  { original := ⟨46414, by norm_num⟩, p := 566149, hp := Block46336.hp566149, r := 448623, t := 363237, hrt := by decide, hc1 := Block46336.hc1566149, hpExp := Block46336.hpExp566149, ht := by decide },
  { original := ⟨46415, by norm_num⟩, p := 566161, hp := Block46336.hp566161, r := 259874, t := 409030, hrt := by decide, hc1 := Block46336.hc1566161, hpExp := Block46336.hpExp566161, ht := by decide },
  { original := ⟨46416, by norm_num⟩, p := 566179, hp := Block46336.hp566179, r := 82013, t := 14476, hrt := by decide, hc1 := Block46336.hc1566179, hpExp := Block46336.hpExp566179, ht := by decide },
  { original := ⟨46417, by norm_num⟩, p := 566183, hp := Block46336.hp566183, r := 501085, t := 46454, hrt := by decide, hc1 := Block46336.hc1566183, hpExp := Block46336.hpExp566183, ht := by decide },
  { original := ⟨46418, by norm_num⟩, p := 566233, hp := Block46336.hp566233, r := 397526, t := 243940, hrt := by decide, hc1 := Block46336.hc1566233, hpExp := Block46336.hpExp566233, ht := by decide },
  { original := ⟨46419, by norm_num⟩, p := 566273, hp := Block46336.hp566273, r := 565294, t := 187684, hrt := by decide, hc1 := Block46336.hc1566273, hpExp := Block46336.hpExp566273, ht := by decide },
  { original := ⟨46420, by norm_num⟩, p := 566387, hp := Block46336.hp566387, r := 474297, t := 524942, hrt := by decide, hc1 := Block46336.hc1566387, hpExp := Block46336.hpExp566387, ht := by decide },
  { original := ⟨46421, by norm_num⟩, p := 566393, hp := Block46336.hp566393, r := 540405, t := 350872, hrt := by decide, hc1 := Block46336.hc1566393, hpExp := Block46336.hpExp566393, ht := by decide },
  { original := ⟨46422, by norm_num⟩, p := 566413, hp := Block46336.hp566413, r := 455516, t := 208364, hrt := by decide, hc1 := Block46336.hc1566413, hpExp := Block46336.hpExp566413, ht := by decide },
  { original := ⟨46423, by norm_num⟩, p := 566417, hp := Block46336.hp566417, r := 91703, t := 43879, hrt := by decide, hc1 := Block46336.hc1566417, hpExp := Block46336.hpExp566417, ht := by decide },
  { original := ⟨46424, by norm_num⟩, p := 566429, hp := Block46336.hp566429, r := 466544, t := 310938, hrt := by decide, hc1 := Block46336.hc1566429, hpExp := Block46336.hpExp566429, ht := by decide },
  { original := ⟨46425, by norm_num⟩, p := 566429, hp := Block46336.hp566429, r := 529899, t := 361866, hrt := by decide, hc1 := Block46336.hc1566429, hpExp := Block46336.hpExp566429, ht := by decide },
  { original := ⟨46426, by norm_num⟩, p := 566429, hp := Block46336.hp566429, r := 532772, t := 460054, hrt := by decide, hc1 := Block46336.hc1566429, hpExp := Block46336.hpExp566429, ht := by decide },
  { original := ⟨46427, by norm_num⟩, p := 566431, hp := Block46336.hp566431, r := 132195, t := 542263, hrt := by decide, hc1 := Block46336.hc1566431, hpExp := Block46336.hpExp566431, ht := by decide },
  { original := ⟨46428, by norm_num⟩, p := 566431, hp := Block46336.hp566431, r := 189379, t := 504757, hrt := by decide, hc1 := Block46336.hc1566431, hpExp := Block46336.hpExp566431, ht := by decide },
  { original := ⟨46429, by norm_num⟩, p := 566431, hp := Block46336.hp566431, r := 561888, t := 85842, hrt := by decide, hc1 := Block46336.hc1566431, hpExp := Block46336.hpExp566431, ht := by decide },
  { original := ⟨46430, by norm_num⟩, p := 566453, hp := Block46336.hp566453, r := 408362, t := 404954, hrt := by decide, hc1 := Block46336.hc1566453, hpExp := Block46336.hpExp566453, ht := by decide },
  { original := ⟨46431, by norm_num⟩, p := 566521, hp := Block46336.hp566521, r := 13336, t := 460759, hrt := by decide, hc1 := Block46336.hc1566521, hpExp := Block46336.hpExp566521, ht := by decide },
  { original := ⟨46432, by norm_num⟩, p := 566521, hp := Block46336.hp566521, r := 185102, t := 481492, hrt := by decide, hc1 := Block46336.hc1566521, hpExp := Block46336.hpExp566521, ht := by decide },
  { original := ⟨46433, by norm_num⟩, p := 566521, hp := Block46336.hp566521, r := 360091, t := 190791, hrt := by decide, hc1 := Block46336.hc1566521, hpExp := Block46336.hpExp566521, ht := by decide },
  { original := ⟨46434, by norm_num⟩, p := 566537, hp := Block46336.hp566537, r := 529044, t := 111395, hrt := by decide, hc1 := Block46336.hc1566537, hpExp := Block46336.hpExp566537, ht := by decide },
  { original := ⟨46435, by norm_num⟩, p := 566539, hp := Block46336.hp566539, r := 292424, t := 148495, hrt := by decide, hc1 := Block46336.hc1566539, hpExp := Block46336.hpExp566539, ht := by decide },
  { original := ⟨46436, by norm_num⟩, p := 566539, hp := Block46336.hp566539, r := 332124, t := 348604, hrt := by decide, hc1 := Block46336.hc1566539, hpExp := Block46336.hpExp566539, ht := by decide },
  { original := ⟨46437, by norm_num⟩, p := 566539, hp := Block46336.hp566539, r := 462727, t := 69440, hrt := by decide, hc1 := Block46336.hc1566539, hpExp := Block46336.hpExp566539, ht := by decide },
  { original := ⟨46438, by norm_num⟩, p := 566543, hp := Block46336.hp566543, r := 196338, t := 290783, hrt := by decide, hc1 := Block46336.hc1566543, hpExp := Block46336.hpExp566543, ht := by decide },
  { original := ⟨46439, by norm_num⟩, p := 566549, hp := Block46336.hp566549, r := 68987, t := 270871, hrt := by decide, hc1 := Block46336.hc1566549, hpExp := Block46336.hpExp566549, ht := by decide },
  { original := ⟨46440, by norm_num⟩, p := 566551, hp := Block46336.hp566551, r := 133812, t := 74044, hrt := by decide, hc1 := Block46336.hc1566551, hpExp := Block46336.hpExp566551, ht := by decide },
  { original := ⟨46441, by norm_num⟩, p := 566557, hp := Block46336.hp566557, r := 233780, t := 140758, hrt := by decide, hc1 := Block46336.hc1566557, hpExp := Block46336.hpExp566557, ht := by decide },
  { original := ⟨46442, by norm_num⟩, p := 566567, hp := Block46336.hp566567, r := 64105, t := 378323, hrt := by decide, hc1 := Block46336.hc1566567, hpExp := Block46336.hpExp566567, ht := by decide },
  { original := ⟨46443, by norm_num⟩, p := 566617, hp := Block46336.hp566617, r := 34680, t := 545889, hrt := by decide, hc1 := Block46336.hc1566617, hpExp := Block46336.hpExp566617, ht := by decide },
  { original := ⟨46444, by norm_num⟩, p := 566617, hp := Block46336.hp566617, r := 182340, t := 355537, hrt := by decide, hc1 := Block46336.hc1566617, hpExp := Block46336.hpExp566617, ht := by decide },
  { original := ⟨46445, by norm_num⟩, p := 566617, hp := Block46336.hp566617, r := 460361, t := 231808, hrt := by decide, hc1 := Block46336.hc1566617, hpExp := Block46336.hpExp566617, ht := by decide },
  { original := ⟨46446, by norm_num⟩, p := 566633, hp := Block46336.hp566633, r := 151706, t := 285577, hrt := by decide, hc1 := Block46336.hc1566633, hpExp := Block46336.hpExp566633, ht := by decide },
  { original := ⟨46447, by norm_num⟩, p := 566633, hp := Block46336.hp566633, r := 181458, t := 453992, hrt := by decide, hc1 := Block46336.hc1566633, hpExp := Block46336.hpExp566633, ht := by decide },
  { original := ⟨46448, by norm_num⟩, p := 566633, hp := Block46336.hp566633, r := 497853, t := 393697, hrt := by decide, hc1 := Block46336.hc1566633, hpExp := Block46336.hpExp566633, ht := by decide },
  { original := ⟨46449, by norm_num⟩, p := 566653, hp := Block46336.hp566653, r := 460472, t := 120449, hrt := by decide, hc1 := Block46336.hc1566653, hpExp := Block46336.hpExp566653, ht := by decide },
  { original := ⟨46450, by norm_num⟩, p := 566677, hp := Block46336.hp566677, r := 21870, t := 338689, hrt := by decide, hc1 := Block46336.hc1566677, hpExp := Block46336.hpExp566677, ht := by decide },
  { original := ⟨46451, by norm_num⟩, p := 566681, hp := Block46336.hp566681, r := 27039, t := 379629, hrt := by decide, hc1 := Block46336.hc1566681, hpExp := Block46336.hpExp566681, ht := by decide },
  { original := ⟨46452, by norm_num⟩, p := 566681, hp := Block46336.hp566681, r := 242603, t := 529006, hrt := by decide, hc1 := Block46336.hc1566681, hpExp := Block46336.hpExp566681, ht := by decide },
  { original := ⟨46453, by norm_num⟩, p := 566681, hp := Block46336.hp566681, r := 363123, t := 224727, hrt := by decide, hc1 := Block46336.hc1566681, hpExp := Block46336.hpExp566681, ht := by decide },
  { original := ⟨46454, by norm_num⟩, p := 566693, hp := Block46336.hp566693, r := 71112, t := 250995, hrt := by decide, hc1 := Block46336.hc1566693, hpExp := Block46336.hpExp566693, ht := by decide },
  { original := ⟨46455, by norm_num⟩, p := 566701, hp := Block46336.hp566701, r := 289875, t := 521434, hrt := by decide, hc1 := Block46336.hc1566701, hpExp := Block46336.hpExp566701, ht := by decide },
  { original := ⟨46456, by norm_num⟩, p := 566707, hp := Block46336.hp566707, r := 187841, t := 232848, hrt := by decide, hc1 := Block46336.hc1566707, hpExp := Block46336.hpExp566707, ht := by decide },
  { original := ⟨46457, by norm_num⟩, p := 566707, hp := Block46336.hp566707, r := 308797, t := 275999, hrt := by decide, hc1 := Block46336.hc1566707, hpExp := Block46336.hpExp566707, ht := by decide },
  { original := ⟨46458, by norm_num⟩, p := 566707, hp := Block46336.hp566707, r := 493976, t := 57860, hrt := by decide, hc1 := Block46336.hc1566707, hpExp := Block46336.hpExp566707, ht := by decide },
  { original := ⟨46459, by norm_num⟩, p := 566717, hp := Block46336.hp566717, r := 491528, t := 83882, hrt := by decide, hc1 := Block46336.hc1566717, hpExp := Block46336.hpExp566717, ht := by decide },
  { original := ⟨46460, by norm_num⟩, p := 566719, hp := Block46336.hp566719, r := 62876, t := 427089, hrt := by decide, hc1 := Block46336.hc1566719, hpExp := Block46336.hpExp566719, ht := by decide },
  { original := ⟨46461, by norm_num⟩, p := 566719, hp := Block46336.hp566719, r := 102755, t := 282607, hrt := by decide, hc1 := Block46336.hc1566719, hpExp := Block46336.hpExp566719, ht := by decide },
  { original := ⟨46462, by norm_num⟩, p := 566719, hp := Block46336.hp566719, r := 305919, t := 423742, hrt := by decide, hc1 := Block46336.hc1566719, hpExp := Block46336.hpExp566719, ht := by decide },
  { original := ⟨46463, by norm_num⟩, p := 566723, hp := Block46336.hp566723, r := 44286, t := 220348, hrt := by decide, hc1 := Block46336.hc1566723, hpExp := Block46336.hpExp566723, ht := by decide },
  { original := ⟨46464, by norm_num⟩, p := 566737, hp := Block46336.hp566737, r := 494415, t := 125250, hrt := by decide, hc1 := Block46336.hc1566737, hpExp := Block46336.hpExp566737, ht := by decide },
  { original := ⟨46465, by norm_num⟩, p := 566767, hp := Block46336.hp566767, r := 127034, t := 485564, hrt := by decide, hc1 := Block46336.hc1566767, hpExp := Block46336.hpExp566767, ht := by decide },
  { original := ⟨46466, by norm_num⟩, p := 566767, hp := Block46336.hp566767, r := 133211, t := 163041, hrt := by decide, hc1 := Block46336.hc1566767, hpExp := Block46336.hpExp566767, ht := by decide },
  { original := ⟨46467, by norm_num⟩, p := 566767, hp := Block46336.hp566767, r := 302032, t := 484929, hrt := by decide, hc1 := Block46336.hc1566767, hpExp := Block46336.hpExp566767, ht := by decide },
  { original := ⟨46468, by norm_num⟩, p := 566791, hp := Block46336.hp566791, r := 284086, t := 208398, hrt := by decide, hc1 := Block46336.hc1566791, hpExp := Block46336.hpExp566791, ht := by decide },
  { original := ⟨46469, by norm_num⟩, p := 566821, hp := Block46336.hp566821, r := 147533, t := 256645, hrt := by decide, hc1 := Block46336.hc1566821, hpExp := Block46336.hpExp566821, ht := by decide },
  { original := ⟨46470, by norm_num⟩, p := 566821, hp := Block46336.hp566821, r := 385253, t := 288696, hrt := by decide, hc1 := Block46336.hc1566821, hpExp := Block46336.hpExp566821, ht := by decide },
  { original := ⟨46471, by norm_num⟩, p := 566821, hp := Block46336.hp566821, r := 415067, t := 21480, hrt := by decide, hc1 := Block46336.hc1566821, hpExp := Block46336.hpExp566821, ht := by decide },
  { original := ⟨46472, by norm_num⟩, p := 566833, hp := Block46336.hp566833, r := 527360, t := 186613, hrt := by decide, hc1 := Block46336.hc1566833, hpExp := Block46336.hpExp566833, ht := by decide },
  { original := ⟨46473, by norm_num⟩, p := 566851, hp := Block46336.hp566851, r := 146714, t := 117, hrt := by decide, hc1 := Block46336.hc1566851, hpExp := Block46336.hpExp566851, ht := by decide },
  { original := ⟨46474, by norm_num⟩, p := 566857, hp := Block46336.hp566857, r := 194994, t := 465581, hrt := by decide, hc1 := Block46336.hc1566857, hpExp := Block46336.hpExp566857, ht := by decide },
  { original := ⟨46475, by norm_num⟩, p := 566857, hp := Block46336.hp566857, r := 206768, t := 225232, hrt := by decide, hc1 := Block46336.hc1566857, hpExp := Block46336.hpExp566857, ht := by decide },
  { original := ⟨46476, by norm_num⟩, p := 566857, hp := Block46336.hp566857, r := 464115, t := 442901, hrt := by decide, hc1 := Block46336.hc1566857, hpExp := Block46336.hpExp566857, ht := by decide },
  { original := ⟨46477, by norm_num⟩, p := 566879, hp := Block46336.hp566879, r := 158807, t := 472250, hrt := by decide, hc1 := Block46336.hc1566879, hpExp := Block46336.hpExp566879, ht := by decide },
  { original := ⟨46478, by norm_num⟩, p := 566911, hp := Block46336.hp566911, r := 309156, t := 39734, hrt := by decide, hc1 := Block46336.hc1566911, hpExp := Block46336.hpExp566911, ht := by decide },
  { original := ⟨46479, by norm_num⟩, p := 566939, hp := Block46336.hp566939, r := 463940, t := 201998, hrt := by decide, hc1 := Block46336.hc1566939, hpExp := Block46336.hpExp566939, ht := by decide },
  { original := ⟨46480, by norm_num⟩, p := 566963, hp := Block46336.hp566963, r := 38534, t := 116074, hrt := by decide, hc1 := Block46336.hc1566963, hpExp := Block46336.hpExp566963, ht := by decide },
  { original := ⟨46481, by norm_num⟩, p := 566987, hp := Block46336.hp566987, r := 270545, t := 158713, hrt := by decide, hc1 := Block46336.hc1566987, hpExp := Block46336.hpExp566987, ht := by decide },
  { original := ⟨46482, by norm_num⟩, p := 566999, hp := Block46336.hp566999, r := 93566, t := 243588, hrt := by decide, hc1 := Block46336.hc1566999, hpExp := Block46336.hpExp566999, ht := by decide },
  { original := ⟨46483, by norm_num⟩, p := 567011, hp := Block46336.hp567011, r := 147785, t := 312178, hrt := by decide, hc1 := Block46336.hc1567011, hpExp := Block46336.hpExp567011, ht := by decide },
  { original := ⟨46484, by norm_num⟩, p := 567013, hp := Block46336.hp567013, r := 318651, t := 169252, hrt := by decide, hc1 := Block46336.hc1567013, hpExp := Block46336.hpExp567013, ht := by decide },
  { original := ⟨46485, by norm_num⟩, p := 567031, hp := Block46336.hp567031, r := 181685, t := 38601, hrt := by decide, hc1 := Block46336.hc1567031, hpExp := Block46336.hpExp567031, ht := by decide },
  { original := ⟨46486, by norm_num⟩, p := 567031, hp := Block46336.hp567031, r := 213709, t := 105065, hrt := by decide, hc1 := Block46336.hc1567031, hpExp := Block46336.hpExp567031, ht := by decide },
  { original := ⟨46487, by norm_num⟩, p := 567031, hp := Block46336.hp567031, r := 377448, t := 423365, hrt := by decide, hc1 := Block46336.hc1567031, hpExp := Block46336.hpExp567031, ht := by decide },
  { original := ⟨46488, by norm_num⟩, p := 567053, hp := Block46336.hp567053, r := 71323, t := 383584, hrt := by decide, hc1 := Block46336.hc1567053, hpExp := Block46336.hpExp567053, ht := by decide },
  { original := ⟨46489, by norm_num⟩, p := 567053, hp := Block46336.hp567053, r := 104163, t := 329976, hrt := by decide, hc1 := Block46336.hc1567053, hpExp := Block46336.hpExp567053, ht := by decide },
  { original := ⟨46490, by norm_num⟩, p := 567053, hp := Block46336.hp567053, r := 360259, t := 420546, hrt := by decide, hc1 := Block46336.hc1567053, hpExp := Block46336.hpExp567053, ht := by decide },
  { original := ⟨46491, by norm_num⟩, p := 567059, hp := Block46336.hp567059, r := 19463, t := 566560, hrt := by decide, hc1 := Block46336.hc1567059, hpExp := Block46336.hpExp567059, ht := by decide },
  { original := ⟨46492, by norm_num⟩, p := 567059, hp := Block46336.hp567059, r := 242789, t := 205672, hrt := by decide, hc1 := Block46336.hc1567059, hpExp := Block46336.hpExp567059, ht := by decide },
  { original := ⟨46493, by norm_num⟩, p := 567059, hp := Block46336.hp567059, r := 407551, t := 361886, hrt := by decide, hc1 := Block46336.hc1567059, hpExp := Block46336.hpExp567059, ht := by decide },
  { original := ⟨46494, by norm_num⟩, p := 567067, hp := Block46336.hp567067, r := 85149, t := 346266, hrt := by decide, hc1 := Block46336.hc1567067, hpExp := Block46336.hpExp567067, ht := by decide },
  { original := ⟨46495, by norm_num⟩, p := 567067, hp := Block46336.hp567067, r := 190385, t := 341329, hrt := by decide, hc1 := Block46336.hc1567067, hpExp := Block46336.hpExp567067, ht := by decide },
  { original := ⟨46496, by norm_num⟩, p := 567067, hp := Block46336.hp567067, r := 228310, t := 446539, hrt := by decide, hc1 := Block46336.hc1567067, hpExp := Block46336.hpExp567067, ht := by decide },
  { original := ⟨46497, by norm_num⟩, p := 567097, hp := Block46336.hp567097, r := 241192, t := 259784, hrt := by decide, hc1 := Block46336.hc1567097, hpExp := Block46336.hpExp567097, ht := by decide },
  { original := ⟨46498, by norm_num⟩, p := 567101, hp := Block46336.hp567101, r := 85773, t := 132505, hrt := by decide, hc1 := Block46336.hc1567101, hpExp := Block46336.hpExp567101, ht := by decide },
  { original := ⟨46499, by norm_num⟩, p := 567107, hp := Block46336.hp567107, r := 170588, t := 539577, hrt := by decide, hc1 := Block46336.hc1567107, hpExp := Block46336.hpExp567107, ht := by decide },
  { original := ⟨46500, by norm_num⟩, p := 567121, hp := Block46336.hp567121, r := 362829, t := 88378, hrt := by decide, hc1 := Block46336.hc1567121, hpExp := Block46336.hpExp567121, ht := by decide },
  { original := ⟨46501, by norm_num⟩, p := 567143, hp := Block46336.hp567143, r := 234599, t := 324985, hrt := by decide, hc1 := Block46336.hc1567143, hpExp := Block46336.hpExp567143, ht := by decide },
  { original := ⟨46502, by norm_num⟩, p := 567143, hp := Block46336.hp567143, r := 429046, t := 184422, hrt := by decide, hc1 := Block46336.hc1567143, hpExp := Block46336.hpExp567143, ht := by decide },
  { original := ⟨46503, by norm_num⟩, p := 567143, hp := Block46336.hp567143, r := 459544, t := 57736, hrt := by decide, hc1 := Block46336.hc1567143, hpExp := Block46336.hpExp567143, ht := by decide },
  { original := ⟨46504, by norm_num⟩, p := 567179, hp := Block46336.hp567179, r := 226856, t := 86611, hrt := by decide, hc1 := Block46336.hc1567179, hpExp := Block46336.hpExp567179, ht := by decide },
  { original := ⟨46505, by norm_num⟩, p := 567179, hp := Block46336.hp567179, r := 361076, t := 89695, hrt := by decide, hc1 := Block46336.hc1567179, hpExp := Block46336.hpExp567179, ht := by decide },
  { original := ⟨46506, by norm_num⟩, p := 567179, hp := Block46336.hp567179, r := 379509, t := 390873, hrt := by decide, hc1 := Block46336.hc1567179, hpExp := Block46336.hpExp567179, ht := by decide },
  { original := ⟨46507, by norm_num⟩, p := 567187, hp := Block46336.hp567187, r := 115940, t := 255858, hrt := by decide, hc1 := Block46336.hc1567187, hpExp := Block46336.hpExp567187, ht := by decide },
  { original := ⟨46508, by norm_num⟩, p := 567187, hp := Block46336.hp567187, r := 246614, t := 521395, hrt := by decide, hc1 := Block46336.hc1567187, hpExp := Block46336.hpExp567187, ht := by decide },
  { original := ⟨46509, by norm_num⟩, p := 567187, hp := Block46336.hp567187, r := 285534, t := 357121, hrt := by decide, hc1 := Block46336.hc1567187, hpExp := Block46336.hpExp567187, ht := by decide },
  { original := ⟨46510, by norm_num⟩, p := 567257, hp := Block46336.hp567257, r := 7941, t := 34275, hrt := by decide, hc1 := Block46336.hc1567257, hpExp := Block46336.hpExp567257, ht := by decide },
  { original := ⟨46511, by norm_num⟩, p := 567263, hp := Block46336.hp567263, r := 534696, t := 289039, hrt := by decide, hc1 := Block46336.hc1567263, hpExp := Block46336.hpExp567263, ht := by decide },
  { original := ⟨46512, by norm_num⟩, p := 567319, hp := Block46336.hp567319, r := 251758, t := 525180, hrt := by decide, hc1 := Block46336.hc1567319, hpExp := Block46336.hpExp567319, ht := by decide },
  { original := ⟨46513, by norm_num⟩, p := 567377, hp := Block46336.hp567377, r := 92766, t := 145772, hrt := by decide, hc1 := Block46336.hc1567377, hpExp := Block46336.hpExp567377, ht := by decide },
  { original := ⟨46514, by norm_num⟩, p := 567383, hp := Block46336.hp567383, r := 71485, t := 192144, hrt := by decide, hc1 := Block46336.hc1567383, hpExp := Block46336.hpExp567383, ht := by decide },
  { original := ⟨46515, by norm_num⟩, p := 567383, hp := Block46336.hp567383, r := 342291, t := 485748, hrt := by decide, hc1 := Block46336.hc1567383, hpExp := Block46336.hpExp567383, ht := by decide },
  { original := ⟨46516, by norm_num⟩, p := 567383, hp := Block46336.hp567383, r := 410219, t := 456874, hrt := by decide, hc1 := Block46336.hc1567383, hpExp := Block46336.hpExp567383, ht := by decide },
  { original := ⟨46517, by norm_num⟩, p := 567401, hp := Block46336.hp567401, r := 139437, t := 525138, hrt := by decide, hc1 := Block46336.hc1567401, hpExp := Block46336.hpExp567401, ht := by decide },
  { original := ⟨46518, by norm_num⟩, p := 567401, hp := Block46336.hp567401, r := 333615, t := 190754, hrt := by decide, hc1 := Block46336.hc1567401, hpExp := Block46336.hpExp567401, ht := by decide },
  { original := ⟨46519, by norm_num⟩, p := 567401, hp := Block46336.hp567401, r := 541513, t := 418910, hrt := by decide, hc1 := Block46336.hc1567401, hpExp := Block46336.hpExp567401, ht := by decide },
  { original := ⟨46520, by norm_num⟩, p := 567407, hp := Block46336.hp567407, r := 76695, t := 84435, hrt := by decide, hc1 := Block46336.hc1567407, hpExp := Block46336.hpExp567407, ht := by decide },
  { original := ⟨46521, by norm_num⟩, p := 567407, hp := Block46336.hp567407, r := 105215, t := 525305, hrt := by decide, hc1 := Block46336.hc1567407, hpExp := Block46336.hpExp567407, ht := by decide },
  { original := ⟨46522, by norm_num⟩, p := 567407, hp := Block46336.hp567407, r := 405860, t := 525074, hrt := by decide, hc1 := Block46336.hc1567407, hpExp := Block46336.hpExp567407, ht := by decide },
  { original := ⟨46523, by norm_num⟩, p := 567439, hp := Block46336.hp567439, r := 39002, t := 514850, hrt := by decide, hc1 := Block46336.hc1567439, hpExp := Block46336.hpExp567439, ht := by decide },
  { original := ⟨46524, by norm_num⟩, p := 567439, hp := Block46336.hp567439, r := 198124, t := 353467, hrt := by decide, hc1 := Block46336.hc1567439, hpExp := Block46336.hpExp567439, ht := by decide },
  { original := ⟨46525, by norm_num⟩, p := 567439, hp := Block46336.hp567439, r := 404914, t := 266561, hrt := by decide, hc1 := Block46336.hc1567439, hpExp := Block46336.hpExp567439, ht := by decide },
  { original := ⟨46526, by norm_num⟩, p := 567449, hp := Block46336.hp567449, r := 483501, t := 159752, hrt := by decide, hc1 := Block46336.hc1567449, hpExp := Block46336.hpExp567449, ht := by decide },
  { original := ⟨46527, by norm_num⟩, p := 567467, hp := Block46336.hp567467, r := 402598, t := 143429, hrt := by decide, hc1 := Block46336.hc1567467, hpExp := Block46336.hpExp567467, ht := by decide },
  { original := ⟨46528, by norm_num⟩, p := 567487, hp := Block46336.hp567487, r := 132346, t := 508558, hrt := by decide, hc1 := Block46336.hc1567487, hpExp := Block46336.hpExp567487, ht := by decide },
  { original := ⟨46529, by norm_num⟩, p := 567487, hp := Block46336.hp567487, r := 161069, t := 170820, hrt := by decide, hc1 := Block46336.hc1567487, hpExp := Block46336.hpExp567487, ht := by decide },
  { original := ⟨46530, by norm_num⟩, p := 567487, hp := Block46336.hp567487, r := 248547, t := 455596, hrt := by decide, hc1 := Block46336.hc1567487, hpExp := Block46336.hpExp567487, ht := by decide },
  { original := ⟨46531, by norm_num⟩, p := 567493, hp := Block46336.hp567493, r := 189496, t := 23198, hrt := by decide, hc1 := Block46336.hc1567493, hpExp := Block46336.hpExp567493, ht := by decide },
  { original := ⟨46532, by norm_num⟩, p := 567527, hp := Block46336.hp567527, r := 203138, t := 471825, hrt := by decide, hc1 := Block46336.hc1567527, hpExp := Block46336.hpExp567527, ht := by decide },
  { original := ⟨46533, by norm_num⟩, p := 567527, hp := Block46336.hp567527, r := 237586, t := 342429, hrt := by decide, hc1 := Block46336.hc1567527, hpExp := Block46336.hpExp567527, ht := by decide },
  { original := ⟨46534, by norm_num⟩, p := 567527, hp := Block46336.hp567527, r := 534362, t := 320800, hrt := by decide, hc1 := Block46336.hc1567527, hpExp := Block46336.hpExp567527, ht := by decide },
  { original := ⟨46535, by norm_num⟩, p := 567529, hp := Block46336.hp567529, r := 45990, t := 380376, hrt := by decide, hc1 := Block46336.hc1567529, hpExp := Block46336.hpExp567529, ht := by decide },
  { original := ⟨46536, by norm_num⟩, p := 567533, hp := Block46336.hp567533, r := 286121, t := 456550, hrt := by decide, hc1 := Block46336.hc1567533, hpExp := Block46336.hpExp567533, ht := by decide },
  { original := ⟨46537, by norm_num⟩, p := 567569, hp := Block46336.hp567569, r := 295125, t := 197688, hrt := by decide, hc1 := Block46336.hc1567569, hpExp := Block46336.hpExp567569, ht := by decide },
  { original := ⟨46538, by norm_num⟩, p := 567601, hp := Block46336.hp567601, r := 403316, t := 293585, hrt := by decide, hc1 := Block46336.hc1567601, hpExp := Block46336.hpExp567601, ht := by decide },
  { original := ⟨46539, by norm_num⟩, p := 567607, hp := Block46336.hp567607, r := 151737, t := 535715, hrt := by decide, hc1 := Block46336.hc1567607, hpExp := Block46336.hpExp567607, ht := by decide },
  { original := ⟨46540, by norm_num⟩, p := 567631, hp := Block46336.hp567631, r := 403601, t := 273415, hrt := by decide, hc1 := Block46336.hc1567631, hpExp := Block46336.hpExp567631, ht := by decide },
  { original := ⟨46541, by norm_num⟩, p := 567649, hp := Block46336.hp567649, r := 173621, t := 266822, hrt := by decide, hc1 := Block46336.hc1567649, hpExp := Block46336.hpExp567649, ht := by decide },
  { original := ⟨46542, by norm_num⟩, p := 567649, hp := Block46336.hp567649, r := 230406, t := 170366, hrt := by decide, hc1 := Block46336.hc1567649, hpExp := Block46336.hpExp567649, ht := by decide },
  { original := ⟨46543, by norm_num⟩, p := 567649, hp := Block46336.hp567649, r := 259307, t := 130461, hrt := by decide, hc1 := Block46336.hc1567649, hpExp := Block46336.hpExp567649, ht := by decide },
  { original := ⟨46544, by norm_num⟩, p := 567659, hp := Block46336.hp567659, r := 478082, t := 255582, hrt := by decide, hc1 := Block46336.hc1567659, hpExp := Block46336.hpExp567659, ht := by decide },
  { original := ⟨46545, by norm_num⟩, p := 567661, hp := Block46336.hp567661, r := 56144, t := 80861, hrt := by decide, hc1 := Block46336.hc1567661, hpExp := Block46336.hpExp567661, ht := by decide },
  { original := ⟨46546, by norm_num⟩, p := 567661, hp := Block46336.hp567661, r := 166259, t := 421909, hrt := by decide, hc1 := Block46336.hc1567661, hpExp := Block46336.hpExp567661, ht := by decide },
  { original := ⟨46547, by norm_num⟩, p := 567661, hp := Block46336.hp567661, r := 210240, t := 64891, hrt := by decide, hc1 := Block46336.hc1567661, hpExp := Block46336.hpExp567661, ht := by decide },
  { original := ⟨46548, by norm_num⟩, p := 567689, hp := Block46336.hp567689, r := 87319, t := 327597, hrt := by decide, hc1 := Block46336.hc1567689, hpExp := Block46336.hpExp567689, ht := by decide },
  { original := ⟨46549, by norm_num⟩, p := 567761, hp := Block46336.hp567761, r := 524096, t := 54603, hrt := by decide, hc1 := Block46336.hc1567761, hpExp := Block46336.hpExp567761, ht := by decide },
  { original := ⟨46550, by norm_num⟩, p := 567767, hp := Block46336.hp567767, r := 62677, t := 38159, hrt := by decide, hc1 := Block46336.hc1567767, hpExp := Block46336.hpExp567767, ht := by decide },
  { original := ⟨46551, by norm_num⟩, p := 567779, hp := Block46336.hp567779, r := 461903, t := 76197, hrt := by decide, hc1 := Block46336.hc1567779, hpExp := Block46336.hpExp567779, ht := by decide },
  { original := ⟨46552, by norm_num⟩, p := 567793, hp := Block46336.hp567793, r := 55264, t := 82145, hrt := by decide, hc1 := Block46336.hc1567793, hpExp := Block46336.hpExp567793, ht := by decide },
  { original := ⟨46553, by norm_num⟩, p := 567811, hp := Block46336.hp567811, r := 16318, t := 386743, hrt := by decide, hc1 := Block46336.hc1567811, hpExp := Block46336.hpExp567811, ht := by decide },
  { original := ⟨46554, by norm_num⟩, p := 567811, hp := Block46336.hp567811, r := 181583, t := 67913, hrt := by decide, hc1 := Block46336.hc1567811, hpExp := Block46336.hpExp567811, ht := by decide },
  { original := ⟨46555, by norm_num⟩, p := 567811, hp := Block46336.hp567811, r := 313072, t := 113155, hrt := by decide, hc1 := Block46336.hc1567811, hpExp := Block46336.hpExp567811, ht := by decide },
  { original := ⟨46556, by norm_num⟩, p := 567841, hp := Block46336.hp567841, r := 420505, t := 156882, hrt := by decide, hc1 := Block46336.hc1567841, hpExp := Block46336.hpExp567841, ht := by decide },
  { original := ⟨46557, by norm_num⟩, p := 567857, hp := Block46336.hp567857, r := 315123, t := 87710, hrt := by decide, hc1 := Block46336.hc1567857, hpExp := Block46336.hpExp567857, ht := by decide },
  { original := ⟨46558, by norm_num⟩, p := 567863, hp := Block46336.hp567863, r := 565733, t := 419086, hrt := by decide, hc1 := Block46336.hc1567863, hpExp := Block46336.hpExp567863, ht := by decide },
  { original := ⟨46559, by norm_num⟩, p := 567871, hp := Block46336.hp567871, r := 130654, t := 7613, hrt := by decide, hc1 := Block46336.hc1567871, hpExp := Block46336.hpExp567871, ht := by decide },
  { original := ⟨46560, by norm_num⟩, p := 567877, hp := Block46336.hp567877, r := 333226, t := 14863, hrt := by decide, hc1 := Block46336.hc1567877, hpExp := Block46336.hpExp567877, ht := by decide },
  { original := ⟨46561, by norm_num⟩, p := 567881, hp := Block46336.hp567881, r := 262302, t := 464738, hrt := by decide, hc1 := Block46336.hc1567881, hpExp := Block46336.hpExp567881, ht := by decide },
  { original := ⟨46562, by norm_num⟩, p := 567883, hp := Block46336.hp567883, r := 559806, t := 554492, hrt := by decide, hc1 := Block46336.hc1567883, hpExp := Block46336.hpExp567883, ht := by decide },
  { original := ⟨46563, by norm_num⟩, p := 567899, hp := Block46336.hp567899, r := 129955, t := 29868, hrt := by decide, hc1 := Block46336.hc1567899, hpExp := Block46336.hpExp567899, ht := by decide },
  { original := ⟨46564, by norm_num⟩, p := 567937, hp := Block46336.hp567937, r := 72477, t := 433710, hrt := by decide, hc1 := Block46336.hc1567937, hpExp := Block46336.hpExp567937, ht := by decide },
  { original := ⟨46565, by norm_num⟩, p := 567943, hp := Block46336.hp567943, r := 60649, t := 35616, hrt := by decide, hc1 := Block46336.hc1567943, hpExp := Block46336.hpExp567943, ht := by decide },
  { original := ⟨46566, by norm_num⟩, p := 567947, hp := Block46336.hp567947, r := 417592, t := 27912, hrt := by decide, hc1 := Block46336.hc1567947, hpExp := Block46336.hpExp567947, ht := by decide },
  { original := ⟨46567, by norm_num⟩, p := 567949, hp := Block46336.hp567949, r := 112351, t := 483785, hrt := by decide, hc1 := Block46336.hc1567949, hpExp := Block46336.hpExp567949, ht := by decide },
  { original := ⟨46568, by norm_num⟩, p := 567961, hp := Block46336.hp567961, r := 281233, t := 318713, hrt := by decide, hc1 := Block46336.hc1567961, hpExp := Block46336.hpExp567961, ht := by decide },
  { original := ⟨46569, by norm_num⟩, p := 567991, hp := Block46336.hp567991, r := 563456, t := 408525, hrt := by decide, hc1 := Block46336.hc1567991, hpExp := Block46336.hpExp567991, ht := by decide },
  { original := ⟨46570, by norm_num⟩, p := 568049, hp := Block46336.hp568049, r := 346927, t := 100675, hrt := by decide, hc1 := Block46336.hc1568049, hpExp := Block46336.hpExp568049, ht := by decide },
  { original := ⟨46571, by norm_num⟩, p := 568133, hp := Block46336.hp568133, r := 434475, t := 519853, hrt := by decide, hc1 := Block46336.hc1568133, hpExp := Block46336.hpExp568133, ht := by decide },
  { original := ⟨46572, by norm_num⟩, p := 568151, hp := Block46336.hp568151, r := 189308, t := 267711, hrt := by decide, hc1 := Block46336.hc1568151, hpExp := Block46336.hpExp568151, ht := by decide },
  { original := ⟨46573, by norm_num⟩, p := 568153, hp := Block46336.hp568153, r := 350373, t := 461032, hrt := by decide, hc1 := Block46336.hc1568153, hpExp := Block46336.hpExp568153, ht := by decide },
  { original := ⟨46574, by norm_num⟩, p := 568163, hp := Block46336.hp568163, r := 560720, t := 564212, hrt := by decide, hc1 := Block46336.hc1568163, hpExp := Block46336.hpExp568163, ht := by decide },
  { original := ⟨46575, by norm_num⟩, p := 568171, hp := Block46336.hp568171, r := 360227, t := 450078, hrt := by decide, hc1 := Block46336.hc1568171, hpExp := Block46336.hpExp568171, ht := by decide },
  { original := ⟨46576, by norm_num⟩, p := 568189, hp := Block46336.hp568189, r := 10887, t := 173022, hrt := by decide, hc1 := Block46336.hc1568189, hpExp := Block46336.hpExp568189, ht := by decide },
  { original := ⟨46577, by norm_num⟩, p := 568189, hp := Block46336.hp568189, r := 158676, t := 264928, hrt := by decide, hc1 := Block46336.hc1568189, hpExp := Block46336.hpExp568189, ht := by decide },
  { original := ⟨46578, by norm_num⟩, p := 568189, hp := Block46336.hp568189, r := 313602, t := 130239, hrt := by decide, hc1 := Block46336.hc1568189, hpExp := Block46336.hpExp568189, ht := by decide },
  { original := ⟨46579, by norm_num⟩, p := 568193, hp := Block46336.hp568193, r := 94223, t := 357871, hrt := by decide, hc1 := Block46336.hc1568193, hpExp := Block46336.hpExp568193, ht := by decide },
  { original := ⟨46580, by norm_num⟩, p := 568193, hp := Block46336.hp568193, r := 235118, t := 366374, hrt := by decide, hc1 := Block46336.hc1568193, hpExp := Block46336.hpExp568193, ht := by decide },
  { original := ⟨46581, by norm_num⟩, p := 568193, hp := Block46336.hp568193, r := 263174, t := 412141, hrt := by decide, hc1 := Block46336.hc1568193, hpExp := Block46336.hpExp568193, ht := by decide },
  { original := ⟨46582, by norm_num⟩, p := 568201, hp := Block46336.hp568201, r := 387995, t := 159578, hrt := by decide, hc1 := Block46336.hc1568201, hpExp := Block46336.hpExp568201, ht := by decide },
  { original := ⟨46583, by norm_num⟩, p := 568207, hp := Block46336.hp568207, r := 89893, t := 395108, hrt := by decide, hc1 := Block46336.hc1568207, hpExp := Block46336.hpExp568207, ht := by decide },
  { original := ⟨46584, by norm_num⟩, p := 568207, hp := Block46336.hp568207, r := 467048, t := 322938, hrt := by decide, hc1 := Block46336.hc1568207, hpExp := Block46336.hpExp568207, ht := by decide },
  { original := ⟨46585, by norm_num⟩, p := 568207, hp := Block46336.hp568207, r := 512768, t := 418368, hrt := by decide, hc1 := Block46336.hc1568207, hpExp := Block46336.hpExp568207, ht := by decide },
  { original := ⟨46586, by norm_num⟩, p := 568237, hp := Block46336.hp568237, r := 345274, t := 393780, hrt := by decide, hc1 := Block46336.hc1568237, hpExp := Block46336.hpExp568237, ht := by decide },
  { original := ⟨46587, by norm_num⟩, p := 568273, hp := Block46336.hp568273, r := 246588, t := 195875, hrt := by decide, hc1 := Block46336.hc1568273, hpExp := Block46336.hpExp568273, ht := by decide },
  { original := ⟨46588, by norm_num⟩, p := 568279, hp := Block46336.hp568279, r := 182553, t := 144661, hrt := by decide, hc1 := Block46336.hc1568279, hpExp := Block46336.hpExp568279, ht := by decide },
  { original := ⟨46589, by norm_num⟩, p := 568289, hp := Block46336.hp568289, r := 391082, t := 229606, hrt := by decide, hc1 := Block46336.hc1568289, hpExp := Block46336.hpExp568289, ht := by decide },
  { original := ⟨46590, by norm_num⟩, p := 568349, hp := Block46336.hp568349, r := 429653, t := 143304, hrt := by decide, hc1 := Block46336.hc1568349, hpExp := Block46336.hpExp568349, ht := by decide },
  { original := ⟨46591, by norm_num⟩, p := 568363, hp := Block46336.hp568363, r := 528653, t := 213828, hrt := by decide, hc1 := Block46336.hc1568363, hpExp := Block46336.hpExp568363, ht := by decide },
  { original := ⟨46592, by norm_num⟩, p := 568367, hp := Block46336.hp568367, r := 335654, t := 504592, hrt := by decide, hc1 := Block46336.hc1568367, hpExp := Block46336.hpExp568367, ht := by decide },
  { original := ⟨46593, by norm_num⟩, p := 568387, hp := Block46336.hp568387, r := 292081, t := 408393, hrt := by decide, hc1 := Block46336.hc1568387, hpExp := Block46336.hpExp568387, ht := by decide },
  { original := ⟨46594, by norm_num⟩, p := 568391, hp := Block46336.hp568391, r := 97387, t := 127828, hrt := by decide, hc1 := Block46336.hc1568391, hpExp := Block46336.hpExp568391, ht := by decide },
  { original := ⟨46595, by norm_num⟩, p := 568433, hp := Block46336.hp568433, r := 312618, t := 199515, hrt := by decide, hc1 := Block46336.hc1568433, hpExp := Block46336.hpExp568433, ht := by decide },
  { original := ⟨46596, by norm_num⟩, p := 568433, hp := Block46336.hp568433, r := 369194, t := 273969, hrt := by decide, hc1 := Block46336.hc1568433, hpExp := Block46336.hpExp568433, ht := by decide },
  { original := ⟨46597, by norm_num⟩, p := 568433, hp := Block46336.hp568433, r := 491045, t := 94949, hrt := by decide, hc1 := Block46336.hc1568433, hpExp := Block46336.hpExp568433, ht := by decide },
  { original := ⟨46598, by norm_num⟩, p := 568439, hp := Block46336.hp568439, r := 334039, t := 442998, hrt := by decide, hc1 := Block46336.hc1568439, hpExp := Block46336.hpExp568439, ht := by decide },
  { original := ⟨46599, by norm_num⟩, p := 568441, hp := Block46336.hp568441, r := 3014, t := 294306, hrt := by decide, hc1 := Block46336.hc1568441, hpExp := Block46336.hpExp568441, ht := by decide },
  { original := ⟨46600, by norm_num⟩, p := 568441, hp := Block46336.hp568441, r := 191190, t := 543915, hrt := by decide, hc1 := Block46336.hc1568441, hpExp := Block46336.hpExp568441, ht := by decide },
  { original := ⟨46601, by norm_num⟩, p := 568441, hp := Block46336.hp568441, r := 502219, t := 298661, hrt := by decide, hc1 := Block46336.hc1568441, hpExp := Block46336.hpExp568441, ht := by decide },
  { original := ⟨46602, by norm_num⟩, p := 568453, hp := Block46336.hp568453, r := 343124, t := 142262, hrt := by decide, hc1 := Block46336.hc1568453, hpExp := Block46336.hpExp568453, ht := by decide },
  { original := ⟨46603, by norm_num⟩, p := 568471, hp := Block46336.hp568471, r := 410123, t := 257653, hrt := by decide, hc1 := Block46336.hc1568471, hpExp := Block46336.hpExp568471, ht := by decide },
  { original := ⟨46604, by norm_num⟩, p := 568481, hp := Block46336.hp568481, r := 42887, t := 210599, hrt := by decide, hc1 := Block46336.hc1568481, hpExp := Block46336.hpExp568481, ht := by decide },
  { original := ⟨46605, by norm_num⟩, p := 568481, hp := Block46336.hp568481, r := 84738, t := 226390, hrt := by decide, hc1 := Block46336.hc1568481, hpExp := Block46336.hpExp568481, ht := by decide },
  { original := ⟨46606, by norm_num⟩, p := 568481, hp := Block46336.hp568481, r := 497975, t := 131492, hrt := by decide, hc1 := Block46336.hc1568481, hpExp := Block46336.hpExp568481, ht := by decide },
  { original := ⟨46607, by norm_num⟩, p := 568493, hp := Block46336.hp568493, r := 490802, t := 98629, hrt := by decide, hc1 := Block46336.hc1568493, hpExp := Block46336.hpExp568493, ht := by decide },
  { original := ⟨46608, by norm_num⟩, p := 568523, hp := Block46336.hp568523, r := 566891, t := 429502, hrt := by decide, hc1 := Block46336.hc1568523, hpExp := Block46336.hpExp568523, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime46336 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert46336 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert46336_original : CertSeq 46336 cert46336 := by intro i; fin_cases i <;> rfl

theorem cert46336_rawRoot (i : Fin 256) : rawEval (cert46336 i).p (cert46336 i).r = 0 := by
  exact cert_rawRoot (cert46336 i)

@[simp] theorem prime46336_absNorm (i : Fin 256) :
    (prime46336 i).asIdeal.absNorm = (cert46336 i).p := by
  simp [prime46336]

@[simp] theorem prime46336_inertiaDeg (i : Fin 256) :
    (prime46336 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime46336]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert46336_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert46336_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime46336_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime46336_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
