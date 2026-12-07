import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block53248
theorem hp658127 : Nat.Prime 658127 := by norm_num
theorem hc1658127 : (K28Cubic.c1 : ZMod 658127) ≠ 0 := by decide
theorem hpExp658127 : ¬ 658127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658139 : Nat.Prime 658139 := by norm_num
theorem hc1658139 : (K28Cubic.c1 : ZMod 658139) ≠ 0 := by decide
theorem hpExp658139 : ¬ 658139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658153 : Nat.Prime 658153 := by norm_num
theorem hc1658153 : (K28Cubic.c1 : ZMod 658153) ≠ 0 := by decide
theorem hpExp658153 : ¬ 658153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658159 : Nat.Prime 658159 := by norm_num
theorem hc1658159 : (K28Cubic.c1 : ZMod 658159) ≠ 0 := by decide
theorem hpExp658159 : ¬ 658159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658169 : Nat.Prime 658169 := by norm_num
theorem hc1658169 : (K28Cubic.c1 : ZMod 658169) ≠ 0 := by decide
theorem hpExp658169 : ¬ 658169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658187 : Nat.Prime 658187 := by norm_num
theorem hc1658187 : (K28Cubic.c1 : ZMod 658187) ≠ 0 := by decide
theorem hpExp658187 : ¬ 658187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658199 : Nat.Prime 658199 := by norm_num
theorem hc1658199 : (K28Cubic.c1 : ZMod 658199) ≠ 0 := by decide
theorem hpExp658199 : ¬ 658199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658211 : Nat.Prime 658211 := by norm_num
theorem hc1658211 : (K28Cubic.c1 : ZMod 658211) ≠ 0 := by decide
theorem hpExp658211 : ¬ 658211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658219 : Nat.Prime 658219 := by norm_num
theorem hc1658219 : (K28Cubic.c1 : ZMod 658219) ≠ 0 := by decide
theorem hpExp658219 : ¬ 658219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658247 : Nat.Prime 658247 := by norm_num
theorem hc1658247 : (K28Cubic.c1 : ZMod 658247) ≠ 0 := by decide
theorem hpExp658247 : ¬ 658247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658253 : Nat.Prime 658253 := by norm_num
theorem hc1658253 : (K28Cubic.c1 : ZMod 658253) ≠ 0 := by decide
theorem hpExp658253 : ¬ 658253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658261 : Nat.Prime 658261 := by norm_num
theorem hc1658261 : (K28Cubic.c1 : ZMod 658261) ≠ 0 := by decide
theorem hpExp658261 : ¬ 658261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658303 : Nat.Prime 658303 := by norm_num
theorem hc1658303 : (K28Cubic.c1 : ZMod 658303) ≠ 0 := by decide
theorem hpExp658303 : ¬ 658303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658309 : Nat.Prime 658309 := by norm_num
theorem hc1658309 : (K28Cubic.c1 : ZMod 658309) ≠ 0 := by decide
theorem hpExp658309 : ¬ 658309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658319 : Nat.Prime 658319 := by norm_num
theorem hc1658319 : (K28Cubic.c1 : ZMod 658319) ≠ 0 := by decide
theorem hpExp658319 : ¬ 658319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658349 : Nat.Prime 658349 := by norm_num
theorem hc1658349 : (K28Cubic.c1 : ZMod 658349) ≠ 0 := by decide
theorem hpExp658349 : ¬ 658349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658367 : Nat.Prime 658367 := by norm_num
theorem hc1658367 : (K28Cubic.c1 : ZMod 658367) ≠ 0 := by decide
theorem hpExp658367 : ¬ 658367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658379 : Nat.Prime 658379 := by norm_num
theorem hc1658379 : (K28Cubic.c1 : ZMod 658379) ≠ 0 := by decide
theorem hpExp658379 : ¬ 658379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658403 : Nat.Prime 658403 := by norm_num
theorem hc1658403 : (K28Cubic.c1 : ZMod 658403) ≠ 0 := by decide
theorem hpExp658403 : ¬ 658403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658433 : Nat.Prime 658433 := by norm_num
theorem hc1658433 : (K28Cubic.c1 : ZMod 658433) ≠ 0 := by decide
theorem hpExp658433 : ¬ 658433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658453 : Nat.Prime 658453 := by norm_num
theorem hc1658453 : (K28Cubic.c1 : ZMod 658453) ≠ 0 := by decide
theorem hpExp658453 : ¬ 658453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658477 : Nat.Prime 658477 := by norm_num
theorem hc1658477 : (K28Cubic.c1 : ZMod 658477) ≠ 0 := by decide
theorem hpExp658477 : ¬ 658477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658549 : Nat.Prime 658549 := by norm_num
theorem hc1658549 : (K28Cubic.c1 : ZMod 658549) ≠ 0 := by decide
theorem hpExp658549 : ¬ 658549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658579 : Nat.Prime 658579 := by norm_num
theorem hc1658579 : (K28Cubic.c1 : ZMod 658579) ≠ 0 := by decide
theorem hpExp658579 : ¬ 658579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658589 : Nat.Prime 658589 := by norm_num
theorem hc1658589 : (K28Cubic.c1 : ZMod 658589) ≠ 0 := by decide
theorem hpExp658589 : ¬ 658589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658601 : Nat.Prime 658601 := by norm_num
theorem hc1658601 : (K28Cubic.c1 : ZMod 658601) ≠ 0 := by decide
theorem hpExp658601 : ¬ 658601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658607 : Nat.Prime 658607 := by norm_num
theorem hc1658607 : (K28Cubic.c1 : ZMod 658607) ≠ 0 := by decide
theorem hpExp658607 : ¬ 658607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658613 : Nat.Prime 658613 := by norm_num
theorem hc1658613 : (K28Cubic.c1 : ZMod 658613) ≠ 0 := by decide
theorem hpExp658613 : ¬ 658613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658639 : Nat.Prime 658639 := by norm_num
theorem hc1658639 : (K28Cubic.c1 : ZMod 658639) ≠ 0 := by decide
theorem hpExp658639 : ¬ 658639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658681 : Nat.Prime 658681 := by norm_num
theorem hc1658681 : (K28Cubic.c1 : ZMod 658681) ≠ 0 := by decide
theorem hpExp658681 : ¬ 658681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658783 : Nat.Prime 658783 := by norm_num
theorem hc1658783 : (K28Cubic.c1 : ZMod 658783) ≠ 0 := by decide
theorem hpExp658783 : ¬ 658783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658817 : Nat.Prime 658817 := by norm_num
theorem hc1658817 : (K28Cubic.c1 : ZMod 658817) ≠ 0 := by decide
theorem hpExp658817 : ¬ 658817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658831 : Nat.Prime 658831 := by norm_num
theorem hc1658831 : (K28Cubic.c1 : ZMod 658831) ≠ 0 := by decide
theorem hpExp658831 : ¬ 658831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658837 : Nat.Prime 658837 := by norm_num
theorem hc1658837 : (K28Cubic.c1 : ZMod 658837) ≠ 0 := by decide
theorem hpExp658837 : ¬ 658837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658841 : Nat.Prime 658841 := by norm_num
theorem hc1658841 : (K28Cubic.c1 : ZMod 658841) ≠ 0 := by decide
theorem hpExp658841 : ¬ 658841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658873 : Nat.Prime 658873 := by norm_num
theorem hc1658873 : (K28Cubic.c1 : ZMod 658873) ≠ 0 := by decide
theorem hpExp658873 : ¬ 658873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658883 : Nat.Prime 658883 := by norm_num
theorem hc1658883 : (K28Cubic.c1 : ZMod 658883) ≠ 0 := by decide
theorem hpExp658883 : ¬ 658883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658897 : Nat.Prime 658897 := by norm_num
theorem hc1658897 : (K28Cubic.c1 : ZMod 658897) ≠ 0 := by decide
theorem hpExp658897 : ¬ 658897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658913 : Nat.Prime 658913 := by norm_num
theorem hc1658913 : (K28Cubic.c1 : ZMod 658913) ≠ 0 := by decide
theorem hpExp658913 : ¬ 658913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658943 : Nat.Prime 658943 := by norm_num
theorem hc1658943 : (K28Cubic.c1 : ZMod 658943) ≠ 0 := by decide
theorem hpExp658943 : ¬ 658943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658961 : Nat.Prime 658961 := by norm_num
theorem hc1658961 : (K28Cubic.c1 : ZMod 658961) ≠ 0 := by decide
theorem hpExp658961 : ¬ 658961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658963 : Nat.Prime 658963 := by norm_num
theorem hc1658963 : (K28Cubic.c1 : ZMod 658963) ≠ 0 := by decide
theorem hpExp658963 : ¬ 658963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658979 : Nat.Prime 658979 := by norm_num
theorem hc1658979 : (K28Cubic.c1 : ZMod 658979) ≠ 0 := by decide
theorem hpExp658979 : ¬ 658979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658997 : Nat.Prime 658997 := by norm_num
theorem hc1658997 : (K28Cubic.c1 : ZMod 658997) ≠ 0 := by decide
theorem hpExp658997 : ¬ 658997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659011 : Nat.Prime 659011 := by norm_num
theorem hc1659011 : (K28Cubic.c1 : ZMod 659011) ≠ 0 := by decide
theorem hpExp659011 : ¬ 659011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659047 : Nat.Prime 659047 := by norm_num
theorem hc1659047 : (K28Cubic.c1 : ZMod 659047) ≠ 0 := by decide
theorem hpExp659047 : ¬ 659047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659059 : Nat.Prime 659059 := by norm_num
theorem hc1659059 : (K28Cubic.c1 : ZMod 659059) ≠ 0 := by decide
theorem hpExp659059 : ¬ 659059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659069 : Nat.Prime 659069 := by norm_num
theorem hc1659069 : (K28Cubic.c1 : ZMod 659069) ≠ 0 := by decide
theorem hpExp659069 : ¬ 659069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659077 : Nat.Prime 659077 := by norm_num
theorem hc1659077 : (K28Cubic.c1 : ZMod 659077) ≠ 0 := by decide
theorem hpExp659077 : ¬ 659077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659101 : Nat.Prime 659101 := by norm_num
theorem hc1659101 : (K28Cubic.c1 : ZMod 659101) ≠ 0 := by decide
theorem hpExp659101 : ¬ 659101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659159 : Nat.Prime 659159 := by norm_num
theorem hc1659159 : (K28Cubic.c1 : ZMod 659159) ≠ 0 := by decide
theorem hpExp659159 : ¬ 659159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659171 : Nat.Prime 659171 := by norm_num
theorem hc1659171 : (K28Cubic.c1 : ZMod 659171) ≠ 0 := by decide
theorem hpExp659171 : ¬ 659171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659189 : Nat.Prime 659189 := by norm_num
theorem hc1659189 : (K28Cubic.c1 : ZMod 659189) ≠ 0 := by decide
theorem hpExp659189 : ¬ 659189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659221 : Nat.Prime 659221 := by norm_num
theorem hc1659221 : (K28Cubic.c1 : ZMod 659221) ≠ 0 := by decide
theorem hpExp659221 : ¬ 659221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659251 : Nat.Prime 659251 := by norm_num
theorem hc1659251 : (K28Cubic.c1 : ZMod 659251) ≠ 0 := by decide
theorem hpExp659251 : ¬ 659251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659279 : Nat.Prime 659279 := by norm_num
theorem hc1659279 : (K28Cubic.c1 : ZMod 659279) ≠ 0 := by decide
theorem hpExp659279 : ¬ 659279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659299 : Nat.Prime 659299 := by norm_num
theorem hc1659299 : (K28Cubic.c1 : ZMod 659299) ≠ 0 := by decide
theorem hpExp659299 : ¬ 659299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659327 : Nat.Prime 659327 := by norm_num
theorem hc1659327 : (K28Cubic.c1 : ZMod 659327) ≠ 0 := by decide
theorem hpExp659327 : ¬ 659327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659333 : Nat.Prime 659333 := by norm_num
theorem hc1659333 : (K28Cubic.c1 : ZMod 659333) ≠ 0 := by decide
theorem hpExp659333 : ¬ 659333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659353 : Nat.Prime 659353 := by norm_num
theorem hc1659353 : (K28Cubic.c1 : ZMod 659353) ≠ 0 := by decide
theorem hpExp659353 : ¬ 659353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659419 : Nat.Prime 659419 := by norm_num
theorem hc1659419 : (K28Cubic.c1 : ZMod 659419) ≠ 0 := by decide
theorem hpExp659419 : ¬ 659419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659423 : Nat.Prime 659423 := by norm_num
theorem hc1659423 : (K28Cubic.c1 : ZMod 659423) ≠ 0 := by decide
theorem hpExp659423 : ¬ 659423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659437 : Nat.Prime 659437 := by norm_num
theorem hc1659437 : (K28Cubic.c1 : ZMod 659437) ≠ 0 := by decide
theorem hpExp659437 : ¬ 659437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659467 : Nat.Prime 659467 := by norm_num
theorem hc1659467 : (K28Cubic.c1 : ZMod 659467) ≠ 0 := by decide
theorem hpExp659467 : ¬ 659467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659497 : Nat.Prime 659497 := by norm_num
theorem hc1659497 : (K28Cubic.c1 : ZMod 659497) ≠ 0 := by decide
theorem hpExp659497 : ¬ 659497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659513 : Nat.Prime 659513 := by norm_num
theorem hc1659513 : (K28Cubic.c1 : ZMod 659513) ≠ 0 := by decide
theorem hpExp659513 : ¬ 659513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659521 : Nat.Prime 659521 := by norm_num
theorem hc1659521 : (K28Cubic.c1 : ZMod 659521) ≠ 0 := by decide
theorem hpExp659521 : ¬ 659521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659531 : Nat.Prime 659531 := by norm_num
theorem hc1659531 : (K28Cubic.c1 : ZMod 659531) ≠ 0 := by decide
theorem hpExp659531 : ¬ 659531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659539 : Nat.Prime 659539 := by norm_num
theorem hc1659539 : (K28Cubic.c1 : ZMod 659539) ≠ 0 := by decide
theorem hpExp659539 : ¬ 659539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659563 : Nat.Prime 659563 := by norm_num
theorem hc1659563 : (K28Cubic.c1 : ZMod 659563) ≠ 0 := by decide
theorem hpExp659563 : ¬ 659563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659591 : Nat.Prime 659591 := by norm_num
theorem hc1659591 : (K28Cubic.c1 : ZMod 659591) ≠ 0 := by decide
theorem hpExp659591 : ¬ 659591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659609 : Nat.Prime 659609 := by norm_num
theorem hc1659609 : (K28Cubic.c1 : ZMod 659609) ≠ 0 := by decide
theorem hpExp659609 : ¬ 659609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659611 : Nat.Prime 659611 := by norm_num
theorem hc1659611 : (K28Cubic.c1 : ZMod 659611) ≠ 0 := by decide
theorem hpExp659611 : ¬ 659611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659621 : Nat.Prime 659621 := by norm_num
theorem hc1659621 : (K28Cubic.c1 : ZMod 659621) ≠ 0 := by decide
theorem hpExp659621 : ¬ 659621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659629 : Nat.Prime 659629 := by norm_num
theorem hc1659629 : (K28Cubic.c1 : ZMod 659629) ≠ 0 := by decide
theorem hpExp659629 : ¬ 659629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659639 : Nat.Prime 659639 := by norm_num
theorem hc1659639 : (K28Cubic.c1 : ZMod 659639) ≠ 0 := by decide
theorem hpExp659639 : ¬ 659639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659653 : Nat.Prime 659653 := by norm_num
theorem hc1659653 : (K28Cubic.c1 : ZMod 659653) ≠ 0 := by decide
theorem hpExp659653 : ¬ 659653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659657 : Nat.Prime 659657 := by norm_num
theorem hc1659657 : (K28Cubic.c1 : ZMod 659657) ≠ 0 := by decide
theorem hpExp659657 : ¬ 659657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659669 : Nat.Prime 659669 := by norm_num
theorem hc1659669 : (K28Cubic.c1 : ZMod 659669) ≠ 0 := by decide
theorem hpExp659669 : ¬ 659669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659689 : Nat.Prime 659689 := by norm_num
theorem hc1659689 : (K28Cubic.c1 : ZMod 659689) ≠ 0 := by decide
theorem hpExp659689 : ¬ 659689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659713 : Nat.Prime 659713 := by norm_num
theorem hc1659713 : (K28Cubic.c1 : ZMod 659713) ≠ 0 := by decide
theorem hpExp659713 : ¬ 659713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659741 : Nat.Prime 659741 := by norm_num
theorem hc1659741 : (K28Cubic.c1 : ZMod 659741) ≠ 0 := by decide
theorem hpExp659741 : ¬ 659741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659759 : Nat.Prime 659759 := by norm_num
theorem hc1659759 : (K28Cubic.c1 : ZMod 659759) ≠ 0 := by decide
theorem hpExp659759 : ¬ 659759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659761 : Nat.Prime 659761 := by norm_num
theorem hc1659761 : (K28Cubic.c1 : ZMod 659761) ≠ 0 := by decide
theorem hpExp659761 : ¬ 659761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659783 : Nat.Prime 659783 := by norm_num
theorem hc1659783 : (K28Cubic.c1 : ZMod 659783) ≠ 0 := by decide
theorem hpExp659783 : ¬ 659783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659819 : Nat.Prime 659819 := by norm_num
theorem hc1659819 : (K28Cubic.c1 : ZMod 659819) ≠ 0 := by decide
theorem hpExp659819 : ¬ 659819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659831 : Nat.Prime 659831 := by norm_num
theorem hc1659831 : (K28Cubic.c1 : ZMod 659831) ≠ 0 := by decide
theorem hpExp659831 : ¬ 659831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659843 : Nat.Prime 659843 := by norm_num
theorem hc1659843 : (K28Cubic.c1 : ZMod 659843) ≠ 0 := by decide
theorem hpExp659843 : ¬ 659843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659881 : Nat.Prime 659881 := by norm_num
theorem hc1659881 : (K28Cubic.c1 : ZMod 659881) ≠ 0 := by decide
theorem hpExp659881 : ¬ 659881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659899 : Nat.Prime 659899 := by norm_num
theorem hc1659899 : (K28Cubic.c1 : ZMod 659899) ≠ 0 := by decide
theorem hpExp659899 : ¬ 659899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659917 : Nat.Prime 659917 := by norm_num
theorem hc1659917 : (K28Cubic.c1 : ZMod 659917) ≠ 0 := by decide
theorem hpExp659917 : ¬ 659917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659941 : Nat.Prime 659941 := by norm_num
theorem hc1659941 : (K28Cubic.c1 : ZMod 659941) ≠ 0 := by decide
theorem hpExp659941 : ¬ 659941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659947 : Nat.Prime 659947 := by norm_num
theorem hc1659947 : (K28Cubic.c1 : ZMod 659947) ≠ 0 := by decide
theorem hpExp659947 : ¬ 659947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659951 : Nat.Prime 659951 := by norm_num
theorem hc1659951 : (K28Cubic.c1 : ZMod 659951) ≠ 0 := by decide
theorem hpExp659951 : ¬ 659951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659963 : Nat.Prime 659963 := by norm_num
theorem hc1659963 : (K28Cubic.c1 : ZMod 659963) ≠ 0 := by decide
theorem hpExp659963 : ¬ 659963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp659999 : Nat.Prime 659999 := by norm_num
theorem hc1659999 : (K28Cubic.c1 : ZMod 659999) ≠ 0 := by decide
theorem hpExp659999 : ¬ 659999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660013 : Nat.Prime 660013 := by norm_num
theorem hc1660013 : (K28Cubic.c1 : ZMod 660013) ≠ 0 := by decide
theorem hpExp660013 : ¬ 660013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660029 : Nat.Prime 660029 := by norm_num
theorem hc1660029 : (K28Cubic.c1 : ZMod 660029) ≠ 0 := by decide
theorem hpExp660029 : ¬ 660029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660053 : Nat.Prime 660053 := by norm_num
theorem hc1660053 : (K28Cubic.c1 : ZMod 660053) ≠ 0 := by decide
theorem hpExp660053 : ¬ 660053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660061 : Nat.Prime 660061 := by norm_num
theorem hc1660061 : (K28Cubic.c1 : ZMod 660061) ≠ 0 := by decide
theorem hpExp660061 : ¬ 660061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660067 : Nat.Prime 660067 := by norm_num
theorem hc1660067 : (K28Cubic.c1 : ZMod 660067) ≠ 0 := by decide
theorem hpExp660067 : ¬ 660067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660071 : Nat.Prime 660071 := by norm_num
theorem hc1660071 : (K28Cubic.c1 : ZMod 660071) ≠ 0 := by decide
theorem hpExp660071 : ¬ 660071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660073 : Nat.Prime 660073 := by norm_num
theorem hc1660073 : (K28Cubic.c1 : ZMod 660073) ≠ 0 := by decide
theorem hpExp660073 : ¬ 660073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660097 : Nat.Prime 660097 := by norm_num
theorem hc1660097 : (K28Cubic.c1 : ZMod 660097) ≠ 0 := by decide
theorem hpExp660097 : ¬ 660097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660103 : Nat.Prime 660103 := by norm_num
theorem hc1660103 : (K28Cubic.c1 : ZMod 660103) ≠ 0 := by decide
theorem hpExp660103 : ¬ 660103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660131 : Nat.Prime 660131 := by norm_num
theorem hc1660131 : (K28Cubic.c1 : ZMod 660131) ≠ 0 := by decide
theorem hpExp660131 : ¬ 660131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660167 : Nat.Prime 660167 := by norm_num
theorem hc1660167 : (K28Cubic.c1 : ZMod 660167) ≠ 0 := by decide
theorem hpExp660167 : ¬ 660167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660181 : Nat.Prime 660181 := by norm_num
theorem hc1660181 : (K28Cubic.c1 : ZMod 660181) ≠ 0 := by decide
theorem hpExp660181 : ¬ 660181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660197 : Nat.Prime 660197 := by norm_num
theorem hc1660197 : (K28Cubic.c1 : ZMod 660197) ≠ 0 := by decide
theorem hpExp660197 : ¬ 660197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660199 : Nat.Prime 660199 := by norm_num
theorem hc1660199 : (K28Cubic.c1 : ZMod 660199) ≠ 0 := by decide
theorem hpExp660199 : ¬ 660199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660217 : Nat.Prime 660217 := by norm_num
theorem hc1660217 : (K28Cubic.c1 : ZMod 660217) ≠ 0 := by decide
theorem hpExp660217 : ¬ 660217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660241 : Nat.Prime 660241 := by norm_num
theorem hc1660241 : (K28Cubic.c1 : ZMod 660241) ≠ 0 := by decide
theorem hpExp660241 : ¬ 660241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660251 : Nat.Prime 660251 := by norm_num
theorem hc1660251 : (K28Cubic.c1 : ZMod 660251) ≠ 0 := by decide
theorem hpExp660251 : ¬ 660251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660271 : Nat.Prime 660271 := by norm_num
theorem hc1660271 : (K28Cubic.c1 : ZMod 660271) ≠ 0 := by decide
theorem hpExp660271 : ¬ 660271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660299 : Nat.Prime 660299 := by norm_num
theorem hc1660299 : (K28Cubic.c1 : ZMod 660299) ≠ 0 := by decide
theorem hpExp660299 : ¬ 660299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660347 : Nat.Prime 660347 := by norm_num
theorem hc1660347 : (K28Cubic.c1 : ZMod 660347) ≠ 0 := by decide
theorem hpExp660347 : ¬ 660347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660367 : Nat.Prime 660367 := by norm_num
theorem hc1660367 : (K28Cubic.c1 : ZMod 660367) ≠ 0 := by decide
theorem hpExp660367 : ¬ 660367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660379 : Nat.Prime 660379 := by norm_num
theorem hc1660379 : (K28Cubic.c1 : ZMod 660379) ≠ 0 := by decide
theorem hpExp660379 : ¬ 660379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660409 : Nat.Prime 660409 := by norm_num
theorem hc1660409 : (K28Cubic.c1 : ZMod 660409) ≠ 0 := by decide
theorem hpExp660409 : ¬ 660409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660493 : Nat.Prime 660493 := by norm_num
theorem hc1660493 : (K28Cubic.c1 : ZMod 660493) ≠ 0 := by decide
theorem hpExp660493 : ¬ 660493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660503 : Nat.Prime 660503 := by norm_num
theorem hc1660503 : (K28Cubic.c1 : ZMod 660503) ≠ 0 := by decide
theorem hpExp660503 : ¬ 660503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660509 : Nat.Prime 660509 := by norm_num
theorem hc1660509 : (K28Cubic.c1 : ZMod 660509) ≠ 0 := by decide
theorem hpExp660509 : ¬ 660509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660529 : Nat.Prime 660529 := by norm_num
theorem hc1660529 : (K28Cubic.c1 : ZMod 660529) ≠ 0 := by decide
theorem hpExp660529 : ¬ 660529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660547 : Nat.Prime 660547 := by norm_num
theorem hc1660547 : (K28Cubic.c1 : ZMod 660547) ≠ 0 := by decide
theorem hpExp660547 : ¬ 660547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660559 : Nat.Prime 660559 := by norm_num
theorem hc1660559 : (K28Cubic.c1 : ZMod 660559) ≠ 0 := by decide
theorem hpExp660559 : ¬ 660559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660589 : Nat.Prime 660589 := by norm_num
theorem hc1660589 : (K28Cubic.c1 : ZMod 660589) ≠ 0 := by decide
theorem hpExp660589 : ¬ 660589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660593 : Nat.Prime 660593 := by norm_num
theorem hc1660593 : (K28Cubic.c1 : ZMod 660593) ≠ 0 := by decide
theorem hpExp660593 : ¬ 660593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660599 : Nat.Prime 660599 := by norm_num
theorem hc1660599 : (K28Cubic.c1 : ZMod 660599) ≠ 0 := by decide
theorem hpExp660599 : ¬ 660599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660601 : Nat.Prime 660601 := by norm_num
theorem hc1660601 : (K28Cubic.c1 : ZMod 660601) ≠ 0 := by decide
theorem hpExp660601 : ¬ 660601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660607 : Nat.Prime 660607 := by norm_num
theorem hc1660607 : (K28Cubic.c1 : ZMod 660607) ≠ 0 := by decide
theorem hpExp660607 : ¬ 660607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660617 : Nat.Prime 660617 := by norm_num
theorem hc1660617 : (K28Cubic.c1 : ZMod 660617) ≠ 0 := by decide
theorem hpExp660617 : ¬ 660617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660619 : Nat.Prime 660619 := by norm_num
theorem hc1660619 : (K28Cubic.c1 : ZMod 660619) ≠ 0 := by decide
theorem hpExp660619 : ¬ 660619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660643 : Nat.Prime 660643 := by norm_num
theorem hc1660643 : (K28Cubic.c1 : ZMod 660643) ≠ 0 := by decide
theorem hpExp660643 : ¬ 660643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660659 : Nat.Prime 660659 := by norm_num
theorem hc1660659 : (K28Cubic.c1 : ZMod 660659) ≠ 0 := by decide
theorem hpExp660659 : ¬ 660659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660683 : Nat.Prime 660683 := by norm_num
theorem hc1660683 : (K28Cubic.c1 : ZMod 660683) ≠ 0 := by decide
theorem hpExp660683 : ¬ 660683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660719 : Nat.Prime 660719 := by norm_num
theorem hc1660719 : (K28Cubic.c1 : ZMod 660719) ≠ 0 := by decide
theorem hpExp660719 : ¬ 660719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660731 : Nat.Prime 660731 := by norm_num
theorem hc1660731 : (K28Cubic.c1 : ZMod 660731) ≠ 0 := by decide
theorem hpExp660731 : ¬ 660731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660787 : Nat.Prime 660787 := by norm_num
theorem hc1660787 : (K28Cubic.c1 : ZMod 660787) ≠ 0 := by decide
theorem hpExp660787 : ¬ 660787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660799 : Nat.Prime 660799 := by norm_num
theorem hc1660799 : (K28Cubic.c1 : ZMod 660799) ≠ 0 := by decide
theorem hpExp660799 : ¬ 660799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660809 : Nat.Prime 660809 := by norm_num
theorem hc1660809 : (K28Cubic.c1 : ZMod 660809) ≠ 0 := by decide
theorem hpExp660809 : ¬ 660809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660811 : Nat.Prime 660811 := by norm_num
theorem hc1660811 : (K28Cubic.c1 : ZMod 660811) ≠ 0 := by decide
theorem hpExp660811 : ¬ 660811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660817 : Nat.Prime 660817 := by norm_num
theorem hc1660817 : (K28Cubic.c1 : ZMod 660817) ≠ 0 := by decide
theorem hpExp660817 : ¬ 660817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660833 : Nat.Prime 660833 := by norm_num
theorem hc1660833 : (K28Cubic.c1 : ZMod 660833) ≠ 0 := by decide
theorem hpExp660833 : ¬ 660833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660851 : Nat.Prime 660851 := by norm_num
theorem hc1660851 : (K28Cubic.c1 : ZMod 660851) ≠ 0 := by decide
theorem hpExp660851 : ¬ 660851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660887 : Nat.Prime 660887 := by norm_num
theorem hc1660887 : (K28Cubic.c1 : ZMod 660887) ≠ 0 := by decide
theorem hpExp660887 : ¬ 660887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660899 : Nat.Prime 660899 := by norm_num
theorem hc1660899 : (K28Cubic.c1 : ZMod 660899) ≠ 0 := by decide
theorem hpExp660899 : ¬ 660899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660901 : Nat.Prime 660901 := by norm_num
theorem hc1660901 : (K28Cubic.c1 : ZMod 660901) ≠ 0 := by decide
theorem hpExp660901 : ¬ 660901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660917 : Nat.Prime 660917 := by norm_num
theorem hc1660917 : (K28Cubic.c1 : ZMod 660917) ≠ 0 := by decide
theorem hpExp660917 : ¬ 660917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660923 : Nat.Prime 660923 := by norm_num
theorem hc1660923 : (K28Cubic.c1 : ZMod 660923) ≠ 0 := by decide
theorem hpExp660923 : ¬ 660923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660949 : Nat.Prime 660949 := by norm_num
theorem hc1660949 : (K28Cubic.c1 : ZMod 660949) ≠ 0 := by decide
theorem hpExp660949 : ¬ 660949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660973 : Nat.Prime 660973 := by norm_num
theorem hc1660973 : (K28Cubic.c1 : ZMod 660973) ≠ 0 := by decide
theorem hpExp660973 : ¬ 660973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp660983 : Nat.Prime 660983 := by norm_num
theorem hc1660983 : (K28Cubic.c1 : ZMod 660983) ≠ 0 := by decide
theorem hpExp660983 : ¬ 660983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 660983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661009 : Nat.Prime 661009 := by norm_num
theorem hc1661009 : (K28Cubic.c1 : ZMod 661009) ≠ 0 := by decide
theorem hpExp661009 : ¬ 661009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661019 : Nat.Prime 661019 := by norm_num
theorem hc1661019 : (K28Cubic.c1 : ZMod 661019) ≠ 0 := by decide
theorem hpExp661019 : ¬ 661019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661027 : Nat.Prime 661027 := by norm_num
theorem hc1661027 : (K28Cubic.c1 : ZMod 661027) ≠ 0 := by decide
theorem hpExp661027 : ¬ 661027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661093 : Nat.Prime 661093 := by norm_num
theorem hc1661093 : (K28Cubic.c1 : ZMod 661093) ≠ 0 := by decide
theorem hpExp661093 : ¬ 661093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661097 : Nat.Prime 661097 := by norm_num
theorem hc1661097 : (K28Cubic.c1 : ZMod 661097) ≠ 0 := by decide
theorem hpExp661097 : ¬ 661097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661099 : Nat.Prime 661099 := by norm_num
theorem hc1661099 : (K28Cubic.c1 : ZMod 661099) ≠ 0 := by decide
theorem hpExp661099 : ¬ 661099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661103 : Nat.Prime 661103 := by norm_num
theorem hc1661103 : (K28Cubic.c1 : ZMod 661103) ≠ 0 := by decide
theorem hpExp661103 : ¬ 661103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661109 : Nat.Prime 661109 := by norm_num
theorem hc1661109 : (K28Cubic.c1 : ZMod 661109) ≠ 0 := by decide
theorem hpExp661109 : ¬ 661109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661117 : Nat.Prime 661117 := by norm_num
theorem hc1661117 : (K28Cubic.c1 : ZMod 661117) ≠ 0 := by decide
theorem hpExp661117 : ¬ 661117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661121 : Nat.Prime 661121 := by norm_num
theorem hc1661121 : (K28Cubic.c1 : ZMod 661121) ≠ 0 := by decide
theorem hpExp661121 : ¬ 661121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661139 : Nat.Prime 661139 := by norm_num
theorem hc1661139 : (K28Cubic.c1 : ZMod 661139) ≠ 0 := by decide
theorem hpExp661139 : ¬ 661139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661183 : Nat.Prime 661183 := by norm_num
theorem hc1661183 : (K28Cubic.c1 : ZMod 661183) ≠ 0 := by decide
theorem hpExp661183 : ¬ 661183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661187 : Nat.Prime 661187 := by norm_num
theorem hc1661187 : (K28Cubic.c1 : ZMod 661187) ≠ 0 := by decide
theorem hpExp661187 : ¬ 661187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661201 : Nat.Prime 661201 := by norm_num
theorem hc1661201 : (K28Cubic.c1 : ZMod 661201) ≠ 0 := by decide
theorem hpExp661201 : ¬ 661201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661217 : Nat.Prime 661217 := by norm_num
theorem hc1661217 : (K28Cubic.c1 : ZMod 661217) ≠ 0 := by decide
theorem hpExp661217 : ¬ 661217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661237 : Nat.Prime 661237 := by norm_num
theorem hc1661237 : (K28Cubic.c1 : ZMod 661237) ≠ 0 := by decide
theorem hpExp661237 : ¬ 661237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661253 : Nat.Prime 661253 := by norm_num
theorem hc1661253 : (K28Cubic.c1 : ZMod 661253) ≠ 0 := by decide
theorem hpExp661253 : ¬ 661253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661267 : Nat.Prime 661267 := by norm_num
theorem hc1661267 : (K28Cubic.c1 : ZMod 661267) ≠ 0 := by decide
theorem hpExp661267 : ¬ 661267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661321 : Nat.Prime 661321 := by norm_num
theorem hc1661321 : (K28Cubic.c1 : ZMod 661321) ≠ 0 := by decide
theorem hpExp661321 : ¬ 661321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661327 : Nat.Prime 661327 := by norm_num
theorem hc1661327 : (K28Cubic.c1 : ZMod 661327) ≠ 0 := by decide
theorem hpExp661327 : ¬ 661327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661343 : Nat.Prime 661343 := by norm_num
theorem hc1661343 : (K28Cubic.c1 : ZMod 661343) ≠ 0 := by decide
theorem hpExp661343 : ¬ 661343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661373 : Nat.Prime 661373 := by norm_num
theorem hc1661373 : (K28Cubic.c1 : ZMod 661373) ≠ 0 := by decide
theorem hpExp661373 : ¬ 661373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661393 : Nat.Prime 661393 := by norm_num
theorem hc1661393 : (K28Cubic.c1 : ZMod 661393) ≠ 0 := by decide
theorem hpExp661393 : ¬ 661393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661417 : Nat.Prime 661417 := by norm_num
theorem hc1661417 : (K28Cubic.c1 : ZMod 661417) ≠ 0 := by decide
theorem hpExp661417 : ¬ 661417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661421 : Nat.Prime 661421 := by norm_num
theorem hc1661421 : (K28Cubic.c1 : ZMod 661421) ≠ 0 := by decide
theorem hpExp661421 : ¬ 661421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661477 : Nat.Prime 661477 := by norm_num
theorem hc1661477 : (K28Cubic.c1 : ZMod 661477) ≠ 0 := by decide
theorem hpExp661477 : ¬ 661477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661481 : Nat.Prime 661481 := by norm_num
theorem hc1661481 : (K28Cubic.c1 : ZMod 661481) ≠ 0 := by decide
theorem hpExp661481 : ¬ 661481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661483 : Nat.Prime 661483 := by norm_num
theorem hc1661483 : (K28Cubic.c1 : ZMod 661483) ≠ 0 := by decide
theorem hpExp661483 : ¬ 661483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661513 : Nat.Prime 661513 := by norm_num
theorem hc1661513 : (K28Cubic.c1 : ZMod 661513) ≠ 0 := by decide
theorem hpExp661513 : ¬ 661513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block53248

/-- Raw-root certificates 53248 through 53503; original columns are stored explicitly. -/
def cert53248 : Fin 256 → RootCert := ![
  { original := ⟨53265, by norm_num⟩, p := 658127, hp := Block53248.hp658127, r := 241011, t := 645627, hrt := by decide, hc1 := Block53248.hc1658127, hpExp := Block53248.hpExp658127, ht := by decide },
  { original := ⟨53266, by norm_num⟩, p := 658127, hp := Block53248.hp658127, r := 572018, t := 203291, hrt := by decide, hc1 := Block53248.hc1658127, hpExp := Block53248.hpExp658127, ht := by decide },
  { original := ⟨53267, by norm_num⟩, p := 658139, hp := Block53248.hp658139, r := 335922, t := 464750, hrt := by decide, hc1 := Block53248.hc1658139, hpExp := Block53248.hpExp658139, ht := by decide },
  { original := ⟨53268, by norm_num⟩, p := 658153, hp := Block53248.hp658153, r := 642776, t := 78065, hrt := by decide, hc1 := Block53248.hc1658153, hpExp := Block53248.hpExp658153, ht := by decide },
  { original := ⟨53269, by norm_num⟩, p := 658159, hp := Block53248.hp658159, r := 555476, t := 510819, hrt := by decide, hc1 := Block53248.hc1658159, hpExp := Block53248.hpExp658159, ht := by decide },
  { original := ⟨53270, by norm_num⟩, p := 658169, hp := Block53248.hp658169, r := 99405, t := 456199, hrt := by decide, hc1 := Block53248.hc1658169, hpExp := Block53248.hpExp658169, ht := by decide },
  { original := ⟨53271, by norm_num⟩, p := 658187, hp := Block53248.hp658187, r := 5759, t := 84337, hrt := by decide, hc1 := Block53248.hc1658187, hpExp := Block53248.hpExp658187, ht := by decide },
  { original := ⟨53272, by norm_num⟩, p := 658199, hp := Block53248.hp658199, r := 608626, t := 644275, hrt := by decide, hc1 := Block53248.hc1658199, hpExp := Block53248.hpExp658199, ht := by decide },
  { original := ⟨53273, by norm_num⟩, p := 658211, hp := Block53248.hp658211, r := 187342, t := 236187, hrt := by decide, hc1 := Block53248.hc1658211, hpExp := Block53248.hpExp658211, ht := by decide },
  { original := ⟨53274, by norm_num⟩, p := 658211, hp := Block53248.hp658211, r := 259919, t := 582226, hrt := by decide, hc1 := Block53248.hc1658211, hpExp := Block53248.hpExp658211, ht := by decide },
  { original := ⟨53275, by norm_num⟩, p := 658211, hp := Block53248.hp658211, r := 383095, t := 498009, hrt := by decide, hc1 := Block53248.hc1658211, hpExp := Block53248.hpExp658211, ht := by decide },
  { original := ⟨53276, by norm_num⟩, p := 658219, hp := Block53248.hp658219, r := 328218, t := 616194, hrt := by decide, hc1 := Block53248.hc1658219, hpExp := Block53248.hpExp658219, ht := by decide },
  { original := ⟨53277, by norm_num⟩, p := 658247, hp := Block53248.hp658247, r := 522450, t := 546504, hrt := by decide, hc1 := Block53248.hc1658247, hpExp := Block53248.hpExp658247, ht := by decide },
  { original := ⟨53278, by norm_num⟩, p := 658247, hp := Block53248.hp658247, r := 566456, t := 206301, hrt := by decide, hc1 := Block53248.hc1658247, hpExp := Block53248.hpExp658247, ht := by decide },
  { original := ⟨53279, by norm_num⟩, p := 658247, hp := Block53248.hp658247, r := 583354, t := 563689, hrt := by decide, hc1 := Block53248.hc1658247, hpExp := Block53248.hpExp658247, ht := by decide },
  { original := ⟨53280, by norm_num⟩, p := 658253, hp := Block53248.hp658253, r := 166190, t := 168781, hrt := by decide, hc1 := Block53248.hc1658253, hpExp := Block53248.hpExp658253, ht := by decide },
  { original := ⟨53281, by norm_num⟩, p := 658253, hp := Block53248.hp658253, r := 222675, t := 317150, hrt := by decide, hc1 := Block53248.hc1658253, hpExp := Block53248.hpExp658253, ht := by decide },
  { original := ⟨53282, by norm_num⟩, p := 658253, hp := Block53248.hp658253, r := 445189, t := 172322, hrt := by decide, hc1 := Block53248.hc1658253, hpExp := Block53248.hpExp658253, ht := by decide },
  { original := ⟨53283, by norm_num⟩, p := 658261, hp := Block53248.hp658261, r := 134210, t := 602620, hrt := by decide, hc1 := Block53248.hc1658261, hpExp := Block53248.hpExp658261, ht := by decide },
  { original := ⟨53284, by norm_num⟩, p := 658303, hp := Block53248.hp658303, r := 552870, t := 443895, hrt := by decide, hc1 := Block53248.hc1658303, hpExp := Block53248.hpExp658303, ht := by decide },
  { original := ⟨53285, by norm_num⟩, p := 658309, hp := Block53248.hp658309, r := 537575, t := 288218, hrt := by decide, hc1 := Block53248.hc1658309, hpExp := Block53248.hpExp658309, ht := by decide },
  { original := ⟨53286, by norm_num⟩, p := 658319, hp := Block53248.hp658319, r := 219795, t := 440330, hrt := by decide, hc1 := Block53248.hc1658319, hpExp := Block53248.hpExp658319, ht := by decide },
  { original := ⟨53287, by norm_num⟩, p := 658349, hp := Block53248.hp658349, r := 389207, t := 570274, hrt := by decide, hc1 := Block53248.hc1658349, hpExp := Block53248.hpExp658349, ht := by decide },
  { original := ⟨53288, by norm_num⟩, p := 658367, hp := Block53248.hp658367, r := 447516, t := 328829, hrt := by decide, hc1 := Block53248.hc1658367, hpExp := Block53248.hpExp658367, ht := by decide },
  { original := ⟨53289, by norm_num⟩, p := 658379, hp := Block53248.hp658379, r := 175996, t := 63156, hrt := by decide, hc1 := Block53248.hc1658379, hpExp := Block53248.hpExp658379, ht := by decide },
  { original := ⟨53290, by norm_num⟩, p := 658403, hp := Block53248.hp658403, r := 139206, t := 110317, hrt := by decide, hc1 := Block53248.hc1658403, hpExp := Block53248.hpExp658403, ht := by decide },
  { original := ⟨53291, by norm_num⟩, p := 658403, hp := Block53248.hp658403, r := 277218, t := 255371, hrt := by decide, hc1 := Block53248.hc1658403, hpExp := Block53248.hpExp658403, ht := by decide },
  { original := ⟨53292, by norm_num⟩, p := 658403, hp := Block53248.hp658403, r := 652531, t := 292715, hrt := by decide, hc1 := Block53248.hc1658403, hpExp := Block53248.hpExp658403, ht := by decide },
  { original := ⟨53293, by norm_num⟩, p := 658433, hp := Block53248.hp658433, r := 550305, t := 179140, hrt := by decide, hc1 := Block53248.hc1658433, hpExp := Block53248.hpExp658433, ht := by decide },
  { original := ⟨53294, by norm_num⟩, p := 658453, hp := Block53248.hp658453, r := 485796, t := 430222, hrt := by decide, hc1 := Block53248.hc1658453, hpExp := Block53248.hpExp658453, ht := by decide },
  { original := ⟨53295, by norm_num⟩, p := 658453, hp := Block53248.hp658453, r := 531967, t := 46600, hrt := by decide, hc1 := Block53248.hc1658453, hpExp := Block53248.hpExp658453, ht := by decide },
  { original := ⟨53296, by norm_num⟩, p := 658453, hp := Block53248.hp658453, r := 548600, t := 181631, hrt := by decide, hc1 := Block53248.hc1658453, hpExp := Block53248.hpExp658453, ht := by decide },
  { original := ⟨53297, by norm_num⟩, p := 658477, hp := Block53248.hp658477, r := 320404, t := 245925, hrt := by decide, hc1 := Block53248.hc1658477, hpExp := Block53248.hpExp658477, ht := by decide },
  { original := ⟨53298, by norm_num⟩, p := 658549, hp := Block53248.hp658549, r := 587432, t := 217093, hrt := by decide, hc1 := Block53248.hc1658549, hpExp := Block53248.hpExp658549, ht := by decide },
  { original := ⟨53299, by norm_num⟩, p := 658579, hp := Block53248.hp658579, r := 411990, t := 456587, hrt := by decide, hc1 := Block53248.hc1658579, hpExp := Block53248.hpExp658579, ht := by decide },
  { original := ⟨53300, by norm_num⟩, p := 658589, hp := Block53248.hp658589, r := 416735, t := 522976, hrt := by decide, hc1 := Block53248.hc1658589, hpExp := Block53248.hpExp658589, ht := by decide },
  { original := ⟨53301, by norm_num⟩, p := 658601, hp := Block53248.hp658601, r := 79739, t := 346415, hrt := by decide, hc1 := Block53248.hc1658601, hpExp := Block53248.hpExp658601, ht := by decide },
  { original := ⟨53302, by norm_num⟩, p := 658607, hp := Block53248.hp658607, r := 258171, t := 391516, hrt := by decide, hc1 := Block53248.hc1658607, hpExp := Block53248.hpExp658607, ht := by decide },
  { original := ⟨53303, by norm_num⟩, p := 658613, hp := Block53248.hp658613, r := 551935, t := 524645, hrt := by decide, hc1 := Block53248.hc1658613, hpExp := Block53248.hpExp658613, ht := by decide },
  { original := ⟨53304, by norm_num⟩, p := 658639, hp := Block53248.hp658639, r := 389749, t := 562376, hrt := by decide, hc1 := Block53248.hc1658639, hpExp := Block53248.hpExp658639, ht := by decide },
  { original := ⟨53305, by norm_num⟩, p := 658681, hp := Block53248.hp658681, r := 551527, t := 648167, hrt := by decide, hc1 := Block53248.hc1658681, hpExp := Block53248.hpExp658681, ht := by decide },
  { original := ⟨53306, by norm_num⟩, p := 658783, hp := Block53248.hp658783, r := 579680, t := 349652, hrt := by decide, hc1 := Block53248.hc1658783, hpExp := Block53248.hpExp658783, ht := by decide },
  { original := ⟨53307, by norm_num⟩, p := 658817, hp := Block53248.hp658817, r := 434730, t := 147461, hrt := by decide, hc1 := Block53248.hc1658817, hpExp := Block53248.hpExp658817, ht := by decide },
  { original := ⟨53308, by norm_num⟩, p := 658831, hp := Block53248.hp658831, r := 64182, t := 155628, hrt := by decide, hc1 := Block53248.hc1658831, hpExp := Block53248.hpExp658831, ht := by decide },
  { original := ⟨53309, by norm_num⟩, p := 658837, hp := Block53248.hp658837, r := 14218, t := 241414, hrt := by decide, hc1 := Block53248.hc1658837, hpExp := Block53248.hpExp658837, ht := by decide },
  { original := ⟨53310, by norm_num⟩, p := 658841, hp := Block53248.hp658841, r := 175859, t := 240976, hrt := by decide, hc1 := Block53248.hc1658841, hpExp := Block53248.hpExp658841, ht := by decide },
  { original := ⟨53311, by norm_num⟩, p := 658841, hp := Block53248.hp658841, r := 472766, t := 283468, hrt := by decide, hc1 := Block53248.hc1658841, hpExp := Block53248.hpExp658841, ht := by decide },
  { original := ⟨53312, by norm_num⟩, p := 658841, hp := Block53248.hp658841, r := 594358, t := 134397, hrt := by decide, hc1 := Block53248.hc1658841, hpExp := Block53248.hpExp658841, ht := by decide },
  { original := ⟨53313, by norm_num⟩, p := 658873, hp := Block53248.hp658873, r := 131358, t := 77140, hrt := by decide, hc1 := Block53248.hc1658873, hpExp := Block53248.hpExp658873, ht := by decide },
  { original := ⟨53314, by norm_num⟩, p := 658883, hp := Block53248.hp658883, r := 214762, t := 93582, hrt := by decide, hc1 := Block53248.hc1658883, hpExp := Block53248.hpExp658883, ht := by decide },
  { original := ⟨53315, by norm_num⟩, p := 658897, hp := Block53248.hp658897, r := 538630, t := 23781, hrt := by decide, hc1 := Block53248.hc1658897, hpExp := Block53248.hpExp658897, ht := by decide },
  { original := ⟨53316, by norm_num⟩, p := 658913, hp := Block53248.hp658913, r := 35056, t := 325369, hrt := by decide, hc1 := Block53248.hc1658913, hpExp := Block53248.hpExp658913, ht := by decide },
  { original := ⟨53317, by norm_num⟩, p := 658943, hp := Block53248.hp658943, r := 292946, t := 355889, hrt := by decide, hc1 := Block53248.hc1658943, hpExp := Block53248.hpExp658943, ht := by decide },
  { original := ⟨53318, by norm_num⟩, p := 658961, hp := Block53248.hp658961, r := 29251, t := 612890, hrt := by decide, hc1 := Block53248.hc1658961, hpExp := Block53248.hpExp658961, ht := by decide },
  { original := ⟨53319, by norm_num⟩, p := 658961, hp := Block53248.hp658961, r := 104961, t := 206528, hrt := by decide, hc1 := Block53248.hc1658961, hpExp := Block53248.hpExp658961, ht := by decide },
  { original := ⟨53320, by norm_num⟩, p := 658961, hp := Block53248.hp658961, r := 473858, t := 498504, hrt := by decide, hc1 := Block53248.hc1658961, hpExp := Block53248.hpExp658961, ht := by decide },
  { original := ⟨53321, by norm_num⟩, p := 658963, hp := Block53248.hp658963, r := 8686, t := 306187, hrt := by decide, hc1 := Block53248.hc1658963, hpExp := Block53248.hpExp658963, ht := by decide },
  { original := ⟨53322, by norm_num⟩, p := 658963, hp := Block53248.hp658963, r := 86058, t := 187214, hrt := by decide, hc1 := Block53248.hc1658963, hpExp := Block53248.hpExp658963, ht := by decide },
  { original := ⟨53323, by norm_num⟩, p := 658963, hp := Block53248.hp658963, r := 413295, t := 165562, hrt := by decide, hc1 := Block53248.hc1658963, hpExp := Block53248.hpExp658963, ht := by decide },
  { original := ⟨53324, by norm_num⟩, p := 658979, hp := Block53248.hp658979, r := 652658, t := 642410, hrt := by decide, hc1 := Block53248.hc1658979, hpExp := Block53248.hpExp658979, ht := by decide },
  { original := ⟨53325, by norm_num⟩, p := 658997, hp := Block53248.hp658997, r := 500528, t := 442058, hrt := by decide, hc1 := Block53248.hc1658997, hpExp := Block53248.hpExp658997, ht := by decide },
  { original := ⟨53326, by norm_num⟩, p := 659011, hp := Block53248.hp659011, r := 586627, t := 3552, hrt := by decide, hc1 := Block53248.hc1659011, hpExp := Block53248.hpExp659011, ht := by decide },
  { original := ⟨53327, by norm_num⟩, p := 659047, hp := Block53248.hp659047, r := 165132, t := 499791, hrt := by decide, hc1 := Block53248.hc1659047, hpExp := Block53248.hpExp659047, ht := by decide },
  { original := ⟨53328, by norm_num⟩, p := 659059, hp := Block53248.hp659059, r := 267917, t := 490038, hrt := by decide, hc1 := Block53248.hc1659059, hpExp := Block53248.hpExp659059, ht := by decide },
  { original := ⟨53329, by norm_num⟩, p := 659059, hp := Block53248.hp659059, r := 301936, t := 23856, hrt := by decide, hc1 := Block53248.hc1659059, hpExp := Block53248.hpExp659059, ht := by decide },
  { original := ⟨53330, by norm_num⟩, p := 659059, hp := Block53248.hp659059, r := 601605, t := 145165, hrt := by decide, hc1 := Block53248.hc1659059, hpExp := Block53248.hpExp659059, ht := by decide },
  { original := ⟨53331, by norm_num⟩, p := 659069, hp := Block53248.hp659069, r := 97146, t := 645511, hrt := by decide, hc1 := Block53248.hc1659069, hpExp := Block53248.hpExp659069, ht := by decide },
  { original := ⟨53332, by norm_num⟩, p := 659077, hp := Block53248.hp659077, r := 430259, t := 232668, hrt := by decide, hc1 := Block53248.hc1659077, hpExp := Block53248.hpExp659077, ht := by decide },
  { original := ⟨53333, by norm_num⟩, p := 659101, hp := Block53248.hp659101, r := 37054, t := 165150, hrt := by decide, hc1 := Block53248.hc1659101, hpExp := Block53248.hpExp659101, ht := by decide },
  { original := ⟨53334, by norm_num⟩, p := 659101, hp := Block53248.hp659101, r := 486835, t := 655255, hrt := by decide, hc1 := Block53248.hc1659101, hpExp := Block53248.hpExp659101, ht := by decide },
  { original := ⟨53335, by norm_num⟩, p := 659101, hp := Block53248.hp659101, r := 487435, t := 497797, hrt := by decide, hc1 := Block53248.hc1659101, hpExp := Block53248.hpExp659101, ht := by decide },
  { original := ⟨53336, by norm_num⟩, p := 659159, hp := Block53248.hp659159, r := 467085, t := 471738, hrt := by decide, hc1 := Block53248.hc1659159, hpExp := Block53248.hpExp659159, ht := by decide },
  { original := ⟨53337, by norm_num⟩, p := 659171, hp := Block53248.hp659171, r := 253316, t := 323255, hrt := by decide, hc1 := Block53248.hc1659171, hpExp := Block53248.hpExp659171, ht := by decide },
  { original := ⟨53338, by norm_num⟩, p := 659189, hp := Block53248.hp659189, r := 299090, t := 76599, hrt := by decide, hc1 := Block53248.hc1659189, hpExp := Block53248.hpExp659189, ht := by decide },
  { original := ⟨53339, by norm_num⟩, p := 659221, hp := Block53248.hp659221, r := 401191, t := 582433, hrt := by decide, hc1 := Block53248.hc1659221, hpExp := Block53248.hpExp659221, ht := by decide },
  { original := ⟨53340, by norm_num⟩, p := 659251, hp := Block53248.hp659251, r := 465447, t := 441273, hrt := by decide, hc1 := Block53248.hc1659251, hpExp := Block53248.hpExp659251, ht := by decide },
  { original := ⟨53341, by norm_num⟩, p := 659279, hp := Block53248.hp659279, r := 369417, t := 247509, hrt := by decide, hc1 := Block53248.hc1659279, hpExp := Block53248.hpExp659279, ht := by decide },
  { original := ⟨53342, by norm_num⟩, p := 659299, hp := Block53248.hp659299, r := 601167, t := 598667, hrt := by decide, hc1 := Block53248.hc1659299, hpExp := Block53248.hpExp659299, ht := by decide },
  { original := ⟨53343, by norm_num⟩, p := 659327, hp := Block53248.hp659327, r := 145698, t := 117174, hrt := by decide, hc1 := Block53248.hc1659327, hpExp := Block53248.hpExp659327, ht := by decide },
  { original := ⟨53344, by norm_num⟩, p := 659327, hp := Block53248.hp659327, r := 231092, t := 621615, hrt := by decide, hc1 := Block53248.hc1659327, hpExp := Block53248.hpExp659327, ht := by decide },
  { original := ⟨53345, by norm_num⟩, p := 659327, hp := Block53248.hp659327, r := 625410, t := 579865, hrt := by decide, hc1 := Block53248.hc1659327, hpExp := Block53248.hpExp659327, ht := by decide },
  { original := ⟨53346, by norm_num⟩, p := 659333, hp := Block53248.hp659333, r := 178930, t := 229682, hrt := by decide, hc1 := Block53248.hc1659333, hpExp := Block53248.hpExp659333, ht := by decide },
  { original := ⟨53347, by norm_num⟩, p := 659353, hp := Block53248.hp659353, r := 491561, t := 455079, hrt := by decide, hc1 := Block53248.hc1659353, hpExp := Block53248.hpExp659353, ht := by decide },
  { original := ⟨53348, by norm_num⟩, p := 659419, hp := Block53248.hp659419, r := 309990, t := 332607, hrt := by decide, hc1 := Block53248.hc1659419, hpExp := Block53248.hpExp659419, ht := by decide },
  { original := ⟨53349, by norm_num⟩, p := 659419, hp := Block53248.hp659419, r := 420045, t := 404587, hrt := by decide, hc1 := Block53248.hc1659419, hpExp := Block53248.hpExp659419, ht := by decide },
  { original := ⟨53350, by norm_num⟩, p := 659419, hp := Block53248.hp659419, r := 573634, t := 581644, hrt := by decide, hc1 := Block53248.hc1659419, hpExp := Block53248.hpExp659419, ht := by decide },
  { original := ⟨53351, by norm_num⟩, p := 659423, hp := Block53248.hp659423, r := 464574, t := 370730, hrt := by decide, hc1 := Block53248.hc1659423, hpExp := Block53248.hpExp659423, ht := by decide },
  { original := ⟨53352, by norm_num⟩, p := 659437, hp := Block53248.hp659437, r := 436548, t := 8368, hrt := by decide, hc1 := Block53248.hc1659437, hpExp := Block53248.hpExp659437, ht := by decide },
  { original := ⟨53353, by norm_num⟩, p := 659437, hp := Block53248.hp659437, r := 586363, t := 111146, hrt := by decide, hc1 := Block53248.hc1659437, hpExp := Block53248.hpExp659437, ht := by decide },
  { original := ⟨53354, by norm_num⟩, p := 659437, hp := Block53248.hp659437, r := 608699, t := 539923, hrt := by decide, hc1 := Block53248.hc1659437, hpExp := Block53248.hpExp659437, ht := by decide },
  { original := ⟨53355, by norm_num⟩, p := 659467, hp := Block53248.hp659467, r := 419040, t := 104756, hrt := by decide, hc1 := Block53248.hc1659467, hpExp := Block53248.hpExp659467, ht := by decide },
  { original := ⟨53356, by norm_num⟩, p := 659497, hp := Block53248.hp659497, r := 187620, t := 252818, hrt := by decide, hc1 := Block53248.hc1659497, hpExp := Block53248.hpExp659497, ht := by decide },
  { original := ⟨53357, by norm_num⟩, p := 659513, hp := Block53248.hp659513, r := 21980, t := 249459, hrt := by decide, hc1 := Block53248.hc1659513, hpExp := Block53248.hpExp659513, ht := by decide },
  { original := ⟨53358, by norm_num⟩, p := 659521, hp := Block53248.hp659521, r := 125993, t := 289540, hrt := by decide, hc1 := Block53248.hc1659521, hpExp := Block53248.hpExp659521, ht := by decide },
  { original := ⟨53359, by norm_num⟩, p := 659521, hp := Block53248.hp659521, r := 427532, t := 617247, hrt := by decide, hc1 := Block53248.hc1659521, hpExp := Block53248.hpExp659521, ht := by decide },
  { original := ⟨53360, by norm_num⟩, p := 659521, hp := Block53248.hp659521, r := 536796, t := 412255, hrt := by decide, hc1 := Block53248.hc1659521, hpExp := Block53248.hpExp659521, ht := by decide },
  { original := ⟨53361, by norm_num⟩, p := 659531, hp := Block53248.hp659531, r := 159969, t := 498155, hrt := by decide, hc1 := Block53248.hc1659531, hpExp := Block53248.hpExp659531, ht := by decide },
  { original := ⟨53362, by norm_num⟩, p := 659539, hp := Block53248.hp659539, r := 37767, t := 102431, hrt := by decide, hc1 := Block53248.hc1659539, hpExp := Block53248.hpExp659539, ht := by decide },
  { original := ⟨53363, by norm_num⟩, p := 659539, hp := Block53248.hp659539, r := 528137, t := 143859, hrt := by decide, hc1 := Block53248.hc1659539, hpExp := Block53248.hpExp659539, ht := by decide },
  { original := ⟨53364, by norm_num⟩, p := 659539, hp := Block53248.hp659539, r := 580046, t := 413249, hrt := by decide, hc1 := Block53248.hc1659539, hpExp := Block53248.hpExp659539, ht := by decide },
  { original := ⟨53365, by norm_num⟩, p := 659563, hp := Block53248.hp659563, r := 218952, t := 2967, hrt := by decide, hc1 := Block53248.hc1659563, hpExp := Block53248.hpExp659563, ht := by decide },
  { original := ⟨53366, by norm_num⟩, p := 659591, hp := Block53248.hp659591, r := 248691, t := 176984, hrt := by decide, hc1 := Block53248.hc1659591, hpExp := Block53248.hpExp659591, ht := by decide },
  { original := ⟨53367, by norm_num⟩, p := 659609, hp := Block53248.hp659609, r := 540759, t := 332656, hrt := by decide, hc1 := Block53248.hc1659609, hpExp := Block53248.hpExp659609, ht := by decide },
  { original := ⟨53368, by norm_num⟩, p := 659611, hp := Block53248.hp659611, r := 575063, t := 359826, hrt := by decide, hc1 := Block53248.hc1659611, hpExp := Block53248.hpExp659611, ht := by decide },
  { original := ⟨53369, by norm_num⟩, p := 659621, hp := Block53248.hp659621, r := 308074, t := 416640, hrt := by decide, hc1 := Block53248.hc1659621, hpExp := Block53248.hpExp659621, ht := by decide },
  { original := ⟨53370, by norm_num⟩, p := 659629, hp := Block53248.hp659629, r := 144279, t := 475766, hrt := by decide, hc1 := Block53248.hc1659629, hpExp := Block53248.hpExp659629, ht := by decide },
  { original := ⟨53371, by norm_num⟩, p := 659639, hp := Block53248.hp659639, r := 617939, t := 563544, hrt := by decide, hc1 := Block53248.hc1659639, hpExp := Block53248.hpExp659639, ht := by decide },
  { original := ⟨53372, by norm_num⟩, p := 659653, hp := Block53248.hp659653, r := 354944, t := 201705, hrt := by decide, hc1 := Block53248.hc1659653, hpExp := Block53248.hpExp659653, ht := by decide },
  { original := ⟨53373, by norm_num⟩, p := 659657, hp := Block53248.hp659657, r := 222368, t := 377712, hrt := by decide, hc1 := Block53248.hc1659657, hpExp := Block53248.hpExp659657, ht := by decide },
  { original := ⟨53374, by norm_num⟩, p := 659669, hp := Block53248.hp659669, r := 256145, t := 203788, hrt := by decide, hc1 := Block53248.hc1659669, hpExp := Block53248.hpExp659669, ht := by decide },
  { original := ⟨53375, by norm_num⟩, p := 659689, hp := Block53248.hp659689, r := 574043, t := 277606, hrt := by decide, hc1 := Block53248.hc1659689, hpExp := Block53248.hpExp659689, ht := by decide },
  { original := ⟨53376, by norm_num⟩, p := 659713, hp := Block53248.hp659713, r := 292854, t := 327704, hrt := by decide, hc1 := Block53248.hc1659713, hpExp := Block53248.hpExp659713, ht := by decide },
  { original := ⟨53377, by norm_num⟩, p := 659741, hp := Block53248.hp659741, r := 164777, t := 479823, hrt := by decide, hc1 := Block53248.hc1659741, hpExp := Block53248.hpExp659741, ht := by decide },
  { original := ⟨53378, by norm_num⟩, p := 659759, hp := Block53248.hp659759, r := 158773, t := 509051, hrt := by decide, hc1 := Block53248.hc1659759, hpExp := Block53248.hpExp659759, ht := by decide },
  { original := ⟨53379, by norm_num⟩, p := 659761, hp := Block53248.hp659761, r := 574927, t := 225097, hrt := by decide, hc1 := Block53248.hc1659761, hpExp := Block53248.hpExp659761, ht := by decide },
  { original := ⟨53380, by norm_num⟩, p := 659783, hp := Block53248.hp659783, r := 92667, t := 466779, hrt := by decide, hc1 := Block53248.hc1659783, hpExp := Block53248.hpExp659783, ht := by decide },
  { original := ⟨53381, by norm_num⟩, p := 659783, hp := Block53248.hp659783, r := 526321, t := 360471, hrt := by decide, hc1 := Block53248.hc1659783, hpExp := Block53248.hpExp659783, ht := by decide },
  { original := ⟨53382, by norm_num⟩, p := 659783, hp := Block53248.hp659783, r := 556090, t := 492316, hrt := by decide, hc1 := Block53248.hc1659783, hpExp := Block53248.hpExp659783, ht := by decide },
  { original := ⟨53383, by norm_num⟩, p := 659819, hp := Block53248.hp659819, r := 113396, t := 606572, hrt := by decide, hc1 := Block53248.hc1659819, hpExp := Block53248.hpExp659819, ht := by decide },
  { original := ⟨53384, by norm_num⟩, p := 659831, hp := Block53248.hp659831, r := 583470, t := 316153, hrt := by decide, hc1 := Block53248.hc1659831, hpExp := Block53248.hpExp659831, ht := by decide },
  { original := ⟨53385, by norm_num⟩, p := 659843, hp := Block53248.hp659843, r := 110358, t := 140991, hrt := by decide, hc1 := Block53248.hc1659843, hpExp := Block53248.hpExp659843, ht := by decide },
  { original := ⟨53386, by norm_num⟩, p := 659881, hp := Block53248.hp659881, r := 156620, t := 20863, hrt := by decide, hc1 := Block53248.hc1659881, hpExp := Block53248.hpExp659881, ht := by decide },
  { original := ⟨53387, by norm_num⟩, p := 659899, hp := Block53248.hp659899, r := 483088, t := 312736, hrt := by decide, hc1 := Block53248.hc1659899, hpExp := Block53248.hpExp659899, ht := by decide },
  { original := ⟨53388, by norm_num⟩, p := 659917, hp := Block53248.hp659917, r := 383303, t := 314096, hrt := by decide, hc1 := Block53248.hc1659917, hpExp := Block53248.hpExp659917, ht := by decide },
  { original := ⟨53389, by norm_num⟩, p := 659941, hp := Block53248.hp659941, r := 640683, t := 645818, hrt := by decide, hc1 := Block53248.hc1659941, hpExp := Block53248.hpExp659941, ht := by decide },
  { original := ⟨53390, by norm_num⟩, p := 659947, hp := Block53248.hp659947, r := 365929, t := 83210, hrt := by decide, hc1 := Block53248.hc1659947, hpExp := Block53248.hpExp659947, ht := by decide },
  { original := ⟨53391, by norm_num⟩, p := 659947, hp := Block53248.hp659947, r := 374440, t := 506766, hrt := by decide, hc1 := Block53248.hc1659947, hpExp := Block53248.hpExp659947, ht := by decide },
  { original := ⟨53392, by norm_num⟩, p := 659947, hp := Block53248.hp659947, r := 499715, t := 69971, hrt := by decide, hc1 := Block53248.hc1659947, hpExp := Block53248.hpExp659947, ht := by decide },
  { original := ⟨53393, by norm_num⟩, p := 659951, hp := Block53248.hp659951, r := 466301, t := 8485, hrt := by decide, hc1 := Block53248.hc1659951, hpExp := Block53248.hpExp659951, ht := by decide },
  { original := ⟨53394, by norm_num⟩, p := 659951, hp := Block53248.hp659951, r := 481231, t := 511273, hrt := by decide, hc1 := Block53248.hc1659951, hpExp := Block53248.hpExp659951, ht := by decide },
  { original := ⟨53395, by norm_num⟩, p := 659951, hp := Block53248.hp659951, r := 525645, t := 140193, hrt := by decide, hc1 := Block53248.hc1659951, hpExp := Block53248.hpExp659951, ht := by decide },
  { original := ⟨53396, by norm_num⟩, p := 659963, hp := Block53248.hp659963, r := 524360, t := 238582, hrt := by decide, hc1 := Block53248.hc1659963, hpExp := Block53248.hpExp659963, ht := by decide },
  { original := ⟨53397, by norm_num⟩, p := 659999, hp := Block53248.hp659999, r := 234877, t := 321575, hrt := by decide, hc1 := Block53248.hc1659999, hpExp := Block53248.hpExp659999, ht := by decide },
  { original := ⟨53398, by norm_num⟩, p := 660013, hp := Block53248.hp660013, r := 226295, t := 47248, hrt := by decide, hc1 := Block53248.hc1660013, hpExp := Block53248.hpExp660013, ht := by decide },
  { original := ⟨53399, by norm_num⟩, p := 660029, hp := Block53248.hp660029, r := 201587, t := 613552, hrt := by decide, hc1 := Block53248.hc1660029, hpExp := Block53248.hpExp660029, ht := by decide },
  { original := ⟨53400, by norm_num⟩, p := 660053, hp := Block53248.hp660053, r := 442356, t := 292979, hrt := by decide, hc1 := Block53248.hc1660053, hpExp := Block53248.hpExp660053, ht := by decide },
  { original := ⟨53401, by norm_num⟩, p := 660061, hp := Block53248.hp660061, r := 393543, t := 457114, hrt := by decide, hc1 := Block53248.hc1660061, hpExp := Block53248.hpExp660061, ht := by decide },
  { original := ⟨53402, by norm_num⟩, p := 660067, hp := Block53248.hp660067, r := 656054, t := 647235, hrt := by decide, hc1 := Block53248.hc1660067, hpExp := Block53248.hpExp660067, ht := by decide },
  { original := ⟨53403, by norm_num⟩, p := 660071, hp := Block53248.hp660071, r := 365973, t := 533345, hrt := by decide, hc1 := Block53248.hc1660071, hpExp := Block53248.hpExp660071, ht := by decide },
  { original := ⟨53404, by norm_num⟩, p := 660073, hp := Block53248.hp660073, r := 192538, t := 494853, hrt := by decide, hc1 := Block53248.hc1660073, hpExp := Block53248.hpExp660073, ht := by decide },
  { original := ⟨53405, by norm_num⟩, p := 660073, hp := Block53248.hp660073, r := 544742, t := 505049, hrt := by decide, hc1 := Block53248.hc1660073, hpExp := Block53248.hpExp660073, ht := by decide },
  { original := ⟨53406, by norm_num⟩, p := 660073, hp := Block53248.hp660073, r := 566696, t := 320244, hrt := by decide, hc1 := Block53248.hc1660073, hpExp := Block53248.hpExp660073, ht := by decide },
  { original := ⟨53407, by norm_num⟩, p := 660097, hp := Block53248.hp660097, r := 600288, t := 172155, hrt := by decide, hc1 := Block53248.hc1660097, hpExp := Block53248.hpExp660097, ht := by decide },
  { original := ⟨53408, by norm_num⟩, p := 660103, hp := Block53248.hp660103, r := 39720, t := 278557, hrt := by decide, hc1 := Block53248.hc1660103, hpExp := Block53248.hpExp660103, ht := by decide },
  { original := ⟨53409, by norm_num⟩, p := 660131, hp := Block53248.hp660131, r := 238123, t := 556543, hrt := by decide, hc1 := Block53248.hc1660131, hpExp := Block53248.hpExp660131, ht := by decide },
  { original := ⟨53410, by norm_num⟩, p := 660167, hp := Block53248.hp660167, r := 2295, t := 226737, hrt := by decide, hc1 := Block53248.hc1660167, hpExp := Block53248.hpExp660167, ht := by decide },
  { original := ⟨53411, by norm_num⟩, p := 660181, hp := Block53248.hp660181, r := 433567, t := 472632, hrt := by decide, hc1 := Block53248.hc1660181, hpExp := Block53248.hpExp660181, ht := by decide },
  { original := ⟨53412, by norm_num⟩, p := 660197, hp := Block53248.hp660197, r := 585684, t := 232550, hrt := by decide, hc1 := Block53248.hc1660197, hpExp := Block53248.hpExp660197, ht := by decide },
  { original := ⟨53413, by norm_num⟩, p := 660199, hp := Block53248.hp660199, r := 172858, t := 259777, hrt := by decide, hc1 := Block53248.hc1660199, hpExp := Block53248.hpExp660199, ht := by decide },
  { original := ⟨53414, by norm_num⟩, p := 660217, hp := Block53248.hp660217, r := 406853, t := 181736, hrt := by decide, hc1 := Block53248.hc1660217, hpExp := Block53248.hpExp660217, ht := by decide },
  { original := ⟨53415, by norm_num⟩, p := 660241, hp := Block53248.hp660241, r := 130849, t := 257989, hrt := by decide, hc1 := Block53248.hc1660241, hpExp := Block53248.hpExp660241, ht := by decide },
  { original := ⟨53416, by norm_num⟩, p := 660241, hp := Block53248.hp660241, r := 351477, t := 380213, hrt := by decide, hc1 := Block53248.hc1660241, hpExp := Block53248.hpExp660241, ht := by decide },
  { original := ⟨53417, by norm_num⟩, p := 660241, hp := Block53248.hp660241, r := 520273, t := 22039, hrt := by decide, hc1 := Block53248.hc1660241, hpExp := Block53248.hpExp660241, ht := by decide },
  { original := ⟨53418, by norm_num⟩, p := 660251, hp := Block53248.hp660251, r := 268523, t := 305024, hrt := by decide, hc1 := Block53248.hc1660251, hpExp := Block53248.hpExp660251, ht := by decide },
  { original := ⟨53419, by norm_num⟩, p := 660271, hp := Block53248.hp660271, r := 400441, t := 359561, hrt := by decide, hc1 := Block53248.hc1660271, hpExp := Block53248.hpExp660271, ht := by decide },
  { original := ⟨53420, by norm_num⟩, p := 660299, hp := Block53248.hp660299, r := 219817, t := 255314, hrt := by decide, hc1 := Block53248.hc1660299, hpExp := Block53248.hpExp660299, ht := by decide },
  { original := ⟨53421, by norm_num⟩, p := 660347, hp := Block53248.hp660347, r := 49200, t := 636348, hrt := by decide, hc1 := Block53248.hc1660347, hpExp := Block53248.hpExp660347, ht := by decide },
  { original := ⟨53422, by norm_num⟩, p := 660367, hp := Block53248.hp660367, r := 315539, t := 9393, hrt := by decide, hc1 := Block53248.hc1660367, hpExp := Block53248.hpExp660367, ht := by decide },
  { original := ⟨53423, by norm_num⟩, p := 660379, hp := Block53248.hp660379, r := 571378, t := 184900, hrt := by decide, hc1 := Block53248.hc1660379, hpExp := Block53248.hpExp660379, ht := by decide },
  { original := ⟨53424, by norm_num⟩, p := 660409, hp := Block53248.hp660409, r := 25620, t := 28537, hrt := by decide, hc1 := Block53248.hc1660409, hpExp := Block53248.hpExp660409, ht := by decide },
  { original := ⟨53425, by norm_num⟩, p := 660409, hp := Block53248.hp660409, r := 290242, t := 445748, hrt := by decide, hc1 := Block53248.hc1660409, hpExp := Block53248.hpExp660409, ht := by decide },
  { original := ⟨53426, by norm_num⟩, p := 660409, hp := Block53248.hp660409, r := 630860, t := 186124, hrt := by decide, hc1 := Block53248.hc1660409, hpExp := Block53248.hpExp660409, ht := by decide },
  { original := ⟨53427, by norm_num⟩, p := 660493, hp := Block53248.hp660493, r := 169139, t := 390894, hrt := by decide, hc1 := Block53248.hc1660493, hpExp := Block53248.hpExp660493, ht := by decide },
  { original := ⟨53428, by norm_num⟩, p := 660503, hp := Block53248.hp660503, r := 261942, t := 354008, hrt := by decide, hc1 := Block53248.hc1660503, hpExp := Block53248.hpExp660503, ht := by decide },
  { original := ⟨53429, by norm_num⟩, p := 660503, hp := Block53248.hp660503, r := 482090, t := 96968, hrt := by decide, hc1 := Block53248.hc1660503, hpExp := Block53248.hpExp660503, ht := by decide },
  { original := ⟨53430, by norm_num⟩, p := 660503, hp := Block53248.hp660503, r := 565572, t := 209527, hrt := by decide, hc1 := Block53248.hc1660503, hpExp := Block53248.hpExp660503, ht := by decide },
  { original := ⟨53431, by norm_num⟩, p := 660509, hp := Block53248.hp660509, r := 567363, t := 270536, hrt := by decide, hc1 := Block53248.hc1660509, hpExp := Block53248.hpExp660509, ht := by decide },
  { original := ⟨53432, by norm_num⟩, p := 660529, hp := Block53248.hp660529, r := 212850, t := 606602, hrt := by decide, hc1 := Block53248.hc1660529, hpExp := Block53248.hpExp660529, ht := by decide },
  { original := ⟨53433, by norm_num⟩, p := 660547, hp := Block53248.hp660547, r := 559786, t := 46508, hrt := by decide, hc1 := Block53248.hc1660547, hpExp := Block53248.hpExp660547, ht := by decide },
  { original := ⟨53434, by norm_num⟩, p := 660559, hp := Block53248.hp660559, r := 510245, t := 518027, hrt := by decide, hc1 := Block53248.hc1660559, hpExp := Block53248.hpExp660559, ht := by decide },
  { original := ⟨53435, by norm_num⟩, p := 660589, hp := Block53248.hp660589, r := 590143, t := 312299, hrt := by decide, hc1 := Block53248.hc1660589, hpExp := Block53248.hpExp660589, ht := by decide },
  { original := ⟨53436, by norm_num⟩, p := 660593, hp := Block53248.hp660593, r := 538392, t := 283355, hrt := by decide, hc1 := Block53248.hc1660593, hpExp := Block53248.hpExp660593, ht := by decide },
  { original := ⟨53437, by norm_num⟩, p := 660599, hp := Block53248.hp660599, r := 52838, t := 552552, hrt := by decide, hc1 := Block53248.hc1660599, hpExp := Block53248.hpExp660599, ht := by decide },
  { original := ⟨53438, by norm_num⟩, p := 660601, hp := Block53248.hp660601, r := 448726, t := 533669, hrt := by decide, hc1 := Block53248.hc1660601, hpExp := Block53248.hpExp660601, ht := by decide },
  { original := ⟨53439, by norm_num⟩, p := 660607, hp := Block53248.hp660607, r := 193036, t := 402886, hrt := by decide, hc1 := Block53248.hc1660607, hpExp := Block53248.hpExp660607, ht := by decide },
  { original := ⟨53440, by norm_num⟩, p := 660617, hp := Block53248.hp660617, r := 77584, t := 216045, hrt := by decide, hc1 := Block53248.hc1660617, hpExp := Block53248.hpExp660617, ht := by decide },
  { original := ⟨53441, by norm_num⟩, p := 660617, hp := Block53248.hp660617, r := 128611, t := 602157, hrt := by decide, hc1 := Block53248.hc1660617, hpExp := Block53248.hpExp660617, ht := by decide },
  { original := ⟨53442, by norm_num⟩, p := 660617, hp := Block53248.hp660617, r := 371727, t := 503032, hrt := by decide, hc1 := Block53248.hc1660617, hpExp := Block53248.hpExp660617, ht := by decide },
  { original := ⟨53443, by norm_num⟩, p := 660619, hp := Block53248.hp660619, r := 650734, t := 616475, hrt := by decide, hc1 := Block53248.hc1660619, hpExp := Block53248.hpExp660619, ht := by decide },
  { original := ⟨53444, by norm_num⟩, p := 660643, hp := Block53248.hp660643, r := 66815, t := 529566, hrt := by decide, hc1 := Block53248.hc1660643, hpExp := Block53248.hpExp660643, ht := by decide },
  { original := ⟨53445, by norm_num⟩, p := 660659, hp := Block53248.hp660659, r := 230750, t := 605182, hrt := by decide, hc1 := Block53248.hc1660659, hpExp := Block53248.hpExp660659, ht := by decide },
  { original := ⟨53446, by norm_num⟩, p := 660659, hp := Block53248.hp660659, r := 302733, t := 275575, hrt := by decide, hc1 := Block53248.hc1660659, hpExp := Block53248.hpExp660659, ht := by decide },
  { original := ⟨53447, by norm_num⟩, p := 660659, hp := Block53248.hp660659, r := 409512, t := 440561, hrt := by decide, hc1 := Block53248.hc1660659, hpExp := Block53248.hpExp660659, ht := by decide },
  { original := ⟨53448, by norm_num⟩, p := 660683, hp := Block53248.hp660683, r := 326002, t := 356840, hrt := by decide, hc1 := Block53248.hc1660683, hpExp := Block53248.hpExp660683, ht := by decide },
  { original := ⟨53449, by norm_num⟩, p := 660719, hp := Block53248.hp660719, r := 95910, t := 195865, hrt := by decide, hc1 := Block53248.hc1660719, hpExp := Block53248.hpExp660719, ht := by decide },
  { original := ⟨53450, by norm_num⟩, p := 660719, hp := Block53248.hp660719, r := 283388, t := 446773, hrt := by decide, hc1 := Block53248.hc1660719, hpExp := Block53248.hpExp660719, ht := by decide },
  { original := ⟨53451, by norm_num⟩, p := 660719, hp := Block53248.hp660719, r := 630246, t := 18081, hrt := by decide, hc1 := Block53248.hc1660719, hpExp := Block53248.hpExp660719, ht := by decide },
  { original := ⟨53452, by norm_num⟩, p := 660731, hp := Block53248.hp660731, r := 8431, t := 146075, hrt := by decide, hc1 := Block53248.hc1660731, hpExp := Block53248.hpExp660731, ht := by decide },
  { original := ⟨53453, by norm_num⟩, p := 660731, hp := Block53248.hp660731, r := 13516, t := 287449, hrt := by decide, hc1 := Block53248.hc1660731, hpExp := Block53248.hpExp660731, ht := by decide },
  { original := ⟨53454, by norm_num⟩, p := 660731, hp := Block53248.hp660731, r := 287178, t := 227207, hrt := by decide, hc1 := Block53248.hc1660731, hpExp := Block53248.hpExp660731, ht := by decide },
  { original := ⟨53455, by norm_num⟩, p := 660787, hp := Block53248.hp660787, r := 360724, t := 465056, hrt := by decide, hc1 := Block53248.hc1660787, hpExp := Block53248.hpExp660787, ht := by decide },
  { original := ⟨53456, by norm_num⟩, p := 660787, hp := Block53248.hp660787, r := 620701, t := 422127, hrt := by decide, hc1 := Block53248.hc1660787, hpExp := Block53248.hpExp660787, ht := by decide },
  { original := ⟨53457, by norm_num⟩, p := 660787, hp := Block53248.hp660787, r := 621500, t := 434391, hrt := by decide, hc1 := Block53248.hc1660787, hpExp := Block53248.hpExp660787, ht := by decide },
  { original := ⟨53458, by norm_num⟩, p := 660799, hp := Block53248.hp660799, r := 15755, t := 391691, hrt := by decide, hc1 := Block53248.hc1660799, hpExp := Block53248.hpExp660799, ht := by decide },
  { original := ⟨53459, by norm_num⟩, p := 660799, hp := Block53248.hp660799, r := 112818, t := 121383, hrt := by decide, hc1 := Block53248.hc1660799, hpExp := Block53248.hpExp660799, ht := by decide },
  { original := ⟨53460, by norm_num⟩, p := 660799, hp := Block53248.hp660799, r := 163345, t := 147725, hrt := by decide, hc1 := Block53248.hc1660799, hpExp := Block53248.hpExp660799, ht := by decide },
  { original := ⟨53461, by norm_num⟩, p := 660809, hp := Block53248.hp660809, r := 389928, t := 594925, hrt := by decide, hc1 := Block53248.hc1660809, hpExp := Block53248.hpExp660809, ht := by decide },
  { original := ⟨53462, by norm_num⟩, p := 660811, hp := Block53248.hp660811, r := 6047, t := 103336, hrt := by decide, hc1 := Block53248.hc1660811, hpExp := Block53248.hpExp660811, ht := by decide },
  { original := ⟨53463, by norm_num⟩, p := 660817, hp := Block53248.hp660817, r := 75856, t := 510606, hrt := by decide, hc1 := Block53248.hc1660817, hpExp := Block53248.hpExp660817, ht := by decide },
  { original := ⟨53464, by norm_num⟩, p := 660817, hp := Block53248.hp660817, r := 337485, t := 63026, hrt := by decide, hc1 := Block53248.hc1660817, hpExp := Block53248.hpExp660817, ht := by decide },
  { original := ⟨53465, by norm_num⟩, p := 660817, hp := Block53248.hp660817, r := 537242, t := 87185, hrt := by decide, hc1 := Block53248.hc1660817, hpExp := Block53248.hpExp660817, ht := by decide },
  { original := ⟨53466, by norm_num⟩, p := 660833, hp := Block53248.hp660833, r := 557708, t := 498178, hrt := by decide, hc1 := Block53248.hc1660833, hpExp := Block53248.hpExp660833, ht := by decide },
  { original := ⟨53467, by norm_num⟩, p := 660851, hp := Block53248.hp660851, r := 8725, t := 287771, hrt := by decide, hc1 := Block53248.hc1660851, hpExp := Block53248.hpExp660851, ht := by decide },
  { original := ⟨53468, by norm_num⟩, p := 660887, hp := Block53248.hp660887, r := 503296, t := 427107, hrt := by decide, hc1 := Block53248.hc1660887, hpExp := Block53248.hpExp660887, ht := by decide },
  { original := ⟨53469, by norm_num⟩, p := 660899, hp := Block53248.hp660899, r := 334598, t := 407807, hrt := by decide, hc1 := Block53248.hc1660899, hpExp := Block53248.hpExp660899, ht := by decide },
  { original := ⟨53470, by norm_num⟩, p := 660901, hp := Block53248.hp660901, r := 612808, t := 378394, hrt := by decide, hc1 := Block53248.hc1660901, hpExp := Block53248.hpExp660901, ht := by decide },
  { original := ⟨53471, by norm_num⟩, p := 660917, hp := Block53248.hp660917, r := 336971, t := 164294, hrt := by decide, hc1 := Block53248.hc1660917, hpExp := Block53248.hpExp660917, ht := by decide },
  { original := ⟨53472, by norm_num⟩, p := 660923, hp := Block53248.hp660923, r := 189110, t := 143312, hrt := by decide, hc1 := Block53248.hc1660923, hpExp := Block53248.hpExp660923, ht := by decide },
  { original := ⟨53473, by norm_num⟩, p := 660949, hp := Block53248.hp660949, r := 366790, t := 577380, hrt := by decide, hc1 := Block53248.hc1660949, hpExp := Block53248.hpExp660949, ht := by decide },
  { original := ⟨53474, by norm_num⟩, p := 660973, hp := Block53248.hp660973, r := 272465, t := 603524, hrt := by decide, hc1 := Block53248.hc1660973, hpExp := Block53248.hpExp660973, ht := by decide },
  { original := ⟨53475, by norm_num⟩, p := 660973, hp := Block53248.hp660973, r := 300844, t := 52161, hrt := by decide, hc1 := Block53248.hc1660973, hpExp := Block53248.hpExp660973, ht := by decide },
  { original := ⟨53476, by norm_num⟩, p := 660973, hp := Block53248.hp660973, r := 440302, t := 5288, hrt := by decide, hc1 := Block53248.hc1660973, hpExp := Block53248.hpExp660973, ht := by decide },
  { original := ⟨53477, by norm_num⟩, p := 660983, hp := Block53248.hp660983, r := 491214, t := 243281, hrt := by decide, hc1 := Block53248.hc1660983, hpExp := Block53248.hpExp660983, ht := by decide },
  { original := ⟨53478, by norm_num⟩, p := 661009, hp := Block53248.hp661009, r := 115924, t := 658370, hrt := by decide, hc1 := Block53248.hc1661009, hpExp := Block53248.hpExp661009, ht := by decide },
  { original := ⟨53479, by norm_num⟩, p := 661019, hp := Block53248.hp661019, r := 309816, t := 564513, hrt := by decide, hc1 := Block53248.hc1661019, hpExp := Block53248.hpExp661019, ht := by decide },
  { original := ⟨53480, by norm_num⟩, p := 661019, hp := Block53248.hp661019, r := 384296, t := 568372, hrt := by decide, hc1 := Block53248.hc1661019, hpExp := Block53248.hpExp661019, ht := by decide },
  { original := ⟨53481, by norm_num⟩, p := 661019, hp := Block53248.hp661019, r := 409250, t := 189153, hrt := by decide, hc1 := Block53248.hc1661019, hpExp := Block53248.hpExp661019, ht := by decide },
  { original := ⟨53482, by norm_num⟩, p := 661027, hp := Block53248.hp661027, r := 613551, t := 546126, hrt := by decide, hc1 := Block53248.hc1661027, hpExp := Block53248.hpExp661027, ht := by decide },
  { original := ⟨53483, by norm_num⟩, p := 661093, hp := Block53248.hp661093, r := 399593, t := 369690, hrt := by decide, hc1 := Block53248.hc1661093, hpExp := Block53248.hpExp661093, ht := by decide },
  { original := ⟨53484, by norm_num⟩, p := 661097, hp := Block53248.hp661097, r := 56006, t := 105581, hrt := by decide, hc1 := Block53248.hc1661097, hpExp := Block53248.hpExp661097, ht := by decide },
  { original := ⟨53485, by norm_num⟩, p := 661099, hp := Block53248.hp661099, r := 333218, t := 458334, hrt := by decide, hc1 := Block53248.hc1661099, hpExp := Block53248.hpExp661099, ht := by decide },
  { original := ⟨53486, by norm_num⟩, p := 661103, hp := Block53248.hp661103, r := 23630, t := 379991, hrt := by decide, hc1 := Block53248.hc1661103, hpExp := Block53248.hpExp661103, ht := by decide },
  { original := ⟨53487, by norm_num⟩, p := 661103, hp := Block53248.hp661103, r := 251983, t := 387790, hrt := by decide, hc1 := Block53248.hc1661103, hpExp := Block53248.hpExp661103, ht := by decide },
  { original := ⟨53488, by norm_num⟩, p := 661103, hp := Block53248.hp661103, r := 260693, t := 554425, hrt := by decide, hc1 := Block53248.hc1661103, hpExp := Block53248.hpExp661103, ht := by decide },
  { original := ⟨53489, by norm_num⟩, p := 661109, hp := Block53248.hp661109, r := 489895, t := 272236, hrt := by decide, hc1 := Block53248.hc1661109, hpExp := Block53248.hpExp661109, ht := by decide },
  { original := ⟨53490, by norm_num⟩, p := 661117, hp := Block53248.hp661117, r := 578265, t := 471447, hrt := by decide, hc1 := Block53248.hc1661117, hpExp := Block53248.hpExp661117, ht := by decide },
  { original := ⟨53491, by norm_num⟩, p := 661121, hp := Block53248.hp661121, r := 10850, t := 316804, hrt := by decide, hc1 := Block53248.hc1661121, hpExp := Block53248.hpExp661121, ht := by decide },
  { original := ⟨53492, by norm_num⟩, p := 661121, hp := Block53248.hp661121, r := 282732, t := 42485, hrt := by decide, hc1 := Block53248.hc1661121, hpExp := Block53248.hpExp661121, ht := by decide },
  { original := ⟨53493, by norm_num⟩, p := 661121, hp := Block53248.hp661121, r := 422498, t := 301832, hrt := by decide, hc1 := Block53248.hc1661121, hpExp := Block53248.hpExp661121, ht := by decide },
  { original := ⟨53494, by norm_num⟩, p := 661139, hp := Block53248.hp661139, r := 254235, t := 369004, hrt := by decide, hc1 := Block53248.hc1661139, hpExp := Block53248.hpExp661139, ht := by decide },
  { original := ⟨53495, by norm_num⟩, p := 661183, hp := Block53248.hp661183, r := 481258, t := 613432, hrt := by decide, hc1 := Block53248.hc1661183, hpExp := Block53248.hpExp661183, ht := by decide },
  { original := ⟨53496, by norm_num⟩, p := 661187, hp := Block53248.hp661187, r := 450867, t := 4933, hrt := by decide, hc1 := Block53248.hc1661187, hpExp := Block53248.hpExp661187, ht := by decide },
  { original := ⟨53497, by norm_num⟩, p := 661201, hp := Block53248.hp661201, r := 324834, t := 197770, hrt := by decide, hc1 := Block53248.hc1661201, hpExp := Block53248.hpExp661201, ht := by decide },
  { original := ⟨53498, by norm_num⟩, p := 661217, hp := Block53248.hp661217, r := 428891, t := 115919, hrt := by decide, hc1 := Block53248.hc1661217, hpExp := Block53248.hpExp661217, ht := by decide },
  { original := ⟨53499, by norm_num⟩, p := 661237, hp := Block53248.hp661237, r := 264261, t := 622814, hrt := by decide, hc1 := Block53248.hc1661237, hpExp := Block53248.hpExp661237, ht := by decide },
  { original := ⟨53500, by norm_num⟩, p := 661253, hp := Block53248.hp661253, r := 504707, t := 553668, hrt := by decide, hc1 := Block53248.hc1661253, hpExp := Block53248.hpExp661253, ht := by decide },
  { original := ⟨53501, by norm_num⟩, p := 661267, hp := Block53248.hp661267, r := 186290, t := 528998, hrt := by decide, hc1 := Block53248.hc1661267, hpExp := Block53248.hpExp661267, ht := by decide },
  { original := ⟨53502, by norm_num⟩, p := 661321, hp := Block53248.hp661321, r := 328707, t := 519354, hrt := by decide, hc1 := Block53248.hc1661321, hpExp := Block53248.hpExp661321, ht := by decide },
  { original := ⟨53503, by norm_num⟩, p := 661327, hp := Block53248.hp661327, r := 97906, t := 401668, hrt := by decide, hc1 := Block53248.hc1661327, hpExp := Block53248.hpExp661327, ht := by decide },
  { original := ⟨53504, by norm_num⟩, p := 661327, hp := Block53248.hp661327, r := 355635, t := 172478, hrt := by decide, hc1 := Block53248.hc1661327, hpExp := Block53248.hpExp661327, ht := by decide },
  { original := ⟨53505, by norm_num⟩, p := 661327, hp := Block53248.hp661327, r := 660293, t := 87181, hrt := by decide, hc1 := Block53248.hc1661327, hpExp := Block53248.hpExp661327, ht := by decide },
  { original := ⟨53506, by norm_num⟩, p := 661343, hp := Block53248.hp661343, r := 438964, t := 531517, hrt := by decide, hc1 := Block53248.hc1661343, hpExp := Block53248.hpExp661343, ht := by decide },
  { original := ⟨53507, by norm_num⟩, p := 661373, hp := Block53248.hp661373, r := 182835, t := 378788, hrt := by decide, hc1 := Block53248.hc1661373, hpExp := Block53248.hpExp661373, ht := by decide },
  { original := ⟨53508, by norm_num⟩, p := 661373, hp := Block53248.hp661373, r := 324918, t := 394258, hrt := by decide, hc1 := Block53248.hc1661373, hpExp := Block53248.hpExp661373, ht := by decide },
  { original := ⟨53509, by norm_num⟩, p := 661373, hp := Block53248.hp661373, r := 454955, t := 549700, hrt := by decide, hc1 := Block53248.hc1661373, hpExp := Block53248.hpExp661373, ht := by decide },
  { original := ⟨53510, by norm_num⟩, p := 661393, hp := Block53248.hp661393, r := 334000, t := 418942, hrt := by decide, hc1 := Block53248.hc1661393, hpExp := Block53248.hpExp661393, ht := by decide },
  { original := ⟨53511, by norm_num⟩, p := 661417, hp := Block53248.hp661417, r := 116814, t := 387074, hrt := by decide, hc1 := Block53248.hc1661417, hpExp := Block53248.hpExp661417, ht := by decide },
  { original := ⟨53512, by norm_num⟩, p := 661417, hp := Block53248.hp661417, r := 501239, t := 29567, hrt := by decide, hc1 := Block53248.hc1661417, hpExp := Block53248.hpExp661417, ht := by decide },
  { original := ⟨53513, by norm_num⟩, p := 661417, hp := Block53248.hp661417, r := 643611, t := 244776, hrt := by decide, hc1 := Block53248.hc1661417, hpExp := Block53248.hpExp661417, ht := by decide },
  { original := ⟨53514, by norm_num⟩, p := 661421, hp := Block53248.hp661421, r := 55926, t := 461057, hrt := by decide, hc1 := Block53248.hc1661421, hpExp := Block53248.hpExp661421, ht := by decide },
  { original := ⟨53515, by norm_num⟩, p := 661477, hp := Block53248.hp661477, r := 271665, t := 343972, hrt := by decide, hc1 := Block53248.hc1661477, hpExp := Block53248.hpExp661477, ht := by decide },
  { original := ⟨53516, by norm_num⟩, p := 661481, hp := Block53248.hp661481, r := 60714, t := 517228, hrt := by decide, hc1 := Block53248.hc1661481, hpExp := Block53248.hpExp661481, ht := by decide },
  { original := ⟨53517, by norm_num⟩, p := 661481, hp := Block53248.hp661481, r := 227896, t := 358688, hrt := by decide, hc1 := Block53248.hc1661481, hpExp := Block53248.hpExp661481, ht := by decide },
  { original := ⟨53518, by norm_num⟩, p := 661481, hp := Block53248.hp661481, r := 472747, t := 447046, hrt := by decide, hc1 := Block53248.hc1661481, hpExp := Block53248.hpExp661481, ht := by decide },
  { original := ⟨53519, by norm_num⟩, p := 661483, hp := Block53248.hp661483, r := 55631, t := 299609, hrt := by decide, hc1 := Block53248.hc1661483, hpExp := Block53248.hpExp661483, ht := by decide },
  { original := ⟨53520, by norm_num⟩, p := 661513, hp := Block53248.hp661513, r := 231750, t := 605594, hrt := by decide, hc1 := Block53248.hc1661513, hpExp := Block53248.hpExp661513, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime53248 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert53248 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert53248_original : CertSeq 53248 cert53248 := by intro i; fin_cases i <;> rfl

theorem cert53248_rawRoot (i : Fin 256) : rawEval (cert53248 i).p (cert53248 i).r = 0 := by
  exact cert_rawRoot (cert53248 i)

@[simp] theorem prime53248_absNorm (i : Fin 256) :
    (prime53248 i).asIdeal.absNorm = (cert53248 i).p := by
  simp [prime53248]

@[simp] theorem prime53248_inertiaDeg (i : Fin 256) :
    (prime53248 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime53248]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert53248_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert53248_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime53248_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime53248_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
