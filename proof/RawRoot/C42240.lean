import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block42240
theorem hp511361 : Nat.Prime 511361 := by norm_num
theorem hc1511361 : (K28Cubic.c1 : ZMod 511361) ≠ 0 := by decide
theorem hpExp511361 : ¬ 511361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511391 : Nat.Prime 511391 := by norm_num
theorem hc1511391 : (K28Cubic.c1 : ZMod 511391) ≠ 0 := by decide
theorem hpExp511391 : ¬ 511391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511409 : Nat.Prime 511409 := by norm_num
theorem hc1511409 : (K28Cubic.c1 : ZMod 511409) ≠ 0 := by decide
theorem hpExp511409 : ¬ 511409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511447 : Nat.Prime 511447 := by norm_num
theorem hc1511447 : (K28Cubic.c1 : ZMod 511447) ≠ 0 := by decide
theorem hpExp511447 : ¬ 511447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511453 : Nat.Prime 511453 := by norm_num
theorem hc1511453 : (K28Cubic.c1 : ZMod 511453) ≠ 0 := by decide
theorem hpExp511453 : ¬ 511453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511457 : Nat.Prime 511457 := by norm_num
theorem hc1511457 : (K28Cubic.c1 : ZMod 511457) ≠ 0 := by decide
theorem hpExp511457 : ¬ 511457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511463 : Nat.Prime 511463 := by norm_num
theorem hc1511463 : (K28Cubic.c1 : ZMod 511463) ≠ 0 := by decide
theorem hpExp511463 : ¬ 511463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511477 : Nat.Prime 511477 := by norm_num
theorem hc1511477 : (K28Cubic.c1 : ZMod 511477) ≠ 0 := by decide
theorem hpExp511477 : ¬ 511477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511487 : Nat.Prime 511487 := by norm_num
theorem hc1511487 : (K28Cubic.c1 : ZMod 511487) ≠ 0 := by decide
theorem hpExp511487 : ¬ 511487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511519 : Nat.Prime 511519 := by norm_num
theorem hc1511519 : (K28Cubic.c1 : ZMod 511519) ≠ 0 := by decide
theorem hpExp511519 : ¬ 511519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511541 : Nat.Prime 511541 := by norm_num
theorem hc1511541 : (K28Cubic.c1 : ZMod 511541) ≠ 0 := by decide
theorem hpExp511541 : ¬ 511541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511549 : Nat.Prime 511549 := by norm_num
theorem hc1511549 : (K28Cubic.c1 : ZMod 511549) ≠ 0 := by decide
theorem hpExp511549 : ¬ 511549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511559 : Nat.Prime 511559 := by norm_num
theorem hc1511559 : (K28Cubic.c1 : ZMod 511559) ≠ 0 := by decide
theorem hpExp511559 : ¬ 511559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511573 : Nat.Prime 511573 := by norm_num
theorem hc1511573 : (K28Cubic.c1 : ZMod 511573) ≠ 0 := by decide
theorem hpExp511573 : ¬ 511573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511579 : Nat.Prime 511579 := by norm_num
theorem hc1511579 : (K28Cubic.c1 : ZMod 511579) ≠ 0 := by decide
theorem hpExp511579 : ¬ 511579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511583 : Nat.Prime 511583 := by norm_num
theorem hc1511583 : (K28Cubic.c1 : ZMod 511583) ≠ 0 := by decide
theorem hpExp511583 : ¬ 511583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511591 : Nat.Prime 511591 := by norm_num
theorem hc1511591 : (K28Cubic.c1 : ZMod 511591) ≠ 0 := by decide
theorem hpExp511591 : ¬ 511591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511603 : Nat.Prime 511603 := by norm_num
theorem hc1511603 : (K28Cubic.c1 : ZMod 511603) ≠ 0 := by decide
theorem hpExp511603 : ¬ 511603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511627 : Nat.Prime 511627 := by norm_num
theorem hc1511627 : (K28Cubic.c1 : ZMod 511627) ≠ 0 := by decide
theorem hpExp511627 : ¬ 511627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511633 : Nat.Prime 511633 := by norm_num
theorem hc1511633 : (K28Cubic.c1 : ZMod 511633) ≠ 0 := by decide
theorem hpExp511633 : ¬ 511633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511691 : Nat.Prime 511691 := by norm_num
theorem hc1511691 : (K28Cubic.c1 : ZMod 511691) ≠ 0 := by decide
theorem hpExp511691 : ¬ 511691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511723 : Nat.Prime 511723 := by norm_num
theorem hc1511723 : (K28Cubic.c1 : ZMod 511723) ≠ 0 := by decide
theorem hpExp511723 : ¬ 511723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511787 : Nat.Prime 511787 := by norm_num
theorem hc1511787 : (K28Cubic.c1 : ZMod 511787) ≠ 0 := by decide
theorem hpExp511787 : ¬ 511787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511793 : Nat.Prime 511793 := by norm_num
theorem hc1511793 : (K28Cubic.c1 : ZMod 511793) ≠ 0 := by decide
theorem hpExp511793 : ¬ 511793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511801 : Nat.Prime 511801 := by norm_num
theorem hc1511801 : (K28Cubic.c1 : ZMod 511801) ≠ 0 := by decide
theorem hpExp511801 : ¬ 511801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511811 : Nat.Prime 511811 := by norm_num
theorem hc1511811 : (K28Cubic.c1 : ZMod 511811) ≠ 0 := by decide
theorem hpExp511811 : ¬ 511811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511831 : Nat.Prime 511831 := by norm_num
theorem hc1511831 : (K28Cubic.c1 : ZMod 511831) ≠ 0 := by decide
theorem hpExp511831 : ¬ 511831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511843 : Nat.Prime 511843 := by norm_num
theorem hc1511843 : (K28Cubic.c1 : ZMod 511843) ≠ 0 := by decide
theorem hpExp511843 : ¬ 511843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511873 : Nat.Prime 511873 := by norm_num
theorem hc1511873 : (K28Cubic.c1 : ZMod 511873) ≠ 0 := by decide
theorem hpExp511873 : ¬ 511873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511891 : Nat.Prime 511891 := by norm_num
theorem hc1511891 : (K28Cubic.c1 : ZMod 511891) ≠ 0 := by decide
theorem hpExp511891 : ¬ 511891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511909 : Nat.Prime 511909 := by norm_num
theorem hc1511909 : (K28Cubic.c1 : ZMod 511909) ≠ 0 := by decide
theorem hpExp511909 : ¬ 511909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511933 : Nat.Prime 511933 := by norm_num
theorem hc1511933 : (K28Cubic.c1 : ZMod 511933) ≠ 0 := by decide
theorem hpExp511933 : ¬ 511933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511939 : Nat.Prime 511939 := by norm_num
theorem hc1511939 : (K28Cubic.c1 : ZMod 511939) ≠ 0 := by decide
theorem hpExp511939 : ¬ 511939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511961 : Nat.Prime 511961 := by norm_num
theorem hc1511961 : (K28Cubic.c1 : ZMod 511961) ≠ 0 := by decide
theorem hpExp511961 : ¬ 511961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511963 : Nat.Prime 511963 := by norm_num
theorem hc1511963 : (K28Cubic.c1 : ZMod 511963) ≠ 0 := by decide
theorem hpExp511963 : ¬ 511963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511991 : Nat.Prime 511991 := by norm_num
theorem hc1511991 : (K28Cubic.c1 : ZMod 511991) ≠ 0 := by decide
theorem hpExp511991 : ¬ 511991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp511997 : Nat.Prime 511997 := by norm_num
theorem hc1511997 : (K28Cubic.c1 : ZMod 511997) ≠ 0 := by decide
theorem hpExp511997 : ¬ 511997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 511997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512009 : Nat.Prime 512009 := by norm_num
theorem hc1512009 : (K28Cubic.c1 : ZMod 512009) ≠ 0 := by decide
theorem hpExp512009 : ¬ 512009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512011 : Nat.Prime 512011 := by norm_num
theorem hc1512011 : (K28Cubic.c1 : ZMod 512011) ≠ 0 := by decide
theorem hpExp512011 : ¬ 512011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512021 : Nat.Prime 512021 := by norm_num
theorem hc1512021 : (K28Cubic.c1 : ZMod 512021) ≠ 0 := by decide
theorem hpExp512021 : ¬ 512021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512059 : Nat.Prime 512059 := by norm_num
theorem hc1512059 : (K28Cubic.c1 : ZMod 512059) ≠ 0 := by decide
theorem hpExp512059 : ¬ 512059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512093 : Nat.Prime 512093 := by norm_num
theorem hc1512093 : (K28Cubic.c1 : ZMod 512093) ≠ 0 := by decide
theorem hpExp512093 : ¬ 512093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512101 : Nat.Prime 512101 := by norm_num
theorem hc1512101 : (K28Cubic.c1 : ZMod 512101) ≠ 0 := by decide
theorem hpExp512101 : ¬ 512101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512137 : Nat.Prime 512137 := by norm_num
theorem hc1512137 : (K28Cubic.c1 : ZMod 512137) ≠ 0 := by decide
theorem hpExp512137 : ¬ 512137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512147 : Nat.Prime 512147 := by norm_num
theorem hc1512147 : (K28Cubic.c1 : ZMod 512147) ≠ 0 := by decide
theorem hpExp512147 : ¬ 512147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512207 : Nat.Prime 512207 := by norm_num
theorem hc1512207 : (K28Cubic.c1 : ZMod 512207) ≠ 0 := by decide
theorem hpExp512207 : ¬ 512207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512269 : Nat.Prime 512269 := by norm_num
theorem hc1512269 : (K28Cubic.c1 : ZMod 512269) ≠ 0 := by decide
theorem hpExp512269 : ¬ 512269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512287 : Nat.Prime 512287 := by norm_num
theorem hc1512287 : (K28Cubic.c1 : ZMod 512287) ≠ 0 := by decide
theorem hpExp512287 : ¬ 512287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512321 : Nat.Prime 512321 := by norm_num
theorem hc1512321 : (K28Cubic.c1 : ZMod 512321) ≠ 0 := by decide
theorem hpExp512321 : ¬ 512321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512353 : Nat.Prime 512353 := by norm_num
theorem hc1512353 : (K28Cubic.c1 : ZMod 512353) ≠ 0 := by decide
theorem hpExp512353 : ¬ 512353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512389 : Nat.Prime 512389 := by norm_num
theorem hc1512389 : (K28Cubic.c1 : ZMod 512389) ≠ 0 := by decide
theorem hpExp512389 : ¬ 512389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512419 : Nat.Prime 512419 := by norm_num
theorem hc1512419 : (K28Cubic.c1 : ZMod 512419) ≠ 0 := by decide
theorem hpExp512419 : ¬ 512419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512429 : Nat.Prime 512429 := by norm_num
theorem hc1512429 : (K28Cubic.c1 : ZMod 512429) ≠ 0 := by decide
theorem hpExp512429 : ¬ 512429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512467 : Nat.Prime 512467 := by norm_num
theorem hc1512467 : (K28Cubic.c1 : ZMod 512467) ≠ 0 := by decide
theorem hpExp512467 : ¬ 512467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512497 : Nat.Prime 512497 := by norm_num
theorem hc1512497 : (K28Cubic.c1 : ZMod 512497) ≠ 0 := by decide
theorem hpExp512497 : ¬ 512497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512503 : Nat.Prime 512503 := by norm_num
theorem hc1512503 : (K28Cubic.c1 : ZMod 512503) ≠ 0 := by decide
theorem hpExp512503 : ¬ 512503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512521 : Nat.Prime 512521 := by norm_num
theorem hc1512521 : (K28Cubic.c1 : ZMod 512521) ≠ 0 := by decide
theorem hpExp512521 : ¬ 512521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512537 : Nat.Prime 512537 := by norm_num
theorem hc1512537 : (K28Cubic.c1 : ZMod 512537) ≠ 0 := by decide
theorem hpExp512537 : ¬ 512537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512543 : Nat.Prime 512543 := by norm_num
theorem hc1512543 : (K28Cubic.c1 : ZMod 512543) ≠ 0 := by decide
theorem hpExp512543 : ¬ 512543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512569 : Nat.Prime 512569 := by norm_num
theorem hc1512569 : (K28Cubic.c1 : ZMod 512569) ≠ 0 := by decide
theorem hpExp512569 : ¬ 512569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512573 : Nat.Prime 512573 := by norm_num
theorem hc1512573 : (K28Cubic.c1 : ZMod 512573) ≠ 0 := by decide
theorem hpExp512573 : ¬ 512573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512591 : Nat.Prime 512591 := by norm_num
theorem hc1512591 : (K28Cubic.c1 : ZMod 512591) ≠ 0 := by decide
theorem hpExp512591 : ¬ 512591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512593 : Nat.Prime 512593 := by norm_num
theorem hc1512593 : (K28Cubic.c1 : ZMod 512593) ≠ 0 := by decide
theorem hpExp512593 : ¬ 512593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512597 : Nat.Prime 512597 := by norm_num
theorem hc1512597 : (K28Cubic.c1 : ZMod 512597) ≠ 0 := by decide
theorem hpExp512597 : ¬ 512597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512621 : Nat.Prime 512621 := by norm_num
theorem hc1512621 : (K28Cubic.c1 : ZMod 512621) ≠ 0 := by decide
theorem hpExp512621 : ¬ 512621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512641 : Nat.Prime 512641 := by norm_num
theorem hc1512641 : (K28Cubic.c1 : ZMod 512641) ≠ 0 := by decide
theorem hpExp512641 : ¬ 512641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512657 : Nat.Prime 512657 := by norm_num
theorem hc1512657 : (K28Cubic.c1 : ZMod 512657) ≠ 0 := by decide
theorem hpExp512657 : ¬ 512657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512671 : Nat.Prime 512671 := by norm_num
theorem hc1512671 : (K28Cubic.c1 : ZMod 512671) ≠ 0 := by decide
theorem hpExp512671 : ¬ 512671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512711 : Nat.Prime 512711 := by norm_num
theorem hc1512711 : (K28Cubic.c1 : ZMod 512711) ≠ 0 := by decide
theorem hpExp512711 : ¬ 512711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512713 : Nat.Prime 512713 := by norm_num
theorem hc1512713 : (K28Cubic.c1 : ZMod 512713) ≠ 0 := by decide
theorem hpExp512713 : ¬ 512713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512717 : Nat.Prime 512717 := by norm_num
theorem hc1512717 : (K28Cubic.c1 : ZMod 512717) ≠ 0 := by decide
theorem hpExp512717 : ¬ 512717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512747 : Nat.Prime 512747 := by norm_num
theorem hc1512747 : (K28Cubic.c1 : ZMod 512747) ≠ 0 := by decide
theorem hpExp512747 : ¬ 512747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512761 : Nat.Prime 512761 := by norm_num
theorem hc1512761 : (K28Cubic.c1 : ZMod 512761) ≠ 0 := by decide
theorem hpExp512761 : ¬ 512761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512767 : Nat.Prime 512767 := by norm_num
theorem hc1512767 : (K28Cubic.c1 : ZMod 512767) ≠ 0 := by decide
theorem hpExp512767 : ¬ 512767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512779 : Nat.Prime 512779 := by norm_num
theorem hc1512779 : (K28Cubic.c1 : ZMod 512779) ≠ 0 := by decide
theorem hpExp512779 : ¬ 512779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512797 : Nat.Prime 512797 := by norm_num
theorem hc1512797 : (K28Cubic.c1 : ZMod 512797) ≠ 0 := by decide
theorem hpExp512797 : ¬ 512797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512803 : Nat.Prime 512803 := by norm_num
theorem hc1512803 : (K28Cubic.c1 : ZMod 512803) ≠ 0 := by decide
theorem hpExp512803 : ¬ 512803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512819 : Nat.Prime 512819 := by norm_num
theorem hc1512819 : (K28Cubic.c1 : ZMod 512819) ≠ 0 := by decide
theorem hpExp512819 : ¬ 512819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512849 : Nat.Prime 512849 := by norm_num
theorem hc1512849 : (K28Cubic.c1 : ZMod 512849) ≠ 0 := by decide
theorem hpExp512849 : ¬ 512849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512903 : Nat.Prime 512903 := by norm_num
theorem hc1512903 : (K28Cubic.c1 : ZMod 512903) ≠ 0 := by decide
theorem hpExp512903 : ¬ 512903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512917 : Nat.Prime 512917 := by norm_num
theorem hc1512917 : (K28Cubic.c1 : ZMod 512917) ≠ 0 := by decide
theorem hpExp512917 : ¬ 512917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512921 : Nat.Prime 512921 := by norm_num
theorem hc1512921 : (K28Cubic.c1 : ZMod 512921) ≠ 0 := by decide
theorem hpExp512921 : ¬ 512921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512927 : Nat.Prime 512927 := by norm_num
theorem hc1512927 : (K28Cubic.c1 : ZMod 512927) ≠ 0 := by decide
theorem hpExp512927 : ¬ 512927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512977 : Nat.Prime 512977 := by norm_num
theorem hc1512977 : (K28Cubic.c1 : ZMod 512977) ≠ 0 := by decide
theorem hpExp512977 : ¬ 512977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512989 : Nat.Prime 512989 := by norm_num
theorem hc1512989 : (K28Cubic.c1 : ZMod 512989) ≠ 0 := by decide
theorem hpExp512989 : ¬ 512989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp512999 : Nat.Prime 512999 := by norm_num
theorem hc1512999 : (K28Cubic.c1 : ZMod 512999) ≠ 0 := by decide
theorem hpExp512999 : ¬ 512999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 512999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513001 : Nat.Prime 513001 := by norm_num
theorem hc1513001 : (K28Cubic.c1 : ZMod 513001) ≠ 0 := by decide
theorem hpExp513001 : ¬ 513001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513013 : Nat.Prime 513013 := by norm_num
theorem hc1513013 : (K28Cubic.c1 : ZMod 513013) ≠ 0 := by decide
theorem hpExp513013 : ¬ 513013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513031 : Nat.Prime 513031 := by norm_num
theorem hc1513031 : (K28Cubic.c1 : ZMod 513031) ≠ 0 := by decide
theorem hpExp513031 : ¬ 513031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513047 : Nat.Prime 513047 := by norm_num
theorem hc1513047 : (K28Cubic.c1 : ZMod 513047) ≠ 0 := by decide
theorem hpExp513047 : ¬ 513047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513059 : Nat.Prime 513059 := by norm_num
theorem hc1513059 : (K28Cubic.c1 : ZMod 513059) ≠ 0 := by decide
theorem hpExp513059 : ¬ 513059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513067 : Nat.Prime 513067 := by norm_num
theorem hc1513067 : (K28Cubic.c1 : ZMod 513067) ≠ 0 := by decide
theorem hpExp513067 : ¬ 513067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513083 : Nat.Prime 513083 := by norm_num
theorem hc1513083 : (K28Cubic.c1 : ZMod 513083) ≠ 0 := by decide
theorem hpExp513083 : ¬ 513083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513101 : Nat.Prime 513101 := by norm_num
theorem hc1513101 : (K28Cubic.c1 : ZMod 513101) ≠ 0 := by decide
theorem hpExp513101 : ¬ 513101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513109 : Nat.Prime 513109 := by norm_num
theorem hc1513109 : (K28Cubic.c1 : ZMod 513109) ≠ 0 := by decide
theorem hpExp513109 : ¬ 513109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513137 : Nat.Prime 513137 := by norm_num
theorem hc1513137 : (K28Cubic.c1 : ZMod 513137) ≠ 0 := by decide
theorem hpExp513137 : ¬ 513137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513157 : Nat.Prime 513157 := by norm_num
theorem hc1513157 : (K28Cubic.c1 : ZMod 513157) ≠ 0 := by decide
theorem hpExp513157 : ¬ 513157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513167 : Nat.Prime 513167 := by norm_num
theorem hc1513167 : (K28Cubic.c1 : ZMod 513167) ≠ 0 := by decide
theorem hpExp513167 : ¬ 513167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513173 : Nat.Prime 513173 := by norm_num
theorem hc1513173 : (K28Cubic.c1 : ZMod 513173) ≠ 0 := by decide
theorem hpExp513173 : ¬ 513173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513269 : Nat.Prime 513269 := by norm_num
theorem hc1513269 : (K28Cubic.c1 : ZMod 513269) ≠ 0 := by decide
theorem hpExp513269 : ¬ 513269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513283 : Nat.Prime 513283 := by norm_num
theorem hc1513283 : (K28Cubic.c1 : ZMod 513283) ≠ 0 := by decide
theorem hpExp513283 : ¬ 513283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513307 : Nat.Prime 513307 := by norm_num
theorem hc1513307 : (K28Cubic.c1 : ZMod 513307) ≠ 0 := by decide
theorem hpExp513307 : ¬ 513307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513311 : Nat.Prime 513311 := by norm_num
theorem hc1513311 : (K28Cubic.c1 : ZMod 513311) ≠ 0 := by decide
theorem hpExp513311 : ¬ 513311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513319 : Nat.Prime 513319 := by norm_num
theorem hc1513319 : (K28Cubic.c1 : ZMod 513319) ≠ 0 := by decide
theorem hpExp513319 : ¬ 513319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513347 : Nat.Prime 513347 := by norm_num
theorem hc1513347 : (K28Cubic.c1 : ZMod 513347) ≠ 0 := by decide
theorem hpExp513347 : ¬ 513347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513367 : Nat.Prime 513367 := by norm_num
theorem hc1513367 : (K28Cubic.c1 : ZMod 513367) ≠ 0 := by decide
theorem hpExp513367 : ¬ 513367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513407 : Nat.Prime 513407 := by norm_num
theorem hc1513407 : (K28Cubic.c1 : ZMod 513407) ≠ 0 := by decide
theorem hpExp513407 : ¬ 513407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513427 : Nat.Prime 513427 := by norm_num
theorem hc1513427 : (K28Cubic.c1 : ZMod 513427) ≠ 0 := by decide
theorem hpExp513427 : ¬ 513427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513431 : Nat.Prime 513431 := by norm_num
theorem hc1513431 : (K28Cubic.c1 : ZMod 513431) ≠ 0 := by decide
theorem hpExp513431 : ¬ 513431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513439 : Nat.Prime 513439 := by norm_num
theorem hc1513439 : (K28Cubic.c1 : ZMod 513439) ≠ 0 := by decide
theorem hpExp513439 : ¬ 513439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513473 : Nat.Prime 513473 := by norm_num
theorem hc1513473 : (K28Cubic.c1 : ZMod 513473) ≠ 0 := by decide
theorem hpExp513473 : ¬ 513473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513479 : Nat.Prime 513479 := by norm_num
theorem hc1513479 : (K28Cubic.c1 : ZMod 513479) ≠ 0 := by decide
theorem hpExp513479 : ¬ 513479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513511 : Nat.Prime 513511 := by norm_num
theorem hc1513511 : (K28Cubic.c1 : ZMod 513511) ≠ 0 := by decide
theorem hpExp513511 : ¬ 513511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513533 : Nat.Prime 513533 := by norm_num
theorem hc1513533 : (K28Cubic.c1 : ZMod 513533) ≠ 0 := by decide
theorem hpExp513533 : ¬ 513533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513631 : Nat.Prime 513631 := by norm_num
theorem hc1513631 : (K28Cubic.c1 : ZMod 513631) ≠ 0 := by decide
theorem hpExp513631 : ¬ 513631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513649 : Nat.Prime 513649 := by norm_num
theorem hc1513649 : (K28Cubic.c1 : ZMod 513649) ≠ 0 := by decide
theorem hpExp513649 : ¬ 513649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513673 : Nat.Prime 513673 := by norm_num
theorem hc1513673 : (K28Cubic.c1 : ZMod 513673) ≠ 0 := by decide
theorem hpExp513673 : ¬ 513673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513683 : Nat.Prime 513683 := by norm_num
theorem hc1513683 : (K28Cubic.c1 : ZMod 513683) ≠ 0 := by decide
theorem hpExp513683 : ¬ 513683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513691 : Nat.Prime 513691 := by norm_num
theorem hc1513691 : (K28Cubic.c1 : ZMod 513691) ≠ 0 := by decide
theorem hpExp513691 : ¬ 513691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513697 : Nat.Prime 513697 := by norm_num
theorem hc1513697 : (K28Cubic.c1 : ZMod 513697) ≠ 0 := by decide
theorem hpExp513697 : ¬ 513697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513731 : Nat.Prime 513731 := by norm_num
theorem hc1513731 : (K28Cubic.c1 : ZMod 513731) ≠ 0 := by decide
theorem hpExp513731 : ¬ 513731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513767 : Nat.Prime 513767 := by norm_num
theorem hc1513767 : (K28Cubic.c1 : ZMod 513767) ≠ 0 := by decide
theorem hpExp513767 : ¬ 513767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513769 : Nat.Prime 513769 := by norm_num
theorem hc1513769 : (K28Cubic.c1 : ZMod 513769) ≠ 0 := by decide
theorem hpExp513769 : ¬ 513769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513781 : Nat.Prime 513781 := by norm_num
theorem hc1513781 : (K28Cubic.c1 : ZMod 513781) ≠ 0 := by decide
theorem hpExp513781 : ¬ 513781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513839 : Nat.Prime 513839 := by norm_num
theorem hc1513839 : (K28Cubic.c1 : ZMod 513839) ≠ 0 := by decide
theorem hpExp513839 : ¬ 513839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513841 : Nat.Prime 513841 := by norm_num
theorem hc1513841 : (K28Cubic.c1 : ZMod 513841) ≠ 0 := by decide
theorem hpExp513841 : ¬ 513841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513871 : Nat.Prime 513871 := by norm_num
theorem hc1513871 : (K28Cubic.c1 : ZMod 513871) ≠ 0 := by decide
theorem hpExp513871 : ¬ 513871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513899 : Nat.Prime 513899 := by norm_num
theorem hc1513899 : (K28Cubic.c1 : ZMod 513899) ≠ 0 := by decide
theorem hpExp513899 : ¬ 513899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513917 : Nat.Prime 513917 := by norm_num
theorem hc1513917 : (K28Cubic.c1 : ZMod 513917) ≠ 0 := by decide
theorem hpExp513917 : ¬ 513917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513937 : Nat.Prime 513937 := by norm_num
theorem hc1513937 : (K28Cubic.c1 : ZMod 513937) ≠ 0 := by decide
theorem hpExp513937 : ¬ 513937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513943 : Nat.Prime 513943 := by norm_num
theorem hc1513943 : (K28Cubic.c1 : ZMod 513943) ≠ 0 := by decide
theorem hpExp513943 : ¬ 513943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp513991 : Nat.Prime 513991 := by norm_num
theorem hc1513991 : (K28Cubic.c1 : ZMod 513991) ≠ 0 := by decide
theorem hpExp513991 : ¬ 513991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 513991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514001 : Nat.Prime 514001 := by norm_num
theorem hc1514001 : (K28Cubic.c1 : ZMod 514001) ≠ 0 := by decide
theorem hpExp514001 : ¬ 514001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514013 : Nat.Prime 514013 := by norm_num
theorem hc1514013 : (K28Cubic.c1 : ZMod 514013) ≠ 0 := by decide
theorem hpExp514013 : ¬ 514013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514021 : Nat.Prime 514021 := by norm_num
theorem hc1514021 : (K28Cubic.c1 : ZMod 514021) ≠ 0 := by decide
theorem hpExp514021 : ¬ 514021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514049 : Nat.Prime 514049 := by norm_num
theorem hc1514049 : (K28Cubic.c1 : ZMod 514049) ≠ 0 := by decide
theorem hpExp514049 : ¬ 514049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514051 : Nat.Prime 514051 := by norm_num
theorem hc1514051 : (K28Cubic.c1 : ZMod 514051) ≠ 0 := by decide
theorem hpExp514051 : ¬ 514051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514057 : Nat.Prime 514057 := by norm_num
theorem hc1514057 : (K28Cubic.c1 : ZMod 514057) ≠ 0 := by decide
theorem hpExp514057 : ¬ 514057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514061 : Nat.Prime 514061 := by norm_num
theorem hc1514061 : (K28Cubic.c1 : ZMod 514061) ≠ 0 := by decide
theorem hpExp514061 : ¬ 514061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514081 : Nat.Prime 514081 := by norm_num
theorem hc1514081 : (K28Cubic.c1 : ZMod 514081) ≠ 0 := by decide
theorem hpExp514081 : ¬ 514081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514103 : Nat.Prime 514103 := by norm_num
theorem hc1514103 : (K28Cubic.c1 : ZMod 514103) ≠ 0 := by decide
theorem hpExp514103 : ¬ 514103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514123 : Nat.Prime 514123 := by norm_num
theorem hc1514123 : (K28Cubic.c1 : ZMod 514123) ≠ 0 := by decide
theorem hpExp514123 : ¬ 514123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514127 : Nat.Prime 514127 := by norm_num
theorem hc1514127 : (K28Cubic.c1 : ZMod 514127) ≠ 0 := by decide
theorem hpExp514127 : ¬ 514127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514147 : Nat.Prime 514147 := by norm_num
theorem hc1514147 : (K28Cubic.c1 : ZMod 514147) ≠ 0 := by decide
theorem hpExp514147 : ¬ 514147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514177 : Nat.Prime 514177 := by norm_num
theorem hc1514177 : (K28Cubic.c1 : ZMod 514177) ≠ 0 := by decide
theorem hpExp514177 : ¬ 514177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514187 : Nat.Prime 514187 := by norm_num
theorem hc1514187 : (K28Cubic.c1 : ZMod 514187) ≠ 0 := by decide
theorem hpExp514187 : ¬ 514187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514201 : Nat.Prime 514201 := by norm_num
theorem hc1514201 : (K28Cubic.c1 : ZMod 514201) ≠ 0 := by decide
theorem hpExp514201 : ¬ 514201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514219 : Nat.Prime 514219 := by norm_num
theorem hc1514219 : (K28Cubic.c1 : ZMod 514219) ≠ 0 := by decide
theorem hpExp514219 : ¬ 514219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514229 : Nat.Prime 514229 := by norm_num
theorem hc1514229 : (K28Cubic.c1 : ZMod 514229) ≠ 0 := by decide
theorem hpExp514229 : ¬ 514229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514243 : Nat.Prime 514243 := by norm_num
theorem hc1514243 : (K28Cubic.c1 : ZMod 514243) ≠ 0 := by decide
theorem hpExp514243 : ¬ 514243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514247 : Nat.Prime 514247 := by norm_num
theorem hc1514247 : (K28Cubic.c1 : ZMod 514247) ≠ 0 := by decide
theorem hpExp514247 : ¬ 514247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514249 : Nat.Prime 514249 := by norm_num
theorem hc1514249 : (K28Cubic.c1 : ZMod 514249) ≠ 0 := by decide
theorem hpExp514249 : ¬ 514249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514271 : Nat.Prime 514271 := by norm_num
theorem hc1514271 : (K28Cubic.c1 : ZMod 514271) ≠ 0 := by decide
theorem hpExp514271 : ¬ 514271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514289 : Nat.Prime 514289 := by norm_num
theorem hc1514289 : (K28Cubic.c1 : ZMod 514289) ≠ 0 := by decide
theorem hpExp514289 : ¬ 514289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514309 : Nat.Prime 514309 := by norm_num
theorem hc1514309 : (K28Cubic.c1 : ZMod 514309) ≠ 0 := by decide
theorem hpExp514309 : ¬ 514309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514313 : Nat.Prime 514313 := by norm_num
theorem hc1514313 : (K28Cubic.c1 : ZMod 514313) ≠ 0 := by decide
theorem hpExp514313 : ¬ 514313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514333 : Nat.Prime 514333 := by norm_num
theorem hc1514333 : (K28Cubic.c1 : ZMod 514333) ≠ 0 := by decide
theorem hpExp514333 : ¬ 514333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514343 : Nat.Prime 514343 := by norm_num
theorem hc1514343 : (K28Cubic.c1 : ZMod 514343) ≠ 0 := by decide
theorem hpExp514343 : ¬ 514343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514357 : Nat.Prime 514357 := by norm_num
theorem hc1514357 : (K28Cubic.c1 : ZMod 514357) ≠ 0 := by decide
theorem hpExp514357 : ¬ 514357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514361 : Nat.Prime 514361 := by norm_num
theorem hc1514361 : (K28Cubic.c1 : ZMod 514361) ≠ 0 := by decide
theorem hpExp514361 : ¬ 514361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514379 : Nat.Prime 514379 := by norm_num
theorem hc1514379 : (K28Cubic.c1 : ZMod 514379) ≠ 0 := by decide
theorem hpExp514379 : ¬ 514379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514399 : Nat.Prime 514399 := by norm_num
theorem hc1514399 : (K28Cubic.c1 : ZMod 514399) ≠ 0 := by decide
theorem hpExp514399 : ¬ 514399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514417 : Nat.Prime 514417 := by norm_num
theorem hc1514417 : (K28Cubic.c1 : ZMod 514417) ≠ 0 := by decide
theorem hpExp514417 : ¬ 514417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514433 : Nat.Prime 514433 := by norm_num
theorem hc1514433 : (K28Cubic.c1 : ZMod 514433) ≠ 0 := by decide
theorem hpExp514433 : ¬ 514433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514499 : Nat.Prime 514499 := by norm_num
theorem hc1514499 : (K28Cubic.c1 : ZMod 514499) ≠ 0 := by decide
theorem hpExp514499 : ¬ 514499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514519 : Nat.Prime 514519 := by norm_num
theorem hc1514519 : (K28Cubic.c1 : ZMod 514519) ≠ 0 := by decide
theorem hpExp514519 : ¬ 514519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514523 : Nat.Prime 514523 := by norm_num
theorem hc1514523 : (K28Cubic.c1 : ZMod 514523) ≠ 0 := by decide
theorem hpExp514523 : ¬ 514523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514529 : Nat.Prime 514529 := by norm_num
theorem hc1514529 : (K28Cubic.c1 : ZMod 514529) ≠ 0 := by decide
theorem hpExp514529 : ¬ 514529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514543 : Nat.Prime 514543 := by norm_num
theorem hc1514543 : (K28Cubic.c1 : ZMod 514543) ≠ 0 := by decide
theorem hpExp514543 : ¬ 514543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514571 : Nat.Prime 514571 := by norm_num
theorem hc1514571 : (K28Cubic.c1 : ZMod 514571) ≠ 0 := by decide
theorem hpExp514571 : ¬ 514571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp514621 : Nat.Prime 514621 := by norm_num
theorem hc1514621 : (K28Cubic.c1 : ZMod 514621) ≠ 0 := by decide
theorem hpExp514621 : ¬ 514621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 514621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block42240

/-- Raw-root certificates 42240 through 42495; original columns are stored explicitly. -/
def cert42240 : Fin 256 → RootCert := ![
  { original := ⟨42257, by norm_num⟩, p := 511361, hp := Block42240.hp511361, r := 382212, t := 334510, hrt := by decide, hc1 := Block42240.hc1511361, hpExp := Block42240.hpExp511361, ht := by decide },
  { original := ⟨42258, by norm_num⟩, p := 511391, hp := Block42240.hp511391, r := 115396, t := 410211, hrt := by decide, hc1 := Block42240.hc1511391, hpExp := Block42240.hpExp511391, ht := by decide },
  { original := ⟨42259, by norm_num⟩, p := 511391, hp := Block42240.hp511391, r := 187327, t := 336364, hrt := by decide, hc1 := Block42240.hc1511391, hpExp := Block42240.hpExp511391, ht := by decide },
  { original := ⟨42260, by norm_num⟩, p := 511391, hp := Block42240.hp511391, r := 421853, t := 276207, hrt := by decide, hc1 := Block42240.hc1511391, hpExp := Block42240.hpExp511391, ht := by decide },
  { original := ⟨42261, by norm_num⟩, p := 511409, hp := Block42240.hp511409, r := 307139, t := 107059, hrt := by decide, hc1 := Block42240.hc1511409, hpExp := Block42240.hpExp511409, ht := by decide },
  { original := ⟨42262, by norm_num⟩, p := 511447, hp := Block42240.hp511447, r := 462284, t := 47160, hrt := by decide, hc1 := Block42240.hc1511447, hpExp := Block42240.hpExp511447, ht := by decide },
  { original := ⟨42263, by norm_num⟩, p := 511453, hp := Block42240.hp511453, r := 251240, t := 450916, hrt := by decide, hc1 := Block42240.hc1511453, hpExp := Block42240.hpExp511453, ht := by decide },
  { original := ⟨42264, by norm_num⟩, p := 511453, hp := Block42240.hp511453, r := 316621, t := 291406, hrt := by decide, hc1 := Block42240.hc1511453, hpExp := Block42240.hpExp511453, ht := by decide },
  { original := ⟨42265, by norm_num⟩, p := 511453, hp := Block42240.hp511453, r := 327072, t := 280584, hrt := by decide, hc1 := Block42240.hc1511453, hpExp := Block42240.hpExp511453, ht := by decide },
  { original := ⟨42266, by norm_num⟩, p := 511457, hp := Block42240.hp511457, r := 90374, t := 473050, hrt := by decide, hc1 := Block42240.hc1511457, hpExp := Block42240.hpExp511457, ht := by decide },
  { original := ⟨42267, by norm_num⟩, p := 511457, hp := Block42240.hp511457, r := 91011, t := 354122, hrt := by decide, hc1 := Block42240.hc1511457, hpExp := Block42240.hpExp511457, ht := by decide },
  { original := ⟨42268, by norm_num⟩, p := 511457, hp := Block42240.hp511457, r := 462688, t := 195742, hrt := by decide, hc1 := Block42240.hc1511457, hpExp := Block42240.hpExp511457, ht := by decide },
  { original := ⟨42269, by norm_num⟩, p := 511463, hp := Block42240.hp511463, r := 441789, t := 331829, hrt := by decide, hc1 := Block42240.hc1511463, hpExp := Block42240.hpExp511463, ht := by decide },
  { original := ⟨42270, by norm_num⟩, p := 511477, hp := Block42240.hp511477, r := 320895, t := 381769, hrt := by decide, hc1 := Block42240.hc1511477, hpExp := Block42240.hpExp511477, ht := by decide },
  { original := ⟨42271, by norm_num⟩, p := 511487, hp := Block42240.hp511487, r := 111008, t := 387482, hrt := by decide, hc1 := Block42240.hc1511487, hpExp := Block42240.hpExp511487, ht := by decide },
  { original := ⟨42272, by norm_num⟩, p := 511487, hp := Block42240.hp511487, r := 297234, t := 363420, hrt := by decide, hc1 := Block42240.hc1511487, hpExp := Block42240.hpExp511487, ht := by decide },
  { original := ⟨42273, by norm_num⟩, p := 511487, hp := Block42240.hp511487, r := 319738, t := 272072, hrt := by decide, hc1 := Block42240.hc1511487, hpExp := Block42240.hpExp511487, ht := by decide },
  { original := ⟨42274, by norm_num⟩, p := 511519, hp := Block42240.hp511519, r := 433006, t := 21859, hrt := by decide, hc1 := Block42240.hc1511519, hpExp := Block42240.hpExp511519, ht := by decide },
  { original := ⟨42275, by norm_num⟩, p := 511541, hp := Block42240.hp511541, r := 285994, t := 42481, hrt := by decide, hc1 := Block42240.hc1511541, hpExp := Block42240.hpExp511541, ht := by decide },
  { original := ⟨42276, by norm_num⟩, p := 511541, hp := Block42240.hp511541, r := 313103, t := 58190, hrt := by decide, hc1 := Block42240.hc1511541, hpExp := Block42240.hpExp511541, ht := by decide },
  { original := ⟨42277, by norm_num⟩, p := 511541, hp := Block42240.hp511541, r := 369249, t := 410870, hrt := by decide, hc1 := Block42240.hc1511541, hpExp := Block42240.hpExp511541, ht := by decide },
  { original := ⟨42278, by norm_num⟩, p := 511549, hp := Block42240.hp511549, r := 440021, t := 327010, hrt := by decide, hc1 := Block42240.hc1511549, hpExp := Block42240.hpExp511549, ht := by decide },
  { original := ⟨42279, by norm_num⟩, p := 511559, hp := Block42240.hp511559, r := 111937, t := 103375, hrt := by decide, hc1 := Block42240.hc1511559, hpExp := Block42240.hpExp511559, ht := by decide },
  { original := ⟨42280, by norm_num⟩, p := 511573, hp := Block42240.hp511573, r := 140823, t := 199265, hrt := by decide, hc1 := Block42240.hc1511573, hpExp := Block42240.hpExp511573, ht := by decide },
  { original := ⟨42281, by norm_num⟩, p := 511573, hp := Block42240.hp511573, r := 221273, t := 219082, hrt := by decide, hc1 := Block42240.hc1511573, hpExp := Block42240.hpExp511573, ht := by decide },
  { original := ⟨42282, by norm_num⟩, p := 511573, hp := Block42240.hp511573, r := 476966, t := 93226, hrt := by decide, hc1 := Block42240.hc1511573, hpExp := Block42240.hpExp511573, ht := by decide },
  { original := ⟨42283, by norm_num⟩, p := 511579, hp := Block42240.hp511579, r := 99304, t := 212276, hrt := by decide, hc1 := Block42240.hc1511579, hpExp := Block42240.hpExp511579, ht := by decide },
  { original := ⟨42284, by norm_num⟩, p := 511579, hp := Block42240.hp511579, r := 146475, t := 144052, hrt := by decide, hc1 := Block42240.hc1511579, hpExp := Block42240.hpExp511579, ht := by decide },
  { original := ⟨42285, by norm_num⟩, p := 511579, hp := Block42240.hp511579, r := 216529, t := 155251, hrt := by decide, hc1 := Block42240.hc1511579, hpExp := Block42240.hpExp511579, ht := by decide },
  { original := ⟨42286, by norm_num⟩, p := 511583, hp := Block42240.hp511583, r := 184003, t := 1490, hrt := by decide, hc1 := Block42240.hc1511583, hpExp := Block42240.hpExp511583, ht := by decide },
  { original := ⟨42287, by norm_num⟩, p := 511591, hp := Block42240.hp511591, r := 234150, t := 393970, hrt := by decide, hc1 := Block42240.hc1511591, hpExp := Block42240.hpExp511591, ht := by decide },
  { original := ⟨42288, by norm_num⟩, p := 511603, hp := Block42240.hp511603, r := 427434, t := 142699, hrt := by decide, hc1 := Block42240.hc1511603, hpExp := Block42240.hpExp511603, ht := by decide },
  { original := ⟨42289, by norm_num⟩, p := 511627, hp := Block42240.hp511627, r := 3531, t := 509474, hrt := by decide, hc1 := Block42240.hc1511627, hpExp := Block42240.hpExp511627, ht := by decide },
  { original := ⟨42290, by norm_num⟩, p := 511627, hp := Block42240.hp511627, r := 166145, t := 496499, hrt := by decide, hc1 := Block42240.hc1511627, hpExp := Block42240.hpExp511627, ht := by decide },
  { original := ⟨42291, by norm_num⟩, p := 511627, hp := Block42240.hp511627, r := 495882, t := 17281, hrt := by decide, hc1 := Block42240.hc1511627, hpExp := Block42240.hpExp511627, ht := by decide },
  { original := ⟨42292, by norm_num⟩, p := 511633, hp := Block42240.hp511633, r := 158641, t := 338543, hrt := by decide, hc1 := Block42240.hc1511633, hpExp := Block42240.hpExp511633, ht := by decide },
  { original := ⟨42293, by norm_num⟩, p := 511633, hp := Block42240.hp511633, r := 291231, t := 422982, hrt := by decide, hc1 := Block42240.hc1511633, hpExp := Block42240.hpExp511633, ht := by decide },
  { original := ⟨42294, by norm_num⟩, p := 511633, hp := Block42240.hp511633, r := 416628, t := 261741, hrt := by decide, hc1 := Block42240.hc1511633, hpExp := Block42240.hpExp511633, ht := by decide },
  { original := ⟨42295, by norm_num⟩, p := 511691, hp := Block42240.hp511691, r := 157001, t := 365745, hrt := by decide, hc1 := Block42240.hc1511691, hpExp := Block42240.hpExp511691, ht := by decide },
  { original := ⟨42296, by norm_num⟩, p := 511691, hp := Block42240.hp511691, r := 157957, t := 213700, hrt := by decide, hc1 := Block42240.hc1511691, hpExp := Block42240.hpExp511691, ht := by decide },
  { original := ⟨42297, by norm_num⟩, p := 511691, hp := Block42240.hp511691, r := 177432, t := 443937, hrt := by decide, hc1 := Block42240.hc1511691, hpExp := Block42240.hpExp511691, ht := by decide },
  { original := ⟨42298, by norm_num⟩, p := 511723, hp := Block42240.hp511723, r := 347331, t := 291089, hrt := by decide, hc1 := Block42240.hc1511723, hpExp := Block42240.hpExp511723, ht := by decide },
  { original := ⟨42299, by norm_num⟩, p := 511787, hp := Block42240.hp511787, r := 189445, t := 235464, hrt := by decide, hc1 := Block42240.hc1511787, hpExp := Block42240.hpExp511787, ht := by decide },
  { original := ⟨42300, by norm_num⟩, p := 511793, hp := Block42240.hp511793, r := 474043, t := 122335, hrt := by decide, hc1 := Block42240.hc1511793, hpExp := Block42240.hpExp511793, ht := by decide },
  { original := ⟨42301, by norm_num⟩, p := 511801, hp := Block42240.hp511801, r := 107871, t := 428158, hrt := by decide, hc1 := Block42240.hc1511801, hpExp := Block42240.hpExp511801, ht := by decide },
  { original := ⟨42302, by norm_num⟩, p := 511811, hp := Block42240.hp511811, r := 113330, t := 390611, hrt := by decide, hc1 := Block42240.hc1511811, hpExp := Block42240.hpExp511811, ht := by decide },
  { original := ⟨42303, by norm_num⟩, p := 511831, hp := Block42240.hp511831, r := 51344, t := 127461, hrt := by decide, hc1 := Block42240.hc1511831, hpExp := Block42240.hpExp511831, ht := by decide },
  { original := ⟨42304, by norm_num⟩, p := 511843, hp := Block42240.hp511843, r := 313169, t := 17116, hrt := by decide, hc1 := Block42240.hc1511843, hpExp := Block42240.hpExp511843, ht := by decide },
  { original := ⟨42305, by norm_num⟩, p := 511873, hp := Block42240.hp511873, r := 148969, t := 93769, hrt := by decide, hc1 := Block42240.hc1511873, hpExp := Block42240.hpExp511873, ht := by decide },
  { original := ⟨42306, by norm_num⟩, p := 511873, hp := Block42240.hp511873, r := 289982, t := 256073, hrt := by decide, hc1 := Block42240.hc1511873, hpExp := Block42240.hpExp511873, ht := by decide },
  { original := ⟨42307, by norm_num⟩, p := 511873, hp := Block42240.hp511873, r := 472192, t := 162031, hrt := by decide, hc1 := Block42240.hc1511873, hpExp := Block42240.hpExp511873, ht := by decide },
  { original := ⟨42308, by norm_num⟩, p := 511891, hp := Block42240.hp511891, r := 273684, t := 217123, hrt := by decide, hc1 := Block42240.hc1511891, hpExp := Block42240.hpExp511891, ht := by decide },
  { original := ⟨42309, by norm_num⟩, p := 511909, hp := Block42240.hp511909, r := 20348, t := 202839, hrt := by decide, hc1 := Block42240.hc1511909, hpExp := Block42240.hpExp511909, ht := by decide },
  { original := ⟨42310, by norm_num⟩, p := 511933, hp := Block42240.hp511933, r := 420824, t := 25828, hrt := by decide, hc1 := Block42240.hc1511933, hpExp := Block42240.hpExp511933, ht := by decide },
  { original := ⟨42311, by norm_num⟩, p := 511939, hp := Block42240.hp511939, r := 394479, t := 6645, hrt := by decide, hc1 := Block42240.hc1511939, hpExp := Block42240.hpExp511939, ht := by decide },
  { original := ⟨42312, by norm_num⟩, p := 511961, hp := Block42240.hp511961, r := 491111, t := 50717, hrt := by decide, hc1 := Block42240.hc1511961, hpExp := Block42240.hpExp511961, ht := by decide },
  { original := ⟨42313, by norm_num⟩, p := 511963, hp := Block42240.hp511963, r := 72782, t := 503108, hrt := by decide, hc1 := Block42240.hc1511963, hpExp := Block42240.hpExp511963, ht := by decide },
  { original := ⟨42314, by norm_num⟩, p := 511991, hp := Block42240.hp511991, r := 454590, t := 114927, hrt := by decide, hc1 := Block42240.hc1511991, hpExp := Block42240.hpExp511991, ht := by decide },
  { original := ⟨42315, by norm_num⟩, p := 511997, hp := Block42240.hp511997, r := 340728, t := 443097, hrt := by decide, hc1 := Block42240.hc1511997, hpExp := Block42240.hpExp511997, ht := by decide },
  { original := ⟨42316, by norm_num⟩, p := 512009, hp := Block42240.hp512009, r := 409926, t := 494056, hrt := by decide, hc1 := Block42240.hc1512009, hpExp := Block42240.hpExp512009, ht := by decide },
  { original := ⟨42317, by norm_num⟩, p := 512011, hp := Block42240.hp512011, r := 44095, t := 503094, hrt := by decide, hc1 := Block42240.hc1512011, hpExp := Block42240.hpExp512011, ht := by decide },
  { original := ⟨42318, by norm_num⟩, p := 512021, hp := Block42240.hp512021, r := 89353, t := 126549, hrt := by decide, hc1 := Block42240.hc1512021, hpExp := Block42240.hpExp512021, ht := by decide },
  { original := ⟨42319, by norm_num⟩, p := 512021, hp := Block42240.hp512021, r := 475327, t := 123519, hrt := by decide, hc1 := Block42240.hc1512021, hpExp := Block42240.hpExp512021, ht := by decide },
  { original := ⟨42320, by norm_num⟩, p := 512021, hp := Block42240.hp512021, r := 483954, t := 261953, hrt := by decide, hc1 := Block42240.hc1512021, hpExp := Block42240.hpExp512021, ht := by decide },
  { original := ⟨42321, by norm_num⟩, p := 512059, hp := Block42240.hp512059, r := 360284, t := 42806, hrt := by decide, hc1 := Block42240.hc1512059, hpExp := Block42240.hpExp512059, ht := by decide },
  { original := ⟨42322, by norm_num⟩, p := 512093, hp := Block42240.hp512093, r := 171235, t := 194445, hrt := by decide, hc1 := Block42240.hc1512093, hpExp := Block42240.hpExp512093, ht := by decide },
  { original := ⟨42323, by norm_num⟩, p := 512093, hp := Block42240.hp512093, r := 380435, t := 40481, hrt := by decide, hc1 := Block42240.hc1512093, hpExp := Block42240.hpExp512093, ht := by decide },
  { original := ⟨42324, by norm_num⟩, p := 512093, hp := Block42240.hp512093, r := 468566, t := 277167, hrt := by decide, hc1 := Block42240.hc1512093, hpExp := Block42240.hpExp512093, ht := by decide },
  { original := ⟨42325, by norm_num⟩, p := 512101, hp := Block42240.hp512101, r := 91229, t := 227814, hrt := by decide, hc1 := Block42240.hc1512101, hpExp := Block42240.hpExp512101, ht := by decide },
  { original := ⟨42326, by norm_num⟩, p := 512137, hp := Block42240.hp512137, r := 202973, t := 456334, hrt := by decide, hc1 := Block42240.hc1512137, hpExp := Block42240.hpExp512137, ht := by decide },
  { original := ⟨42327, by norm_num⟩, p := 512147, hp := Block42240.hp512147, r := 365973, t := 40378, hrt := by decide, hc1 := Block42240.hc1512147, hpExp := Block42240.hpExp512147, ht := by decide },
  { original := ⟨42328, by norm_num⟩, p := 512207, hp := Block42240.hp512207, r := 493359, t := 298672, hrt := by decide, hc1 := Block42240.hc1512207, hpExp := Block42240.hpExp512207, ht := by decide },
  { original := ⟨42329, by norm_num⟩, p := 512269, hp := Block42240.hp512269, r := 116050, t := 1096, hrt := by decide, hc1 := Block42240.hc1512269, hpExp := Block42240.hpExp512269, ht := by decide },
  { original := ⟨42330, by norm_num⟩, p := 512287, hp := Block42240.hp512287, r := 91754, t := 128238, hrt := by decide, hc1 := Block42240.hc1512287, hpExp := Block42240.hpExp512287, ht := by decide },
  { original := ⟨42331, by norm_num⟩, p := 512321, hp := Block42240.hp512321, r := 76006, t := 218961, hrt := by decide, hc1 := Block42240.hc1512321, hpExp := Block42240.hpExp512321, ht := by decide },
  { original := ⟨42332, by norm_num⟩, p := 512353, hp := Block42240.hp512353, r := 22533, t := 190025, hrt := by decide, hc1 := Block42240.hc1512353, hpExp := Block42240.hpExp512353, ht := by decide },
  { original := ⟨42333, by norm_num⟩, p := 512353, hp := Block42240.hp512353, r := 270746, t := 199154, hrt := by decide, hc1 := Block42240.hc1512353, hpExp := Block42240.hpExp512353, ht := by decide },
  { original := ⟨42334, by norm_num⟩, p := 512353, hp := Block42240.hp512353, r := 395282, t := 123174, hrt := by decide, hc1 := Block42240.hc1512353, hpExp := Block42240.hpExp512353, ht := by decide },
  { original := ⟨42335, by norm_num⟩, p := 512389, hp := Block42240.hp512389, r := 50947, t := 489861, hrt := by decide, hc1 := Block42240.hc1512389, hpExp := Block42240.hpExp512389, ht := by decide },
  { original := ⟨42336, by norm_num⟩, p := 512419, hp := Block42240.hp512419, r := 492407, t := 35831, hrt := by decide, hc1 := Block42240.hc1512419, hpExp := Block42240.hpExp512419, ht := by decide },
  { original := ⟨42337, by norm_num⟩, p := 512429, hp := Block42240.hp512429, r := 169798, t := 287037, hrt := by decide, hc1 := Block42240.hc1512429, hpExp := Block42240.hpExp512429, ht := by decide },
  { original := ⟨42338, by norm_num⟩, p := 512429, hp := Block42240.hp512429, r := 374008, t := 505071, hrt := by decide, hc1 := Block42240.hc1512429, hpExp := Block42240.hpExp512429, ht := by decide },
  { original := ⟨42339, by norm_num⟩, p := 512429, hp := Block42240.hp512429, r := 387626, t := 232750, hrt := by decide, hc1 := Block42240.hc1512429, hpExp := Block42240.hpExp512429, ht := by decide },
  { original := ⟨42340, by norm_num⟩, p := 512467, hp := Block42240.hp512467, r := 199074, t := 127942, hrt := by decide, hc1 := Block42240.hc1512467, hpExp := Block42240.hpExp512467, ht := by decide },
  { original := ⟨42341, by norm_num⟩, p := 512497, hp := Block42240.hp512497, r := 118733, t := 51098, hrt := by decide, hc1 := Block42240.hc1512497, hpExp := Block42240.hpExp512497, ht := by decide },
  { original := ⟨42342, by norm_num⟩, p := 512503, hp := Block42240.hp512503, r := 421679, t := 373991, hrt := by decide, hc1 := Block42240.hc1512503, hpExp := Block42240.hpExp512503, ht := by decide },
  { original := ⟨42343, by norm_num⟩, p := 512521, hp := Block42240.hp512521, r := 97332, t := 96797, hrt := by decide, hc1 := Block42240.hc1512521, hpExp := Block42240.hpExp512521, ht := by decide },
  { original := ⟨42344, by norm_num⟩, p := 512537, hp := Block42240.hp512537, r := 216170, t := 230546, hrt := by decide, hc1 := Block42240.hc1512537, hpExp := Block42240.hpExp512537, ht := by decide },
  { original := ⟨42345, by norm_num⟩, p := 512543, hp := Block42240.hp512543, r := 172337, t := 308467, hrt := by decide, hc1 := Block42240.hc1512543, hpExp := Block42240.hpExp512543, ht := by decide },
  { original := ⟨42346, by norm_num⟩, p := 512543, hp := Block42240.hp512543, r := 403778, t := 175304, hrt := by decide, hc1 := Block42240.hc1512543, hpExp := Block42240.hpExp512543, ht := by decide },
  { original := ⟨42347, by norm_num⟩, p := 512543, hp := Block42240.hp512543, r := 406827, t := 28772, hrt := by decide, hc1 := Block42240.hc1512543, hpExp := Block42240.hpExp512543, ht := by decide },
  { original := ⟨42348, by norm_num⟩, p := 512569, hp := Block42240.hp512569, r := 376712, t := 88738, hrt := by decide, hc1 := Block42240.hc1512569, hpExp := Block42240.hpExp512569, ht := by decide },
  { original := ⟨42349, by norm_num⟩, p := 512573, hp := Block42240.hp512573, r := 340997, t := 4658, hrt := by decide, hc1 := Block42240.hc1512573, hpExp := Block42240.hpExp512573, ht := by decide },
  { original := ⟨42350, by norm_num⟩, p := 512591, hp := Block42240.hp512591, r := 152807, t := 394613, hrt := by decide, hc1 := Block42240.hc1512591, hpExp := Block42240.hpExp512591, ht := by decide },
  { original := ⟨42351, by norm_num⟩, p := 512593, hp := Block42240.hp512593, r := 363123, t := 59940, hrt := by decide, hc1 := Block42240.hc1512593, hpExp := Block42240.hpExp512593, ht := by decide },
  { original := ⟨42352, by norm_num⟩, p := 512593, hp := Block42240.hp512593, r := 482463, t := 347870, hrt := by decide, hc1 := Block42240.hc1512593, hpExp := Block42240.hpExp512593, ht := by decide },
  { original := ⟨42353, by norm_num⟩, p := 512593, hp := Block42240.hp512593, r := 490466, t := 104783, hrt := by decide, hc1 := Block42240.hc1512593, hpExp := Block42240.hpExp512593, ht := by decide },
  { original := ⟨42354, by norm_num⟩, p := 512597, hp := Block42240.hp512597, r := 18176, t := 172583, hrt := by decide, hc1 := Block42240.hc1512597, hpExp := Block42240.hpExp512597, ht := by decide },
  { original := ⟨42355, by norm_num⟩, p := 512621, hp := Block42240.hp512621, r := 311582, t := 425426, hrt := by decide, hc1 := Block42240.hc1512621, hpExp := Block42240.hpExp512621, ht := by decide },
  { original := ⟨42356, by norm_num⟩, p := 512641, hp := Block42240.hp512641, r := 491611, t := 374727, hrt := by decide, hc1 := Block42240.hc1512641, hpExp := Block42240.hpExp512641, ht := by decide },
  { original := ⟨42357, by norm_num⟩, p := 512657, hp := Block42240.hp512657, r := 270646, t := 23847, hrt := by decide, hc1 := Block42240.hc1512657, hpExp := Block42240.hpExp512657, ht := by decide },
  { original := ⟨42358, by norm_num⟩, p := 512671, hp := Block42240.hp512671, r := 477628, t := 505340, hrt := by decide, hc1 := Block42240.hc1512671, hpExp := Block42240.hpExp512671, ht := by decide },
  { original := ⟨42359, by norm_num⟩, p := 512711, hp := Block42240.hp512711, r := 390535, t := 134480, hrt := by decide, hc1 := Block42240.hc1512711, hpExp := Block42240.hpExp512711, ht := by decide },
  { original := ⟨42360, by norm_num⟩, p := 512713, hp := Block42240.hp512713, r := 180277, t := 268274, hrt := by decide, hc1 := Block42240.hc1512713, hpExp := Block42240.hpExp512713, ht := by decide },
  { original := ⟨42361, by norm_num⟩, p := 512717, hp := Block42240.hp512717, r := 129925, t := 271755, hrt := by decide, hc1 := Block42240.hc1512717, hpExp := Block42240.hpExp512717, ht := by decide },
  { original := ⟨42362, by norm_num⟩, p := 512747, hp := Block42240.hp512747, r := 66490, t := 464801, hrt := by decide, hc1 := Block42240.hc1512747, hpExp := Block42240.hpExp512747, ht := by decide },
  { original := ⟨42363, by norm_num⟩, p := 512761, hp := Block42240.hp512761, r := 463198, t := 271102, hrt := by decide, hc1 := Block42240.hc1512761, hpExp := Block42240.hpExp512761, ht := by decide },
  { original := ⟨42364, by norm_num⟩, p := 512767, hp := Block42240.hp512767, r := 78140, t := 249016, hrt := by decide, hc1 := Block42240.hc1512767, hpExp := Block42240.hpExp512767, ht := by decide },
  { original := ⟨42365, by norm_num⟩, p := 512767, hp := Block42240.hp512767, r := 335409, t := 21146, hrt := by decide, hc1 := Block42240.hc1512767, hpExp := Block42240.hpExp512767, ht := by decide },
  { original := ⟨42366, by norm_num⟩, p := 512767, hp := Block42240.hp512767, r := 444099, t := 242605, hrt := by decide, hc1 := Block42240.hc1512767, hpExp := Block42240.hpExp512767, ht := by decide },
  { original := ⟨42367, by norm_num⟩, p := 512779, hp := Block42240.hp512779, r := 502022, t := 312249, hrt := by decide, hc1 := Block42240.hc1512779, hpExp := Block42240.hpExp512779, ht := by decide },
  { original := ⟨42368, by norm_num⟩, p := 512797, hp := Block42240.hp512797, r := 249650, t := 43992, hrt := by decide, hc1 := Block42240.hc1512797, hpExp := Block42240.hpExp512797, ht := by decide },
  { original := ⟨42369, by norm_num⟩, p := 512803, hp := Block42240.hp512803, r := 35882, t := 43254, hrt := by decide, hc1 := Block42240.hc1512803, hpExp := Block42240.hpExp512803, ht := by decide },
  { original := ⟨42370, by norm_num⟩, p := 512819, hp := Block42240.hp512819, r := 465502, t := 318776, hrt := by decide, hc1 := Block42240.hc1512819, hpExp := Block42240.hpExp512819, ht := by decide },
  { original := ⟨42371, by norm_num⟩, p := 512849, hp := Block42240.hp512849, r := 230060, t := 235814, hrt := by decide, hc1 := Block42240.hc1512849, hpExp := Block42240.hpExp512849, ht := by decide },
  { original := ⟨42372, by norm_num⟩, p := 512903, hp := Block42240.hp512903, r := 37677, t := 351255, hrt := by decide, hc1 := Block42240.hc1512903, hpExp := Block42240.hpExp512903, ht := by decide },
  { original := ⟨42373, by norm_num⟩, p := 512917, hp := Block42240.hp512917, r := 440013, t := 25388, hrt := by decide, hc1 := Block42240.hc1512917, hpExp := Block42240.hpExp512917, ht := by decide },
  { original := ⟨42374, by norm_num⟩, p := 512917, hp := Block42240.hp512917, r := 443599, t := 499378, hrt := by decide, hc1 := Block42240.hc1512917, hpExp := Block42240.hpExp512917, ht := by decide },
  { original := ⟨42375, by norm_num⟩, p := 512917, hp := Block42240.hp512917, r := 490035, t := 501068, hrt := by decide, hc1 := Block42240.hc1512917, hpExp := Block42240.hpExp512917, ht := by decide },
  { original := ⟨42376, by norm_num⟩, p := 512921, hp := Block42240.hp512921, r := 83715, t := 235420, hrt := by decide, hc1 := Block42240.hc1512921, hpExp := Block42240.hpExp512921, ht := by decide },
  { original := ⟨42377, by norm_num⟩, p := 512927, hp := Block42240.hp512927, r := 86801, t := 293241, hrt := by decide, hc1 := Block42240.hc1512927, hpExp := Block42240.hpExp512927, ht := by decide },
  { original := ⟨42378, by norm_num⟩, p := 512977, hp := Block42240.hp512977, r := 20615, t := 499726, hrt := by decide, hc1 := Block42240.hc1512977, hpExp := Block42240.hpExp512977, ht := by decide },
  { original := ⟨42379, by norm_num⟩, p := 512977, hp := Block42240.hp512977, r := 202873, t := 30855, hrt := by decide, hc1 := Block42240.hc1512977, hpExp := Block42240.hpExp512977, ht := by decide },
  { original := ⟨42380, by norm_num⟩, p := 512977, hp := Block42240.hp512977, r := 338564, t := 495373, hrt := by decide, hc1 := Block42240.hc1512977, hpExp := Block42240.hpExp512977, ht := by decide },
  { original := ⟨42381, by norm_num⟩, p := 512989, hp := Block42240.hp512989, r := 217568, t := 28283, hrt := by decide, hc1 := Block42240.hc1512989, hpExp := Block42240.hpExp512989, ht := by decide },
  { original := ⟨42382, by norm_num⟩, p := 512999, hp := Block42240.hp512999, r := 123786, t := 364560, hrt := by decide, hc1 := Block42240.hc1512999, hpExp := Block42240.hpExp512999, ht := by decide },
  { original := ⟨42383, by norm_num⟩, p := 513001, hp := Block42240.hp513001, r := 334397, t := 300227, hrt := by decide, hc1 := Block42240.hc1513001, hpExp := Block42240.hpExp513001, ht := by decide },
  { original := ⟨42384, by norm_num⟩, p := 513013, hp := Block42240.hp513013, r := 217382, t := 51990, hrt := by decide, hc1 := Block42240.hc1513013, hpExp := Block42240.hpExp513013, ht := by decide },
  { original := ⟨42385, by norm_num⟩, p := 513031, hp := Block42240.hp513031, r := 64380, t := 122808, hrt := by decide, hc1 := Block42240.hc1513031, hpExp := Block42240.hpExp513031, ht := by decide },
  { original := ⟨42386, by norm_num⟩, p := 513047, hp := Block42240.hp513047, r := 258607, t := 90698, hrt := by decide, hc1 := Block42240.hc1513047, hpExp := Block42240.hpExp513047, ht := by decide },
  { original := ⟨42387, by norm_num⟩, p := 513059, hp := Block42240.hp513059, r := 217305, t := 403357, hrt := by decide, hc1 := Block42240.hc1513059, hpExp := Block42240.hpExp513059, ht := by decide },
  { original := ⟨42388, by norm_num⟩, p := 513067, hp := Block42240.hp513067, r := 219403, t := 356972, hrt := by decide, hc1 := Block42240.hc1513067, hpExp := Block42240.hpExp513067, ht := by decide },
  { original := ⟨42389, by norm_num⟩, p := 513083, hp := Block42240.hp513083, r := 458276, t := 83344, hrt := by decide, hc1 := Block42240.hc1513083, hpExp := Block42240.hpExp513083, ht := by decide },
  { original := ⟨42390, by norm_num⟩, p := 513101, hp := Block42240.hp513101, r := 318440, t := 85723, hrt := by decide, hc1 := Block42240.hc1513101, hpExp := Block42240.hpExp513101, ht := by decide },
  { original := ⟨42391, by norm_num⟩, p := 513109, hp := Block42240.hp513109, r := 88164, t := 259732, hrt := by decide, hc1 := Block42240.hc1513109, hpExp := Block42240.hpExp513109, ht := by decide },
  { original := ⟨42392, by norm_num⟩, p := 513109, hp := Block42240.hp513109, r := 413595, t := 4798, hrt := by decide, hc1 := Block42240.hc1513109, hpExp := Block42240.hpExp513109, ht := by decide },
  { original := ⟨42393, by norm_num⟩, p := 513109, hp := Block42240.hp513109, r := 443079, t := 248579, hrt := by decide, hc1 := Block42240.hc1513109, hpExp := Block42240.hpExp513109, ht := by decide },
  { original := ⟨42394, by norm_num⟩, p := 513137, hp := Block42240.hp513137, r := 92821, t := 59931, hrt := by decide, hc1 := Block42240.hc1513137, hpExp := Block42240.hpExp513137, ht := by decide },
  { original := ⟨42395, by norm_num⟩, p := 513137, hp := Block42240.hp513137, r := 306116, t := 109239, hrt := by decide, hc1 := Block42240.hc1513137, hpExp := Block42240.hpExp513137, ht := by decide },
  { original := ⟨42396, by norm_num⟩, p := 513137, hp := Block42240.hp513137, r := 352375, t := 343967, hrt := by decide, hc1 := Block42240.hc1513137, hpExp := Block42240.hpExp513137, ht := by decide },
  { original := ⟨42397, by norm_num⟩, p := 513157, hp := Block42240.hp513157, r := 238567, t := 158615, hrt := by decide, hc1 := Block42240.hc1513157, hpExp := Block42240.hpExp513157, ht := by decide },
  { original := ⟨42398, by norm_num⟩, p := 513167, hp := Block42240.hp513167, r := 16013, t := 200351, hrt := by decide, hc1 := Block42240.hc1513167, hpExp := Block42240.hpExp513167, ht := by decide },
  { original := ⟨42399, by norm_num⟩, p := 513167, hp := Block42240.hp513167, r := 53052, t := 336498, hrt := by decide, hc1 := Block42240.hc1513167, hpExp := Block42240.hpExp513167, ht := by decide },
  { original := ⟨42400, by norm_num⟩, p := 513167, hp := Block42240.hp513167, r := 54926, t := 489485, hrt := by decide, hc1 := Block42240.hc1513167, hpExp := Block42240.hpExp513167, ht := by decide },
  { original := ⟨42401, by norm_num⟩, p := 513173, hp := Block42240.hp513173, r := 444206, t := 227724, hrt := by decide, hc1 := Block42240.hc1513173, hpExp := Block42240.hpExp513173, ht := by decide },
  { original := ⟨42402, by norm_num⟩, p := 513269, hp := Block42240.hp513269, r := 423358, t := 223410, hrt := by decide, hc1 := Block42240.hc1513269, hpExp := Block42240.hpExp513269, ht := by decide },
  { original := ⟨42403, by norm_num⟩, p := 513283, hp := Block42240.hp513283, r := 91888, t := 345194, hrt := by decide, hc1 := Block42240.hc1513283, hpExp := Block42240.hpExp513283, ht := by decide },
  { original := ⟨42404, by norm_num⟩, p := 513307, hp := Block42240.hp513307, r := 472177, t := 398734, hrt := by decide, hc1 := Block42240.hc1513307, hpExp := Block42240.hpExp513307, ht := by decide },
  { original := ⟨42405, by norm_num⟩, p := 513311, hp := Block42240.hp513311, r := 290866, t := 105187, hrt := by decide, hc1 := Block42240.hc1513311, hpExp := Block42240.hpExp513311, ht := by decide },
  { original := ⟨42406, by norm_num⟩, p := 513319, hp := Block42240.hp513319, r := 348649, t := 248404, hrt := by decide, hc1 := Block42240.hc1513319, hpExp := Block42240.hpExp513319, ht := by decide },
  { original := ⟨42407, by norm_num⟩, p := 513347, hp := Block42240.hp513347, r := 91596, t := 46044, hrt := by decide, hc1 := Block42240.hc1513347, hpExp := Block42240.hpExp513347, ht := by decide },
  { original := ⟨42408, by norm_num⟩, p := 513367, hp := Block42240.hp513367, r := 270387, t := 245420, hrt := by decide, hc1 := Block42240.hc1513367, hpExp := Block42240.hpExp513367, ht := by decide },
  { original := ⟨42409, by norm_num⟩, p := 513407, hp := Block42240.hp513407, r := 208783, t := 188700, hrt := by decide, hc1 := Block42240.hc1513407, hpExp := Block42240.hpExp513407, ht := by decide },
  { original := ⟨42410, by norm_num⟩, p := 513427, hp := Block42240.hp513427, r := 343649, t := 208110, hrt := by decide, hc1 := Block42240.hc1513427, hpExp := Block42240.hpExp513427, ht := by decide },
  { original := ⟨42411, by norm_num⟩, p := 513431, hp := Block42240.hp513431, r := 322472, t := 508192, hrt := by decide, hc1 := Block42240.hc1513431, hpExp := Block42240.hpExp513431, ht := by decide },
  { original := ⟨42412, by norm_num⟩, p := 513439, hp := Block42240.hp513439, r := 461654, t := 280779, hrt := by decide, hc1 := Block42240.hc1513439, hpExp := Block42240.hpExp513439, ht := by decide },
  { original := ⟨42413, by norm_num⟩, p := 513473, hp := Block42240.hp513473, r := 26613, t := 180185, hrt := by decide, hc1 := Block42240.hc1513473, hpExp := Block42240.hpExp513473, ht := by decide },
  { original := ⟨42414, by norm_num⟩, p := 513473, hp := Block42240.hp513473, r := 27228, t := 241812, hrt := by decide, hc1 := Block42240.hc1513473, hpExp := Block42240.hpExp513473, ht := by decide },
  { original := ⟨42415, by norm_num⟩, p := 513473, hp := Block42240.hp513473, r := 112405, t := 91476, hrt := by decide, hc1 := Block42240.hc1513473, hpExp := Block42240.hpExp513473, ht := by decide },
  { original := ⟨42416, by norm_num⟩, p := 513479, hp := Block42240.hp513479, r := 275945, t := 409729, hrt := by decide, hc1 := Block42240.hc1513479, hpExp := Block42240.hpExp513479, ht := by decide },
  { original := ⟨42417, by norm_num⟩, p := 513511, hp := Block42240.hp513511, r := 449423, t := 260613, hrt := by decide, hc1 := Block42240.hc1513511, hpExp := Block42240.hpExp513511, ht := by decide },
  { original := ⟨42418, by norm_num⟩, p := 513533, hp := Block42240.hp513533, r := 70365, t := 21461, hrt := by decide, hc1 := Block42240.hc1513533, hpExp := Block42240.hpExp513533, ht := by decide },
  { original := ⟨42419, by norm_num⟩, p := 513631, hp := Block42240.hp513631, r := 280706, t := 398994, hrt := by decide, hc1 := Block42240.hc1513631, hpExp := Block42240.hpExp513631, ht := by decide },
  { original := ⟨42420, by norm_num⟩, p := 513649, hp := Block42240.hp513649, r := 6377, t := 324942, hrt := by decide, hc1 := Block42240.hc1513649, hpExp := Block42240.hpExp513649, ht := by decide },
  { original := ⟨42421, by norm_num⟩, p := 513649, hp := Block42240.hp513649, r := 89259, t := 266715, hrt := by decide, hc1 := Block42240.hc1513649, hpExp := Block42240.hpExp513649, ht := by decide },
  { original := ⟨42422, by norm_num⟩, p := 513649, hp := Block42240.hp513649, r := 420561, t := 435641, hrt := by decide, hc1 := Block42240.hc1513649, hpExp := Block42240.hpExp513649, ht := by decide },
  { original := ⟨42423, by norm_num⟩, p := 513673, hp := Block42240.hp513673, r := 55685, t := 388915, hrt := by decide, hc1 := Block42240.hc1513673, hpExp := Block42240.hpExp513673, ht := by decide },
  { original := ⟨42424, by norm_num⟩, p := 513673, hp := Block42240.hp513673, r := 117770, t := 394985, hrt := by decide, hc1 := Block42240.hc1513673, hpExp := Block42240.hpExp513673, ht := by decide },
  { original := ⟨42425, by norm_num⟩, p := 513673, hp := Block42240.hp513673, r := 121939, t := 243446, hrt := by decide, hc1 := Block42240.hc1513673, hpExp := Block42240.hpExp513673, ht := by decide },
  { original := ⟨42426, by norm_num⟩, p := 513683, hp := Block42240.hp513683, r := 245924, t := 22810, hrt := by decide, hc1 := Block42240.hc1513683, hpExp := Block42240.hpExp513683, ht := by decide },
  { original := ⟨42427, by norm_num⟩, p := 513691, hp := Block42240.hp513691, r := 472034, t := 429620, hrt := by decide, hc1 := Block42240.hc1513691, hpExp := Block42240.hpExp513691, ht := by decide },
  { original := ⟨42428, by norm_num⟩, p := 513697, hp := Block42240.hp513697, r := 229657, t := 8150, hrt := by decide, hc1 := Block42240.hc1513697, hpExp := Block42240.hpExp513697, ht := by decide },
  { original := ⟨42429, by norm_num⟩, p := 513731, hp := Block42240.hp513731, r := 423688, t := 109769, hrt := by decide, hc1 := Block42240.hc1513731, hpExp := Block42240.hpExp513731, ht := by decide },
  { original := ⟨42430, by norm_num⟩, p := 513767, hp := Block42240.hp513767, r := 194637, t := 110394, hrt := by decide, hc1 := Block42240.hc1513767, hpExp := Block42240.hpExp513767, ht := by decide },
  { original := ⟨42431, by norm_num⟩, p := 513767, hp := Block42240.hp513767, r := 365664, t := 361533, hrt := by decide, hc1 := Block42240.hc1513767, hpExp := Block42240.hpExp513767, ht := by decide },
  { original := ⟨42432, by norm_num⟩, p := 513767, hp := Block42240.hp513767, r := 368843, t := 41840, hrt := by decide, hc1 := Block42240.hc1513767, hpExp := Block42240.hpExp513767, ht := by decide },
  { original := ⟨42433, by norm_num⟩, p := 513769, hp := Block42240.hp513769, r := 40367, t := 124061, hrt := by decide, hc1 := Block42240.hc1513769, hpExp := Block42240.hpExp513769, ht := by decide },
  { original := ⟨42434, by norm_num⟩, p := 513781, hp := Block42240.hp513781, r := 237976, t := 330632, hrt := by decide, hc1 := Block42240.hc1513781, hpExp := Block42240.hpExp513781, ht := by decide },
  { original := ⟨42435, by norm_num⟩, p := 513781, hp := Block42240.hp513781, r := 359092, t := 224159, hrt := by decide, hc1 := Block42240.hc1513781, hpExp := Block42240.hpExp513781, ht := by decide },
  { original := ⟨42436, by norm_num⟩, p := 513781, hp := Block42240.hp513781, r := 370362, t := 472771, hrt := by decide, hc1 := Block42240.hc1513781, hpExp := Block42240.hpExp513781, ht := by decide },
  { original := ⟨42437, by norm_num⟩, p := 513839, hp := Block42240.hp513839, r := 39379, t := 109605, hrt := by decide, hc1 := Block42240.hc1513839, hpExp := Block42240.hpExp513839, ht := by decide },
  { original := ⟨42438, by norm_num⟩, p := 513839, hp := Block42240.hp513839, r := 265724, t := 253094, hrt := by decide, hc1 := Block42240.hc1513839, hpExp := Block42240.hpExp513839, ht := by decide },
  { original := ⟨42439, by norm_num⟩, p := 513839, hp := Block42240.hp513839, r := 470081, t := 151140, hrt := by decide, hc1 := Block42240.hc1513839, hpExp := Block42240.hpExp513839, ht := by decide },
  { original := ⟨42440, by norm_num⟩, p := 513841, hp := Block42240.hp513841, r := 472318, t := 77180, hrt := by decide, hc1 := Block42240.hc1513841, hpExp := Block42240.hpExp513841, ht := by decide },
  { original := ⟨42441, by norm_num⟩, p := 513871, hp := Block42240.hp513871, r := 46233, t := 33924, hrt := by decide, hc1 := Block42240.hc1513871, hpExp := Block42240.hpExp513871, ht := by decide },
  { original := ⟨42442, by norm_num⟩, p := 513899, hp := Block42240.hp513899, r := 316951, t := 433368, hrt := by decide, hc1 := Block42240.hc1513899, hpExp := Block42240.hpExp513899, ht := by decide },
  { original := ⟨42443, by norm_num⟩, p := 513917, hp := Block42240.hp513917, r := 136294, t := 361406, hrt := by decide, hc1 := Block42240.hc1513917, hpExp := Block42240.hpExp513917, ht := by decide },
  { original := ⟨42444, by norm_num⟩, p := 513937, hp := Block42240.hp513937, r := 301284, t := 364659, hrt := by decide, hc1 := Block42240.hc1513937, hpExp := Block42240.hpExp513937, ht := by decide },
  { original := ⟨42445, by norm_num⟩, p := 513943, hp := Block42240.hp513943, r := 317616, t := 125128, hrt := by decide, hc1 := Block42240.hc1513943, hpExp := Block42240.hpExp513943, ht := by decide },
  { original := ⟨42446, by norm_num⟩, p := 513991, hp := Block42240.hp513991, r := 320530, t := 21634, hrt := by decide, hc1 := Block42240.hc1513991, hpExp := Block42240.hpExp513991, ht := by decide },
  { original := ⟨42447, by norm_num⟩, p := 514001, hp := Block42240.hp514001, r := 103231, t := 410237, hrt := by decide, hc1 := Block42240.hc1514001, hpExp := Block42240.hpExp514001, ht := by decide },
  { original := ⟨42448, by norm_num⟩, p := 514013, hp := Block42240.hp514013, r := 13302, t := 64982, hrt := by decide, hc1 := Block42240.hc1514013, hpExp := Block42240.hpExp514013, ht := by decide },
  { original := ⟨42449, by norm_num⟩, p := 514021, hp := Block42240.hp514021, r := 205704, t := 333674, hrt := by decide, hc1 := Block42240.hc1514021, hpExp := Block42240.hpExp514021, ht := by decide },
  { original := ⟨42450, by norm_num⟩, p := 514049, hp := Block42240.hp514049, r := 442807, t := 134269, hrt := by decide, hc1 := Block42240.hc1514049, hpExp := Block42240.hpExp514049, ht := by decide },
  { original := ⟨42451, by norm_num⟩, p := 514051, hp := Block42240.hp514051, r := 297969, t := 325793, hrt := by decide, hc1 := Block42240.hc1514051, hpExp := Block42240.hpExp514051, ht := by decide },
  { original := ⟨42452, by norm_num⟩, p := 514057, hp := Block42240.hp514057, r := 345030, t := 22290, hrt := by decide, hc1 := Block42240.hc1514057, hpExp := Block42240.hpExp514057, ht := by decide },
  { original := ⟨42453, by norm_num⟩, p := 514061, hp := Block42240.hp514061, r := 290222, t := 224156, hrt := by decide, hc1 := Block42240.hc1514061, hpExp := Block42240.hpExp514061, ht := by decide },
  { original := ⟨42454, by norm_num⟩, p := 514081, hp := Block42240.hp514081, r := 301286, t := 485957, hrt := by decide, hc1 := Block42240.hc1514081, hpExp := Block42240.hpExp514081, ht := by decide },
  { original := ⟨42455, by norm_num⟩, p := 514081, hp := Block42240.hp514081, r := 424077, t := 29666, hrt := by decide, hc1 := Block42240.hc1514081, hpExp := Block42240.hpExp514081, ht := by decide },
  { original := ⟨42456, by norm_num⟩, p := 514081, hp := Block42240.hp514081, r := 425801, t := 512539, hrt := by decide, hc1 := Block42240.hc1514081, hpExp := Block42240.hpExp514081, ht := by decide },
  { original := ⟨42457, by norm_num⟩, p := 514103, hp := Block42240.hp514103, r := 52897, t := 10092, hrt := by decide, hc1 := Block42240.hc1514103, hpExp := Block42240.hpExp514103, ht := by decide },
  { original := ⟨42458, by norm_num⟩, p := 514123, hp := Block42240.hp514123, r := 315573, t := 481051, hrt := by decide, hc1 := Block42240.hc1514123, hpExp := Block42240.hpExp514123, ht := by decide },
  { original := ⟨42459, by norm_num⟩, p := 514127, hp := Block42240.hp514127, r := 4131, t := 363009, hrt := by decide, hc1 := Block42240.hc1514127, hpExp := Block42240.hpExp514127, ht := by decide },
  { original := ⟨42460, by norm_num⟩, p := 514127, hp := Block42240.hp514127, r := 122532, t := 363107, hrt := by decide, hc1 := Block42240.hc1514127, hpExp := Block42240.hpExp514127, ht := by decide },
  { original := ⟨42461, by norm_num⟩, p := 514127, hp := Block42240.hp514127, r := 448476, t := 302138, hrt := by decide, hc1 := Block42240.hc1514127, hpExp := Block42240.hpExp514127, ht := by decide },
  { original := ⟨42462, by norm_num⟩, p := 514147, hp := Block42240.hp514147, r := 44490, t := 477013, hrt := by decide, hc1 := Block42240.hc1514147, hpExp := Block42240.hpExp514147, ht := by decide },
  { original := ⟨42463, by norm_num⟩, p := 514147, hp := Block42240.hp514147, r := 255771, t := 298899, hrt := by decide, hc1 := Block42240.hc1514147, hpExp := Block42240.hpExp514147, ht := by decide },
  { original := ⟨42464, by norm_num⟩, p := 514147, hp := Block42240.hp514147, r := 442600, t := 252382, hrt := by decide, hc1 := Block42240.hc1514147, hpExp := Block42240.hpExp514147, ht := by decide },
  { original := ⟨42465, by norm_num⟩, p := 514177, hp := Block42240.hp514177, r := 295927, t := 127205, hrt := by decide, hc1 := Block42240.hc1514177, hpExp := Block42240.hpExp514177, ht := by decide },
  { original := ⟨42466, by norm_num⟩, p := 514187, hp := Block42240.hp514187, r := 4697, t := 40577, hrt := by decide, hc1 := Block42240.hc1514187, hpExp := Block42240.hpExp514187, ht := by decide },
  { original := ⟨42467, by norm_num⟩, p := 514187, hp := Block42240.hp514187, r := 138527, t := 319975, hrt := by decide, hc1 := Block42240.hc1514187, hpExp := Block42240.hpExp514187, ht := by decide },
  { original := ⟨42468, by norm_num⟩, p := 514187, hp := Block42240.hp514187, r := 477035, t := 153635, hrt := by decide, hc1 := Block42240.hc1514187, hpExp := Block42240.hpExp514187, ht := by decide },
  { original := ⟨42469, by norm_num⟩, p := 514201, hp := Block42240.hp514201, r := 210976, t := 366893, hrt := by decide, hc1 := Block42240.hc1514201, hpExp := Block42240.hpExp514201, ht := by decide },
  { original := ⟨42470, by norm_num⟩, p := 514219, hp := Block42240.hp514219, r := 278305, t := 46219, hrt := by decide, hc1 := Block42240.hc1514219, hpExp := Block42240.hpExp514219, ht := by decide },
  { original := ⟨42471, by norm_num⟩, p := 514229, hp := Block42240.hp514229, r := 186963, t := 114292, hrt := by decide, hc1 := Block42240.hc1514229, hpExp := Block42240.hpExp514229, ht := by decide },
  { original := ⟨42472, by norm_num⟩, p := 514229, hp := Block42240.hp514229, r := 483947, t := 296594, hrt := by decide, hc1 := Block42240.hc1514229, hpExp := Block42240.hpExp514229, ht := by decide },
  { original := ⟨42473, by norm_num⟩, p := 514229, hp := Block42240.hp514229, r := 490049, t := 103343, hrt := by decide, hc1 := Block42240.hc1514229, hpExp := Block42240.hpExp514229, ht := by decide },
  { original := ⟨42474, by norm_num⟩, p := 514243, hp := Block42240.hp514243, r := 134275, t := 73906, hrt := by decide, hc1 := Block42240.hc1514243, hpExp := Block42240.hpExp514243, ht := by decide },
  { original := ⟨42475, by norm_num⟩, p := 514243, hp := Block42240.hp514243, r := 224261, t := 89135, hrt := by decide, hc1 := Block42240.hc1514243, hpExp := Block42240.hpExp514243, ht := by decide },
  { original := ⟨42476, by norm_num⟩, p := 514243, hp := Block42240.hp514243, r := 306498, t := 351202, hrt := by decide, hc1 := Block42240.hc1514243, hpExp := Block42240.hpExp514243, ht := by decide },
  { original := ⟨42477, by norm_num⟩, p := 514247, hp := Block42240.hp514247, r := 366310, t := 340525, hrt := by decide, hc1 := Block42240.hc1514247, hpExp := Block42240.hpExp514247, ht := by decide },
  { original := ⟨42478, by norm_num⟩, p := 514249, hp := Block42240.hp514249, r := 4718, t := 181069, hrt := by decide, hc1 := Block42240.hc1514249, hpExp := Block42240.hpExp514249, ht := by decide },
  { original := ⟨42479, by norm_num⟩, p := 514249, hp := Block42240.hp514249, r := 87581, t := 316300, hrt := by decide, hc1 := Block42240.hc1514249, hpExp := Block42240.hpExp514249, ht := by decide },
  { original := ⟨42480, by norm_num⟩, p := 514249, hp := Block42240.hp514249, r := 212852, t := 16880, hrt := by decide, hc1 := Block42240.hc1514249, hpExp := Block42240.hpExp514249, ht := by decide },
  { original := ⟨42481, by norm_num⟩, p := 514271, hp := Block42240.hp514271, r := 69816, t := 116956, hrt := by decide, hc1 := Block42240.hc1514271, hpExp := Block42240.hpExp514271, ht := by decide },
  { original := ⟨42482, by norm_num⟩, p := 514289, hp := Block42240.hp514289, r := 480160, t := 370951, hrt := by decide, hc1 := Block42240.hc1514289, hpExp := Block42240.hpExp514289, ht := by decide },
  { original := ⟨42483, by norm_num⟩, p := 514309, hp := Block42240.hp514309, r := 230979, t := 381562, hrt := by decide, hc1 := Block42240.hc1514309, hpExp := Block42240.hpExp514309, ht := by decide },
  { original := ⟨42484, by norm_num⟩, p := 514309, hp := Block42240.hp514309, r := 275913, t := 231800, hrt := by decide, hc1 := Block42240.hc1514309, hpExp := Block42240.hpExp514309, ht := by decide },
  { original := ⟨42485, by norm_num⟩, p := 514309, hp := Block42240.hp514309, r := 394632, t := 415256, hrt := by decide, hc1 := Block42240.hc1514309, hpExp := Block42240.hpExp514309, ht := by decide },
  { original := ⟨42486, by norm_num⟩, p := 514313, hp := Block42240.hp514313, r := 224682, t := 337173, hrt := by decide, hc1 := Block42240.hc1514313, hpExp := Block42240.hpExp514313, ht := by decide },
  { original := ⟨42487, by norm_num⟩, p := 514333, hp := Block42240.hp514333, r := 53512, t := 39543, hrt := by decide, hc1 := Block42240.hc1514333, hpExp := Block42240.hpExp514333, ht := by decide },
  { original := ⟨42488, by norm_num⟩, p := 514343, hp := Block42240.hp514343, r := 161586, t := 340551, hrt := by decide, hc1 := Block42240.hc1514343, hpExp := Block42240.hpExp514343, ht := by decide },
  { original := ⟨42489, by norm_num⟩, p := 514357, hp := Block42240.hp514357, r := 327809, t := 188982, hrt := by decide, hc1 := Block42240.hc1514357, hpExp := Block42240.hpExp514357, ht := by decide },
  { original := ⟨42490, by norm_num⟩, p := 514357, hp := Block42240.hp514357, r := 473959, t := 336804, hrt := by decide, hc1 := Block42240.hc1514357, hpExp := Block42240.hpExp514357, ht := by decide },
  { original := ⟨42491, by norm_num⟩, p := 514357, hp := Block42240.hp514357, r := 502800, t := 502928, hrt := by decide, hc1 := Block42240.hc1514357, hpExp := Block42240.hpExp514357, ht := by decide },
  { original := ⟨42492, by norm_num⟩, p := 514361, hp := Block42240.hp514361, r := 13649, t := 180213, hrt := by decide, hc1 := Block42240.hc1514361, hpExp := Block42240.hpExp514361, ht := by decide },
  { original := ⟨42493, by norm_num⟩, p := 514361, hp := Block42240.hp514361, r := 198155, t := 405563, hrt := by decide, hc1 := Block42240.hc1514361, hpExp := Block42240.hpExp514361, ht := by decide },
  { original := ⟨42494, by norm_num⟩, p := 514361, hp := Block42240.hp514361, r := 380051, t := 442946, hrt := by decide, hc1 := Block42240.hc1514361, hpExp := Block42240.hpExp514361, ht := by decide },
  { original := ⟨42495, by norm_num⟩, p := 514379, hp := Block42240.hp514379, r := 188023, t := 416592, hrt := by decide, hc1 := Block42240.hc1514379, hpExp := Block42240.hpExp514379, ht := by decide },
  { original := ⟨42496, by norm_num⟩, p := 514379, hp := Block42240.hp514379, r := 289903, t := 391333, hrt := by decide, hc1 := Block42240.hc1514379, hpExp := Block42240.hpExp514379, ht := by decide },
  { original := ⟨42497, by norm_num⟩, p := 514379, hp := Block42240.hp514379, r := 504764, t := 220833, hrt := by decide, hc1 := Block42240.hc1514379, hpExp := Block42240.hpExp514379, ht := by decide },
  { original := ⟨42498, by norm_num⟩, p := 514399, hp := Block42240.hp514399, r := 334439, t := 144253, hrt := by decide, hc1 := Block42240.hc1514399, hpExp := Block42240.hpExp514399, ht := by decide },
  { original := ⟨42499, by norm_num⟩, p := 514417, hp := Block42240.hp514417, r := 181384, t := 56909, hrt := by decide, hc1 := Block42240.hc1514417, hpExp := Block42240.hpExp514417, ht := by decide },
  { original := ⟨42500, by norm_num⟩, p := 514433, hp := Block42240.hp514433, r := 426150, t := 210699, hrt := by decide, hc1 := Block42240.hc1514433, hpExp := Block42240.hpExp514433, ht := by decide },
  { original := ⟨42501, by norm_num⟩, p := 514499, hp := Block42240.hp514499, r := 195540, t := 137186, hrt := by decide, hc1 := Block42240.hc1514499, hpExp := Block42240.hpExp514499, ht := by decide },
  { original := ⟨42502, by norm_num⟩, p := 514519, hp := Block42240.hp514519, r := 420219, t := 354058, hrt := by decide, hc1 := Block42240.hc1514519, hpExp := Block42240.hpExp514519, ht := by decide },
  { original := ⟨42503, by norm_num⟩, p := 514523, hp := Block42240.hp514523, r := 424573, t := 179018, hrt := by decide, hc1 := Block42240.hc1514523, hpExp := Block42240.hpExp514523, ht := by decide },
  { original := ⟨42504, by norm_num⟩, p := 514529, hp := Block42240.hp514529, r := 87078, t := 400757, hrt := by decide, hc1 := Block42240.hc1514529, hpExp := Block42240.hpExp514529, ht := by decide },
  { original := ⟨42505, by norm_num⟩, p := 514529, hp := Block42240.hp514529, r := 406994, t := 2879, hrt := by decide, hc1 := Block42240.hc1514529, hpExp := Block42240.hpExp514529, ht := by decide },
  { original := ⟨42506, by norm_num⟩, p := 514529, hp := Block42240.hp514529, r := 461875, t := 110893, hrt := by decide, hc1 := Block42240.hc1514529, hpExp := Block42240.hpExp514529, ht := by decide },
  { original := ⟨42507, by norm_num⟩, p := 514543, hp := Block42240.hp514543, r := 398786, t := 503002, hrt := by decide, hc1 := Block42240.hc1514543, hpExp := Block42240.hpExp514543, ht := by decide },
  { original := ⟨42508, by norm_num⟩, p := 514571, hp := Block42240.hp514571, r := 76660, t := 455742, hrt := by decide, hc1 := Block42240.hc1514571, hpExp := Block42240.hpExp514571, ht := by decide },
  { original := ⟨42509, by norm_num⟩, p := 514571, hp := Block42240.hp514571, r := 326807, t := 508452, hrt := by decide, hc1 := Block42240.hc1514571, hpExp := Block42240.hpExp514571, ht := by decide },
  { original := ⟨42510, by norm_num⟩, p := 514571, hp := Block42240.hp514571, r := 452239, t := 64948, hrt := by decide, hc1 := Block42240.hc1514571, hpExp := Block42240.hpExp514571, ht := by decide },
  { original := ⟨42511, by norm_num⟩, p := 514621, hp := Block42240.hp514621, r := 121815, t := 139093, hrt := by decide, hc1 := Block42240.hc1514621, hpExp := Block42240.hpExp514621, ht := by decide },
  { original := ⟨42512, by norm_num⟩, p := 514621, hp := Block42240.hp514621, r := 161805, t := 303384, hrt := by decide, hc1 := Block42240.hc1514621, hpExp := Block42240.hpExp514621, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime42240 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert42240 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert42240_original : CertSeq 42240 cert42240 := by intro i; fin_cases i <;> rfl

theorem cert42240_rawRoot (i : Fin 256) : rawEval (cert42240 i).p (cert42240 i).r = 0 := by
  exact cert_rawRoot (cert42240 i)

@[simp] theorem prime42240_absNorm (i : Fin 256) :
    (prime42240 i).asIdeal.absNorm = (cert42240 i).p := by
  simp [prime42240]

@[simp] theorem prime42240_inertiaDeg (i : Fin 256) :
    (prime42240 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime42240]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert42240_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert42240_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime42240_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime42240_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
