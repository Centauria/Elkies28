import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block54016
theorem hp668869 : Nat.Prime 668869 := by norm_num
theorem hc1668869 : (K28Cubic.c1 : ZMod 668869) ≠ 0 := by decide
theorem hpExp668869 : ¬ 668869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668873 : Nat.Prime 668873 := by norm_num
theorem hc1668873 : (K28Cubic.c1 : ZMod 668873) ≠ 0 := by decide
theorem hpExp668873 : ¬ 668873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668929 : Nat.Prime 668929 := by norm_num
theorem hc1668929 : (K28Cubic.c1 : ZMod 668929) ≠ 0 := by decide
theorem hpExp668929 : ¬ 668929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668947 : Nat.Prime 668947 := by norm_num
theorem hc1668947 : (K28Cubic.c1 : ZMod 668947) ≠ 0 := by decide
theorem hpExp668947 : ¬ 668947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668959 : Nat.Prime 668959 := by norm_num
theorem hc1668959 : (K28Cubic.c1 : ZMod 668959) ≠ 0 := by decide
theorem hpExp668959 : ¬ 668959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668963 : Nat.Prime 668963 := by norm_num
theorem hc1668963 : (K28Cubic.c1 : ZMod 668963) ≠ 0 := by decide
theorem hpExp668963 : ¬ 668963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668989 : Nat.Prime 668989 := by norm_num
theorem hc1668989 : (K28Cubic.c1 : ZMod 668989) ≠ 0 := by decide
theorem hpExp668989 : ¬ 668989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp668999 : Nat.Prime 668999 := by norm_num
theorem hc1668999 : (K28Cubic.c1 : ZMod 668999) ≠ 0 := by decide
theorem hpExp668999 : ¬ 668999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 668999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669023 : Nat.Prime 669023 := by norm_num
theorem hc1669023 : (K28Cubic.c1 : ZMod 669023) ≠ 0 := by decide
theorem hpExp669023 : ¬ 669023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669029 : Nat.Prime 669029 := by norm_num
theorem hc1669029 : (K28Cubic.c1 : ZMod 669029) ≠ 0 := by decide
theorem hpExp669029 : ¬ 669029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669049 : Nat.Prime 669049 := by norm_num
theorem hc1669049 : (K28Cubic.c1 : ZMod 669049) ≠ 0 := by decide
theorem hpExp669049 : ¬ 669049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669113 : Nat.Prime 669113 := by norm_num
theorem hc1669113 : (K28Cubic.c1 : ZMod 669113) ≠ 0 := by decide
theorem hpExp669113 : ¬ 669113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669121 : Nat.Prime 669121 := by norm_num
theorem hc1669121 : (K28Cubic.c1 : ZMod 669121) ≠ 0 := by decide
theorem hpExp669121 : ¬ 669121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669127 : Nat.Prime 669127 := by norm_num
theorem hc1669127 : (K28Cubic.c1 : ZMod 669127) ≠ 0 := by decide
theorem hpExp669127 : ¬ 669127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669133 : Nat.Prime 669133 := by norm_num
theorem hc1669133 : (K28Cubic.c1 : ZMod 669133) ≠ 0 := by decide
theorem hpExp669133 : ¬ 669133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669167 : Nat.Prime 669167 := by norm_num
theorem hc1669167 : (K28Cubic.c1 : ZMod 669167) ≠ 0 := by decide
theorem hpExp669167 : ¬ 669167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669181 : Nat.Prime 669181 := by norm_num
theorem hc1669181 : (K28Cubic.c1 : ZMod 669181) ≠ 0 := by decide
theorem hpExp669181 : ¬ 669181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669271 : Nat.Prime 669271 := by norm_num
theorem hc1669271 : (K28Cubic.c1 : ZMod 669271) ≠ 0 := by decide
theorem hpExp669271 : ¬ 669271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669287 : Nat.Prime 669287 := by norm_num
theorem hc1669287 : (K28Cubic.c1 : ZMod 669287) ≠ 0 := by decide
theorem hpExp669287 : ¬ 669287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669289 : Nat.Prime 669289 := by norm_num
theorem hc1669289 : (K28Cubic.c1 : ZMod 669289) ≠ 0 := by decide
theorem hpExp669289 : ¬ 669289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669301 : Nat.Prime 669301 := by norm_num
theorem hc1669301 : (K28Cubic.c1 : ZMod 669301) ≠ 0 := by decide
theorem hpExp669301 : ¬ 669301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669311 : Nat.Prime 669311 := by norm_num
theorem hc1669311 : (K28Cubic.c1 : ZMod 669311) ≠ 0 := by decide
theorem hpExp669311 : ¬ 669311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669329 : Nat.Prime 669329 := by norm_num
theorem hc1669329 : (K28Cubic.c1 : ZMod 669329) ≠ 0 := by decide
theorem hpExp669329 : ¬ 669329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669359 : Nat.Prime 669359 := by norm_num
theorem hc1669359 : (K28Cubic.c1 : ZMod 669359) ≠ 0 := by decide
theorem hpExp669359 : ¬ 669359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669379 : Nat.Prime 669379 := by norm_num
theorem hc1669379 : (K28Cubic.c1 : ZMod 669379) ≠ 0 := by decide
theorem hpExp669379 : ¬ 669379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669391 : Nat.Prime 669391 := by norm_num
theorem hc1669391 : (K28Cubic.c1 : ZMod 669391) ≠ 0 := by decide
theorem hpExp669391 : ¬ 669391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669401 : Nat.Prime 669401 := by norm_num
theorem hc1669401 : (K28Cubic.c1 : ZMod 669401) ≠ 0 := by decide
theorem hpExp669401 : ¬ 669401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669413 : Nat.Prime 669413 := by norm_num
theorem hc1669413 : (K28Cubic.c1 : ZMod 669413) ≠ 0 := by decide
theorem hpExp669413 : ¬ 669413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669419 : Nat.Prime 669419 := by norm_num
theorem hc1669419 : (K28Cubic.c1 : ZMod 669419) ≠ 0 := by decide
theorem hpExp669419 : ¬ 669419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669433 : Nat.Prime 669433 := by norm_num
theorem hc1669433 : (K28Cubic.c1 : ZMod 669433) ≠ 0 := by decide
theorem hpExp669433 : ¬ 669433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669437 : Nat.Prime 669437 := by norm_num
theorem hc1669437 : (K28Cubic.c1 : ZMod 669437) ≠ 0 := by decide
theorem hpExp669437 : ¬ 669437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669451 : Nat.Prime 669451 := by norm_num
theorem hc1669451 : (K28Cubic.c1 : ZMod 669451) ≠ 0 := by decide
theorem hpExp669451 : ¬ 669451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669479 : Nat.Prime 669479 := by norm_num
theorem hc1669479 : (K28Cubic.c1 : ZMod 669479) ≠ 0 := by decide
theorem hpExp669479 : ¬ 669479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669481 : Nat.Prime 669481 := by norm_num
theorem hc1669481 : (K28Cubic.c1 : ZMod 669481) ≠ 0 := by decide
theorem hpExp669481 : ¬ 669481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669527 : Nat.Prime 669527 := by norm_num
theorem hc1669527 : (K28Cubic.c1 : ZMod 669527) ≠ 0 := by decide
theorem hpExp669527 : ¬ 669527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669551 : Nat.Prime 669551 := by norm_num
theorem hc1669551 : (K28Cubic.c1 : ZMod 669551) ≠ 0 := by decide
theorem hpExp669551 : ¬ 669551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669577 : Nat.Prime 669577 := by norm_num
theorem hc1669577 : (K28Cubic.c1 : ZMod 669577) ≠ 0 := by decide
theorem hpExp669577 : ¬ 669577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669607 : Nat.Prime 669607 := by norm_num
theorem hc1669607 : (K28Cubic.c1 : ZMod 669607) ≠ 0 := by decide
theorem hpExp669607 : ¬ 669607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669637 : Nat.Prime 669637 := by norm_num
theorem hc1669637 : (K28Cubic.c1 : ZMod 669637) ≠ 0 := by decide
theorem hpExp669637 : ¬ 669637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669649 : Nat.Prime 669649 := by norm_num
theorem hc1669649 : (K28Cubic.c1 : ZMod 669649) ≠ 0 := by decide
theorem hpExp669649 : ¬ 669649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669659 : Nat.Prime 669659 := by norm_num
theorem hc1669659 : (K28Cubic.c1 : ZMod 669659) ≠ 0 := by decide
theorem hpExp669659 : ¬ 669659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669661 : Nat.Prime 669661 := by norm_num
theorem hc1669661 : (K28Cubic.c1 : ZMod 669661) ≠ 0 := by decide
theorem hpExp669661 : ¬ 669661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669667 : Nat.Prime 669667 := by norm_num
theorem hc1669667 : (K28Cubic.c1 : ZMod 669667) ≠ 0 := by decide
theorem hpExp669667 : ¬ 669667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669673 : Nat.Prime 669673 := by norm_num
theorem hc1669673 : (K28Cubic.c1 : ZMod 669673) ≠ 0 := by decide
theorem hpExp669673 : ¬ 669673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669677 : Nat.Prime 669677 := by norm_num
theorem hc1669677 : (K28Cubic.c1 : ZMod 669677) ≠ 0 := by decide
theorem hpExp669677 : ¬ 669677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669679 : Nat.Prime 669679 := by norm_num
theorem hc1669679 : (K28Cubic.c1 : ZMod 669679) ≠ 0 := by decide
theorem hpExp669679 : ¬ 669679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669701 : Nat.Prime 669701 := by norm_num
theorem hc1669701 : (K28Cubic.c1 : ZMod 669701) ≠ 0 := by decide
theorem hpExp669701 : ¬ 669701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669733 : Nat.Prime 669733 := by norm_num
theorem hc1669733 : (K28Cubic.c1 : ZMod 669733) ≠ 0 := by decide
theorem hpExp669733 : ¬ 669733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669763 : Nat.Prime 669763 := by norm_num
theorem hc1669763 : (K28Cubic.c1 : ZMod 669763) ≠ 0 := by decide
theorem hpExp669763 : ¬ 669763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669787 : Nat.Prime 669787 := by norm_num
theorem hc1669787 : (K28Cubic.c1 : ZMod 669787) ≠ 0 := by decide
theorem hpExp669787 : ¬ 669787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669791 : Nat.Prime 669791 := by norm_num
theorem hc1669791 : (K28Cubic.c1 : ZMod 669791) ≠ 0 := by decide
theorem hpExp669791 : ¬ 669791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669859 : Nat.Prime 669859 := by norm_num
theorem hc1669859 : (K28Cubic.c1 : ZMod 669859) ≠ 0 := by decide
theorem hpExp669859 : ¬ 669859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669863 : Nat.Prime 669863 := by norm_num
theorem hc1669863 : (K28Cubic.c1 : ZMod 669863) ≠ 0 := by decide
theorem hpExp669863 : ¬ 669863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669869 : Nat.Prime 669869 := by norm_num
theorem hc1669869 : (K28Cubic.c1 : ZMod 669869) ≠ 0 := by decide
theorem hpExp669869 : ¬ 669869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669901 : Nat.Prime 669901 := by norm_num
theorem hc1669901 : (K28Cubic.c1 : ZMod 669901) ≠ 0 := by decide
theorem hpExp669901 : ¬ 669901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669913 : Nat.Prime 669913 := by norm_num
theorem hc1669913 : (K28Cubic.c1 : ZMod 669913) ≠ 0 := by decide
theorem hpExp669913 : ¬ 669913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669923 : Nat.Prime 669923 := by norm_num
theorem hc1669923 : (K28Cubic.c1 : ZMod 669923) ≠ 0 := by decide
theorem hpExp669923 : ¬ 669923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669931 : Nat.Prime 669931 := by norm_num
theorem hc1669931 : (K28Cubic.c1 : ZMod 669931) ≠ 0 := by decide
theorem hpExp669931 : ¬ 669931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669937 : Nat.Prime 669937 := by norm_num
theorem hc1669937 : (K28Cubic.c1 : ZMod 669937) ≠ 0 := by decide
theorem hpExp669937 : ¬ 669937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp669943 : Nat.Prime 669943 := by norm_num
theorem hc1669943 : (K28Cubic.c1 : ZMod 669943) ≠ 0 := by decide
theorem hpExp669943 : ¬ 669943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 669943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670001 : Nat.Prime 670001 := by norm_num
theorem hc1670001 : (K28Cubic.c1 : ZMod 670001) ≠ 0 := by decide
theorem hpExp670001 : ¬ 670001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670031 : Nat.Prime 670031 := by norm_num
theorem hc1670031 : (K28Cubic.c1 : ZMod 670031) ≠ 0 := by decide
theorem hpExp670031 : ¬ 670031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670037 : Nat.Prime 670037 := by norm_num
theorem hc1670037 : (K28Cubic.c1 : ZMod 670037) ≠ 0 := by decide
theorem hpExp670037 : ¬ 670037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670039 : Nat.Prime 670039 := by norm_num
theorem hc1670039 : (K28Cubic.c1 : ZMod 670039) ≠ 0 := by decide
theorem hpExp670039 : ¬ 670039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670049 : Nat.Prime 670049 := by norm_num
theorem hc1670049 : (K28Cubic.c1 : ZMod 670049) ≠ 0 := by decide
theorem hpExp670049 : ¬ 670049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670099 : Nat.Prime 670099 := by norm_num
theorem hc1670099 : (K28Cubic.c1 : ZMod 670099) ≠ 0 := by decide
theorem hpExp670099 : ¬ 670099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670139 : Nat.Prime 670139 := by norm_num
theorem hc1670139 : (K28Cubic.c1 : ZMod 670139) ≠ 0 := by decide
theorem hpExp670139 : ¬ 670139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670177 : Nat.Prime 670177 := by norm_num
theorem hc1670177 : (K28Cubic.c1 : ZMod 670177) ≠ 0 := by decide
theorem hpExp670177 : ¬ 670177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670193 : Nat.Prime 670193 := by norm_num
theorem hc1670193 : (K28Cubic.c1 : ZMod 670193) ≠ 0 := by decide
theorem hpExp670193 : ¬ 670193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670199 : Nat.Prime 670199 := by norm_num
theorem hc1670199 : (K28Cubic.c1 : ZMod 670199) ≠ 0 := by decide
theorem hpExp670199 : ¬ 670199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670211 : Nat.Prime 670211 := by norm_num
theorem hc1670211 : (K28Cubic.c1 : ZMod 670211) ≠ 0 := by decide
theorem hpExp670211 : ¬ 670211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670217 : Nat.Prime 670217 := by norm_num
theorem hc1670217 : (K28Cubic.c1 : ZMod 670217) ≠ 0 := by decide
theorem hpExp670217 : ¬ 670217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670223 : Nat.Prime 670223 := by norm_num
theorem hc1670223 : (K28Cubic.c1 : ZMod 670223) ≠ 0 := by decide
theorem hpExp670223 : ¬ 670223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670231 : Nat.Prime 670231 := by norm_num
theorem hc1670231 : (K28Cubic.c1 : ZMod 670231) ≠ 0 := by decide
theorem hpExp670231 : ¬ 670231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670237 : Nat.Prime 670237 := by norm_num
theorem hc1670237 : (K28Cubic.c1 : ZMod 670237) ≠ 0 := by decide
theorem hpExp670237 : ¬ 670237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670249 : Nat.Prime 670249 := by norm_num
theorem hc1670249 : (K28Cubic.c1 : ZMod 670249) ≠ 0 := by decide
theorem hpExp670249 : ¬ 670249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670261 : Nat.Prime 670261 := by norm_num
theorem hc1670261 : (K28Cubic.c1 : ZMod 670261) ≠ 0 := by decide
theorem hpExp670261 : ¬ 670261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670279 : Nat.Prime 670279 := by norm_num
theorem hc1670279 : (K28Cubic.c1 : ZMod 670279) ≠ 0 := by decide
theorem hpExp670279 : ¬ 670279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670297 : Nat.Prime 670297 := by norm_num
theorem hc1670297 : (K28Cubic.c1 : ZMod 670297) ≠ 0 := by decide
theorem hpExp670297 : ¬ 670297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670303 : Nat.Prime 670303 := by norm_num
theorem hc1670303 : (K28Cubic.c1 : ZMod 670303) ≠ 0 := by decide
theorem hpExp670303 : ¬ 670303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670333 : Nat.Prime 670333 := by norm_num
theorem hc1670333 : (K28Cubic.c1 : ZMod 670333) ≠ 0 := by decide
theorem hpExp670333 : ¬ 670333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670343 : Nat.Prime 670343 := by norm_num
theorem hc1670343 : (K28Cubic.c1 : ZMod 670343) ≠ 0 := by decide
theorem hpExp670343 : ¬ 670343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670379 : Nat.Prime 670379 := by norm_num
theorem hc1670379 : (K28Cubic.c1 : ZMod 670379) ≠ 0 := by decide
theorem hpExp670379 : ¬ 670379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670409 : Nat.Prime 670409 := by norm_num
theorem hc1670409 : (K28Cubic.c1 : ZMod 670409) ≠ 0 := by decide
theorem hpExp670409 : ¬ 670409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670447 : Nat.Prime 670447 := by norm_num
theorem hc1670447 : (K28Cubic.c1 : ZMod 670447) ≠ 0 := by decide
theorem hpExp670447 : ¬ 670447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670457 : Nat.Prime 670457 := by norm_num
theorem hc1670457 : (K28Cubic.c1 : ZMod 670457) ≠ 0 := by decide
theorem hpExp670457 : ¬ 670457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670471 : Nat.Prime 670471 := by norm_num
theorem hc1670471 : (K28Cubic.c1 : ZMod 670471) ≠ 0 := by decide
theorem hpExp670471 : ¬ 670471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670487 : Nat.Prime 670487 := by norm_num
theorem hc1670487 : (K28Cubic.c1 : ZMod 670487) ≠ 0 := by decide
theorem hpExp670487 : ¬ 670487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670511 : Nat.Prime 670511 := by norm_num
theorem hc1670511 : (K28Cubic.c1 : ZMod 670511) ≠ 0 := by decide
theorem hpExp670511 : ¬ 670511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670517 : Nat.Prime 670517 := by norm_num
theorem hc1670517 : (K28Cubic.c1 : ZMod 670517) ≠ 0 := by decide
theorem hpExp670517 : ¬ 670517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670541 : Nat.Prime 670541 := by norm_num
theorem hc1670541 : (K28Cubic.c1 : ZMod 670541) ≠ 0 := by decide
theorem hpExp670541 : ¬ 670541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670543 : Nat.Prime 670543 := by norm_num
theorem hc1670543 : (K28Cubic.c1 : ZMod 670543) ≠ 0 := by decide
theorem hpExp670543 : ¬ 670543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670559 : Nat.Prime 670559 := by norm_num
theorem hc1670559 : (K28Cubic.c1 : ZMod 670559) ≠ 0 := by decide
theorem hpExp670559 : ¬ 670559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670577 : Nat.Prime 670577 := by norm_num
theorem hc1670577 : (K28Cubic.c1 : ZMod 670577) ≠ 0 := by decide
theorem hpExp670577 : ¬ 670577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670583 : Nat.Prime 670583 := by norm_num
theorem hc1670583 : (K28Cubic.c1 : ZMod 670583) ≠ 0 := by decide
theorem hpExp670583 : ¬ 670583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670597 : Nat.Prime 670597 := by norm_num
theorem hc1670597 : (K28Cubic.c1 : ZMod 670597) ≠ 0 := by decide
theorem hpExp670597 : ¬ 670597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670619 : Nat.Prime 670619 := by norm_num
theorem hc1670619 : (K28Cubic.c1 : ZMod 670619) ≠ 0 := by decide
theorem hpExp670619 : ¬ 670619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670627 : Nat.Prime 670627 := by norm_num
theorem hc1670627 : (K28Cubic.c1 : ZMod 670627) ≠ 0 := by decide
theorem hpExp670627 : ¬ 670627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670669 : Nat.Prime 670669 := by norm_num
theorem hc1670669 : (K28Cubic.c1 : ZMod 670669) ≠ 0 := by decide
theorem hpExp670669 : ¬ 670669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670673 : Nat.Prime 670673 := by norm_num
theorem hc1670673 : (K28Cubic.c1 : ZMod 670673) ≠ 0 := by decide
theorem hpExp670673 : ¬ 670673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670711 : Nat.Prime 670711 := by norm_num
theorem hc1670711 : (K28Cubic.c1 : ZMod 670711) ≠ 0 := by decide
theorem hpExp670711 : ¬ 670711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670727 : Nat.Prime 670727 := by norm_num
theorem hc1670727 : (K28Cubic.c1 : ZMod 670727) ≠ 0 := by decide
theorem hpExp670727 : ¬ 670727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670811 : Nat.Prime 670811 := by norm_num
theorem hc1670811 : (K28Cubic.c1 : ZMod 670811) ≠ 0 := by decide
theorem hpExp670811 : ¬ 670811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670849 : Nat.Prime 670849 := by norm_num
theorem hc1670849 : (K28Cubic.c1 : ZMod 670849) ≠ 0 := by decide
theorem hpExp670849 : ¬ 670849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670853 : Nat.Prime 670853 := by norm_num
theorem hc1670853 : (K28Cubic.c1 : ZMod 670853) ≠ 0 := by decide
theorem hpExp670853 : ¬ 670853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670897 : Nat.Prime 670897 := by norm_num
theorem hc1670897 : (K28Cubic.c1 : ZMod 670897) ≠ 0 := by decide
theorem hpExp670897 : ¬ 670897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670903 : Nat.Prime 670903 := by norm_num
theorem hc1670903 : (K28Cubic.c1 : ZMod 670903) ≠ 0 := by decide
theorem hpExp670903 : ¬ 670903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670919 : Nat.Prime 670919 := by norm_num
theorem hc1670919 : (K28Cubic.c1 : ZMod 670919) ≠ 0 := by decide
theorem hpExp670919 : ¬ 670919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670931 : Nat.Prime 670931 := by norm_num
theorem hc1670931 : (K28Cubic.c1 : ZMod 670931) ≠ 0 := by decide
theorem hpExp670931 : ¬ 670931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670951 : Nat.Prime 670951 := by norm_num
theorem hc1670951 : (K28Cubic.c1 : ZMod 670951) ≠ 0 := by decide
theorem hpExp670951 : ¬ 670951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp670991 : Nat.Prime 670991 := by norm_num
theorem hc1670991 : (K28Cubic.c1 : ZMod 670991) ≠ 0 := by decide
theorem hpExp670991 : ¬ 670991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 670991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671039 : Nat.Prime 671039 := by norm_num
theorem hc1671039 : (K28Cubic.c1 : ZMod 671039) ≠ 0 := by decide
theorem hpExp671039 : ¬ 671039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671087 : Nat.Prime 671087 := by norm_num
theorem hc1671087 : (K28Cubic.c1 : ZMod 671087) ≠ 0 := by decide
theorem hpExp671087 : ¬ 671087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671131 : Nat.Prime 671131 := by norm_num
theorem hc1671131 : (K28Cubic.c1 : ZMod 671131) ≠ 0 := by decide
theorem hpExp671131 : ¬ 671131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671159 : Nat.Prime 671159 := by norm_num
theorem hc1671159 : (K28Cubic.c1 : ZMod 671159) ≠ 0 := by decide
theorem hpExp671159 : ¬ 671159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671161 : Nat.Prime 671161 := by norm_num
theorem hc1671161 : (K28Cubic.c1 : ZMod 671161) ≠ 0 := by decide
theorem hpExp671161 : ¬ 671161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671189 : Nat.Prime 671189 := by norm_num
theorem hc1671189 : (K28Cubic.c1 : ZMod 671189) ≠ 0 := by decide
theorem hpExp671189 : ¬ 671189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671219 : Nat.Prime 671219 := by norm_num
theorem hc1671219 : (K28Cubic.c1 : ZMod 671219) ≠ 0 := by decide
theorem hpExp671219 : ¬ 671219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671233 : Nat.Prime 671233 := by norm_num
theorem hc1671233 : (K28Cubic.c1 : ZMod 671233) ≠ 0 := by decide
theorem hpExp671233 : ¬ 671233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671269 : Nat.Prime 671269 := by norm_num
theorem hc1671269 : (K28Cubic.c1 : ZMod 671269) ≠ 0 := by decide
theorem hpExp671269 : ¬ 671269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671287 : Nat.Prime 671287 := by norm_num
theorem hc1671287 : (K28Cubic.c1 : ZMod 671287) ≠ 0 := by decide
theorem hpExp671287 : ¬ 671287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671299 : Nat.Prime 671299 := by norm_num
theorem hc1671299 : (K28Cubic.c1 : ZMod 671299) ≠ 0 := by decide
theorem hpExp671299 : ¬ 671299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671303 : Nat.Prime 671303 := by norm_num
theorem hc1671303 : (K28Cubic.c1 : ZMod 671303) ≠ 0 := by decide
theorem hpExp671303 : ¬ 671303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671323 : Nat.Prime 671323 := by norm_num
theorem hc1671323 : (K28Cubic.c1 : ZMod 671323) ≠ 0 := by decide
theorem hpExp671323 : ¬ 671323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671339 : Nat.Prime 671339 := by norm_num
theorem hc1671339 : (K28Cubic.c1 : ZMod 671339) ≠ 0 := by decide
theorem hpExp671339 : ¬ 671339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671353 : Nat.Prime 671353 := by norm_num
theorem hc1671353 : (K28Cubic.c1 : ZMod 671353) ≠ 0 := by decide
theorem hpExp671353 : ¬ 671353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671357 : Nat.Prime 671357 := by norm_num
theorem hc1671357 : (K28Cubic.c1 : ZMod 671357) ≠ 0 := by decide
theorem hpExp671357 : ¬ 671357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671369 : Nat.Prime 671369 := by norm_num
theorem hc1671369 : (K28Cubic.c1 : ZMod 671369) ≠ 0 := by decide
theorem hpExp671369 : ¬ 671369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671383 : Nat.Prime 671383 := by norm_num
theorem hc1671383 : (K28Cubic.c1 : ZMod 671383) ≠ 0 := by decide
theorem hpExp671383 : ¬ 671383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671401 : Nat.Prime 671401 := by norm_num
theorem hc1671401 : (K28Cubic.c1 : ZMod 671401) ≠ 0 := by decide
theorem hpExp671401 : ¬ 671401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671417 : Nat.Prime 671417 := by norm_num
theorem hc1671417 : (K28Cubic.c1 : ZMod 671417) ≠ 0 := by decide
theorem hpExp671417 : ¬ 671417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671431 : Nat.Prime 671431 := by norm_num
theorem hc1671431 : (K28Cubic.c1 : ZMod 671431) ≠ 0 := by decide
theorem hpExp671431 : ¬ 671431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671471 : Nat.Prime 671471 := by norm_num
theorem hc1671471 : (K28Cubic.c1 : ZMod 671471) ≠ 0 := by decide
theorem hpExp671471 : ¬ 671471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671477 : Nat.Prime 671477 := by norm_num
theorem hc1671477 : (K28Cubic.c1 : ZMod 671477) ≠ 0 := by decide
theorem hpExp671477 : ¬ 671477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671519 : Nat.Prime 671519 := by norm_num
theorem hc1671519 : (K28Cubic.c1 : ZMod 671519) ≠ 0 := by decide
theorem hpExp671519 : ¬ 671519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671533 : Nat.Prime 671533 := by norm_num
theorem hc1671533 : (K28Cubic.c1 : ZMod 671533) ≠ 0 := by decide
theorem hpExp671533 : ¬ 671533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671557 : Nat.Prime 671557 := by norm_num
theorem hc1671557 : (K28Cubic.c1 : ZMod 671557) ≠ 0 := by decide
theorem hpExp671557 : ¬ 671557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671581 : Nat.Prime 671581 := by norm_num
theorem hc1671581 : (K28Cubic.c1 : ZMod 671581) ≠ 0 := by decide
theorem hpExp671581 : ¬ 671581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671591 : Nat.Prime 671591 := by norm_num
theorem hc1671591 : (K28Cubic.c1 : ZMod 671591) ≠ 0 := by decide
theorem hpExp671591 : ¬ 671591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671603 : Nat.Prime 671603 := by norm_num
theorem hc1671603 : (K28Cubic.c1 : ZMod 671603) ≠ 0 := by decide
theorem hpExp671603 : ¬ 671603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671609 : Nat.Prime 671609 := by norm_num
theorem hc1671609 : (K28Cubic.c1 : ZMod 671609) ≠ 0 := by decide
theorem hpExp671609 : ¬ 671609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671633 : Nat.Prime 671633 := by norm_num
theorem hc1671633 : (K28Cubic.c1 : ZMod 671633) ≠ 0 := by decide
theorem hpExp671633 : ¬ 671633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671647 : Nat.Prime 671647 := by norm_num
theorem hc1671647 : (K28Cubic.c1 : ZMod 671647) ≠ 0 := by decide
theorem hpExp671647 : ¬ 671647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671701 : Nat.Prime 671701 := by norm_num
theorem hc1671701 : (K28Cubic.c1 : ZMod 671701) ≠ 0 := by decide
theorem hpExp671701 : ¬ 671701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671729 : Nat.Prime 671729 := by norm_num
theorem hc1671729 : (K28Cubic.c1 : ZMod 671729) ≠ 0 := by decide
theorem hpExp671729 : ¬ 671729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671743 : Nat.Prime 671743 := by norm_num
theorem hc1671743 : (K28Cubic.c1 : ZMod 671743) ≠ 0 := by decide
theorem hpExp671743 : ¬ 671743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671753 : Nat.Prime 671753 := by norm_num
theorem hc1671753 : (K28Cubic.c1 : ZMod 671753) ≠ 0 := by decide
theorem hpExp671753 : ¬ 671753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671779 : Nat.Prime 671779 := by norm_num
theorem hc1671779 : (K28Cubic.c1 : ZMod 671779) ≠ 0 := by decide
theorem hpExp671779 : ¬ 671779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671791 : Nat.Prime 671791 := by norm_num
theorem hc1671791 : (K28Cubic.c1 : ZMod 671791) ≠ 0 := by decide
theorem hpExp671791 : ¬ 671791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671837 : Nat.Prime 671837 := by norm_num
theorem hc1671837 : (K28Cubic.c1 : ZMod 671837) ≠ 0 := by decide
theorem hpExp671837 : ¬ 671837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671893 : Nat.Prime 671893 := by norm_num
theorem hc1671893 : (K28Cubic.c1 : ZMod 671893) ≠ 0 := by decide
theorem hpExp671893 : ¬ 671893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671903 : Nat.Prime 671903 := by norm_num
theorem hc1671903 : (K28Cubic.c1 : ZMod 671903) ≠ 0 := by decide
theorem hpExp671903 : ¬ 671903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671911 : Nat.Prime 671911 := by norm_num
theorem hc1671911 : (K28Cubic.c1 : ZMod 671911) ≠ 0 := by decide
theorem hpExp671911 : ¬ 671911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671917 : Nat.Prime 671917 := by norm_num
theorem hc1671917 : (K28Cubic.c1 : ZMod 671917) ≠ 0 := by decide
theorem hpExp671917 : ¬ 671917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671921 : Nat.Prime 671921 := by norm_num
theorem hc1671921 : (K28Cubic.c1 : ZMod 671921) ≠ 0 := by decide
theorem hpExp671921 : ¬ 671921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671933 : Nat.Prime 671933 := by norm_num
theorem hc1671933 : (K28Cubic.c1 : ZMod 671933) ≠ 0 := by decide
theorem hpExp671933 : ¬ 671933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671939 : Nat.Prime 671939 := by norm_num
theorem hc1671939 : (K28Cubic.c1 : ZMod 671939) ≠ 0 := by decide
theorem hpExp671939 : ¬ 671939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671941 : Nat.Prime 671941 := by norm_num
theorem hc1671941 : (K28Cubic.c1 : ZMod 671941) ≠ 0 := by decide
theorem hpExp671941 : ¬ 671941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671947 : Nat.Prime 671947 := by norm_num
theorem hc1671947 : (K28Cubic.c1 : ZMod 671947) ≠ 0 := by decide
theorem hpExp671947 : ¬ 671947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp671981 : Nat.Prime 671981 := by norm_num
theorem hc1671981 : (K28Cubic.c1 : ZMod 671981) ≠ 0 := by decide
theorem hpExp671981 : ¬ 671981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 671981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672029 : Nat.Prime 672029 := by norm_num
theorem hc1672029 : (K28Cubic.c1 : ZMod 672029) ≠ 0 := by decide
theorem hpExp672029 : ¬ 672029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672041 : Nat.Prime 672041 := by norm_num
theorem hc1672041 : (K28Cubic.c1 : ZMod 672041) ≠ 0 := by decide
theorem hpExp672041 : ¬ 672041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672043 : Nat.Prime 672043 := by norm_num
theorem hc1672043 : (K28Cubic.c1 : ZMod 672043) ≠ 0 := by decide
theorem hpExp672043 : ¬ 672043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672059 : Nat.Prime 672059 := by norm_num
theorem hc1672059 : (K28Cubic.c1 : ZMod 672059) ≠ 0 := by decide
theorem hpExp672059 : ¬ 672059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672073 : Nat.Prime 672073 := by norm_num
theorem hc1672073 : (K28Cubic.c1 : ZMod 672073) ≠ 0 := by decide
theorem hpExp672073 : ¬ 672073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672079 : Nat.Prime 672079 := by norm_num
theorem hc1672079 : (K28Cubic.c1 : ZMod 672079) ≠ 0 := by decide
theorem hpExp672079 : ¬ 672079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672097 : Nat.Prime 672097 := by norm_num
theorem hc1672097 : (K28Cubic.c1 : ZMod 672097) ≠ 0 := by decide
theorem hpExp672097 : ¬ 672097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672103 : Nat.Prime 672103 := by norm_num
theorem hc1672103 : (K28Cubic.c1 : ZMod 672103) ≠ 0 := by decide
theorem hpExp672103 : ¬ 672103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672107 : Nat.Prime 672107 := by norm_num
theorem hc1672107 : (K28Cubic.c1 : ZMod 672107) ≠ 0 := by decide
theorem hpExp672107 : ¬ 672107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672127 : Nat.Prime 672127 := by norm_num
theorem hc1672127 : (K28Cubic.c1 : ZMod 672127) ≠ 0 := by decide
theorem hpExp672127 : ¬ 672127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672131 : Nat.Prime 672131 := by norm_num
theorem hc1672131 : (K28Cubic.c1 : ZMod 672131) ≠ 0 := by decide
theorem hpExp672131 : ¬ 672131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672137 : Nat.Prime 672137 := by norm_num
theorem hc1672137 : (K28Cubic.c1 : ZMod 672137) ≠ 0 := by decide
theorem hpExp672137 : ¬ 672137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672167 : Nat.Prime 672167 := by norm_num
theorem hc1672167 : (K28Cubic.c1 : ZMod 672167) ≠ 0 := by decide
theorem hpExp672167 : ¬ 672167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672169 : Nat.Prime 672169 := by norm_num
theorem hc1672169 : (K28Cubic.c1 : ZMod 672169) ≠ 0 := by decide
theorem hpExp672169 : ¬ 672169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672193 : Nat.Prime 672193 := by norm_num
theorem hc1672193 : (K28Cubic.c1 : ZMod 672193) ≠ 0 := by decide
theorem hpExp672193 : ¬ 672193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672209 : Nat.Prime 672209 := by norm_num
theorem hc1672209 : (K28Cubic.c1 : ZMod 672209) ≠ 0 := by decide
theorem hpExp672209 : ¬ 672209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672223 : Nat.Prime 672223 := by norm_num
theorem hc1672223 : (K28Cubic.c1 : ZMod 672223) ≠ 0 := by decide
theorem hpExp672223 : ¬ 672223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672227 : Nat.Prime 672227 := by norm_num
theorem hc1672227 : (K28Cubic.c1 : ZMod 672227) ≠ 0 := by decide
theorem hpExp672227 : ¬ 672227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672251 : Nat.Prime 672251 := by norm_num
theorem hc1672251 : (K28Cubic.c1 : ZMod 672251) ≠ 0 := by decide
theorem hpExp672251 : ¬ 672251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block54016

/-- Raw-root certificates 54016 through 54271; original columns are stored explicitly. -/
def cert54016 : Fin 256 → RootCert := ![
  { original := ⟨54033, by norm_num⟩, p := 668869, hp := Block54016.hp668869, r := 550488, t := 126157, hrt := by decide, hc1 := Block54016.hc1668869, hpExp := Block54016.hpExp668869, ht := by decide },
  { original := ⟨54034, by norm_num⟩, p := 668869, hp := Block54016.hp668869, r := 658592, t := 138546, hrt := by decide, hc1 := Block54016.hc1668869, hpExp := Block54016.hpExp668869, ht := by decide },
  { original := ⟨54035, by norm_num⟩, p := 668873, hp := Block54016.hp668873, r := 231396, t := 35210, hrt := by decide, hc1 := Block54016.hc1668873, hpExp := Block54016.hpExp668873, ht := by decide },
  { original := ⟨54036, by norm_num⟩, p := 668929, hp := Block54016.hp668929, r := 167087, t := 83344, hrt := by decide, hc1 := Block54016.hc1668929, hpExp := Block54016.hpExp668929, ht := by decide },
  { original := ⟨54037, by norm_num⟩, p := 668947, hp := Block54016.hp668947, r := 211723, t := 193457, hrt := by decide, hc1 := Block54016.hc1668947, hpExp := Block54016.hpExp668947, ht := by decide },
  { original := ⟨54038, by norm_num⟩, p := 668959, hp := Block54016.hp668959, r := 668861, t := 554651, hrt := by decide, hc1 := Block54016.hc1668959, hpExp := Block54016.hpExp668959, ht := by decide },
  { original := ⟨54039, by norm_num⟩, p := 668963, hp := Block54016.hp668963, r := 229308, t := 254525, hrt := by decide, hc1 := Block54016.hc1668963, hpExp := Block54016.hpExp668963, ht := by decide },
  { original := ⟨54040, by norm_num⟩, p := 668963, hp := Block54016.hp668963, r := 576267, t := 234570, hrt := by decide, hc1 := Block54016.hc1668963, hpExp := Block54016.hpExp668963, ht := by decide },
  { original := ⟨54041, by norm_num⟩, p := 668963, hp := Block54016.hp668963, r := 655728, t := 179868, hrt := by decide, hc1 := Block54016.hc1668963, hpExp := Block54016.hpExp668963, ht := by decide },
  { original := ⟨54042, by norm_num⟩, p := 668989, hp := Block54016.hp668989, r := 4486, t := 90945, hrt := by decide, hc1 := Block54016.hc1668989, hpExp := Block54016.hpExp668989, ht := by decide },
  { original := ⟨54043, by norm_num⟩, p := 668989, hp := Block54016.hp668989, r := 298902, t := 83627, hrt := by decide, hc1 := Block54016.hc1668989, hpExp := Block54016.hpExp668989, ht := by decide },
  { original := ⟨54044, by norm_num⟩, p := 668989, hp := Block54016.hp668989, r := 528088, t := 494417, hrt := by decide, hc1 := Block54016.hc1668989, hpExp := Block54016.hpExp668989, ht := by decide },
  { original := ⟨54045, by norm_num⟩, p := 668999, hp := Block54016.hp668999, r := 239770, t := 71801, hrt := by decide, hc1 := Block54016.hc1668999, hpExp := Block54016.hpExp668999, ht := by decide },
  { original := ⟨54046, by norm_num⟩, p := 669023, hp := Block54016.hp669023, r := 73976, t := 101589, hrt := by decide, hc1 := Block54016.hc1669023, hpExp := Block54016.hpExp669023, ht := by decide },
  { original := ⟨54047, by norm_num⟩, p := 669023, hp := Block54016.hp669023, r := 245268, t := 272370, hrt := by decide, hc1 := Block54016.hc1669023, hpExp := Block54016.hpExp669023, ht := by decide },
  { original := ⟨54048, by norm_num⟩, p := 669023, hp := Block54016.hp669023, r := 419043, t := 295064, hrt := by decide, hc1 := Block54016.hc1669023, hpExp := Block54016.hpExp669023, ht := by decide },
  { original := ⟨54049, by norm_num⟩, p := 669029, hp := Block54016.hp669029, r := 146049, t := 470900, hrt := by decide, hc1 := Block54016.hc1669029, hpExp := Block54016.hpExp669029, ht := by decide },
  { original := ⟨54050, by norm_num⟩, p := 669049, hp := Block54016.hp669049, r := 308225, t := 337280, hrt := by decide, hc1 := Block54016.hc1669049, hpExp := Block54016.hpExp669049, ht := by decide },
  { original := ⟨54051, by norm_num⟩, p := 669113, hp := Block54016.hp669113, r := 313944, t := 544926, hrt := by decide, hc1 := Block54016.hc1669113, hpExp := Block54016.hpExp669113, ht := by decide },
  { original := ⟨54052, by norm_num⟩, p := 669121, hp := Block54016.hp669121, r := 51619, t := 604253, hrt := by decide, hc1 := Block54016.hc1669121, hpExp := Block54016.hpExp669121, ht := by decide },
  { original := ⟨54053, by norm_num⟩, p := 669121, hp := Block54016.hp669121, r := 53568, t := 170632, hrt := by decide, hc1 := Block54016.hc1669121, hpExp := Block54016.hpExp669121, ht := by decide },
  { original := ⟨54054, by norm_num⟩, p := 669121, hp := Block54016.hp669121, r := 305359, t := 563357, hrt := by decide, hc1 := Block54016.hc1669121, hpExp := Block54016.hpExp669121, ht := by decide },
  { original := ⟨54055, by norm_num⟩, p := 669127, hp := Block54016.hp669127, r := 651099, t := 139565, hrt := by decide, hc1 := Block54016.hc1669127, hpExp := Block54016.hpExp669127, ht := by decide },
  { original := ⟨54056, by norm_num⟩, p := 669133, hp := Block54016.hp669133, r := 396797, t := 43112, hrt := by decide, hc1 := Block54016.hc1669133, hpExp := Block54016.hpExp669133, ht := by decide },
  { original := ⟨54057, by norm_num⟩, p := 669167, hp := Block54016.hp669167, r := 322376, t := 21048, hrt := by decide, hc1 := Block54016.hc1669167, hpExp := Block54016.hpExp669167, ht := by decide },
  { original := ⟨54058, by norm_num⟩, p := 669181, hp := Block54016.hp669181, r := 385166, t := 223669, hrt := by decide, hc1 := Block54016.hc1669181, hpExp := Block54016.hpExp669181, ht := by decide },
  { original := ⟨54059, by norm_num⟩, p := 669271, hp := Block54016.hp669271, r := 355670, t := 133469, hrt := by decide, hc1 := Block54016.hc1669271, hpExp := Block54016.hpExp669271, ht := by decide },
  { original := ⟨54060, by norm_num⟩, p := 669287, hp := Block54016.hp669287, r := 506095, t := 402285, hrt := by decide, hc1 := Block54016.hc1669287, hpExp := Block54016.hpExp669287, ht := by decide },
  { original := ⟨54061, by norm_num⟩, p := 669289, hp := Block54016.hp669289, r := 27142, t := 554281, hrt := by decide, hc1 := Block54016.hc1669289, hpExp := Block54016.hpExp669289, ht := by decide },
  { original := ⟨54062, by norm_num⟩, p := 669301, hp := Block54016.hp669301, r := 30604, t := 240473, hrt := by decide, hc1 := Block54016.hc1669301, hpExp := Block54016.hpExp669301, ht := by decide },
  { original := ⟨54063, by norm_num⟩, p := 669311, hp := Block54016.hp669311, r := 240488, t := 446214, hrt := by decide, hc1 := Block54016.hc1669311, hpExp := Block54016.hpExp669311, ht := by decide },
  { original := ⟨54064, by norm_num⟩, p := 669329, hp := Block54016.hp669329, r := 28227, t := 133259, hrt := by decide, hc1 := Block54016.hc1669329, hpExp := Block54016.hpExp669329, ht := by decide },
  { original := ⟨54065, by norm_num⟩, p := 669329, hp := Block54016.hp669329, r := 158039, t := 162101, hrt := by decide, hc1 := Block54016.hc1669329, hpExp := Block54016.hpExp669329, ht := by decide },
  { original := ⟨54066, by norm_num⟩, p := 669329, hp := Block54016.hp669329, r := 344074, t := 373969, hrt := by decide, hc1 := Block54016.hc1669329, hpExp := Block54016.hpExp669329, ht := by decide },
  { original := ⟨54067, by norm_num⟩, p := 669359, hp := Block54016.hp669359, r := 163363, t := 250103, hrt := by decide, hc1 := Block54016.hc1669359, hpExp := Block54016.hpExp669359, ht := by decide },
  { original := ⟨54068, by norm_num⟩, p := 669359, hp := Block54016.hp669359, r := 527839, t := 615834, hrt := by decide, hc1 := Block54016.hc1669359, hpExp := Block54016.hpExp669359, ht := by decide },
  { original := ⟨54069, by norm_num⟩, p := 669359, hp := Block54016.hp669359, r := 542271, t := 472781, hrt := by decide, hc1 := Block54016.hc1669359, hpExp := Block54016.hpExp669359, ht := by decide },
  { original := ⟨54070, by norm_num⟩, p := 669379, hp := Block54016.hp669379, r := 413000, t := 421554, hrt := by decide, hc1 := Block54016.hc1669379, hpExp := Block54016.hpExp669379, ht := by decide },
  { original := ⟨54071, by norm_num⟩, p := 669391, hp := Block54016.hp669391, r := 237207, t := 10656, hrt := by decide, hc1 := Block54016.hc1669391, hpExp := Block54016.hpExp669391, ht := by decide },
  { original := ⟨54072, by norm_num⟩, p := 669401, hp := Block54016.hp669401, r := 438962, t := 251541, hrt := by decide, hc1 := Block54016.hc1669401, hpExp := Block54016.hpExp669401, ht := by decide },
  { original := ⟨54073, by norm_num⟩, p := 669413, hp := Block54016.hp669413, r := 338496, t := 499451, hrt := by decide, hc1 := Block54016.hc1669413, hpExp := Block54016.hpExp669413, ht := by decide },
  { original := ⟨54074, by norm_num⟩, p := 669419, hp := Block54016.hp669419, r := 26524, t := 582042, hrt := by decide, hc1 := Block54016.hc1669419, hpExp := Block54016.hpExp669419, ht := by decide },
  { original := ⟨54075, by norm_num⟩, p := 669419, hp := Block54016.hp669419, r := 117337, t := 119557, hrt := by decide, hc1 := Block54016.hc1669419, hpExp := Block54016.hpExp669419, ht := by decide },
  { original := ⟨54076, by norm_num⟩, p := 669419, hp := Block54016.hp669419, r := 284546, t := 637239, hrt := by decide, hc1 := Block54016.hc1669419, hpExp := Block54016.hpExp669419, ht := by decide },
  { original := ⟨54077, by norm_num⟩, p := 669433, hp := Block54016.hp669433, r := 92099, t := 388149, hrt := by decide, hc1 := Block54016.hc1669433, hpExp := Block54016.hpExp669433, ht := by decide },
  { original := ⟨54078, by norm_num⟩, p := 669437, hp := Block54016.hp669437, r := 64822, t := 11157, hrt := by decide, hc1 := Block54016.hc1669437, hpExp := Block54016.hpExp669437, ht := by decide },
  { original := ⟨54079, by norm_num⟩, p := 669437, hp := Block54016.hp669437, r := 167755, t := 462655, hrt := by decide, hc1 := Block54016.hc1669437, hpExp := Block54016.hpExp669437, ht := by decide },
  { original := ⟨54080, by norm_num⟩, p := 669437, hp := Block54016.hp669437, r := 249783, t := 195625, hrt := by decide, hc1 := Block54016.hc1669437, hpExp := Block54016.hpExp669437, ht := by decide },
  { original := ⟨54081, by norm_num⟩, p := 669451, hp := Block54016.hp669451, r := 663229, t := 375879, hrt := by decide, hc1 := Block54016.hc1669451, hpExp := Block54016.hpExp669451, ht := by decide },
  { original := ⟨54082, by norm_num⟩, p := 669479, hp := Block54016.hp669479, r := 340762, t := 505455, hrt := by decide, hc1 := Block54016.hc1669479, hpExp := Block54016.hpExp669479, ht := by decide },
  { original := ⟨54083, by norm_num⟩, p := 669481, hp := Block54016.hp669481, r := 56762, t := 205404, hrt := by decide, hc1 := Block54016.hc1669481, hpExp := Block54016.hpExp669481, ht := by decide },
  { original := ⟨54084, by norm_num⟩, p := 669527, hp := Block54016.hp669527, r := 53845, t := 166762, hrt := by decide, hc1 := Block54016.hc1669527, hpExp := Block54016.hpExp669527, ht := by decide },
  { original := ⟨54085, by norm_num⟩, p := 669551, hp := Block54016.hp669551, r := 454089, t := 638481, hrt := by decide, hc1 := Block54016.hc1669551, hpExp := Block54016.hpExp669551, ht := by decide },
  { original := ⟨54086, by norm_num⟩, p := 669577, hp := Block54016.hp669577, r := 64747, t := 51594, hrt := by decide, hc1 := Block54016.hc1669577, hpExp := Block54016.hpExp669577, ht := by decide },
  { original := ⟨54087, by norm_num⟩, p := 669577, hp := Block54016.hp669577, r := 94012, t := 604846, hrt := by decide, hc1 := Block54016.hc1669577, hpExp := Block54016.hpExp669577, ht := by decide },
  { original := ⟨54088, by norm_num⟩, p := 669577, hp := Block54016.hp669577, r := 571230, t := 13137, hrt := by decide, hc1 := Block54016.hc1669577, hpExp := Block54016.hpExp669577, ht := by decide },
  { original := ⟨54089, by norm_num⟩, p := 669607, hp := Block54016.hp669607, r := 448928, t := 132019, hrt := by decide, hc1 := Block54016.hc1669607, hpExp := Block54016.hpExp669607, ht := by decide },
  { original := ⟨54090, by norm_num⟩, p := 669637, hp := Block54016.hp669637, r := 136334, t := 597532, hrt := by decide, hc1 := Block54016.hc1669637, hpExp := Block54016.hpExp669637, ht := by decide },
  { original := ⟨54091, by norm_num⟩, p := 669649, hp := Block54016.hp669649, r := 524563, t := 532734, hrt := by decide, hc1 := Block54016.hc1669649, hpExp := Block54016.hpExp669649, ht := by decide },
  { original := ⟨54092, by norm_num⟩, p := 669659, hp := Block54016.hp669659, r := 47917, t := 111019, hrt := by decide, hc1 := Block54016.hc1669659, hpExp := Block54016.hpExp669659, ht := by decide },
  { original := ⟨54093, by norm_num⟩, p := 669659, hp := Block54016.hp669659, r := 298153, t := 565377, hrt := by decide, hc1 := Block54016.hc1669659, hpExp := Block54016.hpExp669659, ht := by decide },
  { original := ⟨54094, by norm_num⟩, p := 669659, hp := Block54016.hp669659, r := 377615, t := 662922, hrt := by decide, hc1 := Block54016.hc1669659, hpExp := Block54016.hpExp669659, ht := by decide },
  { original := ⟨54095, by norm_num⟩, p := 669661, hp := Block54016.hp669661, r := 5415, t := 200429, hrt := by decide, hc1 := Block54016.hc1669661, hpExp := Block54016.hpExp669661, ht := by decide },
  { original := ⟨54096, by norm_num⟩, p := 669667, hp := Block54016.hp669667, r := 498897, t := 231511, hrt := by decide, hc1 := Block54016.hc1669667, hpExp := Block54016.hpExp669667, ht := by decide },
  { original := ⟨54097, by norm_num⟩, p := 669673, hp := Block54016.hp669673, r := 53871, t := 364989, hrt := by decide, hc1 := Block54016.hc1669673, hpExp := Block54016.hpExp669673, ht := by decide },
  { original := ⟨54098, by norm_num⟩, p := 669677, hp := Block54016.hp669677, r := 595451, t := 23430, hrt := by decide, hc1 := Block54016.hc1669677, hpExp := Block54016.hpExp669677, ht := by decide },
  { original := ⟨54099, by norm_num⟩, p := 669679, hp := Block54016.hp669679, r := 502942, t := 372114, hrt := by decide, hc1 := Block54016.hc1669679, hpExp := Block54016.hpExp669679, ht := by decide },
  { original := ⟨54100, by norm_num⟩, p := 669701, hp := Block54016.hp669701, r := 395553, t := 452490, hrt := by decide, hc1 := Block54016.hc1669701, hpExp := Block54016.hpExp669701, ht := by decide },
  { original := ⟨54101, by norm_num⟩, p := 669733, hp := Block54016.hp669733, r := 422512, t := 591978, hrt := by decide, hc1 := Block54016.hc1669733, hpExp := Block54016.hpExp669733, ht := by decide },
  { original := ⟨54102, by norm_num⟩, p := 669763, hp := Block54016.hp669763, r := 401553, t := 466572, hrt := by decide, hc1 := Block54016.hc1669763, hpExp := Block54016.hpExp669763, ht := by decide },
  { original := ⟨54103, by norm_num⟩, p := 669787, hp := Block54016.hp669787, r := 303332, t := 89830, hrt := by decide, hc1 := Block54016.hc1669787, hpExp := Block54016.hpExp669787, ht := by decide },
  { original := ⟨54104, by norm_num⟩, p := 669791, hp := Block54016.hp669791, r := 644536, t := 471194, hrt := by decide, hc1 := Block54016.hc1669791, hpExp := Block54016.hpExp669791, ht := by decide },
  { original := ⟨54105, by norm_num⟩, p := 669859, hp := Block54016.hp669859, r := 619937, t := 69268, hrt := by decide, hc1 := Block54016.hc1669859, hpExp := Block54016.hpExp669859, ht := by decide },
  { original := ⟨54106, by norm_num⟩, p := 669863, hp := Block54016.hp669863, r := 410434, t := 309984, hrt := by decide, hc1 := Block54016.hc1669863, hpExp := Block54016.hpExp669863, ht := by decide },
  { original := ⟨54107, by norm_num⟩, p := 669869, hp := Block54016.hp669869, r := 190380, t := 128633, hrt := by decide, hc1 := Block54016.hc1669869, hpExp := Block54016.hpExp669869, ht := by decide },
  { original := ⟨54108, by norm_num⟩, p := 669869, hp := Block54016.hp669869, r := 575123, t := 305189, hrt := by decide, hc1 := Block54016.hc1669869, hpExp := Block54016.hpExp669869, ht := by decide },
  { original := ⟨54109, by norm_num⟩, p := 669869, hp := Block54016.hp669869, r := 619946, t := 236047, hrt := by decide, hc1 := Block54016.hc1669869, hpExp := Block54016.hpExp669869, ht := by decide },
  { original := ⟨54110, by norm_num⟩, p := 669901, hp := Block54016.hp669901, r := 171514, t := 583018, hrt := by decide, hc1 := Block54016.hc1669901, hpExp := Block54016.hpExp669901, ht := by decide },
  { original := ⟨54111, by norm_num⟩, p := 669901, hp := Block54016.hp669901, r := 361931, t := 312974, hrt := by decide, hc1 := Block54016.hc1669901, hpExp := Block54016.hpExp669901, ht := by decide },
  { original := ⟨54112, by norm_num⟩, p := 669901, hp := Block54016.hp669901, r := 498743, t := 443810, hrt := by decide, hc1 := Block54016.hc1669901, hpExp := Block54016.hpExp669901, ht := by decide },
  { original := ⟨54113, by norm_num⟩, p := 669913, hp := Block54016.hp669913, r := 268074, t := 146053, hrt := by decide, hc1 := Block54016.hc1669913, hpExp := Block54016.hpExp669913, ht := by decide },
  { original := ⟨54114, by norm_num⟩, p := 669923, hp := Block54016.hp669923, r := 394362, t := 240019, hrt := by decide, hc1 := Block54016.hc1669923, hpExp := Block54016.hpExp669923, ht := by decide },
  { original := ⟨54115, by norm_num⟩, p := 669931, hp := Block54016.hp669931, r := 112512, t := 655747, hrt := by decide, hc1 := Block54016.hc1669931, hpExp := Block54016.hpExp669931, ht := by decide },
  { original := ⟨54116, by norm_num⟩, p := 669937, hp := Block54016.hp669937, r := 39838, t := 214823, hrt := by decide, hc1 := Block54016.hc1669937, hpExp := Block54016.hpExp669937, ht := by decide },
  { original := ⟨54117, by norm_num⟩, p := 669937, hp := Block54016.hp669937, r := 271944, t := 116755, hrt := by decide, hc1 := Block54016.hc1669937, hpExp := Block54016.hpExp669937, ht := by decide },
  { original := ⟨54118, by norm_num⟩, p := 669937, hp := Block54016.hp669937, r := 320933, t := 338359, hrt := by decide, hc1 := Block54016.hc1669937, hpExp := Block54016.hpExp669937, ht := by decide },
  { original := ⟨54119, by norm_num⟩, p := 669943, hp := Block54016.hp669943, r := 114242, t := 401624, hrt := by decide, hc1 := Block54016.hc1669943, hpExp := Block54016.hpExp669943, ht := by decide },
  { original := ⟨54120, by norm_num⟩, p := 669943, hp := Block54016.hp669943, r := 395185, t := 421039, hrt := by decide, hc1 := Block54016.hc1669943, hpExp := Block54016.hpExp669943, ht := by decide },
  { original := ⟨54121, by norm_num⟩, p := 669943, hp := Block54016.hp669943, r := 624001, t := 517223, hrt := by decide, hc1 := Block54016.hc1669943, hpExp := Block54016.hpExp669943, ht := by decide },
  { original := ⟨54122, by norm_num⟩, p := 670001, hp := Block54016.hp670001, r := 28982, t := 212444, hrt := by decide, hc1 := Block54016.hc1670001, hpExp := Block54016.hpExp670001, ht := by decide },
  { original := ⟨54123, by norm_num⟩, p := 670001, hp := Block54016.hp670001, r := 409430, t := 76103, hrt := by decide, hc1 := Block54016.hc1670001, hpExp := Block54016.hpExp670001, ht := by decide },
  { original := ⟨54124, by norm_num⟩, p := 670001, hp := Block54016.hp670001, r := 564432, t := 381454, hrt := by decide, hc1 := Block54016.hc1670001, hpExp := Block54016.hpExp670001, ht := by decide },
  { original := ⟨54125, by norm_num⟩, p := 670031, hp := Block54016.hp670031, r := 181448, t := 392241, hrt := by decide, hc1 := Block54016.hc1670031, hpExp := Block54016.hpExp670031, ht := by decide },
  { original := ⟨54126, by norm_num⟩, p := 670031, hp := Block54016.hp670031, r := 293075, t := 561991, hrt := by decide, hc1 := Block54016.hc1670031, hpExp := Block54016.hpExp670031, ht := by decide },
  { original := ⟨54127, by norm_num⟩, p := 670031, hp := Block54016.hp670031, r := 345330, t := 385830, hrt := by decide, hc1 := Block54016.hc1670031, hpExp := Block54016.hpExp670031, ht := by decide },
  { original := ⟨54128, by norm_num⟩, p := 670037, hp := Block54016.hp670037, r := 6084, t := 431848, hrt := by decide, hc1 := Block54016.hc1670037, hpExp := Block54016.hpExp670037, ht := by decide },
  { original := ⟨54129, by norm_num⟩, p := 670039, hp := Block54016.hp670039, r := 246464, t := 659675, hrt := by decide, hc1 := Block54016.hc1670039, hpExp := Block54016.hpExp670039, ht := by decide },
  { original := ⟨54130, by norm_num⟩, p := 670049, hp := Block54016.hp670049, r := 573850, t := 306947, hrt := by decide, hc1 := Block54016.hc1670049, hpExp := Block54016.hpExp670049, ht := by decide },
  { original := ⟨54131, by norm_num⟩, p := 670099, hp := Block54016.hp670099, r := 425394, t := 397904, hrt := by decide, hc1 := Block54016.hc1670099, hpExp := Block54016.hpExp670099, ht := by decide },
  { original := ⟨54132, by norm_num⟩, p := 670139, hp := Block54016.hp670139, r := 95916, t := 636452, hrt := by decide, hc1 := Block54016.hc1670139, hpExp := Block54016.hpExp670139, ht := by decide },
  { original := ⟨54133, by norm_num⟩, p := 670177, hp := Block54016.hp670177, r := 496986, t := 357537, hrt := by decide, hc1 := Block54016.hc1670177, hpExp := Block54016.hpExp670177, ht := by decide },
  { original := ⟨54134, by norm_num⟩, p := 670193, hp := Block54016.hp670193, r := 25216, t := 475144, hrt := by decide, hc1 := Block54016.hc1670193, hpExp := Block54016.hpExp670193, ht := by decide },
  { original := ⟨54135, by norm_num⟩, p := 670199, hp := Block54016.hp670199, r := 22733, t := 130335, hrt := by decide, hc1 := Block54016.hc1670199, hpExp := Block54016.hpExp670199, ht := by decide },
  { original := ⟨54136, by norm_num⟩, p := 670211, hp := Block54016.hp670211, r := 111829, t := 310877, hrt := by decide, hc1 := Block54016.hc1670211, hpExp := Block54016.hpExp670211, ht := by decide },
  { original := ⟨54137, by norm_num⟩, p := 670217, hp := Block54016.hp670217, r := 90615, t := 602574, hrt := by decide, hc1 := Block54016.hc1670217, hpExp := Block54016.hpExp670217, ht := by decide },
  { original := ⟨54138, by norm_num⟩, p := 670223, hp := Block54016.hp670223, r := 89667, t := 641001, hrt := by decide, hc1 := Block54016.hc1670223, hpExp := Block54016.hpExp670223, ht := by decide },
  { original := ⟨54139, by norm_num⟩, p := 670231, hp := Block54016.hp670231, r := 7171, t := 98922, hrt := by decide, hc1 := Block54016.hc1670231, hpExp := Block54016.hpExp670231, ht := by decide },
  { original := ⟨54140, by norm_num⟩, p := 670231, hp := Block54016.hp670231, r := 220204, t := 607444, hrt := by decide, hc1 := Block54016.hc1670231, hpExp := Block54016.hpExp670231, ht := by decide },
  { original := ⟨54141, by norm_num⟩, p := 670231, hp := Block54016.hp670231, r := 653408, t := 634096, hrt := by decide, hc1 := Block54016.hc1670231, hpExp := Block54016.hpExp670231, ht := by decide },
  { original := ⟨54142, by norm_num⟩, p := 670237, hp := Block54016.hp670237, r := 606711, t := 134448, hrt := by decide, hc1 := Block54016.hc1670237, hpExp := Block54016.hpExp670237, ht := by decide },
  { original := ⟨54143, by norm_num⟩, p := 670249, hp := Block54016.hp670249, r := 535825, t := 446986, hrt := by decide, hc1 := Block54016.hc1670249, hpExp := Block54016.hpExp670249, ht := by decide },
  { original := ⟨54144, by norm_num⟩, p := 670261, hp := Block54016.hp670261, r := 652677, t := 149558, hrt := by decide, hc1 := Block54016.hc1670261, hpExp := Block54016.hpExp670261, ht := by decide },
  { original := ⟨54145, by norm_num⟩, p := 670279, hp := Block54016.hp670279, r := 221502, t := 418757, hrt := by decide, hc1 := Block54016.hc1670279, hpExp := Block54016.hpExp670279, ht := by decide },
  { original := ⟨54146, by norm_num⟩, p := 670297, hp := Block54016.hp670297, r := 32826, t := 161393, hrt := by decide, hc1 := Block54016.hc1670297, hpExp := Block54016.hpExp670297, ht := by decide },
  { original := ⟨54147, by norm_num⟩, p := 670303, hp := Block54016.hp670303, r := 38052, t := 370832, hrt := by decide, hc1 := Block54016.hc1670303, hpExp := Block54016.hpExp670303, ht := by decide },
  { original := ⟨54148, by norm_num⟩, p := 670333, hp := Block54016.hp670333, r := 224537, t := 208454, hrt := by decide, hc1 := Block54016.hc1670333, hpExp := Block54016.hpExp670333, ht := by decide },
  { original := ⟨54149, by norm_num⟩, p := 670343, hp := Block54016.hp670343, r := 115584, t := 322642, hrt := by decide, hc1 := Block54016.hc1670343, hpExp := Block54016.hpExp670343, ht := by decide },
  { original := ⟨54150, by norm_num⟩, p := 670379, hp := Block54016.hp670379, r := 418687, t := 411782, hrt := by decide, hc1 := Block54016.hc1670379, hpExp := Block54016.hpExp670379, ht := by decide },
  { original := ⟨54151, by norm_num⟩, p := 670379, hp := Block54016.hp670379, r := 509026, t := 620575, hrt := by decide, hc1 := Block54016.hc1670379, hpExp := Block54016.hpExp670379, ht := by decide },
  { original := ⟨54152, by norm_num⟩, p := 670379, hp := Block54016.hp670379, r := 606565, t := 308401, hrt := by decide, hc1 := Block54016.hc1670379, hpExp := Block54016.hpExp670379, ht := by decide },
  { original := ⟨54153, by norm_num⟩, p := 670409, hp := Block54016.hp670409, r := 56352, t := 649984, hrt := by decide, hc1 := Block54016.hc1670409, hpExp := Block54016.hpExp670409, ht := by decide },
  { original := ⟨54154, by norm_num⟩, p := 670447, hp := Block54016.hp670447, r := 369413, t := 1121, hrt := by decide, hc1 := Block54016.hc1670447, hpExp := Block54016.hpExp670447, ht := by decide },
  { original := ⟨54155, by norm_num⟩, p := 670457, hp := Block54016.hp670457, r := 11966, t := 93899, hrt := by decide, hc1 := Block54016.hc1670457, hpExp := Block54016.hpExp670457, ht := by decide },
  { original := ⟨54156, by norm_num⟩, p := 670471, hp := Block54016.hp670471, r := 358747, t := 343092, hrt := by decide, hc1 := Block54016.hc1670471, hpExp := Block54016.hpExp670471, ht := by decide },
  { original := ⟨54157, by norm_num⟩, p := 670487, hp := Block54016.hp670487, r := 547242, t := 490559, hrt := by decide, hc1 := Block54016.hc1670487, hpExp := Block54016.hpExp670487, ht := by decide },
  { original := ⟨54158, by norm_num⟩, p := 670511, hp := Block54016.hp670511, r := 23925, t := 628437, hrt := by decide, hc1 := Block54016.hc1670511, hpExp := Block54016.hpExp670511, ht := by decide },
  { original := ⟨54159, by norm_num⟩, p := 670517, hp := Block54016.hp670517, r := 132593, t := 321242, hrt := by decide, hc1 := Block54016.hc1670517, hpExp := Block54016.hpExp670517, ht := by decide },
  { original := ⟨54160, by norm_num⟩, p := 670541, hp := Block54016.hp670541, r := 24448, t := 220376, hrt := by decide, hc1 := Block54016.hc1670541, hpExp := Block54016.hpExp670541, ht := by decide },
  { original := ⟨54161, by norm_num⟩, p := 670541, hp := Block54016.hp670541, r := 537681, t := 544657, hrt := by decide, hc1 := Block54016.hc1670541, hpExp := Block54016.hpExp670541, ht := by decide },
  { original := ⟨54162, by norm_num⟩, p := 670541, hp := Block54016.hp670541, r := 618102, t := 576049, hrt := by decide, hc1 := Block54016.hc1670541, hpExp := Block54016.hpExp670541, ht := by decide },
  { original := ⟨54163, by norm_num⟩, p := 670543, hp := Block54016.hp670543, r := 65921, t := 455551, hrt := by decide, hc1 := Block54016.hc1670543, hpExp := Block54016.hpExp670543, ht := by decide },
  { original := ⟨54164, by norm_num⟩, p := 670559, hp := Block54016.hp670559, r := 284963, t := 355986, hrt := by decide, hc1 := Block54016.hc1670559, hpExp := Block54016.hpExp670559, ht := by decide },
  { original := ⟨54165, by norm_num⟩, p := 670577, hp := Block54016.hp670577, r := 149823, t := 580081, hrt := by decide, hc1 := Block54016.hc1670577, hpExp := Block54016.hpExp670577, ht := by decide },
  { original := ⟨54166, by norm_num⟩, p := 670577, hp := Block54016.hp670577, r := 222298, t := 251996, hrt := by decide, hc1 := Block54016.hc1670577, hpExp := Block54016.hpExp670577, ht := by decide },
  { original := ⟨54167, by norm_num⟩, p := 670577, hp := Block54016.hp670577, r := 499749, t := 509077, hrt := by decide, hc1 := Block54016.hc1670577, hpExp := Block54016.hpExp670577, ht := by decide },
  { original := ⟨54168, by norm_num⟩, p := 670583, hp := Block54016.hp670583, r := 274678, t := 164550, hrt := by decide, hc1 := Block54016.hc1670583, hpExp := Block54016.hpExp670583, ht := by decide },
  { original := ⟨54169, by norm_num⟩, p := 670597, hp := Block54016.hp670597, r := 358065, t := 489313, hrt := by decide, hc1 := Block54016.hc1670597, hpExp := Block54016.hpExp670597, ht := by decide },
  { original := ⟨54170, by norm_num⟩, p := 670619, hp := Block54016.hp670619, r := 586893, t := 243812, hrt := by decide, hc1 := Block54016.hc1670619, hpExp := Block54016.hpExp670619, ht := by decide },
  { original := ⟨54171, by norm_num⟩, p := 670627, hp := Block54016.hp670627, r := 562700, t := 557888, hrt := by decide, hc1 := Block54016.hc1670627, hpExp := Block54016.hpExp670627, ht := by decide },
  { original := ⟨54172, by norm_num⟩, p := 670669, hp := Block54016.hp670669, r := 442490, t := 420181, hrt := by decide, hc1 := Block54016.hc1670669, hpExp := Block54016.hpExp670669, ht := by decide },
  { original := ⟨54173, by norm_num⟩, p := 670673, hp := Block54016.hp670673, r := 473222, t := 118394, hrt := by decide, hc1 := Block54016.hc1670673, hpExp := Block54016.hpExp670673, ht := by decide },
  { original := ⟨54174, by norm_num⟩, p := 670711, hp := Block54016.hp670711, r := 251988, t := 356373, hrt := by decide, hc1 := Block54016.hc1670711, hpExp := Block54016.hpExp670711, ht := by decide },
  { original := ⟨54175, by norm_num⟩, p := 670711, hp := Block54016.hp670711, r := 415572, t := 4658, hrt := by decide, hc1 := Block54016.hc1670711, hpExp := Block54016.hpExp670711, ht := by decide },
  { original := ⟨54176, by norm_num⟩, p := 670711, hp := Block54016.hp670711, r := 462463, t := 309680, hrt := by decide, hc1 := Block54016.hc1670711, hpExp := Block54016.hpExp670711, ht := by decide },
  { original := ⟨54177, by norm_num⟩, p := 670727, hp := Block54016.hp670727, r := 475264, t := 609316, hrt := by decide, hc1 := Block54016.hc1670727, hpExp := Block54016.hpExp670727, ht := by decide },
  { original := ⟨54178, by norm_num⟩, p := 670811, hp := Block54016.hp670811, r := 7148, t := 245556, hrt := by decide, hc1 := Block54016.hc1670811, hpExp := Block54016.hpExp670811, ht := by decide },
  { original := ⟨54179, by norm_num⟩, p := 670811, hp := Block54016.hp670811, r := 247123, t := 374716, hrt := by decide, hc1 := Block54016.hc1670811, hpExp := Block54016.hpExp670811, ht := by decide },
  { original := ⟨54180, by norm_num⟩, p := 670811, hp := Block54016.hp670811, r := 454424, t := 50539, hrt := by decide, hc1 := Block54016.hc1670811, hpExp := Block54016.hpExp670811, ht := by decide },
  { original := ⟨54181, by norm_num⟩, p := 670849, hp := Block54016.hp670849, r := 245926, t := 25779, hrt := by decide, hc1 := Block54016.hc1670849, hpExp := Block54016.hpExp670849, ht := by decide },
  { original := ⟨54182, by norm_num⟩, p := 670853, hp := Block54016.hp670853, r := 133575, t := 144151, hrt := by decide, hc1 := Block54016.hc1670853, hpExp := Block54016.hpExp670853, ht := by decide },
  { original := ⟨54183, by norm_num⟩, p := 670897, hp := Block54016.hp670897, r := 294804, t := 507487, hrt := by decide, hc1 := Block54016.hc1670897, hpExp := Block54016.hpExp670897, ht := by decide },
  { original := ⟨54184, by norm_num⟩, p := 670903, hp := Block54016.hp670903, r := 34155, t := 572859, hrt := by decide, hc1 := Block54016.hc1670903, hpExp := Block54016.hpExp670903, ht := by decide },
  { original := ⟨54185, by norm_num⟩, p := 670919, hp := Block54016.hp670919, r := 98361, t := 86648, hrt := by decide, hc1 := Block54016.hc1670919, hpExp := Block54016.hpExp670919, ht := by decide },
  { original := ⟨54186, by norm_num⟩, p := 670931, hp := Block54016.hp670931, r := 311737, t := 477694, hrt := by decide, hc1 := Block54016.hc1670931, hpExp := Block54016.hpExp670931, ht := by decide },
  { original := ⟨54187, by norm_num⟩, p := 670931, hp := Block54016.hp670931, r := 346965, t := 138348, hrt := by decide, hc1 := Block54016.hc1670931, hpExp := Block54016.hpExp670931, ht := by decide },
  { original := ⟨54188, by norm_num⟩, p := 670931, hp := Block54016.hp670931, r := 389517, t := 54889, hrt := by decide, hc1 := Block54016.hc1670931, hpExp := Block54016.hpExp670931, ht := by decide },
  { original := ⟨54189, by norm_num⟩, p := 670951, hp := Block54016.hp670951, r := 538738, t := 197147, hrt := by decide, hc1 := Block54016.hc1670951, hpExp := Block54016.hpExp670951, ht := by decide },
  { original := ⟨54190, by norm_num⟩, p := 670991, hp := Block54016.hp670991, r := 105554, t := 4911, hrt := by decide, hc1 := Block54016.hc1670991, hpExp := Block54016.hpExp670991, ht := by decide },
  { original := ⟨54191, by norm_num⟩, p := 670991, hp := Block54016.hp670991, r := 180531, t := 192344, hrt := by decide, hc1 := Block54016.hc1670991, hpExp := Block54016.hpExp670991, ht := by decide },
  { original := ⟨54192, by norm_num⟩, p := 670991, hp := Block54016.hp670991, r := 293967, t := 473736, hrt := by decide, hc1 := Block54016.hc1670991, hpExp := Block54016.hpExp670991, ht := by decide },
  { original := ⟨54193, by norm_num⟩, p := 671039, hp := Block54016.hp671039, r := 538305, t := 11154, hrt := by decide, hc1 := Block54016.hc1671039, hpExp := Block54016.hpExp671039, ht := by decide },
  { original := ⟨54194, by norm_num⟩, p := 671087, hp := Block54016.hp671087, r := 119182, t := 581311, hrt := by decide, hc1 := Block54016.hc1671087, hpExp := Block54016.hpExp671087, ht := by decide },
  { original := ⟨54195, by norm_num⟩, p := 671131, hp := Block54016.hp671131, r := 74616, t := 557791, hrt := by decide, hc1 := Block54016.hc1671131, hpExp := Block54016.hpExp671131, ht := by decide },
  { original := ⟨54196, by norm_num⟩, p := 671159, hp := Block54016.hp671159, r := 645288, t := 558485, hrt := by decide, hc1 := Block54016.hc1671159, hpExp := Block54016.hpExp671159, ht := by decide },
  { original := ⟨54197, by norm_num⟩, p := 671161, hp := Block54016.hp671161, r := 625660, t := 317647, hrt := by decide, hc1 := Block54016.hc1671161, hpExp := Block54016.hpExp671161, ht := by decide },
  { original := ⟨54198, by norm_num⟩, p := 671189, hp := Block54016.hp671189, r := 501200, t := 315405, hrt := by decide, hc1 := Block54016.hc1671189, hpExp := Block54016.hpExp671189, ht := by decide },
  { original := ⟨54199, by norm_num⟩, p := 671219, hp := Block54016.hp671219, r := 145405, t := 514486, hrt := by decide, hc1 := Block54016.hc1671219, hpExp := Block54016.hpExp671219, ht := by decide },
  { original := ⟨54200, by norm_num⟩, p := 671219, hp := Block54016.hp671219, r := 353165, t := 559246, hrt := by decide, hc1 := Block54016.hc1671219, hpExp := Block54016.hpExp671219, ht := by decide },
  { original := ⟨54201, by norm_num⟩, p := 671219, hp := Block54016.hp671219, r := 531170, t := 268706, hrt := by decide, hc1 := Block54016.hc1671219, hpExp := Block54016.hpExp671219, ht := by decide },
  { original := ⟨54202, by norm_num⟩, p := 671233, hp := Block54016.hp671233, r := 240534, t := 198505, hrt := by decide, hc1 := Block54016.hc1671233, hpExp := Block54016.hpExp671233, ht := by decide },
  { original := ⟨54203, by norm_num⟩, p := 671233, hp := Block54016.hp671233, r := 286876, t := 530812, hrt := by decide, hc1 := Block54016.hc1671233, hpExp := Block54016.hpExp671233, ht := by decide },
  { original := ⟨54204, by norm_num⟩, p := 671233, hp := Block54016.hp671233, r := 447194, t := 613149, hrt := by decide, hc1 := Block54016.hc1671233, hpExp := Block54016.hpExp671233, ht := by decide },
  { original := ⟨54205, by norm_num⟩, p := 671269, hp := Block54016.hp671269, r := 346597, t := 494960, hrt := by decide, hc1 := Block54016.hc1671269, hpExp := Block54016.hpExp671269, ht := by decide },
  { original := ⟨54206, by norm_num⟩, p := 671287, hp := Block54016.hp671287, r := 58963, t := 408191, hrt := by decide, hc1 := Block54016.hc1671287, hpExp := Block54016.hpExp671287, ht := by decide },
  { original := ⟨54207, by norm_num⟩, p := 671299, hp := Block54016.hp671299, r := 283411, t := 564738, hrt := by decide, hc1 := Block54016.hc1671299, hpExp := Block54016.hpExp671299, ht := by decide },
  { original := ⟨54208, by norm_num⟩, p := 671303, hp := Block54016.hp671303, r := 101580, t := 343166, hrt := by decide, hc1 := Block54016.hc1671303, hpExp := Block54016.hpExp671303, ht := by decide },
  { original := ⟨54209, by norm_num⟩, p := 671303, hp := Block54016.hp671303, r := 156347, t := 518877, hrt := by decide, hc1 := Block54016.hc1671303, hpExp := Block54016.hpExp671303, ht := by decide },
  { original := ⟨54210, by norm_num⟩, p := 671303, hp := Block54016.hp671303, r := 328954, t := 480563, hrt := by decide, hc1 := Block54016.hc1671303, hpExp := Block54016.hpExp671303, ht := by decide },
  { original := ⟨54211, by norm_num⟩, p := 671323, hp := Block54016.hp671323, r := 51878, t := 125834, hrt := by decide, hc1 := Block54016.hc1671323, hpExp := Block54016.hpExp671323, ht := by decide },
  { original := ⟨54212, by norm_num⟩, p := 671339, hp := Block54016.hp671339, r := 645606, t := 455591, hrt := by decide, hc1 := Block54016.hc1671339, hpExp := Block54016.hpExp671339, ht := by decide },
  { original := ⟨54213, by norm_num⟩, p := 671353, hp := Block54016.hp671353, r := 480324, t := 363248, hrt := by decide, hc1 := Block54016.hc1671353, hpExp := Block54016.hpExp671353, ht := by decide },
  { original := ⟨54214, by norm_num⟩, p := 671357, hp := Block54016.hp671357, r := 567236, t := 47971, hrt := by decide, hc1 := Block54016.hc1671357, hpExp := Block54016.hpExp671357, ht := by decide },
  { original := ⟨54215, by norm_num⟩, p := 671369, hp := Block54016.hp671369, r := 378123, t := 35933, hrt := by decide, hc1 := Block54016.hc1671369, hpExp := Block54016.hpExp671369, ht := by decide },
  { original := ⟨54216, by norm_num⟩, p := 671383, hp := Block54016.hp671383, r := 334118, t := 94092, hrt := by decide, hc1 := Block54016.hc1671383, hpExp := Block54016.hpExp671383, ht := by decide },
  { original := ⟨54217, by norm_num⟩, p := 671401, hp := Block54016.hp671401, r := 375713, t := 229388, hrt := by decide, hc1 := Block54016.hc1671401, hpExp := Block54016.hpExp671401, ht := by decide },
  { original := ⟨54218, by norm_num⟩, p := 671417, hp := Block54016.hp671417, r := 6981, t := 516244, hrt := by decide, hc1 := Block54016.hc1671417, hpExp := Block54016.hpExp671417, ht := by decide },
  { original := ⟨54219, by norm_num⟩, p := 671417, hp := Block54016.hp671417, r := 314619, t := 48991, hrt := by decide, hc1 := Block54016.hc1671417, hpExp := Block54016.hpExp671417, ht := by decide },
  { original := ⟨54220, by norm_num⟩, p := 671417, hp := Block54016.hp671417, r := 515259, t := 106182, hrt := by decide, hc1 := Block54016.hc1671417, hpExp := Block54016.hpExp671417, ht := by decide },
  { original := ⟨54221, by norm_num⟩, p := 671431, hp := Block54016.hp671431, r := 481559, t := 103411, hrt := by decide, hc1 := Block54016.hc1671431, hpExp := Block54016.hpExp671431, ht := by decide },
  { original := ⟨54222, by norm_num⟩, p := 671471, hp := Block54016.hp671471, r := 605696, t := 226269, hrt := by decide, hc1 := Block54016.hc1671471, hpExp := Block54016.hpExp671471, ht := by decide },
  { original := ⟨54223, by norm_num⟩, p := 671477, hp := Block54016.hp671477, r := 588097, t := 422717, hrt := by decide, hc1 := Block54016.hc1671477, hpExp := Block54016.hpExp671477, ht := by decide },
  { original := ⟨54224, by norm_num⟩, p := 671519, hp := Block54016.hp671519, r := 278863, t := 514511, hrt := by decide, hc1 := Block54016.hc1671519, hpExp := Block54016.hpExp671519, ht := by decide },
  { original := ⟨54225, by norm_num⟩, p := 671519, hp := Block54016.hp671519, r := 295291, t := 666101, hrt := by decide, hc1 := Block54016.hc1671519, hpExp := Block54016.hpExp671519, ht := by decide },
  { original := ⟨54226, by norm_num⟩, p := 671519, hp := Block54016.hp671519, r := 539854, t := 162426, hrt := by decide, hc1 := Block54016.hc1671519, hpExp := Block54016.hpExp671519, ht := by decide },
  { original := ⟨54227, by norm_num⟩, p := 671533, hp := Block54016.hp671533, r := 456152, t := 346187, hrt := by decide, hc1 := Block54016.hc1671533, hpExp := Block54016.hpExp671533, ht := by decide },
  { original := ⟨54228, by norm_num⟩, p := 671557, hp := Block54016.hp671557, r := 168565, t := 356602, hrt := by decide, hc1 := Block54016.hc1671557, hpExp := Block54016.hpExp671557, ht := by decide },
  { original := ⟨54229, by norm_num⟩, p := 671581, hp := Block54016.hp671581, r := 562634, t := 70264, hrt := by decide, hc1 := Block54016.hc1671581, hpExp := Block54016.hpExp671581, ht := by decide },
  { original := ⟨54230, by norm_num⟩, p := 671591, hp := Block54016.hp671591, r := 153364, t := 220774, hrt := by decide, hc1 := Block54016.hc1671591, hpExp := Block54016.hpExp671591, ht := by decide },
  { original := ⟨54231, by norm_num⟩, p := 671603, hp := Block54016.hp671603, r := 640943, t := 6902, hrt := by decide, hc1 := Block54016.hc1671603, hpExp := Block54016.hpExp671603, ht := by decide },
  { original := ⟨54232, by norm_num⟩, p := 671609, hp := Block54016.hp671609, r := 573014, t := 471590, hrt := by decide, hc1 := Block54016.hc1671609, hpExp := Block54016.hpExp671609, ht := by decide },
  { original := ⟨54233, by norm_num⟩, p := 671633, hp := Block54016.hp671633, r := 196633, t := 32822, hrt := by decide, hc1 := Block54016.hc1671633, hpExp := Block54016.hpExp671633, ht := by decide },
  { original := ⟨54234, by norm_num⟩, p := 671647, hp := Block54016.hp671647, r := 565975, t := 393741, hrt := by decide, hc1 := Block54016.hc1671647, hpExp := Block54016.hpExp671647, ht := by decide },
  { original := ⟨54235, by norm_num⟩, p := 671701, hp := Block54016.hp671701, r := 72665, t := 637807, hrt := by decide, hc1 := Block54016.hc1671701, hpExp := Block54016.hpExp671701, ht := by decide },
  { original := ⟨54236, by norm_num⟩, p := 671701, hp := Block54016.hp671701, r := 504568, t := 408445, hrt := by decide, hc1 := Block54016.hc1671701, hpExp := Block54016.hpExp671701, ht := by decide },
  { original := ⟨54237, by norm_num⟩, p := 671701, hp := Block54016.hp671701, r := 601426, t := 297150, hrt := by decide, hc1 := Block54016.hc1671701, hpExp := Block54016.hpExp671701, ht := by decide },
  { original := ⟨54238, by norm_num⟩, p := 671729, hp := Block54016.hp671729, r := 602204, t := 348494, hrt := by decide, hc1 := Block54016.hc1671729, hpExp := Block54016.hpExp671729, ht := by decide },
  { original := ⟨54239, by norm_num⟩, p := 671743, hp := Block54016.hp671743, r := 257125, t := 341065, hrt := by decide, hc1 := Block54016.hc1671743, hpExp := Block54016.hpExp671743, ht := by decide },
  { original := ⟨54240, by norm_num⟩, p := 671753, hp := Block54016.hp671753, r := 368079, t := 462805, hrt := by decide, hc1 := Block54016.hc1671753, hpExp := Block54016.hpExp671753, ht := by decide },
  { original := ⟨54241, by norm_num⟩, p := 671779, hp := Block54016.hp671779, r := 159276, t := 40840, hrt := by decide, hc1 := Block54016.hc1671779, hpExp := Block54016.hpExp671779, ht := by decide },
  { original := ⟨54242, by norm_num⟩, p := 671791, hp := Block54016.hp671791, r := 602735, t := 163621, hrt := by decide, hc1 := Block54016.hc1671791, hpExp := Block54016.hpExp671791, ht := by decide },
  { original := ⟨54243, by norm_num⟩, p := 671837, hp := Block54016.hp671837, r := 19756, t := 202827, hrt := by decide, hc1 := Block54016.hc1671837, hpExp := Block54016.hpExp671837, ht := by decide },
  { original := ⟨54244, by norm_num⟩, p := 671893, hp := Block54016.hp671893, r := 413941, t := 461265, hrt := by decide, hc1 := Block54016.hc1671893, hpExp := Block54016.hpExp671893, ht := by decide },
  { original := ⟨54245, by norm_num⟩, p := 671903, hp := Block54016.hp671903, r := 651661, t := 377320, hrt := by decide, hc1 := Block54016.hc1671903, hpExp := Block54016.hpExp671903, ht := by decide },
  { original := ⟨54246, by norm_num⟩, p := 671911, hp := Block54016.hp671911, r := 387631, t := 159084, hrt := by decide, hc1 := Block54016.hc1671911, hpExp := Block54016.hpExp671911, ht := by decide },
  { original := ⟨54247, by norm_num⟩, p := 671917, hp := Block54016.hp671917, r := 101536, t := 401738, hrt := by decide, hc1 := Block54016.hc1671917, hpExp := Block54016.hpExp671917, ht := by decide },
  { original := ⟨54248, by norm_num⟩, p := 671917, hp := Block54016.hp671917, r := 341978, t := 65915, hrt := by decide, hc1 := Block54016.hc1671917, hpExp := Block54016.hpExp671917, ht := by decide },
  { original := ⟨54249, by norm_num⟩, p := 671917, hp := Block54016.hp671917, r := 386455, t := 204264, hrt := by decide, hc1 := Block54016.hc1671917, hpExp := Block54016.hpExp671917, ht := by decide },
  { original := ⟨54250, by norm_num⟩, p := 671921, hp := Block54016.hp671921, r := 546277, t := 206559, hrt := by decide, hc1 := Block54016.hc1671921, hpExp := Block54016.hpExp671921, ht := by decide },
  { original := ⟨54251, by norm_num⟩, p := 671933, hp := Block54016.hp671933, r := 348717, t := 607943, hrt := by decide, hc1 := Block54016.hc1671933, hpExp := Block54016.hpExp671933, ht := by decide },
  { original := ⟨54252, by norm_num⟩, p := 671939, hp := Block54016.hp671939, r := 145375, t := 661904, hrt := by decide, hc1 := Block54016.hc1671939, hpExp := Block54016.hpExp671939, ht := by decide },
  { original := ⟨54253, by norm_num⟩, p := 671939, hp := Block54016.hp671939, r := 315824, t := 4653, hrt := by decide, hc1 := Block54016.hc1671939, hpExp := Block54016.hpExp671939, ht := by decide },
  { original := ⟨54254, by norm_num⟩, p := 671939, hp := Block54016.hp671939, r := 570085, t := 5382, hrt := by decide, hc1 := Block54016.hc1671939, hpExp := Block54016.hpExp671939, ht := by decide },
  { original := ⟨54255, by norm_num⟩, p := 671941, hp := Block54016.hp671941, r := 56798, t := 538086, hrt := by decide, hc1 := Block54016.hc1671941, hpExp := Block54016.hpExp671941, ht := by decide },
  { original := ⟨54256, by norm_num⟩, p := 671941, hp := Block54016.hp671941, r := 311686, t := 111928, hrt := by decide, hc1 := Block54016.hc1671941, hpExp := Block54016.hpExp671941, ht := by decide },
  { original := ⟨54257, by norm_num⟩, p := 671941, hp := Block54016.hp671941, r := 426123, t := 21927, hrt := by decide, hc1 := Block54016.hc1671941, hpExp := Block54016.hpExp671941, ht := by decide },
  { original := ⟨54258, by norm_num⟩, p := 671947, hp := Block54016.hp671947, r := 486364, t := 335098, hrt := by decide, hc1 := Block54016.hc1671947, hpExp := Block54016.hpExp671947, ht := by decide },
  { original := ⟨54259, by norm_num⟩, p := 671981, hp := Block54016.hp671981, r := 563673, t := 75225, hrt := by decide, hc1 := Block54016.hc1671981, hpExp := Block54016.hpExp671981, ht := by decide },
  { original := ⟨54260, by norm_num⟩, p := 672029, hp := Block54016.hp672029, r := 89283, t := 353910, hrt := by decide, hc1 := Block54016.hc1672029, hpExp := Block54016.hpExp672029, ht := by decide },
  { original := ⟨54261, by norm_num⟩, p := 672041, hp := Block54016.hp672041, r := 448756, t := 96709, hrt := by decide, hc1 := Block54016.hc1672041, hpExp := Block54016.hpExp672041, ht := by decide },
  { original := ⟨54262, by norm_num⟩, p := 672043, hp := Block54016.hp672043, r := 64411, t := 27848, hrt := by decide, hc1 := Block54016.hc1672043, hpExp := Block54016.hpExp672043, ht := by decide },
  { original := ⟨54263, by norm_num⟩, p := 672059, hp := Block54016.hp672059, r := 347877, t := 654042, hrt := by decide, hc1 := Block54016.hc1672059, hpExp := Block54016.hpExp672059, ht := by decide },
  { original := ⟨54264, by norm_num⟩, p := 672073, hp := Block54016.hp672073, r := 189273, t := 505218, hrt := by decide, hc1 := Block54016.hc1672073, hpExp := Block54016.hpExp672073, ht := by decide },
  { original := ⟨54265, by norm_num⟩, p := 672079, hp := Block54016.hp672079, r := 648946, t := 580617, hrt := by decide, hc1 := Block54016.hc1672079, hpExp := Block54016.hpExp672079, ht := by decide },
  { original := ⟨54266, by norm_num⟩, p := 672097, hp := Block54016.hp672097, r := 148399, t := 195174, hrt := by decide, hc1 := Block54016.hc1672097, hpExp := Block54016.hpExp672097, ht := by decide },
  { original := ⟨54267, by norm_num⟩, p := 672103, hp := Block54016.hp672103, r := 290882, t := 472009, hrt := by decide, hc1 := Block54016.hc1672103, hpExp := Block54016.hpExp672103, ht := by decide },
  { original := ⟨54268, by norm_num⟩, p := 672107, hp := Block54016.hp672107, r := 47290, t := 326270, hrt := by decide, hc1 := Block54016.hc1672107, hpExp := Block54016.hpExp672107, ht := by decide },
  { original := ⟨54269, by norm_num⟩, p := 672107, hp := Block54016.hp672107, r := 506652, t := 544724, hrt := by decide, hc1 := Block54016.hc1672107, hpExp := Block54016.hpExp672107, ht := by decide },
  { original := ⟨54270, by norm_num⟩, p := 672107, hp := Block54016.hp672107, r := 554800, t := 473220, hrt := by decide, hc1 := Block54016.hc1672107, hpExp := Block54016.hpExp672107, ht := by decide },
  { original := ⟨54271, by norm_num⟩, p := 672127, hp := Block54016.hp672127, r := 291191, t := 610550, hrt := by decide, hc1 := Block54016.hc1672127, hpExp := Block54016.hpExp672127, ht := by decide },
  { original := ⟨54272, by norm_num⟩, p := 672127, hp := Block54016.hp672127, r := 393758, t := 239783, hrt := by decide, hc1 := Block54016.hc1672127, hpExp := Block54016.hpExp672127, ht := by decide },
  { original := ⟨54273, by norm_num⟩, p := 672127, hp := Block54016.hp672127, r := 575938, t := 493921, hrt := by decide, hc1 := Block54016.hc1672127, hpExp := Block54016.hpExp672127, ht := by decide },
  { original := ⟨54274, by norm_num⟩, p := 672131, hp := Block54016.hp672131, r := 339853, t := 209901, hrt := by decide, hc1 := Block54016.hc1672131, hpExp := Block54016.hpExp672131, ht := by decide },
  { original := ⟨54275, by norm_num⟩, p := 672137, hp := Block54016.hp672137, r := 528955, t := 575129, hrt := by decide, hc1 := Block54016.hc1672137, hpExp := Block54016.hpExp672137, ht := by decide },
  { original := ⟨54276, by norm_num⟩, p := 672167, hp := Block54016.hp672167, r := 10851, t := 357929, hrt := by decide, hc1 := Block54016.hc1672167, hpExp := Block54016.hpExp672167, ht := by decide },
  { original := ⟨54277, by norm_num⟩, p := 672167, hp := Block54016.hp672167, r := 154792, t := 263978, hrt := by decide, hc1 := Block54016.hc1672167, hpExp := Block54016.hpExp672167, ht := by decide },
  { original := ⟨54278, by norm_num⟩, p := 672167, hp := Block54016.hp672167, r := 493051, t := 50260, hrt := by decide, hc1 := Block54016.hc1672167, hpExp := Block54016.hpExp672167, ht := by decide },
  { original := ⟨54279, by norm_num⟩, p := 672169, hp := Block54016.hp672169, r := 261935, t := 90435, hrt := by decide, hc1 := Block54016.hc1672169, hpExp := Block54016.hpExp672169, ht := by decide },
  { original := ⟨54280, by norm_num⟩, p := 672169, hp := Block54016.hp672169, r := 403208, t := 613376, hrt := by decide, hc1 := Block54016.hc1672169, hpExp := Block54016.hpExp672169, ht := by decide },
  { original := ⟨54281, by norm_num⟩, p := 672169, hp := Block54016.hp672169, r := 659902, t := 640527, hrt := by decide, hc1 := Block54016.hc1672169, hpExp := Block54016.hpExp672169, ht := by decide },
  { original := ⟨54282, by norm_num⟩, p := 672193, hp := Block54016.hp672193, r := 628695, t := 654474, hrt := by decide, hc1 := Block54016.hc1672193, hpExp := Block54016.hpExp672193, ht := by decide },
  { original := ⟨54283, by norm_num⟩, p := 672209, hp := Block54016.hp672209, r := 363361, t := 496631, hrt := by decide, hc1 := Block54016.hc1672209, hpExp := Block54016.hpExp672209, ht := by decide },
  { original := ⟨54284, by norm_num⟩, p := 672223, hp := Block54016.hp672223, r := 133516, t := 526807, hrt := by decide, hc1 := Block54016.hc1672223, hpExp := Block54016.hpExp672223, ht := by decide },
  { original := ⟨54285, by norm_num⟩, p := 672223, hp := Block54016.hp672223, r := 226351, t := 139738, hrt := by decide, hc1 := Block54016.hc1672223, hpExp := Block54016.hpExp672223, ht := by decide },
  { original := ⟨54286, by norm_num⟩, p := 672223, hp := Block54016.hp672223, r := 238143, t := 5678, hrt := by decide, hc1 := Block54016.hc1672223, hpExp := Block54016.hpExp672223, ht := by decide },
  { original := ⟨54287, by norm_num⟩, p := 672227, hp := Block54016.hp672227, r := 52035, t := 426004, hrt := by decide, hc1 := Block54016.hc1672227, hpExp := Block54016.hpExp672227, ht := by decide },
  { original := ⟨54288, by norm_num⟩, p := 672251, hp := Block54016.hp672251, r := 554703, t := 408128, hrt := by decide, hc1 := Block54016.hc1672251, hpExp := Block54016.hpExp672251, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime54016 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert54016 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert54016_original : CertSeq 54016 cert54016 := by intro i; fin_cases i <;> rfl

theorem cert54016_rawRoot (i : Fin 256) : rawEval (cert54016 i).p (cert54016 i).r = 0 := by
  exact cert_rawRoot (cert54016 i)

@[simp] theorem prime54016_absNorm (i : Fin 256) :
    (prime54016 i).asIdeal.absNorm = (cert54016 i).p := by
  simp [prime54016]

@[simp] theorem prime54016_inertiaDeg (i : Fin 256) :
    (prime54016 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime54016]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert54016_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert54016_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime54016_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime54016_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
