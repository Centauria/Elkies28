import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block78592
theorem hp1001797 : Nat.Prime 1001797 := by norm_num
theorem hc11001797 : (K28Cubic.c1 : ZMod 1001797) ≠ 0 := by decide
theorem hpExp1001797 : ¬ 1001797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001801 : Nat.Prime 1001801 := by norm_num
theorem hc11001801 : (K28Cubic.c1 : ZMod 1001801) ≠ 0 := by decide
theorem hpExp1001801 : ¬ 1001801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001809 : Nat.Prime 1001809 := by norm_num
theorem hc11001809 : (K28Cubic.c1 : ZMod 1001809) ≠ 0 := by decide
theorem hpExp1001809 : ¬ 1001809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001821 : Nat.Prime 1001821 := by norm_num
theorem hc11001821 : (K28Cubic.c1 : ZMod 1001821) ≠ 0 := by decide
theorem hpExp1001821 : ¬ 1001821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001831 : Nat.Prime 1001831 := by norm_num
theorem hc11001831 : (K28Cubic.c1 : ZMod 1001831) ≠ 0 := by decide
theorem hpExp1001831 : ¬ 1001831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001911 : Nat.Prime 1001911 := by norm_num
theorem hc11001911 : (K28Cubic.c1 : ZMod 1001911) ≠ 0 := by decide
theorem hpExp1001911 : ¬ 1001911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001933 : Nat.Prime 1001933 := by norm_num
theorem hc11001933 : (K28Cubic.c1 : ZMod 1001933) ≠ 0 := by decide
theorem hpExp1001933 : ¬ 1001933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001947 : Nat.Prime 1001947 := by norm_num
theorem hc11001947 : (K28Cubic.c1 : ZMod 1001947) ≠ 0 := by decide
theorem hpExp1001947 : ¬ 1001947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001953 : Nat.Prime 1001953 := by norm_num
theorem hc11001953 : (K28Cubic.c1 : ZMod 1001953) ≠ 0 := by decide
theorem hpExp1001953 : ¬ 1001953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001977 : Nat.Prime 1001977 := by norm_num
theorem hc11001977 : (K28Cubic.c1 : ZMod 1001977) ≠ 0 := by decide
theorem hpExp1001977 : ¬ 1001977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001983 : Nat.Prime 1001983 := by norm_num
theorem hc11001983 : (K28Cubic.c1 : ZMod 1001983) ≠ 0 := by decide
theorem hpExp1001983 : ¬ 1001983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001989 : Nat.Prime 1001989 := by norm_num
theorem hc11001989 : (K28Cubic.c1 : ZMod 1001989) ≠ 0 := by decide
theorem hpExp1001989 : ¬ 1001989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002017 : Nat.Prime 1002017 := by norm_num
theorem hc11002017 : (K28Cubic.c1 : ZMod 1002017) ≠ 0 := by decide
theorem hpExp1002017 : ¬ 1002017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002049 : Nat.Prime 1002049 := by norm_num
theorem hc11002049 : (K28Cubic.c1 : ZMod 1002049) ≠ 0 := by decide
theorem hpExp1002049 : ¬ 1002049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002061 : Nat.Prime 1002061 := by norm_num
theorem hc11002061 : (K28Cubic.c1 : ZMod 1002061) ≠ 0 := by decide
theorem hpExp1002061 : ¬ 1002061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002083 : Nat.Prime 1002083 := by norm_num
theorem hc11002083 : (K28Cubic.c1 : ZMod 1002083) ≠ 0 := by decide
theorem hpExp1002083 : ¬ 1002083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002091 : Nat.Prime 1002091 := by norm_num
theorem hc11002091 : (K28Cubic.c1 : ZMod 1002091) ≠ 0 := by decide
theorem hpExp1002091 : ¬ 1002091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002101 : Nat.Prime 1002101 := by norm_num
theorem hc11002101 : (K28Cubic.c1 : ZMod 1002101) ≠ 0 := by decide
theorem hpExp1002101 : ¬ 1002101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002109 : Nat.Prime 1002109 := by norm_num
theorem hc11002109 : (K28Cubic.c1 : ZMod 1002109) ≠ 0 := by decide
theorem hpExp1002109 : ¬ 1002109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002121 : Nat.Prime 1002121 := by norm_num
theorem hc11002121 : (K28Cubic.c1 : ZMod 1002121) ≠ 0 := by decide
theorem hpExp1002121 : ¬ 1002121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002151 : Nat.Prime 1002151 := by norm_num
theorem hc11002151 : (K28Cubic.c1 : ZMod 1002151) ≠ 0 := by decide
theorem hpExp1002151 : ¬ 1002151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002241 : Nat.Prime 1002241 := by norm_num
theorem hc11002241 : (K28Cubic.c1 : ZMod 1002241) ≠ 0 := by decide
theorem hpExp1002241 : ¬ 1002241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002257 : Nat.Prime 1002257 := by norm_num
theorem hc11002257 : (K28Cubic.c1 : ZMod 1002257) ≠ 0 := by decide
theorem hpExp1002257 : ¬ 1002257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002259 : Nat.Prime 1002259 := by norm_num
theorem hc11002259 : (K28Cubic.c1 : ZMod 1002259) ≠ 0 := by decide
theorem hpExp1002259 : ¬ 1002259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002263 : Nat.Prime 1002263 := by norm_num
theorem hc11002263 : (K28Cubic.c1 : ZMod 1002263) ≠ 0 := by decide
theorem hpExp1002263 : ¬ 1002263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002289 : Nat.Prime 1002289 := by norm_num
theorem hc11002289 : (K28Cubic.c1 : ZMod 1002289) ≠ 0 := by decide
theorem hpExp1002289 : ¬ 1002289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002299 : Nat.Prime 1002299 := by norm_num
theorem hc11002299 : (K28Cubic.c1 : ZMod 1002299) ≠ 0 := by decide
theorem hpExp1002299 : ¬ 1002299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002343 : Nat.Prime 1002343 := by norm_num
theorem hc11002343 : (K28Cubic.c1 : ZMod 1002343) ≠ 0 := by decide
theorem hpExp1002343 : ¬ 1002343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002359 : Nat.Prime 1002359 := by norm_num
theorem hc11002359 : (K28Cubic.c1 : ZMod 1002359) ≠ 0 := by decide
theorem hpExp1002359 : ¬ 1002359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002361 : Nat.Prime 1002361 := by norm_num
theorem hc11002361 : (K28Cubic.c1 : ZMod 1002361) ≠ 0 := by decide
theorem hpExp1002361 : ¬ 1002361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002377 : Nat.Prime 1002377 := by norm_num
theorem hc11002377 : (K28Cubic.c1 : ZMod 1002377) ≠ 0 := by decide
theorem hpExp1002377 : ¬ 1002377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002403 : Nat.Prime 1002403 := by norm_num
theorem hc11002403 : (K28Cubic.c1 : ZMod 1002403) ≠ 0 := by decide
theorem hpExp1002403 : ¬ 1002403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002451 : Nat.Prime 1002451 := by norm_num
theorem hc11002451 : (K28Cubic.c1 : ZMod 1002451) ≠ 0 := by decide
theorem hpExp1002451 : ¬ 1002451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002467 : Nat.Prime 1002467 := by norm_num
theorem hc11002467 : (K28Cubic.c1 : ZMod 1002467) ≠ 0 := by decide
theorem hpExp1002467 : ¬ 1002467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002493 : Nat.Prime 1002493 := by norm_num
theorem hc11002493 : (K28Cubic.c1 : ZMod 1002493) ≠ 0 := by decide
theorem hpExp1002493 : ¬ 1002493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002503 : Nat.Prime 1002503 := by norm_num
theorem hc11002503 : (K28Cubic.c1 : ZMod 1002503) ≠ 0 := by decide
theorem hpExp1002503 : ¬ 1002503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002511 : Nat.Prime 1002511 := by norm_num
theorem hc11002511 : (K28Cubic.c1 : ZMod 1002511) ≠ 0 := by decide
theorem hpExp1002511 : ¬ 1002511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002517 : Nat.Prime 1002517 := by norm_num
theorem hc11002517 : (K28Cubic.c1 : ZMod 1002517) ≠ 0 := by decide
theorem hpExp1002517 : ¬ 1002517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002569 : Nat.Prime 1002569 := by norm_num
theorem hc11002569 : (K28Cubic.c1 : ZMod 1002569) ≠ 0 := by decide
theorem hpExp1002569 : ¬ 1002569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002583 : Nat.Prime 1002583 := by norm_num
theorem hc11002583 : (K28Cubic.c1 : ZMod 1002583) ≠ 0 := by decide
theorem hpExp1002583 : ¬ 1002583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002619 : Nat.Prime 1002619 := by norm_num
theorem hc11002619 : (K28Cubic.c1 : ZMod 1002619) ≠ 0 := by decide
theorem hpExp1002619 : ¬ 1002619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002679 : Nat.Prime 1002679 := by norm_num
theorem hc11002679 : (K28Cubic.c1 : ZMod 1002679) ≠ 0 := by decide
theorem hpExp1002679 : ¬ 1002679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002719 : Nat.Prime 1002719 := by norm_num
theorem hc11002719 : (K28Cubic.c1 : ZMod 1002719) ≠ 0 := by decide
theorem hpExp1002719 : ¬ 1002719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002721 : Nat.Prime 1002721 := by norm_num
theorem hc11002721 : (K28Cubic.c1 : ZMod 1002721) ≠ 0 := by decide
theorem hpExp1002721 : ¬ 1002721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002769 : Nat.Prime 1002769 := by norm_num
theorem hc11002769 : (K28Cubic.c1 : ZMod 1002769) ≠ 0 := by decide
theorem hpExp1002769 : ¬ 1002769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002787 : Nat.Prime 1002787 := by norm_num
theorem hc11002787 : (K28Cubic.c1 : ZMod 1002787) ≠ 0 := by decide
theorem hpExp1002787 : ¬ 1002787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002797 : Nat.Prime 1002797 := by norm_num
theorem hc11002797 : (K28Cubic.c1 : ZMod 1002797) ≠ 0 := by decide
theorem hpExp1002797 : ¬ 1002797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002851 : Nat.Prime 1002851 := by norm_num
theorem hc11002851 : (K28Cubic.c1 : ZMod 1002851) ≠ 0 := by decide
theorem hpExp1002851 : ¬ 1002851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002853 : Nat.Prime 1002853 := by norm_num
theorem hc11002853 : (K28Cubic.c1 : ZMod 1002853) ≠ 0 := by decide
theorem hpExp1002853 : ¬ 1002853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002857 : Nat.Prime 1002857 := by norm_num
theorem hc11002857 : (K28Cubic.c1 : ZMod 1002857) ≠ 0 := by decide
theorem hpExp1002857 : ¬ 1002857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002863 : Nat.Prime 1002863 := by norm_num
theorem hc11002863 : (K28Cubic.c1 : ZMod 1002863) ≠ 0 := by decide
theorem hpExp1002863 : ¬ 1002863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002871 : Nat.Prime 1002871 := by norm_num
theorem hc11002871 : (K28Cubic.c1 : ZMod 1002871) ≠ 0 := by decide
theorem hpExp1002871 : ¬ 1002871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002893 : Nat.Prime 1002893 := by norm_num
theorem hc11002893 : (K28Cubic.c1 : ZMod 1002893) ≠ 0 := by decide
theorem hpExp1002893 : ¬ 1002893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002899 : Nat.Prime 1002899 := by norm_num
theorem hc11002899 : (K28Cubic.c1 : ZMod 1002899) ≠ 0 := by decide
theorem hpExp1002899 : ¬ 1002899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002917 : Nat.Prime 1002917 := by norm_num
theorem hc11002917 : (K28Cubic.c1 : ZMod 1002917) ≠ 0 := by decide
theorem hpExp1002917 : ¬ 1002917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002929 : Nat.Prime 1002929 := by norm_num
theorem hc11002929 : (K28Cubic.c1 : ZMod 1002929) ≠ 0 := by decide
theorem hpExp1002929 : ¬ 1002929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002931 : Nat.Prime 1002931 := by norm_num
theorem hc11002931 : (K28Cubic.c1 : ZMod 1002931) ≠ 0 := by decide
theorem hpExp1002931 : ¬ 1002931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1002973 : Nat.Prime 1002973 := by norm_num
theorem hc11002973 : (K28Cubic.c1 : ZMod 1002973) ≠ 0 := by decide
theorem hpExp1002973 : ¬ 1002973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1002973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003003 : Nat.Prime 1003003 := by norm_num
theorem hc11003003 : (K28Cubic.c1 : ZMod 1003003) ≠ 0 := by decide
theorem hpExp1003003 : ¬ 1003003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003039 : Nat.Prime 1003039 := by norm_num
theorem hc11003039 : (K28Cubic.c1 : ZMod 1003039) ≠ 0 := by decide
theorem hpExp1003039 : ¬ 1003039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003091 : Nat.Prime 1003091 := by norm_num
theorem hc11003091 : (K28Cubic.c1 : ZMod 1003091) ≠ 0 := by decide
theorem hpExp1003091 : ¬ 1003091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003097 : Nat.Prime 1003097 := by norm_num
theorem hc11003097 : (K28Cubic.c1 : ZMod 1003097) ≠ 0 := by decide
theorem hpExp1003097 : ¬ 1003097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003109 : Nat.Prime 1003109 := by norm_num
theorem hc11003109 : (K28Cubic.c1 : ZMod 1003109) ≠ 0 := by decide
theorem hpExp1003109 : ¬ 1003109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003141 : Nat.Prime 1003141 := by norm_num
theorem hc11003141 : (K28Cubic.c1 : ZMod 1003141) ≠ 0 := by decide
theorem hpExp1003141 : ¬ 1003141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003199 : Nat.Prime 1003199 := by norm_num
theorem hc11003199 : (K28Cubic.c1 : ZMod 1003199) ≠ 0 := by decide
theorem hpExp1003199 : ¬ 1003199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003201 : Nat.Prime 1003201 := by norm_num
theorem hc11003201 : (K28Cubic.c1 : ZMod 1003201) ≠ 0 := by decide
theorem hpExp1003201 : ¬ 1003201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003241 : Nat.Prime 1003241 := by norm_num
theorem hc11003241 : (K28Cubic.c1 : ZMod 1003241) ≠ 0 := by decide
theorem hpExp1003241 : ¬ 1003241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003259 : Nat.Prime 1003259 := by norm_num
theorem hc11003259 : (K28Cubic.c1 : ZMod 1003259) ≠ 0 := by decide
theorem hpExp1003259 : ¬ 1003259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003273 : Nat.Prime 1003273 := by norm_num
theorem hc11003273 : (K28Cubic.c1 : ZMod 1003273) ≠ 0 := by decide
theorem hpExp1003273 : ¬ 1003273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003279 : Nat.Prime 1003279 := by norm_num
theorem hc11003279 : (K28Cubic.c1 : ZMod 1003279) ≠ 0 := by decide
theorem hpExp1003279 : ¬ 1003279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003291 : Nat.Prime 1003291 := by norm_num
theorem hc11003291 : (K28Cubic.c1 : ZMod 1003291) ≠ 0 := by decide
theorem hpExp1003291 : ¬ 1003291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003349 : Nat.Prime 1003349 := by norm_num
theorem hc11003349 : (K28Cubic.c1 : ZMod 1003349) ≠ 0 := by decide
theorem hpExp1003349 : ¬ 1003349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003351 : Nat.Prime 1003351 := by norm_num
theorem hc11003351 : (K28Cubic.c1 : ZMod 1003351) ≠ 0 := by decide
theorem hpExp1003351 : ¬ 1003351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003367 : Nat.Prime 1003367 := by norm_num
theorem hc11003367 : (K28Cubic.c1 : ZMod 1003367) ≠ 0 := by decide
theorem hpExp1003367 : ¬ 1003367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003369 : Nat.Prime 1003369 := by norm_num
theorem hc11003369 : (K28Cubic.c1 : ZMod 1003369) ≠ 0 := by decide
theorem hpExp1003369 : ¬ 1003369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003381 : Nat.Prime 1003381 := by norm_num
theorem hc11003381 : (K28Cubic.c1 : ZMod 1003381) ≠ 0 := by decide
theorem hpExp1003381 : ¬ 1003381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003411 : Nat.Prime 1003411 := by norm_num
theorem hc11003411 : (K28Cubic.c1 : ZMod 1003411) ≠ 0 := by decide
theorem hpExp1003411 : ¬ 1003411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003433 : Nat.Prime 1003433 := by norm_num
theorem hc11003433 : (K28Cubic.c1 : ZMod 1003433) ≠ 0 := by decide
theorem hpExp1003433 : ¬ 1003433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003463 : Nat.Prime 1003463 := by norm_num
theorem hc11003463 : (K28Cubic.c1 : ZMod 1003463) ≠ 0 := by decide
theorem hpExp1003463 : ¬ 1003463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003469 : Nat.Prime 1003469 := by norm_num
theorem hc11003469 : (K28Cubic.c1 : ZMod 1003469) ≠ 0 := by decide
theorem hpExp1003469 : ¬ 1003469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003507 : Nat.Prime 1003507 := by norm_num
theorem hc11003507 : (K28Cubic.c1 : ZMod 1003507) ≠ 0 := by decide
theorem hpExp1003507 : ¬ 1003507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003543 : Nat.Prime 1003543 := by norm_num
theorem hc11003543 : (K28Cubic.c1 : ZMod 1003543) ≠ 0 := by decide
theorem hpExp1003543 : ¬ 1003543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003589 : Nat.Prime 1003589 := by norm_num
theorem hc11003589 : (K28Cubic.c1 : ZMod 1003589) ≠ 0 := by decide
theorem hpExp1003589 : ¬ 1003589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003619 : Nat.Prime 1003619 := by norm_num
theorem hc11003619 : (K28Cubic.c1 : ZMod 1003619) ≠ 0 := by decide
theorem hpExp1003619 : ¬ 1003619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003627 : Nat.Prime 1003627 := by norm_num
theorem hc11003627 : (K28Cubic.c1 : ZMod 1003627) ≠ 0 := by decide
theorem hpExp1003627 : ¬ 1003627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003631 : Nat.Prime 1003631 := by norm_num
theorem hc11003631 : (K28Cubic.c1 : ZMod 1003631) ≠ 0 := by decide
theorem hpExp1003631 : ¬ 1003631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003679 : Nat.Prime 1003679 := by norm_num
theorem hc11003679 : (K28Cubic.c1 : ZMod 1003679) ≠ 0 := by decide
theorem hpExp1003679 : ¬ 1003679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003693 : Nat.Prime 1003693 := by norm_num
theorem hc11003693 : (K28Cubic.c1 : ZMod 1003693) ≠ 0 := by decide
theorem hpExp1003693 : ¬ 1003693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003711 : Nat.Prime 1003711 := by norm_num
theorem hc11003711 : (K28Cubic.c1 : ZMod 1003711) ≠ 0 := by decide
theorem hpExp1003711 : ¬ 1003711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003729 : Nat.Prime 1003729 := by norm_num
theorem hc11003729 : (K28Cubic.c1 : ZMod 1003729) ≠ 0 := by decide
theorem hpExp1003729 : ¬ 1003729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003741 : Nat.Prime 1003741 := by norm_num
theorem hc11003741 : (K28Cubic.c1 : ZMod 1003741) ≠ 0 := by decide
theorem hpExp1003741 : ¬ 1003741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003747 : Nat.Prime 1003747 := by norm_num
theorem hc11003747 : (K28Cubic.c1 : ZMod 1003747) ≠ 0 := by decide
theorem hpExp1003747 : ¬ 1003747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003753 : Nat.Prime 1003753 := by norm_num
theorem hc11003753 : (K28Cubic.c1 : ZMod 1003753) ≠ 0 := by decide
theorem hpExp1003753 : ¬ 1003753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003757 : Nat.Prime 1003757 := by norm_num
theorem hc11003757 : (K28Cubic.c1 : ZMod 1003757) ≠ 0 := by decide
theorem hpExp1003757 : ¬ 1003757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003771 : Nat.Prime 1003771 := by norm_num
theorem hc11003771 : (K28Cubic.c1 : ZMod 1003771) ≠ 0 := by decide
theorem hpExp1003771 : ¬ 1003771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003817 : Nat.Prime 1003817 := by norm_num
theorem hc11003817 : (K28Cubic.c1 : ZMod 1003817) ≠ 0 := by decide
theorem hpExp1003817 : ¬ 1003817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003819 : Nat.Prime 1003819 := by norm_num
theorem hc11003819 : (K28Cubic.c1 : ZMod 1003819) ≠ 0 := by decide
theorem hpExp1003819 : ¬ 1003819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003879 : Nat.Prime 1003879 := by norm_num
theorem hc11003879 : (K28Cubic.c1 : ZMod 1003879) ≠ 0 := by decide
theorem hpExp1003879 : ¬ 1003879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003889 : Nat.Prime 1003889 := by norm_num
theorem hc11003889 : (K28Cubic.c1 : ZMod 1003889) ≠ 0 := by decide
theorem hpExp1003889 : ¬ 1003889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003897 : Nat.Prime 1003897 := by norm_num
theorem hc11003897 : (K28Cubic.c1 : ZMod 1003897) ≠ 0 := by decide
theorem hpExp1003897 : ¬ 1003897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003913 : Nat.Prime 1003913 := by norm_num
theorem hc11003913 : (K28Cubic.c1 : ZMod 1003913) ≠ 0 := by decide
theorem hpExp1003913 : ¬ 1003913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003931 : Nat.Prime 1003931 := by norm_num
theorem hc11003931 : (K28Cubic.c1 : ZMod 1003931) ≠ 0 := by decide
theorem hpExp1003931 : ¬ 1003931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003943 : Nat.Prime 1003943 := by norm_num
theorem hc11003943 : (K28Cubic.c1 : ZMod 1003943) ≠ 0 := by decide
theorem hpExp1003943 : ¬ 1003943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1003963 : Nat.Prime 1003963 := by norm_num
theorem hc11003963 : (K28Cubic.c1 : ZMod 1003963) ≠ 0 := by decide
theorem hpExp1003963 : ¬ 1003963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1003963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004027 : Nat.Prime 1004027 := by norm_num
theorem hc11004027 : (K28Cubic.c1 : ZMod 1004027) ≠ 0 := by decide
theorem hpExp1004027 : ¬ 1004027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004063 : Nat.Prime 1004063 := by norm_num
theorem hc11004063 : (K28Cubic.c1 : ZMod 1004063) ≠ 0 := by decide
theorem hpExp1004063 : ¬ 1004063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004119 : Nat.Prime 1004119 := by norm_num
theorem hc11004119 : (K28Cubic.c1 : ZMod 1004119) ≠ 0 := by decide
theorem hpExp1004119 : ¬ 1004119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004137 : Nat.Prime 1004137 := by norm_num
theorem hc11004137 : (K28Cubic.c1 : ZMod 1004137) ≠ 0 := by decide
theorem hpExp1004137 : ¬ 1004137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004141 : Nat.Prime 1004141 := by norm_num
theorem hc11004141 : (K28Cubic.c1 : ZMod 1004141) ≠ 0 := by decide
theorem hpExp1004141 : ¬ 1004141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004209 : Nat.Prime 1004209 := by norm_num
theorem hc11004209 : (K28Cubic.c1 : ZMod 1004209) ≠ 0 := by decide
theorem hpExp1004209 : ¬ 1004209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004233 : Nat.Prime 1004233 := by norm_num
theorem hc11004233 : (K28Cubic.c1 : ZMod 1004233) ≠ 0 := by decide
theorem hpExp1004233 : ¬ 1004233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004279 : Nat.Prime 1004279 := by norm_num
theorem hc11004279 : (K28Cubic.c1 : ZMod 1004279) ≠ 0 := by decide
theorem hpExp1004279 : ¬ 1004279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004287 : Nat.Prime 1004287 := by norm_num
theorem hc11004287 : (K28Cubic.c1 : ZMod 1004287) ≠ 0 := by decide
theorem hpExp1004287 : ¬ 1004287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004293 : Nat.Prime 1004293 := by norm_num
theorem hc11004293 : (K28Cubic.c1 : ZMod 1004293) ≠ 0 := by decide
theorem hpExp1004293 : ¬ 1004293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004303 : Nat.Prime 1004303 := by norm_num
theorem hc11004303 : (K28Cubic.c1 : ZMod 1004303) ≠ 0 := by decide
theorem hpExp1004303 : ¬ 1004303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004317 : Nat.Prime 1004317 := by norm_num
theorem hc11004317 : (K28Cubic.c1 : ZMod 1004317) ≠ 0 := by decide
theorem hpExp1004317 : ¬ 1004317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004323 : Nat.Prime 1004323 := by norm_num
theorem hc11004323 : (K28Cubic.c1 : ZMod 1004323) ≠ 0 := by decide
theorem hpExp1004323 : ¬ 1004323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004363 : Nat.Prime 1004363 := by norm_num
theorem hc11004363 : (K28Cubic.c1 : ZMod 1004363) ≠ 0 := by decide
theorem hpExp1004363 : ¬ 1004363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004371 : Nat.Prime 1004371 := by norm_num
theorem hc11004371 : (K28Cubic.c1 : ZMod 1004371) ≠ 0 := by decide
theorem hpExp1004371 : ¬ 1004371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004401 : Nat.Prime 1004401 := by norm_num
theorem hc11004401 : (K28Cubic.c1 : ZMod 1004401) ≠ 0 := by decide
theorem hpExp1004401 : ¬ 1004401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004449 : Nat.Prime 1004449 := by norm_num
theorem hc11004449 : (K28Cubic.c1 : ZMod 1004449) ≠ 0 := by decide
theorem hpExp1004449 : ¬ 1004449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004461 : Nat.Prime 1004461 := by norm_num
theorem hc11004461 : (K28Cubic.c1 : ZMod 1004461) ≠ 0 := by decide
theorem hpExp1004461 : ¬ 1004461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004483 : Nat.Prime 1004483 := by norm_num
theorem hc11004483 : (K28Cubic.c1 : ZMod 1004483) ≠ 0 := by decide
theorem hpExp1004483 : ¬ 1004483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004527 : Nat.Prime 1004527 := by norm_num
theorem hc11004527 : (K28Cubic.c1 : ZMod 1004527) ≠ 0 := by decide
theorem hpExp1004527 : ¬ 1004527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004551 : Nat.Prime 1004551 := by norm_num
theorem hc11004551 : (K28Cubic.c1 : ZMod 1004551) ≠ 0 := by decide
theorem hpExp1004551 : ¬ 1004551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004651 : Nat.Prime 1004651 := by norm_num
theorem hc11004651 : (K28Cubic.c1 : ZMod 1004651) ≠ 0 := by decide
theorem hpExp1004651 : ¬ 1004651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004657 : Nat.Prime 1004657 := by norm_num
theorem hc11004657 : (K28Cubic.c1 : ZMod 1004657) ≠ 0 := by decide
theorem hpExp1004657 : ¬ 1004657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004671 : Nat.Prime 1004671 := by norm_num
theorem hc11004671 : (K28Cubic.c1 : ZMod 1004671) ≠ 0 := by decide
theorem hpExp1004671 : ¬ 1004671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004677 : Nat.Prime 1004677 := by norm_num
theorem hc11004677 : (K28Cubic.c1 : ZMod 1004677) ≠ 0 := by decide
theorem hpExp1004677 : ¬ 1004677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004687 : Nat.Prime 1004687 := by norm_num
theorem hc11004687 : (K28Cubic.c1 : ZMod 1004687) ≠ 0 := by decide
theorem hpExp1004687 : ¬ 1004687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004723 : Nat.Prime 1004723 := by norm_num
theorem hc11004723 : (K28Cubic.c1 : ZMod 1004723) ≠ 0 := by decide
theorem hpExp1004723 : ¬ 1004723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004737 : Nat.Prime 1004737 := by norm_num
theorem hc11004737 : (K28Cubic.c1 : ZMod 1004737) ≠ 0 := by decide
theorem hpExp1004737 : ¬ 1004737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004747 : Nat.Prime 1004747 := by norm_num
theorem hc11004747 : (K28Cubic.c1 : ZMod 1004747) ≠ 0 := by decide
theorem hpExp1004747 : ¬ 1004747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004749 : Nat.Prime 1004749 := by norm_num
theorem hc11004749 : (K28Cubic.c1 : ZMod 1004749) ≠ 0 := by decide
theorem hpExp1004749 : ¬ 1004749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004761 : Nat.Prime 1004761 := by norm_num
theorem hc11004761 : (K28Cubic.c1 : ZMod 1004761) ≠ 0 := by decide
theorem hpExp1004761 : ¬ 1004761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004873 : Nat.Prime 1004873 := by norm_num
theorem hc11004873 : (K28Cubic.c1 : ZMod 1004873) ≠ 0 := by decide
theorem hpExp1004873 : ¬ 1004873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004903 : Nat.Prime 1004903 := by norm_num
theorem hc11004903 : (K28Cubic.c1 : ZMod 1004903) ≠ 0 := by decide
theorem hpExp1004903 : ¬ 1004903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004911 : Nat.Prime 1004911 := by norm_num
theorem hc11004911 : (K28Cubic.c1 : ZMod 1004911) ≠ 0 := by decide
theorem hpExp1004911 : ¬ 1004911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004917 : Nat.Prime 1004917 := by norm_num
theorem hc11004917 : (K28Cubic.c1 : ZMod 1004917) ≠ 0 := by decide
theorem hpExp1004917 : ¬ 1004917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004977 : Nat.Prime 1004977 := by norm_num
theorem hc11004977 : (K28Cubic.c1 : ZMod 1004977) ≠ 0 := by decide
theorem hpExp1004977 : ¬ 1004977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1004987 : Nat.Prime 1004987 := by norm_num
theorem hc11004987 : (K28Cubic.c1 : ZMod 1004987) ≠ 0 := by decide
theorem hpExp1004987 : ¬ 1004987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1004987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005013 : Nat.Prime 1005013 := by norm_num
theorem hc11005013 : (K28Cubic.c1 : ZMod 1005013) ≠ 0 := by decide
theorem hpExp1005013 : ¬ 1005013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005019 : Nat.Prime 1005019 := by norm_num
theorem hc11005019 : (K28Cubic.c1 : ZMod 1005019) ≠ 0 := by decide
theorem hpExp1005019 : ¬ 1005019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005041 : Nat.Prime 1005041 := by norm_num
theorem hc11005041 : (K28Cubic.c1 : ZMod 1005041) ≠ 0 := by decide
theorem hpExp1005041 : ¬ 1005041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005049 : Nat.Prime 1005049 := by norm_num
theorem hc11005049 : (K28Cubic.c1 : ZMod 1005049) ≠ 0 := by decide
theorem hpExp1005049 : ¬ 1005049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005071 : Nat.Prime 1005071 := by norm_num
theorem hc11005071 : (K28Cubic.c1 : ZMod 1005071) ≠ 0 := by decide
theorem hpExp1005071 : ¬ 1005071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005073 : Nat.Prime 1005073 := by norm_num
theorem hc11005073 : (K28Cubic.c1 : ZMod 1005073) ≠ 0 := by decide
theorem hpExp1005073 : ¬ 1005073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005079 : Nat.Prime 1005079 := by norm_num
theorem hc11005079 : (K28Cubic.c1 : ZMod 1005079) ≠ 0 := by decide
theorem hpExp1005079 : ¬ 1005079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005101 : Nat.Prime 1005101 := by norm_num
theorem hc11005101 : (K28Cubic.c1 : ZMod 1005101) ≠ 0 := by decide
theorem hpExp1005101 : ¬ 1005101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005107 : Nat.Prime 1005107 := by norm_num
theorem hc11005107 : (K28Cubic.c1 : ZMod 1005107) ≠ 0 := by decide
theorem hpExp1005107 : ¬ 1005107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005143 : Nat.Prime 1005143 := by norm_num
theorem hc11005143 : (K28Cubic.c1 : ZMod 1005143) ≠ 0 := by decide
theorem hpExp1005143 : ¬ 1005143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005187 : Nat.Prime 1005187 := by norm_num
theorem hc11005187 : (K28Cubic.c1 : ZMod 1005187) ≠ 0 := by decide
theorem hpExp1005187 : ¬ 1005187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005203 : Nat.Prime 1005203 := by norm_num
theorem hc11005203 : (K28Cubic.c1 : ZMod 1005203) ≠ 0 := by decide
theorem hpExp1005203 : ¬ 1005203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005209 : Nat.Prime 1005209 := by norm_num
theorem hc11005209 : (K28Cubic.c1 : ZMod 1005209) ≠ 0 := by decide
theorem hpExp1005209 : ¬ 1005209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005223 : Nat.Prime 1005223 := by norm_num
theorem hc11005223 : (K28Cubic.c1 : ZMod 1005223) ≠ 0 := by decide
theorem hpExp1005223 : ¬ 1005223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005239 : Nat.Prime 1005239 := by norm_num
theorem hc11005239 : (K28Cubic.c1 : ZMod 1005239) ≠ 0 := by decide
theorem hpExp1005239 : ¬ 1005239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005293 : Nat.Prime 1005293 := by norm_num
theorem hc11005293 : (K28Cubic.c1 : ZMod 1005293) ≠ 0 := by decide
theorem hpExp1005293 : ¬ 1005293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005313 : Nat.Prime 1005313 := by norm_num
theorem hc11005313 : (K28Cubic.c1 : ZMod 1005313) ≠ 0 := by decide
theorem hpExp1005313 : ¬ 1005313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005359 : Nat.Prime 1005359 := by norm_num
theorem hc11005359 : (K28Cubic.c1 : ZMod 1005359) ≠ 0 := by decide
theorem hpExp1005359 : ¬ 1005359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005371 : Nat.Prime 1005371 := by norm_num
theorem hc11005371 : (K28Cubic.c1 : ZMod 1005371) ≠ 0 := by decide
theorem hpExp1005371 : ¬ 1005371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005391 : Nat.Prime 1005391 := by norm_num
theorem hc11005391 : (K28Cubic.c1 : ZMod 1005391) ≠ 0 := by decide
theorem hpExp1005391 : ¬ 1005391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005409 : Nat.Prime 1005409 := by norm_num
theorem hc11005409 : (K28Cubic.c1 : ZMod 1005409) ≠ 0 := by decide
theorem hpExp1005409 : ¬ 1005409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005437 : Nat.Prime 1005437 := by norm_num
theorem hc11005437 : (K28Cubic.c1 : ZMod 1005437) ≠ 0 := by decide
theorem hpExp1005437 : ¬ 1005437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005439 : Nat.Prime 1005439 := by norm_num
theorem hc11005439 : (K28Cubic.c1 : ZMod 1005439) ≠ 0 := by decide
theorem hpExp1005439 : ¬ 1005439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005457 : Nat.Prime 1005457 := by norm_num
theorem hc11005457 : (K28Cubic.c1 : ZMod 1005457) ≠ 0 := by decide
theorem hpExp1005457 : ¬ 1005457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005481 : Nat.Prime 1005481 := by norm_num
theorem hc11005481 : (K28Cubic.c1 : ZMod 1005481) ≠ 0 := by decide
theorem hpExp1005481 : ¬ 1005481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005527 : Nat.Prime 1005527 := by norm_num
theorem hc11005527 : (K28Cubic.c1 : ZMod 1005527) ≠ 0 := by decide
theorem hpExp1005527 : ¬ 1005527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005541 : Nat.Prime 1005541 := by norm_num
theorem hc11005541 : (K28Cubic.c1 : ZMod 1005541) ≠ 0 := by decide
theorem hpExp1005541 : ¬ 1005541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005551 : Nat.Prime 1005551 := by norm_num
theorem hc11005551 : (K28Cubic.c1 : ZMod 1005551) ≠ 0 := by decide
theorem hpExp1005551 : ¬ 1005551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005593 : Nat.Prime 1005593 := by norm_num
theorem hc11005593 : (K28Cubic.c1 : ZMod 1005593) ≠ 0 := by decide
theorem hpExp1005593 : ¬ 1005593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005619 : Nat.Prime 1005619 := by norm_num
theorem hc11005619 : (K28Cubic.c1 : ZMod 1005619) ≠ 0 := by decide
theorem hpExp1005619 : ¬ 1005619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005637 : Nat.Prime 1005637 := by norm_num
theorem hc11005637 : (K28Cubic.c1 : ZMod 1005637) ≠ 0 := by decide
theorem hpExp1005637 : ¬ 1005637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005643 : Nat.Prime 1005643 := by norm_num
theorem hc11005643 : (K28Cubic.c1 : ZMod 1005643) ≠ 0 := by decide
theorem hpExp1005643 : ¬ 1005643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005647 : Nat.Prime 1005647 := by norm_num
theorem hc11005647 : (K28Cubic.c1 : ZMod 1005647) ≠ 0 := by decide
theorem hpExp1005647 : ¬ 1005647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005661 : Nat.Prime 1005661 := by norm_num
theorem hc11005661 : (K28Cubic.c1 : ZMod 1005661) ≠ 0 := by decide
theorem hpExp1005661 : ¬ 1005661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block78592

/-- Raw-root certificates 78592 through 78847; original columns are stored explicitly. -/
def cert78592 : Fin 256 → RootCert := ![
  { original := ⟨78609, by norm_num⟩, p := 1001797, hp := Block78592.hp1001797, r := 588038, t := 871061, hrt := by decide, hc1 := Block78592.hc11001797, hpExp := Block78592.hpExp1001797, ht := by decide },
  { original := ⟨78610, by norm_num⟩, p := 1001797, hp := Block78592.hp1001797, r := 733725, t := 139944, hrt := by decide, hc1 := Block78592.hc11001797, hpExp := Block78592.hpExp1001797, ht := by decide },
  { original := ⟨78611, by norm_num⟩, p := 1001801, hp := Block78592.hp1001801, r := 589367, t := 415427, hrt := by decide, hc1 := Block78592.hc11001801, hpExp := Block78592.hpExp1001801, ht := by decide },
  { original := ⟨78612, by norm_num⟩, p := 1001809, hp := Block78592.hp1001809, r := 237131, t := 255881, hrt := by decide, hc1 := Block78592.hc11001809, hpExp := Block78592.hpExp1001809, ht := by decide },
  { original := ⟨78613, by norm_num⟩, p := 1001821, hp := Block78592.hp1001821, r := 12450, t := 340127, hrt := by decide, hc1 := Block78592.hc11001821, hpExp := Block78592.hpExp1001821, ht := by decide },
  { original := ⟨78614, by norm_num⟩, p := 1001821, hp := Block78592.hp1001821, r := 478579, t := 615572, hrt := by decide, hc1 := Block78592.hc11001821, hpExp := Block78592.hpExp1001821, ht := by decide },
  { original := ⟨78615, by norm_num⟩, p := 1001821, hp := Block78592.hp1001821, r := 562579, t := 46122, hrt := by decide, hc1 := Block78592.hc11001821, hpExp := Block78592.hpExp1001821, ht := by decide },
  { original := ⟨78616, by norm_num⟩, p := 1001831, hp := Block78592.hp1001831, r := 626015, t := 498326, hrt := by decide, hc1 := Block78592.hc11001831, hpExp := Block78592.hpExp1001831, ht := by decide },
  { original := ⟨78617, by norm_num⟩, p := 1001911, hp := Block78592.hp1001911, r := 537809, t := 310281, hrt := by decide, hc1 := Block78592.hc11001911, hpExp := Block78592.hpExp1001911, ht := by decide },
  { original := ⟨78618, by norm_num⟩, p := 1001933, hp := Block78592.hp1001933, r := 329432, t := 429437, hrt := by decide, hc1 := Block78592.hc11001933, hpExp := Block78592.hpExp1001933, ht := by decide },
  { original := ⟨78619, by norm_num⟩, p := 1001933, hp := Block78592.hp1001933, r := 722374, t := 494287, hrt := by decide, hc1 := Block78592.hc11001933, hpExp := Block78592.hpExp1001933, ht := by decide },
  { original := ⟨78620, by norm_num⟩, p := 1001933, hp := Block78592.hp1001933, r := 998047, t := 78209, hrt := by decide, hc1 := Block78592.hc11001933, hpExp := Block78592.hpExp1001933, ht := by decide },
  { original := ⟨78621, by norm_num⟩, p := 1001947, hp := Block78592.hp1001947, r := 129364, t := 3871, hrt := by decide, hc1 := Block78592.hc11001947, hpExp := Block78592.hpExp1001947, ht := by decide },
  { original := ⟨78622, by norm_num⟩, p := 1001953, hp := Block78592.hp1001953, r := 568320, t := 1732, hrt := by decide, hc1 := Block78592.hc11001953, hpExp := Block78592.hpExp1001953, ht := by decide },
  { original := ⟨78623, by norm_num⟩, p := 1001977, hp := Block78592.hp1001977, r := 4933, t := 277088, hrt := by decide, hc1 := Block78592.hc11001977, hpExp := Block78592.hpExp1001977, ht := by decide },
  { original := ⟨78624, by norm_num⟩, p := 1001983, hp := Block78592.hp1001983, r := 225840, t := 132618, hrt := by decide, hc1 := Block78592.hc11001983, hpExp := Block78592.hpExp1001983, ht := by decide },
  { original := ⟨78625, by norm_num⟩, p := 1001983, hp := Block78592.hp1001983, r := 407554, t := 814140, hrt := by decide, hc1 := Block78592.hc11001983, hpExp := Block78592.hpExp1001983, ht := by decide },
  { original := ⟨78626, by norm_num⟩, p := 1001983, hp := Block78592.hp1001983, r := 945869, t := 55225, hrt := by decide, hc1 := Block78592.hc11001983, hpExp := Block78592.hpExp1001983, ht := by decide },
  { original := ⟨78627, by norm_num⟩, p := 1001989, hp := Block78592.hp1001989, r := 293920, t := 423704, hrt := by decide, hc1 := Block78592.hc11001989, hpExp := Block78592.hpExp1001989, ht := by decide },
  { original := ⟨78628, by norm_num⟩, p := 1002017, hp := Block78592.hp1002017, r := 28900, t := 776015, hrt := by decide, hc1 := Block78592.hc11002017, hpExp := Block78592.hpExp1002017, ht := by decide },
  { original := ⟨78629, by norm_num⟩, p := 1002049, hp := Block78592.hp1002049, r := 212181, t := 361132, hrt := by decide, hc1 := Block78592.hc11002049, hpExp := Block78592.hpExp1002049, ht := by decide },
  { original := ⟨78630, by norm_num⟩, p := 1002061, hp := Block78592.hp1002061, r := 822218, t := 399853, hrt := by decide, hc1 := Block78592.hc11002061, hpExp := Block78592.hpExp1002061, ht := by decide },
  { original := ⟨78631, by norm_num⟩, p := 1002083, hp := Block78592.hp1002083, r := 105406, t := 921229, hrt := by decide, hc1 := Block78592.hc11002083, hpExp := Block78592.hpExp1002083, ht := by decide },
  { original := ⟨78632, by norm_num⟩, p := 1002091, hp := Block78592.hp1002091, r := 862871, t := 795667, hrt := by decide, hc1 := Block78592.hc11002091, hpExp := Block78592.hpExp1002091, ht := by decide },
  { original := ⟨78633, by norm_num⟩, p := 1002101, hp := Block78592.hp1002101, r := 798594, t := 904890, hrt := by decide, hc1 := Block78592.hc11002101, hpExp := Block78592.hpExp1002101, ht := by decide },
  { original := ⟨78634, by norm_num⟩, p := 1002109, hp := Block78592.hp1002109, r := 938922, t := 629134, hrt := by decide, hc1 := Block78592.hc11002109, hpExp := Block78592.hpExp1002109, ht := by decide },
  { original := ⟨78635, by norm_num⟩, p := 1002121, hp := Block78592.hp1002121, r := 276946, t := 413896, hrt := by decide, hc1 := Block78592.hc11002121, hpExp := Block78592.hpExp1002121, ht := by decide },
  { original := ⟨78636, by norm_num⟩, p := 1002151, hp := Block78592.hp1002151, r := 430035, t := 662287, hrt := by decide, hc1 := Block78592.hc11002151, hpExp := Block78592.hpExp1002151, ht := by decide },
  { original := ⟨78637, by norm_num⟩, p := 1002241, hp := Block78592.hp1002241, r := 101277, t := 663094, hrt := by decide, hc1 := Block78592.hc11002241, hpExp := Block78592.hpExp1002241, ht := by decide },
  { original := ⟨78638, by norm_num⟩, p := 1002257, hp := Block78592.hp1002257, r := 407156, t := 622647, hrt := by decide, hc1 := Block78592.hc11002257, hpExp := Block78592.hpExp1002257, ht := by decide },
  { original := ⟨78639, by norm_num⟩, p := 1002259, hp := Block78592.hp1002259, r := 391230, t := 922987, hrt := by decide, hc1 := Block78592.hc11002259, hpExp := Block78592.hpExp1002259, ht := by decide },
  { original := ⟨78640, by norm_num⟩, p := 1002263, hp := Block78592.hp1002263, r := 129042, t := 895472, hrt := by decide, hc1 := Block78592.hc11002263, hpExp := Block78592.hpExp1002263, ht := by decide },
  { original := ⟨78641, by norm_num⟩, p := 1002263, hp := Block78592.hp1002263, r := 163442, t := 409193, hrt := by decide, hc1 := Block78592.hc11002263, hpExp := Block78592.hpExp1002263, ht := by decide },
  { original := ⟨78642, by norm_num⟩, p := 1002263, hp := Block78592.hp1002263, r := 941425, t := 699861, hrt := by decide, hc1 := Block78592.hc11002263, hpExp := Block78592.hpExp1002263, ht := by decide },
  { original := ⟨78643, by norm_num⟩, p := 1002289, hp := Block78592.hp1002289, r := 318685, t := 191610, hrt := by decide, hc1 := Block78592.hc11002289, hpExp := Block78592.hpExp1002289, ht := by decide },
  { original := ⟨78644, by norm_num⟩, p := 1002299, hp := Block78592.hp1002299, r := 883404, t := 444238, hrt := by decide, hc1 := Block78592.hc11002299, hpExp := Block78592.hpExp1002299, ht := by decide },
  { original := ⟨78645, by norm_num⟩, p := 1002343, hp := Block78592.hp1002343, r := 530543, t := 32743, hrt := by decide, hc1 := Block78592.hc11002343, hpExp := Block78592.hpExp1002343, ht := by decide },
  { original := ⟨78646, by norm_num⟩, p := 1002359, hp := Block78592.hp1002359, r := 21295, t := 717540, hrt := by decide, hc1 := Block78592.hc11002359, hpExp := Block78592.hpExp1002359, ht := by decide },
  { original := ⟨78647, by norm_num⟩, p := 1002359, hp := Block78592.hp1002359, r := 810448, t := 741321, hrt := by decide, hc1 := Block78592.hc11002359, hpExp := Block78592.hpExp1002359, ht := by decide },
  { original := ⟨78648, by norm_num⟩, p := 1002359, hp := Block78592.hp1002359, r := 867983, t := 545857, hrt := by decide, hc1 := Block78592.hc11002359, hpExp := Block78592.hpExp1002359, ht := by decide },
  { original := ⟨78649, by norm_num⟩, p := 1002361, hp := Block78592.hp1002361, r := 469757, t := 366443, hrt := by decide, hc1 := Block78592.hc11002361, hpExp := Block78592.hpExp1002361, ht := by decide },
  { original := ⟨78650, by norm_num⟩, p := 1002377, hp := Block78592.hp1002377, r := 581655, t := 500161, hrt := by decide, hc1 := Block78592.hc11002377, hpExp := Block78592.hpExp1002377, ht := by decide },
  { original := ⟨78651, by norm_num⟩, p := 1002377, hp := Block78592.hp1002377, r := 593464, t := 968818, hrt := by decide, hc1 := Block78592.hc11002377, hpExp := Block78592.hpExp1002377, ht := by decide },
  { original := ⟨78652, by norm_num⟩, p := 1002377, hp := Block78592.hp1002377, r := 873170, t := 535775, hrt := by decide, hc1 := Block78592.hc11002377, hpExp := Block78592.hpExp1002377, ht := by decide },
  { original := ⟨78653, by norm_num⟩, p := 1002403, hp := Block78592.hp1002403, r := 464070, t := 398893, hrt := by decide, hc1 := Block78592.hc11002403, hpExp := Block78592.hpExp1002403, ht := by decide },
  { original := ⟨78654, by norm_num⟩, p := 1002451, hp := Block78592.hp1002451, r := 689599, t := 541681, hrt := by decide, hc1 := Block78592.hc11002451, hpExp := Block78592.hpExp1002451, ht := by decide },
  { original := ⟨78655, by norm_num⟩, p := 1002467, hp := Block78592.hp1002467, r := 891442, t := 821110, hrt := by decide, hc1 := Block78592.hc11002467, hpExp := Block78592.hpExp1002467, ht := by decide },
  { original := ⟨78656, by norm_num⟩, p := 1002493, hp := Block78592.hp1002493, r := 289502, t := 48595, hrt := by decide, hc1 := Block78592.hc11002493, hpExp := Block78592.hpExp1002493, ht := by decide },
  { original := ⟨78657, by norm_num⟩, p := 1002503, hp := Block78592.hp1002503, r := 811392, t := 950949, hrt := by decide, hc1 := Block78592.hc11002503, hpExp := Block78592.hpExp1002503, ht := by decide },
  { original := ⟨78658, by norm_num⟩, p := 1002511, hp := Block78592.hp1002511, r := 25554, t := 367445, hrt := by decide, hc1 := Block78592.hc11002511, hpExp := Block78592.hpExp1002511, ht := by decide },
  { original := ⟨78659, by norm_num⟩, p := 1002517, hp := Block78592.hp1002517, r := 343119, t := 80286, hrt := by decide, hc1 := Block78592.hc11002517, hpExp := Block78592.hpExp1002517, ht := by decide },
  { original := ⟨78660, by norm_num⟩, p := 1002569, hp := Block78592.hp1002569, r := 303615, t := 607444, hrt := by decide, hc1 := Block78592.hc11002569, hpExp := Block78592.hpExp1002569, ht := by decide },
  { original := ⟨78661, by norm_num⟩, p := 1002583, hp := Block78592.hp1002583, r := 330102, t := 709639, hrt := by decide, hc1 := Block78592.hc11002583, hpExp := Block78592.hpExp1002583, ht := by decide },
  { original := ⟨78662, by norm_num⟩, p := 1002583, hp := Block78592.hp1002583, r := 455153, t := 3003, hrt := by decide, hc1 := Block78592.hc11002583, hpExp := Block78592.hpExp1002583, ht := by decide },
  { original := ⟨78663, by norm_num⟩, p := 1002583, hp := Block78592.hp1002583, r := 938276, t := 289941, hrt := by decide, hc1 := Block78592.hc11002583, hpExp := Block78592.hpExp1002583, ht := by decide },
  { original := ⟨78664, by norm_num⟩, p := 1002619, hp := Block78592.hp1002619, r := 500536, t := 835024, hrt := by decide, hc1 := Block78592.hc11002619, hpExp := Block78592.hpExp1002619, ht := by decide },
  { original := ⟨78665, by norm_num⟩, p := 1002679, hp := Block78592.hp1002679, r := 688574, t := 965351, hrt := by decide, hc1 := Block78592.hc11002679, hpExp := Block78592.hpExp1002679, ht := by decide },
  { original := ⟨78666, by norm_num⟩, p := 1002719, hp := Block78592.hp1002719, r := 659039, t := 186058, hrt := by decide, hc1 := Block78592.hc11002719, hpExp := Block78592.hpExp1002719, ht := by decide },
  { original := ⟨78667, by norm_num⟩, p := 1002721, hp := Block78592.hp1002721, r := 829119, t := 329852, hrt := by decide, hc1 := Block78592.hc11002721, hpExp := Block78592.hpExp1002721, ht := by decide },
  { original := ⟨78668, by norm_num⟩, p := 1002769, hp := Block78592.hp1002769, r := 286098, t := 997198, hrt := by decide, hc1 := Block78592.hc11002769, hpExp := Block78592.hpExp1002769, ht := by decide },
  { original := ⟨78669, by norm_num⟩, p := 1002787, hp := Block78592.hp1002787, r := 257624, t := 620251, hrt := by decide, hc1 := Block78592.hc11002787, hpExp := Block78592.hpExp1002787, ht := by decide },
  { original := ⟨78670, by norm_num⟩, p := 1002787, hp := Block78592.hp1002787, r := 461962, t := 79019, hrt := by decide, hc1 := Block78592.hc11002787, hpExp := Block78592.hpExp1002787, ht := by decide },
  { original := ⟨78671, by norm_num⟩, p := 1002787, hp := Block78592.hp1002787, r := 795067, t := 303517, hrt := by decide, hc1 := Block78592.hc11002787, hpExp := Block78592.hpExp1002787, ht := by decide },
  { original := ⟨78672, by norm_num⟩, p := 1002797, hp := Block78592.hp1002797, r := 655566, t := 409043, hrt := by decide, hc1 := Block78592.hc11002797, hpExp := Block78592.hpExp1002797, ht := by decide },
  { original := ⟨78673, by norm_num⟩, p := 1002851, hp := Block78592.hp1002851, r := 474567, t := 311700, hrt := by decide, hc1 := Block78592.hc11002851, hpExp := Block78592.hpExp1002851, ht := by decide },
  { original := ⟨78674, by norm_num⟩, p := 1002853, hp := Block78592.hp1002853, r := 293698, t := 610793, hrt := by decide, hc1 := Block78592.hc11002853, hpExp := Block78592.hpExp1002853, ht := by decide },
  { original := ⟨78675, by norm_num⟩, p := 1002857, hp := Block78592.hp1002857, r := 478999, t := 19202, hrt := by decide, hc1 := Block78592.hc11002857, hpExp := Block78592.hpExp1002857, ht := by decide },
  { original := ⟨78676, by norm_num⟩, p := 1002863, hp := Block78592.hp1002863, r := 690009, t := 77519, hrt := by decide, hc1 := Block78592.hc11002863, hpExp := Block78592.hpExp1002863, ht := by decide },
  { original := ⟨78677, by norm_num⟩, p := 1002863, hp := Block78592.hp1002863, r := 825208, t := 754061, hrt := by decide, hc1 := Block78592.hc11002863, hpExp := Block78592.hpExp1002863, ht := by decide },
  { original := ⟨78678, by norm_num⟩, p := 1002863, hp := Block78592.hp1002863, r := 874881, t := 171283, hrt := by decide, hc1 := Block78592.hc11002863, hpExp := Block78592.hpExp1002863, ht := by decide },
  { original := ⟨78679, by norm_num⟩, p := 1002871, hp := Block78592.hp1002871, r := 283039, t := 603218, hrt := by decide, hc1 := Block78592.hc11002871, hpExp := Block78592.hpExp1002871, ht := by decide },
  { original := ⟨78680, by norm_num⟩, p := 1002871, hp := Block78592.hp1002871, r := 584813, t := 845995, hrt := by decide, hc1 := Block78592.hc11002871, hpExp := Block78592.hpExp1002871, ht := by decide },
  { original := ⟨78681, by norm_num⟩, p := 1002871, hp := Block78592.hp1002871, r := 839705, t := 556529, hrt := by decide, hc1 := Block78592.hc11002871, hpExp := Block78592.hpExp1002871, ht := by decide },
  { original := ⟨78682, by norm_num⟩, p := 1002893, hp := Block78592.hp1002893, r := 758271, t := 884834, hrt := by decide, hc1 := Block78592.hc11002893, hpExp := Block78592.hpExp1002893, ht := by decide },
  { original := ⟨78683, by norm_num⟩, p := 1002899, hp := Block78592.hp1002899, r := 856259, t := 633858, hrt := by decide, hc1 := Block78592.hc11002899, hpExp := Block78592.hpExp1002899, ht := by decide },
  { original := ⟨78684, by norm_num⟩, p := 1002917, hp := Block78592.hp1002917, r := 364869, t := 584606, hrt := by decide, hc1 := Block78592.hc11002917, hpExp := Block78592.hpExp1002917, ht := by decide },
  { original := ⟨78685, by norm_num⟩, p := 1002929, hp := Block78592.hp1002929, r := 759711, t := 942267, hrt := by decide, hc1 := Block78592.hc11002929, hpExp := Block78592.hpExp1002929, ht := by decide },
  { original := ⟨78686, by norm_num⟩, p := 1002931, hp := Block78592.hp1002931, r := 779443, t := 641300, hrt := by decide, hc1 := Block78592.hc11002931, hpExp := Block78592.hpExp1002931, ht := by decide },
  { original := ⟨78687, by norm_num⟩, p := 1002973, hp := Block78592.hp1002973, r := 201862, t := 325518, hrt := by decide, hc1 := Block78592.hc11002973, hpExp := Block78592.hpExp1002973, ht := by decide },
  { original := ⟨78688, by norm_num⟩, p := 1003003, hp := Block78592.hp1003003, r := 413650, t := 36886, hrt := by decide, hc1 := Block78592.hc11003003, hpExp := Block78592.hpExp1003003, ht := by decide },
  { original := ⟨78689, by norm_num⟩, p := 1003039, hp := Block78592.hp1003039, r := 338953, t := 714205, hrt := by decide, hc1 := Block78592.hc11003039, hpExp := Block78592.hpExp1003039, ht := by decide },
  { original := ⟨78690, by norm_num⟩, p := 1003091, hp := Block78592.hp1003091, r := 43691, t := 569641, hrt := by decide, hc1 := Block78592.hc11003091, hpExp := Block78592.hpExp1003091, ht := by decide },
  { original := ⟨78691, by norm_num⟩, p := 1003097, hp := Block78592.hp1003097, r := 50736, t := 875762, hrt := by decide, hc1 := Block78592.hc11003097, hpExp := Block78592.hpExp1003097, ht := by decide },
  { original := ⟨78692, by norm_num⟩, p := 1003109, hp := Block78592.hp1003109, r := 868229, t := 158733, hrt := by decide, hc1 := Block78592.hc11003109, hpExp := Block78592.hpExp1003109, ht := by decide },
  { original := ⟨78693, by norm_num⟩, p := 1003141, hp := Block78592.hp1003141, r := 975554, t := 291117, hrt := by decide, hc1 := Block78592.hc11003141, hpExp := Block78592.hpExp1003141, ht := by decide },
  { original := ⟨78694, by norm_num⟩, p := 1003199, hp := Block78592.hp1003199, r := 448617, t := 12415, hrt := by decide, hc1 := Block78592.hc11003199, hpExp := Block78592.hpExp1003199, ht := by decide },
  { original := ⟨78695, by norm_num⟩, p := 1003201, hp := Block78592.hp1003201, r := 684239, t := 345024, hrt := by decide, hc1 := Block78592.hc11003201, hpExp := Block78592.hpExp1003201, ht := by decide },
  { original := ⟨78696, by norm_num⟩, p := 1003201, hp := Block78592.hp1003201, r := 858222, t := 926835, hrt := by decide, hc1 := Block78592.hc11003201, hpExp := Block78592.hpExp1003201, ht := by decide },
  { original := ⟨78697, by norm_num⟩, p := 1003201, hp := Block78592.hp1003201, r := 927983, t := 734543, hrt := by decide, hc1 := Block78592.hc11003201, hpExp := Block78592.hpExp1003201, ht := by decide },
  { original := ⟨78698, by norm_num⟩, p := 1003241, hp := Block78592.hp1003241, r := 181417, t := 266746, hrt := by decide, hc1 := Block78592.hc11003241, hpExp := Block78592.hpExp1003241, ht := by decide },
  { original := ⟨78699, by norm_num⟩, p := 1003259, hp := Block78592.hp1003259, r := 367520, t := 425915, hrt := by decide, hc1 := Block78592.hc11003259, hpExp := Block78592.hpExp1003259, ht := by decide },
  { original := ⟨78700, by norm_num⟩, p := 1003259, hp := Block78592.hp1003259, r := 458825, t := 572547, hrt := by decide, hc1 := Block78592.hc11003259, hpExp := Block78592.hpExp1003259, ht := by decide },
  { original := ⟨78701, by norm_num⟩, p := 1003259, hp := Block78592.hp1003259, r := 984593, t := 4797, hrt := by decide, hc1 := Block78592.hc11003259, hpExp := Block78592.hpExp1003259, ht := by decide },
  { original := ⟨78702, by norm_num⟩, p := 1003273, hp := Block78592.hp1003273, r := 84785, t := 87385, hrt := by decide, hc1 := Block78592.hc11003273, hpExp := Block78592.hpExp1003273, ht := by decide },
  { original := ⟨78703, by norm_num⟩, p := 1003273, hp := Block78592.hp1003273, r := 539509, t := 541302, hrt := by decide, hc1 := Block78592.hc11003273, hpExp := Block78592.hpExp1003273, ht := by decide },
  { original := ⟨78704, by norm_num⟩, p := 1003273, hp := Block78592.hp1003273, r := 559376, t := 374586, hrt := by decide, hc1 := Block78592.hc11003273, hpExp := Block78592.hpExp1003273, ht := by decide },
  { original := ⟨78705, by norm_num⟩, p := 1003279, hp := Block78592.hp1003279, r := 109187, t := 783361, hrt := by decide, hc1 := Block78592.hc11003279, hpExp := Block78592.hpExp1003279, ht := by decide },
  { original := ⟨78706, by norm_num⟩, p := 1003279, hp := Block78592.hp1003279, r := 923577, t := 413827, hrt := by decide, hc1 := Block78592.hc11003279, hpExp := Block78592.hpExp1003279, ht := by decide },
  { original := ⟨78707, by norm_num⟩, p := 1003279, hp := Block78592.hp1003279, r := 972888, t := 809370, hrt := by decide, hc1 := Block78592.hc11003279, hpExp := Block78592.hpExp1003279, ht := by decide },
  { original := ⟨78708, by norm_num⟩, p := 1003291, hp := Block78592.hp1003291, r := 894740, t := 775013, hrt := by decide, hc1 := Block78592.hc11003291, hpExp := Block78592.hpExp1003291, ht := by decide },
  { original := ⟨78709, by norm_num⟩, p := 1003349, hp := Block78592.hp1003349, r := 157298, t := 903997, hrt := by decide, hc1 := Block78592.hc11003349, hpExp := Block78592.hpExp1003349, ht := by decide },
  { original := ⟨78710, by norm_num⟩, p := 1003351, hp := Block78592.hp1003351, r := 453654, t := 605877, hrt := by decide, hc1 := Block78592.hc11003351, hpExp := Block78592.hpExp1003351, ht := by decide },
  { original := ⟨78711, by norm_num⟩, p := 1003367, hp := Block78592.hp1003367, r := 106873, t := 873161, hrt := by decide, hc1 := Block78592.hc11003367, hpExp := Block78592.hpExp1003367, ht := by decide },
  { original := ⟨78712, by norm_num⟩, p := 1003367, hp := Block78592.hp1003367, r := 532177, t := 795421, hrt := by decide, hc1 := Block78592.hc11003367, hpExp := Block78592.hpExp1003367, ht := by decide },
  { original := ⟨78713, by norm_num⟩, p := 1003367, hp := Block78592.hp1003367, r := 696579, t := 338152, hrt := by decide, hc1 := Block78592.hc11003367, hpExp := Block78592.hpExp1003367, ht := by decide },
  { original := ⟨78714, by norm_num⟩, p := 1003369, hp := Block78592.hp1003369, r := 343327, t := 432161, hrt := by decide, hc1 := Block78592.hc11003369, hpExp := Block78592.hpExp1003369, ht := by decide },
  { original := ⟨78715, by norm_num⟩, p := 1003381, hp := Block78592.hp1003381, r := 700688, t := 272985, hrt := by decide, hc1 := Block78592.hc11003381, hpExp := Block78592.hpExp1003381, ht := by decide },
  { original := ⟨78716, by norm_num⟩, p := 1003411, hp := Block78592.hp1003411, r := 695593, t := 468846, hrt := by decide, hc1 := Block78592.hc11003411, hpExp := Block78592.hpExp1003411, ht := by decide },
  { original := ⟨78717, by norm_num⟩, p := 1003433, hp := Block78592.hp1003433, r := 476931, t := 66378, hrt := by decide, hc1 := Block78592.hc11003433, hpExp := Block78592.hpExp1003433, ht := by decide },
  { original := ⟨78718, by norm_num⟩, p := 1003463, hp := Block78592.hp1003463, r := 602697, t := 207331, hrt := by decide, hc1 := Block78592.hc11003463, hpExp := Block78592.hpExp1003463, ht := by decide },
  { original := ⟨78719, by norm_num⟩, p := 1003469, hp := Block78592.hp1003469, r := 78912, t := 94911, hrt := by decide, hc1 := Block78592.hc11003469, hpExp := Block78592.hpExp1003469, ht := by decide },
  { original := ⟨78720, by norm_num⟩, p := 1003507, hp := Block78592.hp1003507, r := 504134, t := 415242, hrt := by decide, hc1 := Block78592.hc11003507, hpExp := Block78592.hpExp1003507, ht := by decide },
  { original := ⟨78721, by norm_num⟩, p := 1003543, hp := Block78592.hp1003543, r := 262059, t := 729626, hrt := by decide, hc1 := Block78592.hc11003543, hpExp := Block78592.hpExp1003543, ht := by decide },
  { original := ⟨78722, by norm_num⟩, p := 1003543, hp := Block78592.hp1003543, r := 916608, t := 884472, hrt := by decide, hc1 := Block78592.hc11003543, hpExp := Block78592.hpExp1003543, ht := by decide },
  { original := ⟨78723, by norm_num⟩, p := 1003543, hp := Block78592.hp1003543, r := 927505, t := 392988, hrt := by decide, hc1 := Block78592.hc11003543, hpExp := Block78592.hpExp1003543, ht := by decide },
  { original := ⟨78724, by norm_num⟩, p := 1003589, hp := Block78592.hp1003589, r := 315305, t := 368596, hrt := by decide, hc1 := Block78592.hc11003589, hpExp := Block78592.hpExp1003589, ht := by decide },
  { original := ⟨78725, by norm_num⟩, p := 1003619, hp := Block78592.hp1003619, r := 295406, t := 427304, hrt := by decide, hc1 := Block78592.hc11003619, hpExp := Block78592.hpExp1003619, ht := by decide },
  { original := ⟨78726, by norm_num⟩, p := 1003627, hp := Block78592.hp1003627, r := 215488, t := 583632, hrt := by decide, hc1 := Block78592.hc11003627, hpExp := Block78592.hpExp1003627, ht := by decide },
  { original := ⟨78727, by norm_num⟩, p := 1003627, hp := Block78592.hp1003627, r := 329491, t := 776725, hrt := by decide, hc1 := Block78592.hc11003627, hpExp := Block78592.hpExp1003627, ht := by decide },
  { original := ⟨78728, by norm_num⟩, p := 1003627, hp := Block78592.hp1003627, r := 491874, t := 646897, hrt := by decide, hc1 := Block78592.hc11003627, hpExp := Block78592.hpExp1003627, ht := by decide },
  { original := ⟨78729, by norm_num⟩, p := 1003631, hp := Block78592.hp1003631, r := 47462, t := 275356, hrt := by decide, hc1 := Block78592.hc11003631, hpExp := Block78592.hpExp1003631, ht := by decide },
  { original := ⟨78730, by norm_num⟩, p := 1003631, hp := Block78592.hp1003631, r := 520467, t := 778111, hrt := by decide, hc1 := Block78592.hc11003631, hpExp := Block78592.hpExp1003631, ht := by decide },
  { original := ⟨78731, by norm_num⟩, p := 1003631, hp := Block78592.hp1003631, r := 543721, t := 953795, hrt := by decide, hc1 := Block78592.hc11003631, hpExp := Block78592.hpExp1003631, ht := by decide },
  { original := ⟨78732, by norm_num⟩, p := 1003679, hp := Block78592.hp1003679, r := 38400, t := 255097, hrt := by decide, hc1 := Block78592.hc11003679, hpExp := Block78592.hpExp1003679, ht := by decide },
  { original := ⟨78733, by norm_num⟩, p := 1003693, hp := Block78592.hp1003693, r := 601788, t := 371526, hrt := by decide, hc1 := Block78592.hc11003693, hpExp := Block78592.hpExp1003693, ht := by decide },
  { original := ⟨78734, by norm_num⟩, p := 1003711, hp := Block78592.hp1003711, r := 575580, t := 432426, hrt := by decide, hc1 := Block78592.hc11003711, hpExp := Block78592.hpExp1003711, ht := by decide },
  { original := ⟨78735, by norm_num⟩, p := 1003729, hp := Block78592.hp1003729, r := 164734, t := 637492, hrt := by decide, hc1 := Block78592.hc11003729, hpExp := Block78592.hpExp1003729, ht := by decide },
  { original := ⟨78736, by norm_num⟩, p := 1003729, hp := Block78592.hp1003729, r := 594677, t := 372646, hrt := by decide, hc1 := Block78592.hc11003729, hpExp := Block78592.hpExp1003729, ht := by decide },
  { original := ⟨78737, by norm_num⟩, p := 1003729, hp := Block78592.hp1003729, r := 777574, t := 997320, hrt := by decide, hc1 := Block78592.hc11003729, hpExp := Block78592.hpExp1003729, ht := by decide },
  { original := ⟨78738, by norm_num⟩, p := 1003741, hp := Block78592.hp1003741, r := 768752, t := 292900, hrt := by decide, hc1 := Block78592.hc11003741, hpExp := Block78592.hpExp1003741, ht := by decide },
  { original := ⟨78739, by norm_num⟩, p := 1003747, hp := Block78592.hp1003747, r := 611288, t := 917826, hrt := by decide, hc1 := Block78592.hc11003747, hpExp := Block78592.hpExp1003747, ht := by decide },
  { original := ⟨78740, by norm_num⟩, p := 1003753, hp := Block78592.hp1003753, r := 785748, t := 624164, hrt := by decide, hc1 := Block78592.hc11003753, hpExp := Block78592.hpExp1003753, ht := by decide },
  { original := ⟨78741, by norm_num⟩, p := 1003757, hp := Block78592.hp1003757, r := 23580, t := 483820, hrt := by decide, hc1 := Block78592.hc11003757, hpExp := Block78592.hpExp1003757, ht := by decide },
  { original := ⟨78742, by norm_num⟩, p := 1003757, hp := Block78592.hp1003757, r := 578723, t := 681382, hrt := by decide, hc1 := Block78592.hc11003757, hpExp := Block78592.hpExp1003757, ht := by decide },
  { original := ⟨78743, by norm_num⟩, p := 1003757, hp := Block78592.hp1003757, r := 706192, t := 842312, hrt := by decide, hc1 := Block78592.hc11003757, hpExp := Block78592.hpExp1003757, ht := by decide },
  { original := ⟨78744, by norm_num⟩, p := 1003771, hp := Block78592.hp1003771, r := 45638, t := 700474, hrt := by decide, hc1 := Block78592.hc11003771, hpExp := Block78592.hpExp1003771, ht := by decide },
  { original := ⟨78745, by norm_num⟩, p := 1003817, hp := Block78592.hp1003817, r := 91074, t := 370626, hrt := by decide, hc1 := Block78592.hc11003817, hpExp := Block78592.hpExp1003817, ht := by decide },
  { original := ⟨78746, by norm_num⟩, p := 1003819, hp := Block78592.hp1003819, r := 374618, t := 828353, hrt := by decide, hc1 := Block78592.hc11003819, hpExp := Block78592.hpExp1003819, ht := by decide },
  { original := ⟨78747, by norm_num⟩, p := 1003879, hp := Block78592.hp1003879, r := 80299, t := 593025, hrt := by decide, hc1 := Block78592.hc11003879, hpExp := Block78592.hpExp1003879, ht := by decide },
  { original := ⟨78748, by norm_num⟩, p := 1003879, hp := Block78592.hp1003879, r := 496557, t := 337617, hrt := by decide, hc1 := Block78592.hc11003879, hpExp := Block78592.hpExp1003879, ht := by decide },
  { original := ⟨78749, by norm_num⟩, p := 1003879, hp := Block78592.hp1003879, r := 710317, t := 73237, hrt := by decide, hc1 := Block78592.hc11003879, hpExp := Block78592.hpExp1003879, ht := by decide },
  { original := ⟨78750, by norm_num⟩, p := 1003889, hp := Block78592.hp1003889, r := 668447, t := 240420, hrt := by decide, hc1 := Block78592.hc11003889, hpExp := Block78592.hpExp1003889, ht := by decide },
  { original := ⟨78751, by norm_num⟩, p := 1003897, hp := Block78592.hp1003897, r := 502944, t := 970438, hrt := by decide, hc1 := Block78592.hc11003897, hpExp := Block78592.hpExp1003897, ht := by decide },
  { original := ⟨78752, by norm_num⟩, p := 1003913, hp := Block78592.hp1003913, r := 788434, t := 824196, hrt := by decide, hc1 := Block78592.hc11003913, hpExp := Block78592.hpExp1003913, ht := by decide },
  { original := ⟨78753, by norm_num⟩, p := 1003931, hp := Block78592.hp1003931, r := 250273, t := 22170, hrt := by decide, hc1 := Block78592.hc11003931, hpExp := Block78592.hpExp1003931, ht := by decide },
  { original := ⟨78754, by norm_num⟩, p := 1003943, hp := Block78592.hp1003943, r := 822762, t := 311638, hrt := by decide, hc1 := Block78592.hc11003943, hpExp := Block78592.hpExp1003943, ht := by decide },
  { original := ⟨78755, by norm_num⟩, p := 1003963, hp := Block78592.hp1003963, r := 674217, t := 889344, hrt := by decide, hc1 := Block78592.hc11003963, hpExp := Block78592.hpExp1003963, ht := by decide },
  { original := ⟨78756, by norm_num⟩, p := 1003963, hp := Block78592.hp1003963, r := 721370, t := 347583, hrt := by decide, hc1 := Block78592.hc11003963, hpExp := Block78592.hpExp1003963, ht := by decide },
  { original := ⟨78757, by norm_num⟩, p := 1003963, hp := Block78592.hp1003963, r := 925660, t := 770999, hrt := by decide, hc1 := Block78592.hc11003963, hpExp := Block78592.hpExp1003963, ht := by decide },
  { original := ⟨78758, by norm_num⟩, p := 1004027, hp := Block78592.hp1004027, r := 171284, t := 419459, hrt := by decide, hc1 := Block78592.hc11004027, hpExp := Block78592.hpExp1004027, ht := by decide },
  { original := ⟨78759, by norm_num⟩, p := 1004027, hp := Block78592.hp1004027, r := 272579, t := 599781, hrt := by decide, hc1 := Block78592.hc11004027, hpExp := Block78592.hpExp1004027, ht := by decide },
  { original := ⟨78760, by norm_num⟩, p := 1004027, hp := Block78592.hp1004027, r := 748195, t := 988814, hrt := by decide, hc1 := Block78592.hc11004027, hpExp := Block78592.hpExp1004027, ht := by decide },
  { original := ⟨78761, by norm_num⟩, p := 1004063, hp := Block78592.hp1004063, r := 609064, t := 212381, hrt := by decide, hc1 := Block78592.hc11004063, hpExp := Block78592.hpExp1004063, ht := by decide },
  { original := ⟨78762, by norm_num⟩, p := 1004119, hp := Block78592.hp1004119, r := 696497, t := 296729, hrt := by decide, hc1 := Block78592.hc11004119, hpExp := Block78592.hpExp1004119, ht := by decide },
  { original := ⟨78763, by norm_num⟩, p := 1004137, hp := Block78592.hp1004137, r := 958182, t := 532473, hrt := by decide, hc1 := Block78592.hc11004137, hpExp := Block78592.hpExp1004137, ht := by decide },
  { original := ⟨78764, by norm_num⟩, p := 1004141, hp := Block78592.hp1004141, r := 334219, t := 803901, hrt := by decide, hc1 := Block78592.hc11004141, hpExp := Block78592.hpExp1004141, ht := by decide },
  { original := ⟨78765, by norm_num⟩, p := 1004209, hp := Block78592.hp1004209, r := 345539, t := 261400, hrt := by decide, hc1 := Block78592.hc11004209, hpExp := Block78592.hpExp1004209, ht := by decide },
  { original := ⟨78766, by norm_num⟩, p := 1004233, hp := Block78592.hp1004233, r := 22785, t := 822536, hrt := by decide, hc1 := Block78592.hc11004233, hpExp := Block78592.hpExp1004233, ht := by decide },
  { original := ⟨78767, by norm_num⟩, p := 1004279, hp := Block78592.hp1004279, r := 571846, t := 31599, hrt := by decide, hc1 := Block78592.hc11004279, hpExp := Block78592.hpExp1004279, ht := by decide },
  { original := ⟨78768, by norm_num⟩, p := 1004287, hp := Block78592.hp1004287, r := 211081, t := 798802, hrt := by decide, hc1 := Block78592.hc11004287, hpExp := Block78592.hpExp1004287, ht := by decide },
  { original := ⟨78769, by norm_num⟩, p := 1004287, hp := Block78592.hp1004287, r := 269209, t := 809374, hrt := by decide, hc1 := Block78592.hc11004287, hpExp := Block78592.hpExp1004287, ht := by decide },
  { original := ⟨78770, by norm_num⟩, p := 1004287, hp := Block78592.hp1004287, r := 509026, t := 400398, hrt := by decide, hc1 := Block78592.hc11004287, hpExp := Block78592.hpExp1004287, ht := by decide },
  { original := ⟨78771, by norm_num⟩, p := 1004293, hp := Block78592.hp1004293, r := 865053, t := 660610, hrt := by decide, hc1 := Block78592.hc11004293, hpExp := Block78592.hpExp1004293, ht := by decide },
  { original := ⟨78772, by norm_num⟩, p := 1004303, hp := Block78592.hp1004303, r := 498702, t := 279862, hrt := by decide, hc1 := Block78592.hc11004303, hpExp := Block78592.hpExp1004303, ht := by decide },
  { original := ⟨78773, by norm_num⟩, p := 1004317, hp := Block78592.hp1004317, r := 685119, t := 242488, hrt := by decide, hc1 := Block78592.hc11004317, hpExp := Block78592.hpExp1004317, ht := by decide },
  { original := ⟨78774, by norm_num⟩, p := 1004323, hp := Block78592.hp1004323, r := 199501, t := 809195, hrt := by decide, hc1 := Block78592.hc11004323, hpExp := Block78592.hpExp1004323, ht := by decide },
  { original := ⟨78775, by norm_num⟩, p := 1004323, hp := Block78592.hp1004323, r := 878555, t := 782044, hrt := by decide, hc1 := Block78592.hc11004323, hpExp := Block78592.hpExp1004323, ht := by decide },
  { original := ⟨78776, by norm_num⟩, p := 1004323, hp := Block78592.hp1004323, r := 981995, t := 417407, hrt := by decide, hc1 := Block78592.hc11004323, hpExp := Block78592.hpExp1004323, ht := by decide },
  { original := ⟨78777, by norm_num⟩, p := 1004363, hp := Block78592.hp1004363, r := 274070, t := 470899, hrt := by decide, hc1 := Block78592.hc11004363, hpExp := Block78592.hpExp1004363, ht := by decide },
  { original := ⟨78778, by norm_num⟩, p := 1004363, hp := Block78592.hp1004363, r := 516809, t := 999660, hrt := by decide, hc1 := Block78592.hc11004363, hpExp := Block78592.hpExp1004363, ht := by decide },
  { original := ⟨78779, by norm_num⟩, p := 1004363, hp := Block78592.hp1004363, r := 923787, t := 538167, hrt := by decide, hc1 := Block78592.hc11004363, hpExp := Block78592.hpExp1004363, ht := by decide },
  { original := ⟨78780, by norm_num⟩, p := 1004371, hp := Block78592.hp1004371, r := 242603, t := 441742, hrt := by decide, hc1 := Block78592.hc11004371, hpExp := Block78592.hpExp1004371, ht := by decide },
  { original := ⟨78781, by norm_num⟩, p := 1004371, hp := Block78592.hp1004371, r := 477113, t := 251752, hrt := by decide, hc1 := Block78592.hc11004371, hpExp := Block78592.hpExp1004371, ht := by decide },
  { original := ⟨78782, by norm_num⟩, p := 1004371, hp := Block78592.hp1004371, r := 952073, t := 310877, hrt := by decide, hc1 := Block78592.hc11004371, hpExp := Block78592.hpExp1004371, ht := by decide },
  { original := ⟨78783, by norm_num⟩, p := 1004401, hp := Block78592.hp1004401, r := 137815, t := 778202, hrt := by decide, hc1 := Block78592.hc11004401, hpExp := Block78592.hpExp1004401, ht := by decide },
  { original := ⟨78784, by norm_num⟩, p := 1004401, hp := Block78592.hp1004401, r := 611118, t := 203405, hrt := by decide, hc1 := Block78592.hc11004401, hpExp := Block78592.hpExp1004401, ht := by decide },
  { original := ⟨78785, by norm_num⟩, p := 1004401, hp := Block78592.hp1004401, r := 709144, t := 22794, hrt := by decide, hc1 := Block78592.hc11004401, hpExp := Block78592.hpExp1004401, ht := by decide },
  { original := ⟨78786, by norm_num⟩, p := 1004449, hp := Block78592.hp1004449, r := 891054, t := 569338, hrt := by decide, hc1 := Block78592.hc11004449, hpExp := Block78592.hpExp1004449, ht := by decide },
  { original := ⟨78787, by norm_num⟩, p := 1004461, hp := Block78592.hp1004461, r := 341708, t := 710809, hrt := by decide, hc1 := Block78592.hc11004461, hpExp := Block78592.hpExp1004461, ht := by decide },
  { original := ⟨78788, by norm_num⟩, p := 1004483, hp := Block78592.hp1004483, r := 848087, t := 47249, hrt := by decide, hc1 := Block78592.hc11004483, hpExp := Block78592.hpExp1004483, ht := by decide },
  { original := ⟨78789, by norm_num⟩, p := 1004527, hp := Block78592.hp1004527, r := 373841, t := 413013, hrt := by decide, hc1 := Block78592.hc11004527, hpExp := Block78592.hpExp1004527, ht := by decide },
  { original := ⟨78790, by norm_num⟩, p := 1004551, hp := Block78592.hp1004551, r := 646471, t := 87134, hrt := by decide, hc1 := Block78592.hc11004551, hpExp := Block78592.hpExp1004551, ht := by decide },
  { original := ⟨78791, by norm_num⟩, p := 1004651, hp := Block78592.hp1004651, r := 97366, t := 471093, hrt := by decide, hc1 := Block78592.hc11004651, hpExp := Block78592.hpExp1004651, ht := by decide },
  { original := ⟨78792, by norm_num⟩, p := 1004651, hp := Block78592.hp1004651, r := 227768, t := 742397, hrt := by decide, hc1 := Block78592.hc11004651, hpExp := Block78592.hpExp1004651, ht := by decide },
  { original := ⟨78793, by norm_num⟩, p := 1004651, hp := Block78592.hp1004651, r := 292272, t := 795812, hrt := by decide, hc1 := Block78592.hc11004651, hpExp := Block78592.hpExp1004651, ht := by decide },
  { original := ⟨78794, by norm_num⟩, p := 1004657, hp := Block78592.hp1004657, r := 649654, t := 287728, hrt := by decide, hc1 := Block78592.hc11004657, hpExp := Block78592.hpExp1004657, ht := by decide },
  { original := ⟨78795, by norm_num⟩, p := 1004671, hp := Block78592.hp1004671, r := 209131, t := 458298, hrt := by decide, hc1 := Block78592.hc11004671, hpExp := Block78592.hpExp1004671, ht := by decide },
  { original := ⟨78796, by norm_num⟩, p := 1004677, hp := Block78592.hp1004677, r := 925880, t := 966463, hrt := by decide, hc1 := Block78592.hc11004677, hpExp := Block78592.hpExp1004677, ht := by decide },
  { original := ⟨78797, by norm_num⟩, p := 1004687, hp := Block78592.hp1004687, r := 349152, t := 319071, hrt := by decide, hc1 := Block78592.hc11004687, hpExp := Block78592.hpExp1004687, ht := by decide },
  { original := ⟨78798, by norm_num⟩, p := 1004723, hp := Block78592.hp1004723, r := 512411, t := 88296, hrt := by decide, hc1 := Block78592.hc11004723, hpExp := Block78592.hpExp1004723, ht := by decide },
  { original := ⟨78799, by norm_num⟩, p := 1004737, hp := Block78592.hp1004737, r := 412273, t := 161640, hrt := by decide, hc1 := Block78592.hc11004737, hpExp := Block78592.hpExp1004737, ht := by decide },
  { original := ⟨78800, by norm_num⟩, p := 1004747, hp := Block78592.hp1004747, r := 956816, t := 372226, hrt := by decide, hc1 := Block78592.hc11004747, hpExp := Block78592.hpExp1004747, ht := by decide },
  { original := ⟨78801, by norm_num⟩, p := 1004749, hp := Block78592.hp1004749, r := 485211, t := 160092, hrt := by decide, hc1 := Block78592.hc11004749, hpExp := Block78592.hpExp1004749, ht := by decide },
  { original := ⟨78802, by norm_num⟩, p := 1004761, hp := Block78592.hp1004761, r := 90309, t := 846580, hrt := by decide, hc1 := Block78592.hc11004761, hpExp := Block78592.hpExp1004761, ht := by decide },
  { original := ⟨78803, by norm_num⟩, p := 1004761, hp := Block78592.hp1004761, r := 699566, t := 656982, hrt := by decide, hc1 := Block78592.hc11004761, hpExp := Block78592.hpExp1004761, ht := by decide },
  { original := ⟨78804, by norm_num⟩, p := 1004761, hp := Block78592.hp1004761, r := 993129, t := 505960, hrt := by decide, hc1 := Block78592.hc11004761, hpExp := Block78592.hpExp1004761, ht := by decide },
  { original := ⟨78805, by norm_num⟩, p := 1004873, hp := Block78592.hp1004873, r := 79534, t := 875678, hrt := by decide, hc1 := Block78592.hc11004873, hpExp := Block78592.hpExp1004873, ht := by decide },
  { original := ⟨78806, by norm_num⟩, p := 1004903, hp := Block78592.hp1004903, r := 332062, t := 12232, hrt := by decide, hc1 := Block78592.hc11004903, hpExp := Block78592.hpExp1004903, ht := by decide },
  { original := ⟨78807, by norm_num⟩, p := 1004903, hp := Block78592.hp1004903, r := 423373, t := 832413, hrt := by decide, hc1 := Block78592.hc11004903, hpExp := Block78592.hpExp1004903, ht := by decide },
  { original := ⟨78808, by norm_num⟩, p := 1004903, hp := Block78592.hp1004903, r := 900929, t := 160258, hrt := by decide, hc1 := Block78592.hc11004903, hpExp := Block78592.hpExp1004903, ht := by decide },
  { original := ⟨78809, by norm_num⟩, p := 1004911, hp := Block78592.hp1004911, r := 83509, t := 263395, hrt := by decide, hc1 := Block78592.hc11004911, hpExp := Block78592.hpExp1004911, ht := by decide },
  { original := ⟨78810, by norm_num⟩, p := 1004917, hp := Block78592.hp1004917, r := 31986, t := 368091, hrt := by decide, hc1 := Block78592.hc11004917, hpExp := Block78592.hpExp1004917, ht := by decide },
  { original := ⟨78811, by norm_num⟩, p := 1004977, hp := Block78592.hp1004977, r := 57644, t := 332493, hrt := by decide, hc1 := Block78592.hc11004977, hpExp := Block78592.hpExp1004977, ht := by decide },
  { original := ⟨78812, by norm_num⟩, p := 1004987, hp := Block78592.hp1004987, r := 982071, t := 646470, hrt := by decide, hc1 := Block78592.hc11004987, hpExp := Block78592.hpExp1004987, ht := by decide },
  { original := ⟨78813, by norm_num⟩, p := 1005013, hp := Block78592.hp1005013, r := 836160, t := 523751, hrt := by decide, hc1 := Block78592.hc11005013, hpExp := Block78592.hpExp1005013, ht := by decide },
  { original := ⟨78814, by norm_num⟩, p := 1005019, hp := Block78592.hp1005019, r := 293103, t := 298177, hrt := by decide, hc1 := Block78592.hc11005019, hpExp := Block78592.hpExp1005019, ht := by decide },
  { original := ⟨78815, by norm_num⟩, p := 1005019, hp := Block78592.hp1005019, r := 365221, t := 893944, hrt := by decide, hc1 := Block78592.hc11005019, hpExp := Block78592.hpExp1005019, ht := by decide },
  { original := ⟨78816, by norm_num⟩, p := 1005019, hp := Block78592.hp1005019, r := 914418, t := 817917, hrt := by decide, hc1 := Block78592.hc11005019, hpExp := Block78592.hpExp1005019, ht := by decide },
  { original := ⟨78817, by norm_num⟩, p := 1005041, hp := Block78592.hp1005041, r := 735670, t := 526702, hrt := by decide, hc1 := Block78592.hc11005041, hpExp := Block78592.hpExp1005041, ht := by decide },
  { original := ⟨78818, by norm_num⟩, p := 1005049, hp := Block78592.hp1005049, r := 227495, t := 534372, hrt := by decide, hc1 := Block78592.hc11005049, hpExp := Block78592.hpExp1005049, ht := by decide },
  { original := ⟨78819, by norm_num⟩, p := 1005049, hp := Block78592.hp1005049, r := 457444, t := 393680, hrt := by decide, hc1 := Block78592.hc11005049, hpExp := Block78592.hpExp1005049, ht := by decide },
  { original := ⟨78820, by norm_num⟩, p := 1005049, hp := Block78592.hp1005049, r := 961098, t := 76997, hrt := by decide, hc1 := Block78592.hc11005049, hpExp := Block78592.hpExp1005049, ht := by decide },
  { original := ⟨78821, by norm_num⟩, p := 1005071, hp := Block78592.hp1005071, r := 372782, t := 777910, hrt := by decide, hc1 := Block78592.hc11005071, hpExp := Block78592.hpExp1005071, ht := by decide },
  { original := ⟨78822, by norm_num⟩, p := 1005071, hp := Block78592.hp1005071, r := 665499, t := 781293, hrt := by decide, hc1 := Block78592.hc11005071, hpExp := Block78592.hpExp1005071, ht := by decide },
  { original := ⟨78823, by norm_num⟩, p := 1005071, hp := Block78592.hp1005071, r := 724223, t := 450939, hrt := by decide, hc1 := Block78592.hc11005071, hpExp := Block78592.hpExp1005071, ht := by decide },
  { original := ⟨78824, by norm_num⟩, p := 1005073, hp := Block78592.hp1005073, r := 685206, t := 574566, hrt := by decide, hc1 := Block78592.hc11005073, hpExp := Block78592.hpExp1005073, ht := by decide },
  { original := ⟨78825, by norm_num⟩, p := 1005079, hp := Block78592.hp1005079, r := 564675, t := 429271, hrt := by decide, hc1 := Block78592.hc11005079, hpExp := Block78592.hpExp1005079, ht := by decide },
  { original := ⟨78826, by norm_num⟩, p := 1005101, hp := Block78592.hp1005101, r := 514713, t := 886647, hrt := by decide, hc1 := Block78592.hc11005101, hpExp := Block78592.hpExp1005101, ht := by decide },
  { original := ⟨78827, by norm_num⟩, p := 1005107, hp := Block78592.hp1005107, r := 433184, t := 899356, hrt := by decide, hc1 := Block78592.hc11005107, hpExp := Block78592.hpExp1005107, ht := by decide },
  { original := ⟨78828, by norm_num⟩, p := 1005143, hp := Block78592.hp1005143, r := 552709, t := 875370, hrt := by decide, hc1 := Block78592.hc11005143, hpExp := Block78592.hpExp1005143, ht := by decide },
  { original := ⟨78829, by norm_num⟩, p := 1005187, hp := Block78592.hp1005187, r := 232617, t := 643921, hrt := by decide, hc1 := Block78592.hc11005187, hpExp := Block78592.hpExp1005187, ht := by decide },
  { original := ⟨78830, by norm_num⟩, p := 1005203, hp := Block78592.hp1005203, r := 14168, t := 831177, hrt := by decide, hc1 := Block78592.hc11005203, hpExp := Block78592.hpExp1005203, ht := by decide },
  { original := ⟨78831, by norm_num⟩, p := 1005209, hp := Block78592.hp1005209, r := 541506, t := 1931, hrt := by decide, hc1 := Block78592.hc11005209, hpExp := Block78592.hpExp1005209, ht := by decide },
  { original := ⟨78832, by norm_num⟩, p := 1005223, hp := Block78592.hp1005223, r := 217408, t := 900211, hrt := by decide, hc1 := Block78592.hc11005223, hpExp := Block78592.hpExp1005223, ht := by decide },
  { original := ⟨78833, by norm_num⟩, p := 1005239, hp := Block78592.hp1005239, r := 14428, t := 87094, hrt := by decide, hc1 := Block78592.hc11005239, hpExp := Block78592.hpExp1005239, ht := by decide },
  { original := ⟨78834, by norm_num⟩, p := 1005239, hp := Block78592.hp1005239, r := 373765, t := 743001, hrt := by decide, hc1 := Block78592.hc11005239, hpExp := Block78592.hpExp1005239, ht := by decide },
  { original := ⟨78835, by norm_num⟩, p := 1005239, hp := Block78592.hp1005239, r := 408554, t := 175144, hrt := by decide, hc1 := Block78592.hc11005239, hpExp := Block78592.hpExp1005239, ht := by decide },
  { original := ⟨78836, by norm_num⟩, p := 1005293, hp := Block78592.hp1005293, r := 89529, t := 65478, hrt := by decide, hc1 := Block78592.hc11005293, hpExp := Block78592.hpExp1005293, ht := by decide },
  { original := ⟨78837, by norm_num⟩, p := 1005313, hp := Block78592.hp1005313, r := 522046, t := 947592, hrt := by decide, hc1 := Block78592.hc11005313, hpExp := Block78592.hpExp1005313, ht := by decide },
  { original := ⟨78838, by norm_num⟩, p := 1005359, hp := Block78592.hp1005359, r := 785512, t := 218182, hrt := by decide, hc1 := Block78592.hc11005359, hpExp := Block78592.hpExp1005359, ht := by decide },
  { original := ⟨78839, by norm_num⟩, p := 1005371, hp := Block78592.hp1005371, r := 736518, t := 568560, hrt := by decide, hc1 := Block78592.hc11005371, hpExp := Block78592.hpExp1005371, ht := by decide },
  { original := ⟨78840, by norm_num⟩, p := 1005391, hp := Block78592.hp1005391, r := 992109, t := 671631, hrt := by decide, hc1 := Block78592.hc11005391, hpExp := Block78592.hpExp1005391, ht := by decide },
  { original := ⟨78841, by norm_num⟩, p := 1005409, hp := Block78592.hp1005409, r := 182847, t := 600483, hrt := by decide, hc1 := Block78592.hc11005409, hpExp := Block78592.hpExp1005409, ht := by decide },
  { original := ⟨78842, by norm_num⟩, p := 1005437, hp := Block78592.hp1005437, r := 853778, t := 984796, hrt := by decide, hc1 := Block78592.hc11005437, hpExp := Block78592.hpExp1005437, ht := by decide },
  { original := ⟨78843, by norm_num⟩, p := 1005439, hp := Block78592.hp1005439, r := 47456, t := 667736, hrt := by decide, hc1 := Block78592.hc11005439, hpExp := Block78592.hpExp1005439, ht := by decide },
  { original := ⟨78844, by norm_num⟩, p := 1005457, hp := Block78592.hp1005457, r := 570279, t := 895864, hrt := by decide, hc1 := Block78592.hc11005457, hpExp := Block78592.hpExp1005457, ht := by decide },
  { original := ⟨78845, by norm_num⟩, p := 1005481, hp := Block78592.hp1005481, r := 98946, t := 485771, hrt := by decide, hc1 := Block78592.hc11005481, hpExp := Block78592.hpExp1005481, ht := by decide },
  { original := ⟨78846, by norm_num⟩, p := 1005481, hp := Block78592.hp1005481, r := 245650, t := 185736, hrt := by decide, hc1 := Block78592.hc11005481, hpExp := Block78592.hpExp1005481, ht := by decide },
  { original := ⟨78847, by norm_num⟩, p := 1005481, hp := Block78592.hp1005481, r := 342344, t := 333974, hrt := by decide, hc1 := Block78592.hc11005481, hpExp := Block78592.hpExp1005481, ht := by decide },
  { original := ⟨78848, by norm_num⟩, p := 1005527, hp := Block78592.hp1005527, r := 74736, t := 988613, hrt := by decide, hc1 := Block78592.hc11005527, hpExp := Block78592.hpExp1005527, ht := by decide },
  { original := ⟨78849, by norm_num⟩, p := 1005527, hp := Block78592.hp1005527, r := 548102, t := 116432, hrt := by decide, hc1 := Block78592.hc11005527, hpExp := Block78592.hpExp1005527, ht := by decide },
  { original := ⟨78850, by norm_num⟩, p := 1005527, hp := Block78592.hp1005527, r := 855255, t := 906009, hrt := by decide, hc1 := Block78592.hc11005527, hpExp := Block78592.hpExp1005527, ht := by decide },
  { original := ⟨78851, by norm_num⟩, p := 1005541, hp := Block78592.hp1005541, r := 228125, t := 270957, hrt := by decide, hc1 := Block78592.hc11005541, hpExp := Block78592.hpExp1005541, ht := by decide },
  { original := ⟨78852, by norm_num⟩, p := 1005551, hp := Block78592.hp1005551, r := 132216, t := 357060, hrt := by decide, hc1 := Block78592.hc11005551, hpExp := Block78592.hpExp1005551, ht := by decide },
  { original := ⟨78853, by norm_num⟩, p := 1005593, hp := Block78592.hp1005593, r := 457212, t := 290983, hrt := by decide, hc1 := Block78592.hc11005593, hpExp := Block78592.hpExp1005593, ht := by decide },
  { original := ⟨78854, by norm_num⟩, p := 1005619, hp := Block78592.hp1005619, r := 14591, t := 252718, hrt := by decide, hc1 := Block78592.hc11005619, hpExp := Block78592.hpExp1005619, ht := by decide },
  { original := ⟨78855, by norm_num⟩, p := 1005619, hp := Block78592.hp1005619, r := 96320, t := 105654, hrt := by decide, hc1 := Block78592.hc11005619, hpExp := Block78592.hpExp1005619, ht := by decide },
  { original := ⟨78856, by norm_num⟩, p := 1005619, hp := Block78592.hp1005619, r := 331016, t := 647247, hrt := by decide, hc1 := Block78592.hc11005619, hpExp := Block78592.hpExp1005619, ht := by decide },
  { original := ⟨78857, by norm_num⟩, p := 1005637, hp := Block78592.hp1005637, r := 233848, t := 254645, hrt := by decide, hc1 := Block78592.hc11005637, hpExp := Block78592.hpExp1005637, ht := by decide },
  { original := ⟨78858, by norm_num⟩, p := 1005637, hp := Block78592.hp1005637, r := 693407, t := 974886, hrt := by decide, hc1 := Block78592.hc11005637, hpExp := Block78592.hpExp1005637, ht := by decide },
  { original := ⟨78859, by norm_num⟩, p := 1005637, hp := Block78592.hp1005637, r := 897152, t := 781743, hrt := by decide, hc1 := Block78592.hc11005637, hpExp := Block78592.hpExp1005637, ht := by decide },
  { original := ⟨78860, by norm_num⟩, p := 1005643, hp := Block78592.hp1005643, r := 724351, t := 149490, hrt := by decide, hc1 := Block78592.hc11005643, hpExp := Block78592.hpExp1005643, ht := by decide },
  { original := ⟨78861, by norm_num⟩, p := 1005647, hp := Block78592.hp1005647, r := 255179, t := 889737, hrt := by decide, hc1 := Block78592.hc11005647, hpExp := Block78592.hpExp1005647, ht := by decide },
  { original := ⟨78862, by norm_num⟩, p := 1005647, hp := Block78592.hp1005647, r := 571139, t := 288290, hrt := by decide, hc1 := Block78592.hc11005647, hpExp := Block78592.hpExp1005647, ht := by decide },
  { original := ⟨78863, by norm_num⟩, p := 1005647, hp := Block78592.hp1005647, r := 922603, t := 833267, hrt := by decide, hc1 := Block78592.hc11005647, hpExp := Block78592.hpExp1005647, ht := by decide },
  { original := ⟨78864, by norm_num⟩, p := 1005661, hp := Block78592.hp1005661, r := 306788, t := 847977, hrt := by decide, hc1 := Block78592.hc11005661, hpExp := Block78592.hpExp1005661, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime78592 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert78592 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert78592_original : CertSeq 78592 cert78592 := by intro i; fin_cases i <;> rfl

theorem cert78592_rawRoot (i : Fin 256) : rawEval (cert78592 i).p (cert78592 i).r = 0 := by
  exact cert_rawRoot (cert78592 i)

@[simp] theorem prime78592_absNorm (i : Fin 256) :
    (prime78592 i).asIdeal.absNorm = (cert78592 i).p := by
  simp [prime78592]

@[simp] theorem prime78592_inertiaDeg (i : Fin 256) :
    (prime78592 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime78592]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert78592_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert78592_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime78592_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime78592_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
