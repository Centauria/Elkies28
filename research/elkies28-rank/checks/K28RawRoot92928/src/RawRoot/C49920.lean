import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block49920
theorem hp612331 : Nat.Prime 612331 := by norm_num
theorem hc1612331 : (K28Cubic.c1 : ZMod 612331) ≠ 0 := by decide
theorem hpExp612331 : ¬ 612331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612341 : Nat.Prime 612341 := by norm_num
theorem hc1612341 : (K28Cubic.c1 : ZMod 612341) ≠ 0 := by decide
theorem hpExp612341 : ¬ 612341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612373 : Nat.Prime 612373 := by norm_num
theorem hc1612373 : (K28Cubic.c1 : ZMod 612373) ≠ 0 := by decide
theorem hpExp612373 : ¬ 612373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612377 : Nat.Prime 612377 := by norm_num
theorem hc1612377 : (K28Cubic.c1 : ZMod 612377) ≠ 0 := by decide
theorem hpExp612377 : ¬ 612377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612383 : Nat.Prime 612383 := by norm_num
theorem hc1612383 : (K28Cubic.c1 : ZMod 612383) ≠ 0 := by decide
theorem hpExp612383 : ¬ 612383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612401 : Nat.Prime 612401 := by norm_num
theorem hc1612401 : (K28Cubic.c1 : ZMod 612401) ≠ 0 := by decide
theorem hpExp612401 : ¬ 612401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612407 : Nat.Prime 612407 := by norm_num
theorem hc1612407 : (K28Cubic.c1 : ZMod 612407) ≠ 0 := by decide
theorem hpExp612407 : ¬ 612407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612439 : Nat.Prime 612439 := by norm_num
theorem hc1612439 : (K28Cubic.c1 : ZMod 612439) ≠ 0 := by decide
theorem hpExp612439 : ¬ 612439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612497 : Nat.Prime 612497 := by norm_num
theorem hc1612497 : (K28Cubic.c1 : ZMod 612497) ≠ 0 := by decide
theorem hpExp612497 : ¬ 612497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612553 : Nat.Prime 612553 := by norm_num
theorem hc1612553 : (K28Cubic.c1 : ZMod 612553) ≠ 0 := by decide
theorem hpExp612553 : ¬ 612553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612613 : Nat.Prime 612613 := by norm_num
theorem hc1612613 : (K28Cubic.c1 : ZMod 612613) ≠ 0 := by decide
theorem hpExp612613 : ¬ 612613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612637 : Nat.Prime 612637 := by norm_num
theorem hc1612637 : (K28Cubic.c1 : ZMod 612637) ≠ 0 := by decide
theorem hpExp612637 : ¬ 612637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612643 : Nat.Prime 612643 := by norm_num
theorem hc1612643 : (K28Cubic.c1 : ZMod 612643) ≠ 0 := by decide
theorem hpExp612643 : ¬ 612643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612649 : Nat.Prime 612649 := by norm_num
theorem hc1612649 : (K28Cubic.c1 : ZMod 612649) ≠ 0 := by decide
theorem hpExp612649 : ¬ 612649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612671 : Nat.Prime 612671 := by norm_num
theorem hc1612671 : (K28Cubic.c1 : ZMod 612671) ≠ 0 := by decide
theorem hpExp612671 : ¬ 612671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612679 : Nat.Prime 612679 := by norm_num
theorem hc1612679 : (K28Cubic.c1 : ZMod 612679) ≠ 0 := by decide
theorem hpExp612679 : ¬ 612679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612719 : Nat.Prime 612719 := by norm_num
theorem hc1612719 : (K28Cubic.c1 : ZMod 612719) ≠ 0 := by decide
theorem hpExp612719 : ¬ 612719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612727 : Nat.Prime 612727 := by norm_num
theorem hc1612727 : (K28Cubic.c1 : ZMod 612727) ≠ 0 := by decide
theorem hpExp612727 : ¬ 612727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612751 : Nat.Prime 612751 := by norm_num
theorem hc1612751 : (K28Cubic.c1 : ZMod 612751) ≠ 0 := by decide
theorem hpExp612751 : ¬ 612751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612763 : Nat.Prime 612763 := by norm_num
theorem hc1612763 : (K28Cubic.c1 : ZMod 612763) ≠ 0 := by decide
theorem hpExp612763 : ¬ 612763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612797 : Nat.Prime 612797 := by norm_num
theorem hc1612797 : (K28Cubic.c1 : ZMod 612797) ≠ 0 := by decide
theorem hpExp612797 : ¬ 612797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612809 : Nat.Prime 612809 := by norm_num
theorem hc1612809 : (K28Cubic.c1 : ZMod 612809) ≠ 0 := by decide
theorem hpExp612809 : ¬ 612809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612811 : Nat.Prime 612811 := by norm_num
theorem hc1612811 : (K28Cubic.c1 : ZMod 612811) ≠ 0 := by decide
theorem hpExp612811 : ¬ 612811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612841 : Nat.Prime 612841 := by norm_num
theorem hc1612841 : (K28Cubic.c1 : ZMod 612841) ≠ 0 := by decide
theorem hpExp612841 : ¬ 612841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612847 : Nat.Prime 612847 := by norm_num
theorem hc1612847 : (K28Cubic.c1 : ZMod 612847) ≠ 0 := by decide
theorem hpExp612847 : ¬ 612847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612877 : Nat.Prime 612877 := by norm_num
theorem hc1612877 : (K28Cubic.c1 : ZMod 612877) ≠ 0 := by decide
theorem hpExp612877 : ¬ 612877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612889 : Nat.Prime 612889 := by norm_num
theorem hc1612889 : (K28Cubic.c1 : ZMod 612889) ≠ 0 := by decide
theorem hpExp612889 : ¬ 612889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612923 : Nat.Prime 612923 := by norm_num
theorem hc1612923 : (K28Cubic.c1 : ZMod 612923) ≠ 0 := by decide
theorem hpExp612923 : ¬ 612923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612929 : Nat.Prime 612929 := by norm_num
theorem hc1612929 : (K28Cubic.c1 : ZMod 612929) ≠ 0 := by decide
theorem hpExp612929 : ¬ 612929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612947 : Nat.Prime 612947 := by norm_num
theorem hc1612947 : (K28Cubic.c1 : ZMod 612947) ≠ 0 := by decide
theorem hpExp612947 : ¬ 612947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612967 : Nat.Prime 612967 := by norm_num
theorem hc1612967 : (K28Cubic.c1 : ZMod 612967) ≠ 0 := by decide
theorem hpExp612967 : ¬ 612967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612971 : Nat.Prime 612971 := by norm_num
theorem hc1612971 : (K28Cubic.c1 : ZMod 612971) ≠ 0 := by decide
theorem hpExp612971 : ¬ 612971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612977 : Nat.Prime 612977 := by norm_num
theorem hc1612977 : (K28Cubic.c1 : ZMod 612977) ≠ 0 := by decide
theorem hpExp612977 : ¬ 612977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613013 : Nat.Prime 613013 := by norm_num
theorem hc1613013 : (K28Cubic.c1 : ZMod 613013) ≠ 0 := by decide
theorem hpExp613013 : ¬ 613013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613049 : Nat.Prime 613049 := by norm_num
theorem hc1613049 : (K28Cubic.c1 : ZMod 613049) ≠ 0 := by decide
theorem hpExp613049 : ¬ 613049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613061 : Nat.Prime 613061 := by norm_num
theorem hc1613061 : (K28Cubic.c1 : ZMod 613061) ≠ 0 := by decide
theorem hpExp613061 : ¬ 613061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613097 : Nat.Prime 613097 := by norm_num
theorem hc1613097 : (K28Cubic.c1 : ZMod 613097) ≠ 0 := by decide
theorem hpExp613097 : ¬ 613097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613153 : Nat.Prime 613153 := by norm_num
theorem hc1613153 : (K28Cubic.c1 : ZMod 613153) ≠ 0 := by decide
theorem hpExp613153 : ¬ 613153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613163 : Nat.Prime 613163 := by norm_num
theorem hc1613163 : (K28Cubic.c1 : ZMod 613163) ≠ 0 := by decide
theorem hpExp613163 : ¬ 613163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613169 : Nat.Prime 613169 := by norm_num
theorem hc1613169 : (K28Cubic.c1 : ZMod 613169) ≠ 0 := by decide
theorem hpExp613169 : ¬ 613169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613177 : Nat.Prime 613177 := by norm_num
theorem hc1613177 : (K28Cubic.c1 : ZMod 613177) ≠ 0 := by decide
theorem hpExp613177 : ¬ 613177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613181 : Nat.Prime 613181 := by norm_num
theorem hc1613181 : (K28Cubic.c1 : ZMod 613181) ≠ 0 := by decide
theorem hpExp613181 : ¬ 613181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613189 : Nat.Prime 613189 := by norm_num
theorem hc1613189 : (K28Cubic.c1 : ZMod 613189) ≠ 0 := by decide
theorem hpExp613189 : ¬ 613189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613199 : Nat.Prime 613199 := by norm_num
theorem hc1613199 : (K28Cubic.c1 : ZMod 613199) ≠ 0 := by decide
theorem hpExp613199 : ¬ 613199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613213 : Nat.Prime 613213 := by norm_num
theorem hc1613213 : (K28Cubic.c1 : ZMod 613213) ≠ 0 := by decide
theorem hpExp613213 : ¬ 613213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613219 : Nat.Prime 613219 := by norm_num
theorem hc1613219 : (K28Cubic.c1 : ZMod 613219) ≠ 0 := by decide
theorem hpExp613219 : ¬ 613219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613229 : Nat.Prime 613229 := by norm_num
theorem hc1613229 : (K28Cubic.c1 : ZMod 613229) ≠ 0 := by decide
theorem hpExp613229 : ¬ 613229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613231 : Nat.Prime 613231 := by norm_num
theorem hc1613231 : (K28Cubic.c1 : ZMod 613231) ≠ 0 := by decide
theorem hpExp613231 : ¬ 613231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613243 : Nat.Prime 613243 := by norm_num
theorem hc1613243 : (K28Cubic.c1 : ZMod 613243) ≠ 0 := by decide
theorem hpExp613243 : ¬ 613243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613247 : Nat.Prime 613247 := by norm_num
theorem hc1613247 : (K28Cubic.c1 : ZMod 613247) ≠ 0 := by decide
theorem hpExp613247 : ¬ 613247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613289 : Nat.Prime 613289 := by norm_num
theorem hc1613289 : (K28Cubic.c1 : ZMod 613289) ≠ 0 := by decide
theorem hpExp613289 : ¬ 613289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613297 : Nat.Prime 613297 := by norm_num
theorem hc1613297 : (K28Cubic.c1 : ZMod 613297) ≠ 0 := by decide
theorem hpExp613297 : ¬ 613297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613337 : Nat.Prime 613337 := by norm_num
theorem hc1613337 : (K28Cubic.c1 : ZMod 613337) ≠ 0 := by decide
theorem hpExp613337 : ¬ 613337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613357 : Nat.Prime 613357 := by norm_num
theorem hc1613357 : (K28Cubic.c1 : ZMod 613357) ≠ 0 := by decide
theorem hpExp613357 : ¬ 613357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613363 : Nat.Prime 613363 := by norm_num
theorem hc1613363 : (K28Cubic.c1 : ZMod 613363) ≠ 0 := by decide
theorem hpExp613363 : ¬ 613363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613367 : Nat.Prime 613367 := by norm_num
theorem hc1613367 : (K28Cubic.c1 : ZMod 613367) ≠ 0 := by decide
theorem hpExp613367 : ¬ 613367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613381 : Nat.Prime 613381 := by norm_num
theorem hc1613381 : (K28Cubic.c1 : ZMod 613381) ≠ 0 := by decide
theorem hpExp613381 : ¬ 613381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613439 : Nat.Prime 613439 := by norm_num
theorem hc1613439 : (K28Cubic.c1 : ZMod 613439) ≠ 0 := by decide
theorem hpExp613439 : ¬ 613439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613441 : Nat.Prime 613441 := by norm_num
theorem hc1613441 : (K28Cubic.c1 : ZMod 613441) ≠ 0 := by decide
theorem hpExp613441 : ¬ 613441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613451 : Nat.Prime 613451 := by norm_num
theorem hc1613451 : (K28Cubic.c1 : ZMod 613451) ≠ 0 := by decide
theorem hpExp613451 : ¬ 613451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613469 : Nat.Prime 613469 := by norm_num
theorem hc1613469 : (K28Cubic.c1 : ZMod 613469) ≠ 0 := by decide
theorem hpExp613469 : ¬ 613469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613493 : Nat.Prime 613493 := by norm_num
theorem hc1613493 : (K28Cubic.c1 : ZMod 613493) ≠ 0 := by decide
theorem hpExp613493 : ¬ 613493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613507 : Nat.Prime 613507 := by norm_num
theorem hc1613507 : (K28Cubic.c1 : ZMod 613507) ≠ 0 := by decide
theorem hpExp613507 : ¬ 613507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613549 : Nat.Prime 613549 := by norm_num
theorem hc1613549 : (K28Cubic.c1 : ZMod 613549) ≠ 0 := by decide
theorem hpExp613549 : ¬ 613549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613633 : Nat.Prime 613633 := by norm_num
theorem hc1613633 : (K28Cubic.c1 : ZMod 613633) ≠ 0 := by decide
theorem hpExp613633 : ¬ 613633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613661 : Nat.Prime 613661 := by norm_num
theorem hc1613661 : (K28Cubic.c1 : ZMod 613661) ≠ 0 := by decide
theorem hpExp613661 : ¬ 613661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613673 : Nat.Prime 613673 := by norm_num
theorem hc1613673 : (K28Cubic.c1 : ZMod 613673) ≠ 0 := by decide
theorem hpExp613673 : ¬ 613673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613759 : Nat.Prime 613759 := by norm_num
theorem hc1613759 : (K28Cubic.c1 : ZMod 613759) ≠ 0 := by decide
theorem hpExp613759 : ¬ 613759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613763 : Nat.Prime 613763 := by norm_num
theorem hc1613763 : (K28Cubic.c1 : ZMod 613763) ≠ 0 := by decide
theorem hpExp613763 : ¬ 613763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613807 : Nat.Prime 613807 := by norm_num
theorem hc1613807 : (K28Cubic.c1 : ZMod 613807) ≠ 0 := by decide
theorem hpExp613807 : ¬ 613807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613813 : Nat.Prime 613813 := by norm_num
theorem hc1613813 : (K28Cubic.c1 : ZMod 613813) ≠ 0 := by decide
theorem hpExp613813 : ¬ 613813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613817 : Nat.Prime 613817 := by norm_num
theorem hc1613817 : (K28Cubic.c1 : ZMod 613817) ≠ 0 := by decide
theorem hpExp613817 : ¬ 613817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613829 : Nat.Prime 613829 := by norm_num
theorem hc1613829 : (K28Cubic.c1 : ZMod 613829) ≠ 0 := by decide
theorem hpExp613829 : ¬ 613829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613849 : Nat.Prime 613849 := by norm_num
theorem hc1613849 : (K28Cubic.c1 : ZMod 613849) ≠ 0 := by decide
theorem hpExp613849 : ¬ 613849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613861 : Nat.Prime 613861 := by norm_num
theorem hc1613861 : (K28Cubic.c1 : ZMod 613861) ≠ 0 := by decide
theorem hpExp613861 : ¬ 613861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613883 : Nat.Prime 613883 := by norm_num
theorem hc1613883 : (K28Cubic.c1 : ZMod 613883) ≠ 0 := by decide
theorem hpExp613883 : ¬ 613883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613957 : Nat.Prime 613957 := by norm_num
theorem hc1613957 : (K28Cubic.c1 : ZMod 613957) ≠ 0 := by decide
theorem hpExp613957 : ¬ 613957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp613981 : Nat.Prime 613981 := by norm_num
theorem hc1613981 : (K28Cubic.c1 : ZMod 613981) ≠ 0 := by decide
theorem hpExp613981 : ¬ 613981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614041 : Nat.Prime 614041 := by norm_num
theorem hc1614041 : (K28Cubic.c1 : ZMod 614041) ≠ 0 := by decide
theorem hpExp614041 : ¬ 614041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614051 : Nat.Prime 614051 := by norm_num
theorem hc1614051 : (K28Cubic.c1 : ZMod 614051) ≠ 0 := by decide
theorem hpExp614051 : ¬ 614051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614063 : Nat.Prime 614063 := by norm_num
theorem hc1614063 : (K28Cubic.c1 : ZMod 614063) ≠ 0 := by decide
theorem hpExp614063 : ¬ 614063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614071 : Nat.Prime 614071 := by norm_num
theorem hc1614071 : (K28Cubic.c1 : ZMod 614071) ≠ 0 := by decide
theorem hpExp614071 : ¬ 614071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614093 : Nat.Prime 614093 := by norm_num
theorem hc1614093 : (K28Cubic.c1 : ZMod 614093) ≠ 0 := by decide
theorem hpExp614093 : ¬ 614093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614113 : Nat.Prime 614113 := by norm_num
theorem hc1614113 : (K28Cubic.c1 : ZMod 614113) ≠ 0 := by decide
theorem hpExp614113 : ¬ 614113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614129 : Nat.Prime 614129 := by norm_num
theorem hc1614129 : (K28Cubic.c1 : ZMod 614129) ≠ 0 := by decide
theorem hpExp614129 : ¬ 614129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614143 : Nat.Prime 614143 := by norm_num
theorem hc1614143 : (K28Cubic.c1 : ZMod 614143) ≠ 0 := by decide
theorem hpExp614143 : ¬ 614143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614147 : Nat.Prime 614147 := by norm_num
theorem hc1614147 : (K28Cubic.c1 : ZMod 614147) ≠ 0 := by decide
theorem hpExp614147 : ¬ 614147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614167 : Nat.Prime 614167 := by norm_num
theorem hc1614167 : (K28Cubic.c1 : ZMod 614167) ≠ 0 := by decide
theorem hpExp614167 : ¬ 614167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614177 : Nat.Prime 614177 := by norm_num
theorem hc1614177 : (K28Cubic.c1 : ZMod 614177) ≠ 0 := by decide
theorem hpExp614177 : ¬ 614177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614179 : Nat.Prime 614179 := by norm_num
theorem hc1614179 : (K28Cubic.c1 : ZMod 614179) ≠ 0 := by decide
theorem hpExp614179 : ¬ 614179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614183 : Nat.Prime 614183 := by norm_num
theorem hc1614183 : (K28Cubic.c1 : ZMod 614183) ≠ 0 := by decide
theorem hpExp614183 : ¬ 614183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614219 : Nat.Prime 614219 := by norm_num
theorem hc1614219 : (K28Cubic.c1 : ZMod 614219) ≠ 0 := by decide
theorem hpExp614219 : ¬ 614219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614267 : Nat.Prime 614267 := by norm_num
theorem hc1614267 : (K28Cubic.c1 : ZMod 614267) ≠ 0 := by decide
theorem hpExp614267 : ¬ 614267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614293 : Nat.Prime 614293 := by norm_num
theorem hc1614293 : (K28Cubic.c1 : ZMod 614293) ≠ 0 := by decide
theorem hpExp614293 : ¬ 614293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614297 : Nat.Prime 614297 := by norm_num
theorem hc1614297 : (K28Cubic.c1 : ZMod 614297) ≠ 0 := by decide
theorem hpExp614297 : ¬ 614297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614333 : Nat.Prime 614333 := by norm_num
theorem hc1614333 : (K28Cubic.c1 : ZMod 614333) ≠ 0 := by decide
theorem hpExp614333 : ¬ 614333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614413 : Nat.Prime 614413 := by norm_num
theorem hc1614413 : (K28Cubic.c1 : ZMod 614413) ≠ 0 := by decide
theorem hpExp614413 : ¬ 614413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614417 : Nat.Prime 614417 := by norm_num
theorem hc1614417 : (K28Cubic.c1 : ZMod 614417) ≠ 0 := by decide
theorem hpExp614417 : ¬ 614417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614437 : Nat.Prime 614437 := by norm_num
theorem hc1614437 : (K28Cubic.c1 : ZMod 614437) ≠ 0 := by decide
theorem hpExp614437 : ¬ 614437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614477 : Nat.Prime 614477 := by norm_num
theorem hc1614477 : (K28Cubic.c1 : ZMod 614477) ≠ 0 := by decide
theorem hpExp614477 : ¬ 614477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614483 : Nat.Prime 614483 := by norm_num
theorem hc1614483 : (K28Cubic.c1 : ZMod 614483) ≠ 0 := by decide
theorem hpExp614483 : ¬ 614483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614527 : Nat.Prime 614527 := by norm_num
theorem hc1614527 : (K28Cubic.c1 : ZMod 614527) ≠ 0 := by decide
theorem hpExp614527 : ¬ 614527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614563 : Nat.Prime 614563 := by norm_num
theorem hc1614563 : (K28Cubic.c1 : ZMod 614563) ≠ 0 := by decide
theorem hpExp614563 : ¬ 614563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614569 : Nat.Prime 614569 := by norm_num
theorem hc1614569 : (K28Cubic.c1 : ZMod 614569) ≠ 0 := by decide
theorem hpExp614569 : ¬ 614569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614609 : Nat.Prime 614609 := by norm_num
theorem hc1614609 : (K28Cubic.c1 : ZMod 614609) ≠ 0 := by decide
theorem hpExp614609 : ¬ 614609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614617 : Nat.Prime 614617 := by norm_num
theorem hc1614617 : (K28Cubic.c1 : ZMod 614617) ≠ 0 := by decide
theorem hpExp614617 : ¬ 614617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614623 : Nat.Prime 614623 := by norm_num
theorem hc1614623 : (K28Cubic.c1 : ZMod 614623) ≠ 0 := by decide
theorem hpExp614623 : ¬ 614623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614657 : Nat.Prime 614657 := by norm_num
theorem hc1614657 : (K28Cubic.c1 : ZMod 614657) ≠ 0 := by decide
theorem hpExp614657 : ¬ 614657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614659 : Nat.Prime 614659 := by norm_num
theorem hc1614659 : (K28Cubic.c1 : ZMod 614659) ≠ 0 := by decide
theorem hpExp614659 : ¬ 614659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614671 : Nat.Prime 614671 := by norm_num
theorem hc1614671 : (K28Cubic.c1 : ZMod 614671) ≠ 0 := by decide
theorem hpExp614671 : ¬ 614671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614683 : Nat.Prime 614683 := by norm_num
theorem hc1614683 : (K28Cubic.c1 : ZMod 614683) ≠ 0 := by decide
theorem hpExp614683 : ¬ 614683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614693 : Nat.Prime 614693 := by norm_num
theorem hc1614693 : (K28Cubic.c1 : ZMod 614693) ≠ 0 := by decide
theorem hpExp614693 : ¬ 614693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614701 : Nat.Prime 614701 := by norm_num
theorem hc1614701 : (K28Cubic.c1 : ZMod 614701) ≠ 0 := by decide
theorem hpExp614701 : ¬ 614701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614717 : Nat.Prime 614717 := by norm_num
theorem hc1614717 : (K28Cubic.c1 : ZMod 614717) ≠ 0 := by decide
theorem hpExp614717 : ¬ 614717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614741 : Nat.Prime 614741 := by norm_num
theorem hc1614741 : (K28Cubic.c1 : ZMod 614741) ≠ 0 := by decide
theorem hpExp614741 : ¬ 614741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614759 : Nat.Prime 614759 := by norm_num
theorem hc1614759 : (K28Cubic.c1 : ZMod 614759) ≠ 0 := by decide
theorem hpExp614759 : ¬ 614759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614773 : Nat.Prime 614773 := by norm_num
theorem hc1614773 : (K28Cubic.c1 : ZMod 614773) ≠ 0 := by decide
theorem hpExp614773 : ¬ 614773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614827 : Nat.Prime 614827 := by norm_num
theorem hc1614827 : (K28Cubic.c1 : ZMod 614827) ≠ 0 := by decide
theorem hpExp614827 : ¬ 614827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614843 : Nat.Prime 614843 := by norm_num
theorem hc1614843 : (K28Cubic.c1 : ZMod 614843) ≠ 0 := by decide
theorem hpExp614843 : ¬ 614843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614849 : Nat.Prime 614849 := by norm_num
theorem hc1614849 : (K28Cubic.c1 : ZMod 614849) ≠ 0 := by decide
theorem hpExp614849 : ¬ 614849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614851 : Nat.Prime 614851 := by norm_num
theorem hc1614851 : (K28Cubic.c1 : ZMod 614851) ≠ 0 := by decide
theorem hpExp614851 : ¬ 614851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614893 : Nat.Prime 614893 := by norm_num
theorem hc1614893 : (K28Cubic.c1 : ZMod 614893) ≠ 0 := by decide
theorem hpExp614893 : ¬ 614893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614917 : Nat.Prime 614917 := by norm_num
theorem hc1614917 : (K28Cubic.c1 : ZMod 614917) ≠ 0 := by decide
theorem hpExp614917 : ¬ 614917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614927 : Nat.Prime 614927 := by norm_num
theorem hc1614927 : (K28Cubic.c1 : ZMod 614927) ≠ 0 := by decide
theorem hpExp614927 : ¬ 614927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp614981 : Nat.Prime 614981 := by norm_num
theorem hc1614981 : (K28Cubic.c1 : ZMod 614981) ≠ 0 := by decide
theorem hpExp614981 : ¬ 614981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 614981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615019 : Nat.Prime 615019 := by norm_num
theorem hc1615019 : (K28Cubic.c1 : ZMod 615019) ≠ 0 := by decide
theorem hpExp615019 : ¬ 615019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615047 : Nat.Prime 615047 := by norm_num
theorem hc1615047 : (K28Cubic.c1 : ZMod 615047) ≠ 0 := by decide
theorem hpExp615047 : ¬ 615047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615067 : Nat.Prime 615067 := by norm_num
theorem hc1615067 : (K28Cubic.c1 : ZMod 615067) ≠ 0 := by decide
theorem hpExp615067 : ¬ 615067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615103 : Nat.Prime 615103 := by norm_num
theorem hc1615103 : (K28Cubic.c1 : ZMod 615103) ≠ 0 := by decide
theorem hpExp615103 : ¬ 615103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615107 : Nat.Prime 615107 := by norm_num
theorem hc1615107 : (K28Cubic.c1 : ZMod 615107) ≠ 0 := by decide
theorem hpExp615107 : ¬ 615107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615137 : Nat.Prime 615137 := by norm_num
theorem hc1615137 : (K28Cubic.c1 : ZMod 615137) ≠ 0 := by decide
theorem hpExp615137 : ¬ 615137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615151 : Nat.Prime 615151 := by norm_num
theorem hc1615151 : (K28Cubic.c1 : ZMod 615151) ≠ 0 := by decide
theorem hpExp615151 : ¬ 615151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615187 : Nat.Prime 615187 := by norm_num
theorem hc1615187 : (K28Cubic.c1 : ZMod 615187) ≠ 0 := by decide
theorem hpExp615187 : ¬ 615187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615233 : Nat.Prime 615233 := by norm_num
theorem hc1615233 : (K28Cubic.c1 : ZMod 615233) ≠ 0 := by decide
theorem hpExp615233 : ¬ 615233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615289 : Nat.Prime 615289 := by norm_num
theorem hc1615289 : (K28Cubic.c1 : ZMod 615289) ≠ 0 := by decide
theorem hpExp615289 : ¬ 615289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615299 : Nat.Prime 615299 := by norm_num
theorem hc1615299 : (K28Cubic.c1 : ZMod 615299) ≠ 0 := by decide
theorem hpExp615299 : ¬ 615299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615337 : Nat.Prime 615337 := by norm_num
theorem hc1615337 : (K28Cubic.c1 : ZMod 615337) ≠ 0 := by decide
theorem hpExp615337 : ¬ 615337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615341 : Nat.Prime 615341 := by norm_num
theorem hc1615341 : (K28Cubic.c1 : ZMod 615341) ≠ 0 := by decide
theorem hpExp615341 : ¬ 615341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615343 : Nat.Prime 615343 := by norm_num
theorem hc1615343 : (K28Cubic.c1 : ZMod 615343) ≠ 0 := by decide
theorem hpExp615343 : ¬ 615343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615367 : Nat.Prime 615367 := by norm_num
theorem hc1615367 : (K28Cubic.c1 : ZMod 615367) ≠ 0 := by decide
theorem hpExp615367 : ¬ 615367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615389 : Nat.Prime 615389 := by norm_num
theorem hc1615389 : (K28Cubic.c1 : ZMod 615389) ≠ 0 := by decide
theorem hpExp615389 : ¬ 615389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615413 : Nat.Prime 615413 := by norm_num
theorem hc1615413 : (K28Cubic.c1 : ZMod 615413) ≠ 0 := by decide
theorem hpExp615413 : ¬ 615413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615431 : Nat.Prime 615431 := by norm_num
theorem hc1615431 : (K28Cubic.c1 : ZMod 615431) ≠ 0 := by decide
theorem hpExp615431 : ¬ 615431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615473 : Nat.Prime 615473 := by norm_num
theorem hc1615473 : (K28Cubic.c1 : ZMod 615473) ≠ 0 := by decide
theorem hpExp615473 : ¬ 615473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615491 : Nat.Prime 615491 := by norm_num
theorem hc1615491 : (K28Cubic.c1 : ZMod 615491) ≠ 0 := by decide
theorem hpExp615491 : ¬ 615491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615493 : Nat.Prime 615493 := by norm_num
theorem hc1615493 : (K28Cubic.c1 : ZMod 615493) ≠ 0 := by decide
theorem hpExp615493 : ¬ 615493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615497 : Nat.Prime 615497 := by norm_num
theorem hc1615497 : (K28Cubic.c1 : ZMod 615497) ≠ 0 := by decide
theorem hpExp615497 : ¬ 615497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615509 : Nat.Prime 615509 := by norm_num
theorem hc1615509 : (K28Cubic.c1 : ZMod 615509) ≠ 0 := by decide
theorem hpExp615509 : ¬ 615509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615521 : Nat.Prime 615521 := by norm_num
theorem hc1615521 : (K28Cubic.c1 : ZMod 615521) ≠ 0 := by decide
theorem hpExp615521 : ¬ 615521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615539 : Nat.Prime 615539 := by norm_num
theorem hc1615539 : (K28Cubic.c1 : ZMod 615539) ≠ 0 := by decide
theorem hpExp615539 : ¬ 615539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615607 : Nat.Prime 615607 := by norm_num
theorem hc1615607 : (K28Cubic.c1 : ZMod 615607) ≠ 0 := by decide
theorem hpExp615607 : ¬ 615607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615617 : Nat.Prime 615617 := by norm_num
theorem hc1615617 : (K28Cubic.c1 : ZMod 615617) ≠ 0 := by decide
theorem hpExp615617 : ¬ 615617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615623 : Nat.Prime 615623 := by norm_num
theorem hc1615623 : (K28Cubic.c1 : ZMod 615623) ≠ 0 := by decide
theorem hpExp615623 : ¬ 615623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615661 : Nat.Prime 615661 := by norm_num
theorem hc1615661 : (K28Cubic.c1 : ZMod 615661) ≠ 0 := by decide
theorem hpExp615661 : ¬ 615661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615677 : Nat.Prime 615677 := by norm_num
theorem hc1615677 : (K28Cubic.c1 : ZMod 615677) ≠ 0 := by decide
theorem hpExp615677 : ¬ 615677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615679 : Nat.Prime 615679 := by norm_num
theorem hc1615679 : (K28Cubic.c1 : ZMod 615679) ≠ 0 := by decide
theorem hpExp615679 : ¬ 615679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615709 : Nat.Prime 615709 := by norm_num
theorem hc1615709 : (K28Cubic.c1 : ZMod 615709) ≠ 0 := by decide
theorem hpExp615709 : ¬ 615709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615721 : Nat.Prime 615721 := by norm_num
theorem hc1615721 : (K28Cubic.c1 : ZMod 615721) ≠ 0 := by decide
theorem hpExp615721 : ¬ 615721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615731 : Nat.Prime 615731 := by norm_num
theorem hc1615731 : (K28Cubic.c1 : ZMod 615731) ≠ 0 := by decide
theorem hpExp615731 : ¬ 615731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615749 : Nat.Prime 615749 := by norm_num
theorem hc1615749 : (K28Cubic.c1 : ZMod 615749) ≠ 0 := by decide
theorem hpExp615749 : ¬ 615749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615761 : Nat.Prime 615761 := by norm_num
theorem hc1615761 : (K28Cubic.c1 : ZMod 615761) ≠ 0 := by decide
theorem hpExp615761 : ¬ 615761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615773 : Nat.Prime 615773 := by norm_num
theorem hc1615773 : (K28Cubic.c1 : ZMod 615773) ≠ 0 := by decide
theorem hpExp615773 : ¬ 615773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615793 : Nat.Prime 615793 := by norm_num
theorem hc1615793 : (K28Cubic.c1 : ZMod 615793) ≠ 0 := by decide
theorem hpExp615793 : ¬ 615793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615799 : Nat.Prime 615799 := by norm_num
theorem hc1615799 : (K28Cubic.c1 : ZMod 615799) ≠ 0 := by decide
theorem hpExp615799 : ¬ 615799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615821 : Nat.Prime 615821 := by norm_num
theorem hc1615821 : (K28Cubic.c1 : ZMod 615821) ≠ 0 := by decide
theorem hpExp615821 : ¬ 615821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615827 : Nat.Prime 615827 := by norm_num
theorem hc1615827 : (K28Cubic.c1 : ZMod 615827) ≠ 0 := by decide
theorem hpExp615827 : ¬ 615827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615829 : Nat.Prime 615829 := by norm_num
theorem hc1615829 : (K28Cubic.c1 : ZMod 615829) ≠ 0 := by decide
theorem hpExp615829 : ¬ 615829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615833 : Nat.Prime 615833 := by norm_num
theorem hc1615833 : (K28Cubic.c1 : ZMod 615833) ≠ 0 := by decide
theorem hpExp615833 : ¬ 615833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615869 : Nat.Prime 615869 := by norm_num
theorem hc1615869 : (K28Cubic.c1 : ZMod 615869) ≠ 0 := by decide
theorem hpExp615869 : ¬ 615869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615883 : Nat.Prime 615883 := by norm_num
theorem hc1615883 : (K28Cubic.c1 : ZMod 615883) ≠ 0 := by decide
theorem hpExp615883 : ¬ 615883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615887 : Nat.Prime 615887 := by norm_num
theorem hc1615887 : (K28Cubic.c1 : ZMod 615887) ≠ 0 := by decide
theorem hpExp615887 : ¬ 615887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615907 : Nat.Prime 615907 := by norm_num
theorem hc1615907 : (K28Cubic.c1 : ZMod 615907) ≠ 0 := by decide
theorem hpExp615907 : ¬ 615907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615919 : Nat.Prime 615919 := by norm_num
theorem hc1615919 : (K28Cubic.c1 : ZMod 615919) ≠ 0 := by decide
theorem hpExp615919 : ¬ 615919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615941 : Nat.Prime 615941 := by norm_num
theorem hc1615941 : (K28Cubic.c1 : ZMod 615941) ≠ 0 := by decide
theorem hpExp615941 : ¬ 615941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615971 : Nat.Prime 615971 := by norm_num
theorem hc1615971 : (K28Cubic.c1 : ZMod 615971) ≠ 0 := by decide
theorem hpExp615971 : ¬ 615971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp615997 : Nat.Prime 615997 := by norm_num
theorem hc1615997 : (K28Cubic.c1 : ZMod 615997) ≠ 0 := by decide
theorem hpExp615997 : ¬ 615997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 615997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block49920

/-- Raw-root certificates 49920 through 50175; original columns are stored explicitly. -/
def cert49920 : Fin 256 → RootCert := ![
  { original := ⟨49937, by norm_num⟩, p := 612331, hp := Block49920.hp612331, r := 119562, t := 337234, hrt := by decide, hc1 := Block49920.hc1612331, hpExp := Block49920.hpExp612331, ht := by decide },
  { original := ⟨49938, by norm_num⟩, p := 612341, hp := Block49920.hp612341, r := 254443, t := 15843, hrt := by decide, hc1 := Block49920.hc1612341, hpExp := Block49920.hpExp612341, ht := by decide },
  { original := ⟨49939, by norm_num⟩, p := 612373, hp := Block49920.hp612373, r := 137752, t := 409776, hrt := by decide, hc1 := Block49920.hc1612373, hpExp := Block49920.hpExp612373, ht := by decide },
  { original := ⟨49940, by norm_num⟩, p := 612377, hp := Block49920.hp612377, r := 27323, t := 328706, hrt := by decide, hc1 := Block49920.hc1612377, hpExp := Block49920.hpExp612377, ht := by decide },
  { original := ⟨49941, by norm_num⟩, p := 612377, hp := Block49920.hp612377, r := 367946, t := 291063, hrt := by decide, hc1 := Block49920.hc1612377, hpExp := Block49920.hpExp612377, ht := by decide },
  { original := ⟨49942, by norm_num⟩, p := 612377, hp := Block49920.hp612377, r := 576793, t := 604985, hrt := by decide, hc1 := Block49920.hc1612377, hpExp := Block49920.hpExp612377, ht := by decide },
  { original := ⟨49943, by norm_num⟩, p := 612383, hp := Block49920.hp612383, r := 77951, t := 24631, hrt := by decide, hc1 := Block49920.hc1612383, hpExp := Block49920.hpExp612383, ht := by decide },
  { original := ⟨49944, by norm_num⟩, p := 612401, hp := Block49920.hp612401, r := 586858, t := 412787, hrt := by decide, hc1 := Block49920.hc1612401, hpExp := Block49920.hpExp612401, ht := by decide },
  { original := ⟨49945, by norm_num⟩, p := 612407, hp := Block49920.hp612407, r := 22261, t := 354784, hrt := by decide, hc1 := Block49920.hc1612407, hpExp := Block49920.hpExp612407, ht := by decide },
  { original := ⟨49946, by norm_num⟩, p := 612407, hp := Block49920.hp612407, r := 180041, t := 396109, hrt := by decide, hc1 := Block49920.hc1612407, hpExp := Block49920.hpExp612407, ht := by decide },
  { original := ⟨49947, by norm_num⟩, p := 612407, hp := Block49920.hp612407, r := 503730, t := 473921, hrt := by decide, hc1 := Block49920.hc1612407, hpExp := Block49920.hpExp612407, ht := by decide },
  { original := ⟨49948, by norm_num⟩, p := 612439, hp := Block49920.hp612439, r := 535274, t := 386659, hrt := by decide, hc1 := Block49920.hc1612439, hpExp := Block49920.hpExp612439, ht := by decide },
  { original := ⟨49949, by norm_num⟩, p := 612497, hp := Block49920.hp612497, r := 253101, t := 507022, hrt := by decide, hc1 := Block49920.hc1612497, hpExp := Block49920.hpExp612497, ht := by decide },
  { original := ⟨49950, by norm_num⟩, p := 612553, hp := Block49920.hp612553, r := 54072, t := 297615, hrt := by decide, hc1 := Block49920.hc1612553, hpExp := Block49920.hpExp612553, ht := by decide },
  { original := ⟨49951, by norm_num⟩, p := 612553, hp := Block49920.hp612553, r := 172680, t := 36373, hrt := by decide, hc1 := Block49920.hc1612553, hpExp := Block49920.hpExp612553, ht := by decide },
  { original := ⟨49952, by norm_num⟩, p := 612553, hp := Block49920.hp612553, r := 222128, t := 278565, hrt := by decide, hc1 := Block49920.hc1612553, hpExp := Block49920.hpExp612553, ht := by decide },
  { original := ⟨49953, by norm_num⟩, p := 612613, hp := Block49920.hp612613, r := 50206, t := 461321, hrt := by decide, hc1 := Block49920.hc1612613, hpExp := Block49920.hpExp612613, ht := by decide },
  { original := ⟨49954, by norm_num⟩, p := 612637, hp := Block49920.hp612637, r := 267891, t := 239514, hrt := by decide, hc1 := Block49920.hc1612637, hpExp := Block49920.hpExp612637, ht := by decide },
  { original := ⟨49955, by norm_num⟩, p := 612637, hp := Block49920.hp612637, r := 500025, t := 330480, hrt := by decide, hc1 := Block49920.hc1612637, hpExp := Block49920.hpExp612637, ht := by decide },
  { original := ⟨49956, by norm_num⟩, p := 612637, hp := Block49920.hp612637, r := 577191, t := 42643, hrt := by decide, hc1 := Block49920.hc1612637, hpExp := Block49920.hpExp612637, ht := by decide },
  { original := ⟨49957, by norm_num⟩, p := 612643, hp := Block49920.hp612643, r := 546126, t := 317664, hrt := by decide, hc1 := Block49920.hc1612643, hpExp := Block49920.hpExp612643, ht := by decide },
  { original := ⟨49958, by norm_num⟩, p := 612649, hp := Block49920.hp612649, r := 102894, t := 120619, hrt := by decide, hc1 := Block49920.hc1612649, hpExp := Block49920.hpExp612649, ht := by decide },
  { original := ⟨49959, by norm_num⟩, p := 612649, hp := Block49920.hp612649, r := 329124, t := 590903, hrt := by decide, hc1 := Block49920.hc1612649, hpExp := Block49920.hpExp612649, ht := by decide },
  { original := ⟨49960, by norm_num⟩, p := 612649, hp := Block49920.hp612649, r := 573944, t := 513776, hrt := by decide, hc1 := Block49920.hc1612649, hpExp := Block49920.hpExp612649, ht := by decide },
  { original := ⟨49961, by norm_num⟩, p := 612671, hp := Block49920.hp612671, r := 33287, t := 18503, hrt := by decide, hc1 := Block49920.hc1612671, hpExp := Block49920.hpExp612671, ht := by decide },
  { original := ⟨49962, by norm_num⟩, p := 612679, hp := Block49920.hp612679, r := 317379, t := 392194, hrt := by decide, hc1 := Block49920.hc1612679, hpExp := Block49920.hpExp612679, ht := by decide },
  { original := ⟨49963, by norm_num⟩, p := 612679, hp := Block49920.hp612679, r := 326029, t := 193416, hrt := by decide, hc1 := Block49920.hc1612679, hpExp := Block49920.hpExp612679, ht := by decide },
  { original := ⟨49964, by norm_num⟩, p := 612679, hp := Block49920.hp612679, r := 479316, t := 27069, hrt := by decide, hc1 := Block49920.hc1612679, hpExp := Block49920.hpExp612679, ht := by decide },
  { original := ⟨49965, by norm_num⟩, p := 612719, hp := Block49920.hp612719, r := 226052, t := 397412, hrt := by decide, hc1 := Block49920.hc1612719, hpExp := Block49920.hpExp612719, ht := by decide },
  { original := ⟨49966, by norm_num⟩, p := 612719, hp := Block49920.hp612719, r := 342006, t := 506451, hrt := by decide, hc1 := Block49920.hc1612719, hpExp := Block49920.hpExp612719, ht := by decide },
  { original := ⟨49967, by norm_num⟩, p := 612719, hp := Block49920.hp612719, r := 506050, t := 321575, hrt := by decide, hc1 := Block49920.hc1612719, hpExp := Block49920.hpExp612719, ht := by decide },
  { original := ⟨49968, by norm_num⟩, p := 612727, hp := Block49920.hp612727, r := 181954, t := 139720, hrt := by decide, hc1 := Block49920.hc1612727, hpExp := Block49920.hpExp612727, ht := by decide },
  { original := ⟨49969, by norm_num⟩, p := 612751, hp := Block49920.hp612751, r := 103114, t := 161486, hrt := by decide, hc1 := Block49920.hc1612751, hpExp := Block49920.hpExp612751, ht := by decide },
  { original := ⟨49970, by norm_num⟩, p := 612763, hp := Block49920.hp612763, r := 58393, t := 264246, hrt := by decide, hc1 := Block49920.hc1612763, hpExp := Block49920.hpExp612763, ht := by decide },
  { original := ⟨49971, by norm_num⟩, p := 612797, hp := Block49920.hp612797, r := 177997, t := 334811, hrt := by decide, hc1 := Block49920.hc1612797, hpExp := Block49920.hpExp612797, ht := by decide },
  { original := ⟨49972, by norm_num⟩, p := 612809, hp := Block49920.hp612809, r := 421943, t := 384295, hrt := by decide, hc1 := Block49920.hc1612809, hpExp := Block49920.hpExp612809, ht := by decide },
  { original := ⟨49973, by norm_num⟩, p := 612811, hp := Block49920.hp612811, r := 307322, t := 364615, hrt := by decide, hc1 := Block49920.hc1612811, hpExp := Block49920.hpExp612811, ht := by decide },
  { original := ⟨49974, by norm_num⟩, p := 612841, hp := Block49920.hp612841, r := 486587, t := 1510, hrt := by decide, hc1 := Block49920.hc1612841, hpExp := Block49920.hpExp612841, ht := by decide },
  { original := ⟨49975, by norm_num⟩, p := 612847, hp := Block49920.hp612847, r := 274864, t := 153794, hrt := by decide, hc1 := Block49920.hc1612847, hpExp := Block49920.hpExp612847, ht := by decide },
  { original := ⟨49976, by norm_num⟩, p := 612847, hp := Block49920.hp612847, r := 340000, t := 184200, hrt := by decide, hc1 := Block49920.hc1612847, hpExp := Block49920.hpExp612847, ht := by decide },
  { original := ⟨49977, by norm_num⟩, p := 612847, hp := Block49920.hp612847, r := 352476, t := 274853, hrt := by decide, hc1 := Block49920.hc1612847, hpExp := Block49920.hpExp612847, ht := by decide },
  { original := ⟨49978, by norm_num⟩, p := 612877, hp := Block49920.hp612877, r := 590599, t := 587656, hrt := by decide, hc1 := Block49920.hc1612877, hpExp := Block49920.hpExp612877, ht := by decide },
  { original := ⟨49979, by norm_num⟩, p := 612889, hp := Block49920.hp612889, r := 160159, t := 54019, hrt := by decide, hc1 := Block49920.hc1612889, hpExp := Block49920.hpExp612889, ht := by decide },
  { original := ⟨49980, by norm_num⟩, p := 612889, hp := Block49920.hp612889, r := 255991, t := 244640, hrt := by decide, hc1 := Block49920.hc1612889, hpExp := Block49920.hpExp612889, ht := by decide },
  { original := ⟨49981, by norm_num⟩, p := 612889, hp := Block49920.hp612889, r := 570495, t := 314230, hrt := by decide, hc1 := Block49920.hc1612889, hpExp := Block49920.hpExp612889, ht := by decide },
  { original := ⟨49982, by norm_num⟩, p := 612923, hp := Block49920.hp612923, r := 550374, t := 148635, hrt := by decide, hc1 := Block49920.hc1612923, hpExp := Block49920.hpExp612923, ht := by decide },
  { original := ⟨49983, by norm_num⟩, p := 612929, hp := Block49920.hp612929, r := 159582, t := 308040, hrt := by decide, hc1 := Block49920.hc1612929, hpExp := Block49920.hpExp612929, ht := by decide },
  { original := ⟨49984, by norm_num⟩, p := 612947, hp := Block49920.hp612947, r := 167566, t := 383130, hrt := by decide, hc1 := Block49920.hc1612947, hpExp := Block49920.hpExp612947, ht := by decide },
  { original := ⟨49985, by norm_num⟩, p := 612947, hp := Block49920.hp612947, r := 354430, t := 291038, hrt := by decide, hc1 := Block49920.hc1612947, hpExp := Block49920.hpExp612947, ht := by decide },
  { original := ⟨49986, by norm_num⟩, p := 612947, hp := Block49920.hp612947, r := 487854, t := 551726, hrt := by decide, hc1 := Block49920.hc1612947, hpExp := Block49920.hpExp612947, ht := by decide },
  { original := ⟨49987, by norm_num⟩, p := 612967, hp := Block49920.hp612967, r := 496336, t := 306774, hrt := by decide, hc1 := Block49920.hc1612967, hpExp := Block49920.hpExp612967, ht := by decide },
  { original := ⟨49988, by norm_num⟩, p := 612971, hp := Block49920.hp612971, r := 374741, t := 248588, hrt := by decide, hc1 := Block49920.hc1612971, hpExp := Block49920.hpExp612971, ht := by decide },
  { original := ⟨49989, by norm_num⟩, p := 612977, hp := Block49920.hp612977, r := 151416, t := 60260, hrt := by decide, hc1 := Block49920.hc1612977, hpExp := Block49920.hpExp612977, ht := by decide },
  { original := ⟨49990, by norm_num⟩, p := 613013, hp := Block49920.hp613013, r := 400952, t := 411315, hrt := by decide, hc1 := Block49920.hc1613013, hpExp := Block49920.hpExp613013, ht := by decide },
  { original := ⟨49991, by norm_num⟩, p := 613049, hp := Block49920.hp613049, r := 470949, t := 170588, hrt := by decide, hc1 := Block49920.hc1613049, hpExp := Block49920.hpExp613049, ht := by decide },
  { original := ⟨49992, by norm_num⟩, p := 613061, hp := Block49920.hp613061, r := 223746, t := 548450, hrt := by decide, hc1 := Block49920.hc1613061, hpExp := Block49920.hpExp613061, ht := by decide },
  { original := ⟨49993, by norm_num⟩, p := 613097, hp := Block49920.hp613097, r := 57743, t := 336902, hrt := by decide, hc1 := Block49920.hc1613097, hpExp := Block49920.hpExp613097, ht := by decide },
  { original := ⟨49994, by norm_num⟩, p := 613153, hp := Block49920.hp613153, r := 231157, t := 556663, hrt := by decide, hc1 := Block49920.hc1613153, hpExp := Block49920.hpExp613153, ht := by decide },
  { original := ⟨49995, by norm_num⟩, p := 613153, hp := Block49920.hp613153, r := 394271, t := 114516, hrt := by decide, hc1 := Block49920.hc1613153, hpExp := Block49920.hpExp613153, ht := by decide },
  { original := ⟨49996, by norm_num⟩, p := 613153, hp := Block49920.hp613153, r := 564978, t := 555127, hrt := by decide, hc1 := Block49920.hc1613153, hpExp := Block49920.hpExp613153, ht := by decide },
  { original := ⟨49997, by norm_num⟩, p := 613163, hp := Block49920.hp613163, r := 1261, t := 478642, hrt := by decide, hc1 := Block49920.hc1613163, hpExp := Block49920.hpExp613163, ht := by decide },
  { original := ⟨49998, by norm_num⟩, p := 613163, hp := Block49920.hp613163, r := 242501, t := 74397, hrt := by decide, hc1 := Block49920.hc1613163, hpExp := Block49920.hpExp613163, ht := by decide },
  { original := ⟨49999, by norm_num⟩, p := 613163, hp := Block49920.hp613163, r := 338258, t := 60124, hrt := by decide, hc1 := Block49920.hc1613163, hpExp := Block49920.hpExp613163, ht := by decide },
  { original := ⟨50000, by norm_num⟩, p := 613169, hp := Block49920.hp613169, r := 306358, t := 43427, hrt := by decide, hc1 := Block49920.hc1613169, hpExp := Block49920.hpExp613169, ht := by decide },
  { original := ⟨50001, by norm_num⟩, p := 613177, hp := Block49920.hp613177, r := 344860, t := 206222, hrt := by decide, hc1 := Block49920.hc1613177, hpExp := Block49920.hpExp613177, ht := by decide },
  { original := ⟨50002, by norm_num⟩, p := 613181, hp := Block49920.hp613181, r := 94910, t := 57297, hrt := by decide, hc1 := Block49920.hc1613181, hpExp := Block49920.hpExp613181, ht := by decide },
  { original := ⟨50003, by norm_num⟩, p := 613189, hp := Block49920.hp613189, r := 304002, t := 546747, hrt := by decide, hc1 := Block49920.hc1613189, hpExp := Block49920.hpExp613189, ht := by decide },
  { original := ⟨50004, by norm_num⟩, p := 613199, hp := Block49920.hp613199, r := 474806, t := 145674, hrt := by decide, hc1 := Block49920.hc1613199, hpExp := Block49920.hpExp613199, ht := by decide },
  { original := ⟨50005, by norm_num⟩, p := 613213, hp := Block49920.hp613213, r := 168413, t := 134276, hrt := by decide, hc1 := Block49920.hc1613213, hpExp := Block49920.hpExp613213, ht := by decide },
  { original := ⟨50006, by norm_num⟩, p := 613219, hp := Block49920.hp613219, r := 16406, t := 302471, hrt := by decide, hc1 := Block49920.hc1613219, hpExp := Block49920.hpExp613219, ht := by decide },
  { original := ⟨50007, by norm_num⟩, p := 613229, hp := Block49920.hp613229, r := 224483, t := 484601, hrt := by decide, hc1 := Block49920.hc1613229, hpExp := Block49920.hpExp613229, ht := by decide },
  { original := ⟨50008, by norm_num⟩, p := 613231, hp := Block49920.hp613231, r := 91582, t := 507254, hrt := by decide, hc1 := Block49920.hc1613231, hpExp := Block49920.hpExp613231, ht := by decide },
  { original := ⟨50009, by norm_num⟩, p := 613231, hp := Block49920.hp613231, r := 140078, t := 404915, hrt := by decide, hc1 := Block49920.hc1613231, hpExp := Block49920.hpExp613231, ht := by decide },
  { original := ⟨50010, by norm_num⟩, p := 613231, hp := Block49920.hp613231, r := 377449, t := 314293, hrt := by decide, hc1 := Block49920.hc1613231, hpExp := Block49920.hpExp613231, ht := by decide },
  { original := ⟨50011, by norm_num⟩, p := 613243, hp := Block49920.hp613243, r := 444885, t := 183013, hrt := by decide, hc1 := Block49920.hc1613243, hpExp := Block49920.hpExp613243, ht := by decide },
  { original := ⟨50012, by norm_num⟩, p := 613247, hp := Block49920.hp613247, r := 80539, t := 569564, hrt := by decide, hc1 := Block49920.hc1613247, hpExp := Block49920.hpExp613247, ht := by decide },
  { original := ⟨50013, by norm_num⟩, p := 613289, hp := Block49920.hp613289, r := 98382, t := 152068, hrt := by decide, hc1 := Block49920.hc1613289, hpExp := Block49920.hpExp613289, ht := by decide },
  { original := ⟨50014, by norm_num⟩, p := 613289, hp := Block49920.hp613289, r := 277376, t := 481460, hrt := by decide, hc1 := Block49920.hc1613289, hpExp := Block49920.hpExp613289, ht := by decide },
  { original := ⟨50015, by norm_num⟩, p := 613289, hp := Block49920.hp613289, r := 456289, t := 593050, hrt := by decide, hc1 := Block49920.hc1613289, hpExp := Block49920.hpExp613289, ht := by decide },
  { original := ⟨50016, by norm_num⟩, p := 613297, hp := Block49920.hp613297, r := 201847, t := 286174, hrt := by decide, hc1 := Block49920.hc1613297, hpExp := Block49920.hpExp613297, ht := by decide },
  { original := ⟨50017, by norm_num⟩, p := 613337, hp := Block49920.hp613337, r := 222805, t := 259561, hrt := by decide, hc1 := Block49920.hc1613337, hpExp := Block49920.hpExp613337, ht := by decide },
  { original := ⟨50018, by norm_num⟩, p := 613357, hp := Block49920.hp613357, r := 226527, t := 159036, hrt := by decide, hc1 := Block49920.hc1613357, hpExp := Block49920.hpExp613357, ht := by decide },
  { original := ⟨50019, by norm_num⟩, p := 613357, hp := Block49920.hp613357, r := 351061, t := 130101, hrt := by decide, hc1 := Block49920.hc1613357, hpExp := Block49920.hpExp613357, ht := by decide },
  { original := ⟨50020, by norm_num⟩, p := 613357, hp := Block49920.hp613357, r := 557839, t := 324220, hrt := by decide, hc1 := Block49920.hc1613357, hpExp := Block49920.hpExp613357, ht := by decide },
  { original := ⟨50021, by norm_num⟩, p := 613363, hp := Block49920.hp613363, r := 487964, t := 261267, hrt := by decide, hc1 := Block49920.hc1613363, hpExp := Block49920.hpExp613363, ht := by decide },
  { original := ⟨50022, by norm_num⟩, p := 613363, hp := Block49920.hp613363, r := 567177, t := 190779, hrt := by decide, hc1 := Block49920.hc1613363, hpExp := Block49920.hpExp613363, ht := by decide },
  { original := ⟨50023, by norm_num⟩, p := 613363, hp := Block49920.hp613363, r := 608622, t := 161317, hrt := by decide, hc1 := Block49920.hc1613363, hpExp := Block49920.hpExp613363, ht := by decide },
  { original := ⟨50024, by norm_num⟩, p := 613367, hp := Block49920.hp613367, r := 561844, t := 147475, hrt := by decide, hc1 := Block49920.hc1613367, hpExp := Block49920.hpExp613367, ht := by decide },
  { original := ⟨50025, by norm_num⟩, p := 613381, hp := Block49920.hp613381, r := 92121, t := 79268, hrt := by decide, hc1 := Block49920.hc1613381, hpExp := Block49920.hpExp613381, ht := by decide },
  { original := ⟨50026, by norm_num⟩, p := 613381, hp := Block49920.hp613381, r := 167348, t := 392414, hrt := by decide, hc1 := Block49920.hc1613381, hpExp := Block49920.hpExp613381, ht := by decide },
  { original := ⟨50027, by norm_num⟩, p := 613381, hp := Block49920.hp613381, r := 343748, t := 141699, hrt := by decide, hc1 := Block49920.hc1613381, hpExp := Block49920.hpExp613381, ht := by decide },
  { original := ⟨50028, by norm_num⟩, p := 613439, hp := Block49920.hp613439, r := 174689, t := 191000, hrt := by decide, hc1 := Block49920.hc1613439, hpExp := Block49920.hpExp613439, ht := by decide },
  { original := ⟨50029, by norm_num⟩, p := 613441, hp := Block49920.hp613441, r := 357750, t := 383053, hrt := by decide, hc1 := Block49920.hc1613441, hpExp := Block49920.hpExp613441, ht := by decide },
  { original := ⟨50030, by norm_num⟩, p := 613451, hp := Block49920.hp613451, r := 73364, t := 576537, hrt := by decide, hc1 := Block49920.hc1613451, hpExp := Block49920.hpExp613451, ht := by decide },
  { original := ⟨50031, by norm_num⟩, p := 613469, hp := Block49920.hp613469, r := 507993, t := 258676, hrt := by decide, hc1 := Block49920.hc1613469, hpExp := Block49920.hpExp613469, ht := by decide },
  { original := ⟨50032, by norm_num⟩, p := 613493, hp := Block49920.hp613493, r := 138444, t := 300248, hrt := by decide, hc1 := Block49920.hc1613493, hpExp := Block49920.hpExp613493, ht := by decide },
  { original := ⟨50033, by norm_num⟩, p := 613507, hp := Block49920.hp613507, r := 515704, t := 204662, hrt := by decide, hc1 := Block49920.hc1613507, hpExp := Block49920.hpExp613507, ht := by decide },
  { original := ⟨50034, by norm_num⟩, p := 613549, hp := Block49920.hp613549, r := 307665, t := 345493, hrt := by decide, hc1 := Block49920.hc1613549, hpExp := Block49920.hpExp613549, ht := by decide },
  { original := ⟨50035, by norm_num⟩, p := 613549, hp := Block49920.hp613549, r := 337845, t := 216447, hrt := by decide, hc1 := Block49920.hc1613549, hpExp := Block49920.hpExp613549, ht := by decide },
  { original := ⟨50036, by norm_num⟩, p := 613549, hp := Block49920.hp613549, r := 448607, t := 51609, hrt := by decide, hc1 := Block49920.hc1613549, hpExp := Block49920.hpExp613549, ht := by decide },
  { original := ⟨50037, by norm_num⟩, p := 613633, hp := Block49920.hp613633, r := 557957, t := 419705, hrt := by decide, hc1 := Block49920.hc1613633, hpExp := Block49920.hpExp613633, ht := by decide },
  { original := ⟨50038, by norm_num⟩, p := 613661, hp := Block49920.hp613661, r := 341464, t := 523130, hrt := by decide, hc1 := Block49920.hc1613661, hpExp := Block49920.hpExp613661, ht := by decide },
  { original := ⟨50039, by norm_num⟩, p := 613673, hp := Block49920.hp613673, r := 526322, t := 10433, hrt := by decide, hc1 := Block49920.hc1613673, hpExp := Block49920.hpExp613673, ht := by decide },
  { original := ⟨50040, by norm_num⟩, p := 613759, hp := Block49920.hp613759, r := 370598, t := 364181, hrt := by decide, hc1 := Block49920.hc1613759, hpExp := Block49920.hpExp613759, ht := by decide },
  { original := ⟨50041, by norm_num⟩, p := 613759, hp := Block49920.hp613759, r := 489641, t := 221965, hrt := by decide, hc1 := Block49920.hc1613759, hpExp := Block49920.hpExp613759, ht := by decide },
  { original := ⟨50042, by norm_num⟩, p := 613759, hp := Block49920.hp613759, r := 563698, t := 27613, hrt := by decide, hc1 := Block49920.hc1613759, hpExp := Block49920.hpExp613759, ht := by decide },
  { original := ⟨50043, by norm_num⟩, p := 613763, hp := Block49920.hp613763, r := 85940, t := 127966, hrt := by decide, hc1 := Block49920.hc1613763, hpExp := Block49920.hpExp613763, ht := by decide },
  { original := ⟨50044, by norm_num⟩, p := 613763, hp := Block49920.hp613763, r := 257225, t := 151111, hrt := by decide, hc1 := Block49920.hc1613763, hpExp := Block49920.hpExp613763, ht := by decide },
  { original := ⟨50045, by norm_num⟩, p := 613763, hp := Block49920.hp613763, r := 468997, t := 334686, hrt := by decide, hc1 := Block49920.hc1613763, hpExp := Block49920.hpExp613763, ht := by decide },
  { original := ⟨50046, by norm_num⟩, p := 613807, hp := Block49920.hp613807, r := 183263, t := 604412, hrt := by decide, hc1 := Block49920.hc1613807, hpExp := Block49920.hpExp613807, ht := by decide },
  { original := ⟨50047, by norm_num⟩, p := 613813, hp := Block49920.hp613813, r := 20014, t := 249498, hrt := by decide, hc1 := Block49920.hc1613813, hpExp := Block49920.hpExp613813, ht := by decide },
  { original := ⟨50048, by norm_num⟩, p := 613813, hp := Block49920.hp613813, r := 92684, t := 426502, hrt := by decide, hc1 := Block49920.hc1613813, hpExp := Block49920.hpExp613813, ht := by decide },
  { original := ⟨50049, by norm_num⟩, p := 613813, hp := Block49920.hp613813, r := 419508, t := 551626, hrt := by decide, hc1 := Block49920.hc1613813, hpExp := Block49920.hpExp613813, ht := by decide },
  { original := ⟨50050, by norm_num⟩, p := 613817, hp := Block49920.hp613817, r := 613135, t := 467756, hrt := by decide, hc1 := Block49920.hc1613817, hpExp := Block49920.hpExp613817, ht := by decide },
  { original := ⟨50051, by norm_num⟩, p := 613829, hp := Block49920.hp613829, r := 182748, t := 569729, hrt := by decide, hc1 := Block49920.hc1613829, hpExp := Block49920.hpExp613829, ht := by decide },
  { original := ⟨50052, by norm_num⟩, p := 613849, hp := Block49920.hp613849, r := 52155, t := 309250, hrt := by decide, hc1 := Block49920.hc1613849, hpExp := Block49920.hpExp613849, ht := by decide },
  { original := ⟨50053, by norm_num⟩, p := 613849, hp := Block49920.hp613849, r := 194655, t := 567575, hrt := by decide, hc1 := Block49920.hc1613849, hpExp := Block49920.hpExp613849, ht := by decide },
  { original := ⟨50054, by norm_num⟩, p := 613849, hp := Block49920.hp613849, r := 248880, t := 350873, hrt := by decide, hc1 := Block49920.hc1613849, hpExp := Block49920.hpExp613849, ht := by decide },
  { original := ⟨50055, by norm_num⟩, p := 613861, hp := Block49920.hp613861, r := 12489, t := 141074, hrt := by decide, hc1 := Block49920.hc1613861, hpExp := Block49920.hpExp613861, ht := by decide },
  { original := ⟨50056, by norm_num⟩, p := 613883, hp := Block49920.hp613883, r := 184679, t := 271373, hrt := by decide, hc1 := Block49920.hc1613883, hpExp := Block49920.hpExp613883, ht := by decide },
  { original := ⟨50057, by norm_num⟩, p := 613957, hp := Block49920.hp613957, r := 178027, t := 52010, hrt := by decide, hc1 := Block49920.hc1613957, hpExp := Block49920.hpExp613957, ht := by decide },
  { original := ⟨50058, by norm_num⟩, p := 613981, hp := Block49920.hp613981, r := 484905, t := 188559, hrt := by decide, hc1 := Block49920.hc1613981, hpExp := Block49920.hpExp613981, ht := by decide },
  { original := ⟨50059, by norm_num⟩, p := 614041, hp := Block49920.hp614041, r := 532277, t := 52106, hrt := by decide, hc1 := Block49920.hc1614041, hpExp := Block49920.hpExp614041, ht := by decide },
  { original := ⟨50060, by norm_num⟩, p := 614051, hp := Block49920.hp614051, r := 36942, t := 528146, hrt := by decide, hc1 := Block49920.hc1614051, hpExp := Block49920.hpExp614051, ht := by decide },
  { original := ⟨50061, by norm_num⟩, p := 614063, hp := Block49920.hp614063, r := 86126, t := 431630, hrt := by decide, hc1 := Block49920.hc1614063, hpExp := Block49920.hpExp614063, ht := by decide },
  { original := ⟨50062, by norm_num⟩, p := 614071, hp := Block49920.hp614071, r := 23406, t := 565900, hrt := by decide, hc1 := Block49920.hc1614071, hpExp := Block49920.hpExp614071, ht := by decide },
  { original := ⟨50063, by norm_num⟩, p := 614093, hp := Block49920.hp614093, r := 454944, t := 154431, hrt := by decide, hc1 := Block49920.hc1614093, hpExp := Block49920.hpExp614093, ht := by decide },
  { original := ⟨50064, by norm_num⟩, p := 614093, hp := Block49920.hp614093, r := 555790, t := 14912, hrt := by decide, hc1 := Block49920.hc1614093, hpExp := Block49920.hpExp614093, ht := by decide },
  { original := ⟨50065, by norm_num⟩, p := 614093, hp := Block49920.hp614093, r := 594203, t := 444750, hrt := by decide, hc1 := Block49920.hc1614093, hpExp := Block49920.hpExp614093, ht := by decide },
  { original := ⟨50066, by norm_num⟩, p := 614113, hp := Block49920.hp614113, r := 73741, t := 531646, hrt := by decide, hc1 := Block49920.hc1614113, hpExp := Block49920.hpExp614113, ht := by decide },
  { original := ⟨50067, by norm_num⟩, p := 614129, hp := Block49920.hp614129, r := 138445, t := 254283, hrt := by decide, hc1 := Block49920.hc1614129, hpExp := Block49920.hpExp614129, ht := by decide },
  { original := ⟨50068, by norm_num⟩, p := 614129, hp := Block49920.hp614129, r := 190704, t := 441285, hrt := by decide, hc1 := Block49920.hc1614129, hpExp := Block49920.hpExp614129, ht := by decide },
  { original := ⟨50069, by norm_num⟩, p := 614129, hp := Block49920.hp614129, r := 547043, t := 532690, hrt := by decide, hc1 := Block49920.hc1614129, hpExp := Block49920.hpExp614129, ht := by decide },
  { original := ⟨50070, by norm_num⟩, p := 614143, hp := Block49920.hp614143, r := 565525, t := 173015, hrt := by decide, hc1 := Block49920.hc1614143, hpExp := Block49920.hpExp614143, ht := by decide },
  { original := ⟨50071, by norm_num⟩, p := 614147, hp := Block49920.hp614147, r := 211877, t := 302626, hrt := by decide, hc1 := Block49920.hc1614147, hpExp := Block49920.hpExp614147, ht := by decide },
  { original := ⟨50072, by norm_num⟩, p := 614167, hp := Block49920.hp614167, r := 342374, t := 305332, hrt := by decide, hc1 := Block49920.hc1614167, hpExp := Block49920.hpExp614167, ht := by decide },
  { original := ⟨50073, by norm_num⟩, p := 614167, hp := Block49920.hp614167, r := 368438, t := 304133, hrt := by decide, hc1 := Block49920.hc1614167, hpExp := Block49920.hpExp614167, ht := by decide },
  { original := ⟨50074, by norm_num⟩, p := 614167, hp := Block49920.hp614167, r := 448471, t := 4702, hrt := by decide, hc1 := Block49920.hc1614167, hpExp := Block49920.hpExp614167, ht := by decide },
  { original := ⟨50075, by norm_num⟩, p := 614177, hp := Block49920.hp614177, r := 213627, t := 177379, hrt := by decide, hc1 := Block49920.hc1614177, hpExp := Block49920.hpExp614177, ht := by decide },
  { original := ⟨50076, by norm_num⟩, p := 614177, hp := Block49920.hp614177, r := 356532, t := 183249, hrt := by decide, hc1 := Block49920.hc1614177, hpExp := Block49920.hpExp614177, ht := by decide },
  { original := ⟨50077, by norm_num⟩, p := 614177, hp := Block49920.hp614177, r := 394953, t := 253549, hrt := by decide, hc1 := Block49920.hc1614177, hpExp := Block49920.hpExp614177, ht := by decide },
  { original := ⟨50078, by norm_num⟩, p := 614179, hp := Block49920.hp614179, r := 509839, t := 193899, hrt := by decide, hc1 := Block49920.hc1614179, hpExp := Block49920.hpExp614179, ht := by decide },
  { original := ⟨50079, by norm_num⟩, p := 614183, hp := Block49920.hp614183, r := 182682, t := 22022, hrt := by decide, hc1 := Block49920.hc1614183, hpExp := Block49920.hpExp614183, ht := by decide },
  { original := ⟨50080, by norm_num⟩, p := 614219, hp := Block49920.hp614219, r := 399583, t := 332535, hrt := by decide, hc1 := Block49920.hc1614219, hpExp := Block49920.hpExp614219, ht := by decide },
  { original := ⟨50081, by norm_num⟩, p := 614267, hp := Block49920.hp614267, r := 281473, t := 570845, hrt := by decide, hc1 := Block49920.hc1614267, hpExp := Block49920.hpExp614267, ht := by decide },
  { original := ⟨50082, by norm_num⟩, p := 614267, hp := Block49920.hp614267, r := 343952, t := 124848, hrt := by decide, hc1 := Block49920.hc1614267, hpExp := Block49920.hpExp614267, ht := by decide },
  { original := ⟨50083, by norm_num⟩, p := 614267, hp := Block49920.hp614267, r := 484157, t := 532841, hrt := by decide, hc1 := Block49920.hc1614267, hpExp := Block49920.hpExp614267, ht := by decide },
  { original := ⟨50084, by norm_num⟩, p := 614293, hp := Block49920.hp614293, r := 226792, t := 416008, hrt := by decide, hc1 := Block49920.hc1614293, hpExp := Block49920.hpExp614293, ht := by decide },
  { original := ⟨50085, by norm_num⟩, p := 614297, hp := Block49920.hp614297, r := 92630, t := 506466, hrt := by decide, hc1 := Block49920.hc1614297, hpExp := Block49920.hpExp614297, ht := by decide },
  { original := ⟨50086, by norm_num⟩, p := 614333, hp := Block49920.hp614333, r := 164358, t := 125733, hrt := by decide, hc1 := Block49920.hc1614333, hpExp := Block49920.hpExp614333, ht := by decide },
  { original := ⟨50087, by norm_num⟩, p := 614333, hp := Block49920.hp614333, r := 286154, t := 84778, hrt := by decide, hc1 := Block49920.hc1614333, hpExp := Block49920.hpExp614333, ht := by decide },
  { original := ⟨50088, by norm_num⟩, p := 614333, hp := Block49920.hp614333, r := 287357, t := 403822, hrt := by decide, hc1 := Block49920.hc1614333, hpExp := Block49920.hpExp614333, ht := by decide },
  { original := ⟨50089, by norm_num⟩, p := 614413, hp := Block49920.hp614413, r := 89055, t := 165478, hrt := by decide, hc1 := Block49920.hc1614413, hpExp := Block49920.hpExp614413, ht := by decide },
  { original := ⟨50090, by norm_num⟩, p := 614417, hp := Block49920.hp614417, r := 50599, t := 566165, hrt := by decide, hc1 := Block49920.hc1614417, hpExp := Block49920.hpExp614417, ht := by decide },
  { original := ⟨50091, by norm_num⟩, p := 614417, hp := Block49920.hp614417, r := 204270, t := 528796, hrt := by decide, hc1 := Block49920.hc1614417, hpExp := Block49920.hpExp614417, ht := by decide },
  { original := ⟨50092, by norm_num⟩, p := 614417, hp := Block49920.hp614417, r := 325030, t := 133873, hrt := by decide, hc1 := Block49920.hc1614417, hpExp := Block49920.hpExp614417, ht := by decide },
  { original := ⟨50093, by norm_num⟩, p := 614437, hp := Block49920.hp614437, r := 305101, t := 311122, hrt := by decide, hc1 := Block49920.hc1614437, hpExp := Block49920.hpExp614437, ht := by decide },
  { original := ⟨50094, by norm_num⟩, p := 614477, hp := Block49920.hp614477, r := 140471, t := 553016, hrt := by decide, hc1 := Block49920.hc1614477, hpExp := Block49920.hpExp614477, ht := by decide },
  { original := ⟨50095, by norm_num⟩, p := 614483, hp := Block49920.hp614483, r := 422527, t := 301376, hrt := by decide, hc1 := Block49920.hc1614483, hpExp := Block49920.hpExp614483, ht := by decide },
  { original := ⟨50096, by norm_num⟩, p := 614527, hp := Block49920.hp614527, r := 500666, t := 460504, hrt := by decide, hc1 := Block49920.hc1614527, hpExp := Block49920.hpExp614527, ht := by decide },
  { original := ⟨50097, by norm_num⟩, p := 614563, hp := Block49920.hp614563, r := 599840, t := 240480, hrt := by decide, hc1 := Block49920.hc1614563, hpExp := Block49920.hpExp614563, ht := by decide },
  { original := ⟨50098, by norm_num⟩, p := 614569, hp := Block49920.hp614569, r := 303380, t := 265567, hrt := by decide, hc1 := Block49920.hc1614569, hpExp := Block49920.hpExp614569, ht := by decide },
  { original := ⟨50099, by norm_num⟩, p := 614609, hp := Block49920.hp614609, r := 508670, t := 505803, hrt := by decide, hc1 := Block49920.hc1614609, hpExp := Block49920.hpExp614609, ht := by decide },
  { original := ⟨50100, by norm_num⟩, p := 614617, hp := Block49920.hp614617, r := 507272, t := 494656, hrt := by decide, hc1 := Block49920.hc1614617, hpExp := Block49920.hpExp614617, ht := by decide },
  { original := ⟨50101, by norm_num⟩, p := 614623, hp := Block49920.hp614623, r := 19077, t := 66211, hrt := by decide, hc1 := Block49920.hc1614623, hpExp := Block49920.hpExp614623, ht := by decide },
  { original := ⟨50102, by norm_num⟩, p := 614623, hp := Block49920.hp614623, r := 63927, t := 47965, hrt := by decide, hc1 := Block49920.hc1614623, hpExp := Block49920.hpExp614623, ht := by decide },
  { original := ⟨50103, by norm_num⟩, p := 614623, hp := Block49920.hp614623, r := 139102, t := 500447, hrt := by decide, hc1 := Block49920.hc1614623, hpExp := Block49920.hpExp614623, ht := by decide },
  { original := ⟨50104, by norm_num⟩, p := 614657, hp := Block49920.hp614657, r := 574859, t := 306600, hrt := by decide, hc1 := Block49920.hc1614657, hpExp := Block49920.hpExp614657, ht := by decide },
  { original := ⟨50105, by norm_num⟩, p := 614659, hp := Block49920.hp614659, r := 506834, t := 197877, hrt := by decide, hc1 := Block49920.hc1614659, hpExp := Block49920.hpExp614659, ht := by decide },
  { original := ⟨50106, by norm_num⟩, p := 614671, hp := Block49920.hp614671, r := 72154, t := 193806, hrt := by decide, hc1 := Block49920.hc1614671, hpExp := Block49920.hpExp614671, ht := by decide },
  { original := ⟨50107, by norm_num⟩, p := 614683, hp := Block49920.hp614683, r := 193874, t := 60505, hrt := by decide, hc1 := Block49920.hc1614683, hpExp := Block49920.hpExp614683, ht := by decide },
  { original := ⟨50108, by norm_num⟩, p := 614693, hp := Block49920.hp614693, r := 114174, t := 365010, hrt := by decide, hc1 := Block49920.hc1614693, hpExp := Block49920.hpExp614693, ht := by decide },
  { original := ⟨50109, by norm_num⟩, p := 614701, hp := Block49920.hp614701, r := 20076, t := 84927, hrt := by decide, hc1 := Block49920.hc1614701, hpExp := Block49920.hpExp614701, ht := by decide },
  { original := ⟨50110, by norm_num⟩, p := 614701, hp := Block49920.hp614701, r := 377446, t := 336453, hrt := by decide, hc1 := Block49920.hc1614701, hpExp := Block49920.hpExp614701, ht := by decide },
  { original := ⟨50111, by norm_num⟩, p := 614701, hp := Block49920.hp614701, r := 614530, t := 193321, hrt := by decide, hc1 := Block49920.hc1614701, hpExp := Block49920.hpExp614701, ht := by decide },
  { original := ⟨50112, by norm_num⟩, p := 614717, hp := Block49920.hp614717, r := 612232, t := 185166, hrt := by decide, hc1 := Block49920.hc1614717, hpExp := Block49920.hpExp614717, ht := by decide },
  { original := ⟨50113, by norm_num⟩, p := 614741, hp := Block49920.hp614741, r := 536721, t := 374970, hrt := by decide, hc1 := Block49920.hc1614741, hpExp := Block49920.hpExp614741, ht := by decide },
  { original := ⟨50114, by norm_num⟩, p := 614759, hp := Block49920.hp614759, r := 543419, t := 169792, hrt := by decide, hc1 := Block49920.hc1614759, hpExp := Block49920.hpExp614759, ht := by decide },
  { original := ⟨50115, by norm_num⟩, p := 614773, hp := Block49920.hp614773, r := 422716, t := 14054, hrt := by decide, hc1 := Block49920.hc1614773, hpExp := Block49920.hpExp614773, ht := by decide },
  { original := ⟨50116, by norm_num⟩, p := 614827, hp := Block49920.hp614827, r := 483495, t := 48016, hrt := by decide, hc1 := Block49920.hc1614827, hpExp := Block49920.hpExp614827, ht := by decide },
  { original := ⟨50117, by norm_num⟩, p := 614827, hp := Block49920.hp614827, r := 551683, t := 155248, hrt := by decide, hc1 := Block49920.hc1614827, hpExp := Block49920.hpExp614827, ht := by decide },
  { original := ⟨50118, by norm_num⟩, p := 614827, hp := Block49920.hp614827, r := 576354, t := 411563, hrt := by decide, hc1 := Block49920.hc1614827, hpExp := Block49920.hpExp614827, ht := by decide },
  { original := ⟨50119, by norm_num⟩, p := 614843, hp := Block49920.hp614843, r := 177110, t := 418379, hrt := by decide, hc1 := Block49920.hc1614843, hpExp := Block49920.hpExp614843, ht := by decide },
  { original := ⟨50120, by norm_num⟩, p := 614849, hp := Block49920.hp614849, r := 161168, t := 59139, hrt := by decide, hc1 := Block49920.hc1614849, hpExp := Block49920.hpExp614849, ht := by decide },
  { original := ⟨50121, by norm_num⟩, p := 614851, hp := Block49920.hp614851, r := 62413, t := 281621, hrt := by decide, hc1 := Block49920.hc1614851, hpExp := Block49920.hpExp614851, ht := by decide },
  { original := ⟨50122, by norm_num⟩, p := 614851, hp := Block49920.hp614851, r := 461528, t := 496681, hrt := by decide, hc1 := Block49920.hc1614851, hpExp := Block49920.hpExp614851, ht := by decide },
  { original := ⟨50123, by norm_num⟩, p := 614851, hp := Block49920.hp614851, r := 479002, t := 451400, hrt := by decide, hc1 := Block49920.hc1614851, hpExp := Block49920.hpExp614851, ht := by decide },
  { original := ⟨50124, by norm_num⟩, p := 614893, hp := Block49920.hp614893, r := 221343, t := 228060, hrt := by decide, hc1 := Block49920.hc1614893, hpExp := Block49920.hpExp614893, ht := by decide },
  { original := ⟨50125, by norm_num⟩, p := 614917, hp := Block49920.hp614917, r := 167803, t := 146585, hrt := by decide, hc1 := Block49920.hc1614917, hpExp := Block49920.hpExp614917, ht := by decide },
  { original := ⟨50126, by norm_num⟩, p := 614927, hp := Block49920.hp614927, r := 524443, t := 541323, hrt := by decide, hc1 := Block49920.hc1614927, hpExp := Block49920.hpExp614927, ht := by decide },
  { original := ⟨50127, by norm_num⟩, p := 614981, hp := Block49920.hp614981, r := 279136, t := 517141, hrt := by decide, hc1 := Block49920.hc1614981, hpExp := Block49920.hpExp614981, ht := by decide },
  { original := ⟨50128, by norm_num⟩, p := 615019, hp := Block49920.hp615019, r := 98789, t := 30533, hrt := by decide, hc1 := Block49920.hc1615019, hpExp := Block49920.hpExp615019, ht := by decide },
  { original := ⟨50129, by norm_num⟩, p := 615047, hp := Block49920.hp615047, r := 435051, t := 22260, hrt := by decide, hc1 := Block49920.hc1615047, hpExp := Block49920.hpExp615047, ht := by decide },
  { original := ⟨50130, by norm_num⟩, p := 615067, hp := Block49920.hp615067, r := 280051, t := 578759, hrt := by decide, hc1 := Block49920.hc1615067, hpExp := Block49920.hpExp615067, ht := by decide },
  { original := ⟨50131, by norm_num⟩, p := 615067, hp := Block49920.hp615067, r := 507274, t := 548793, hrt := by decide, hc1 := Block49920.hc1615067, hpExp := Block49920.hpExp615067, ht := by decide },
  { original := ⟨50132, by norm_num⟩, p := 615067, hp := Block49920.hp615067, r := 536992, t := 102582, hrt := by decide, hc1 := Block49920.hc1615067, hpExp := Block49920.hpExp615067, ht := by decide },
  { original := ⟨50133, by norm_num⟩, p := 615103, hp := Block49920.hp615103, r := 36108, t := 584910, hrt := by decide, hc1 := Block49920.hc1615103, hpExp := Block49920.hpExp615103, ht := by decide },
  { original := ⟨50134, by norm_num⟩, p := 615107, hp := Block49920.hp615107, r := 394703, t := 368798, hrt := by decide, hc1 := Block49920.hc1615107, hpExp := Block49920.hpExp615107, ht := by decide },
  { original := ⟨50135, by norm_num⟩, p := 615137, hp := Block49920.hp615137, r := 555682, t := 177710, hrt := by decide, hc1 := Block49920.hc1615137, hpExp := Block49920.hpExp615137, ht := by decide },
  { original := ⟨50136, by norm_num⟩, p := 615151, hp := Block49920.hp615151, r := 433463, t := 184991, hrt := by decide, hc1 := Block49920.hc1615151, hpExp := Block49920.hpExp615151, ht := by decide },
  { original := ⟨50137, by norm_num⟩, p := 615187, hp := Block49920.hp615187, r := 348751, t := 29483, hrt := by decide, hc1 := Block49920.hc1615187, hpExp := Block49920.hpExp615187, ht := by decide },
  { original := ⟨50138, by norm_num⟩, p := 615233, hp := Block49920.hp615233, r := 226913, t := 30671, hrt := by decide, hc1 := Block49920.hc1615233, hpExp := Block49920.hpExp615233, ht := by decide },
  { original := ⟨50139, by norm_num⟩, p := 615289, hp := Block49920.hp615289, r := 133786, t := 69666, hrt := by decide, hc1 := Block49920.hc1615289, hpExp := Block49920.hpExp615289, ht := by decide },
  { original := ⟨50140, by norm_num⟩, p := 615299, hp := Block49920.hp615299, r := 79037, t := 192420, hrt := by decide, hc1 := Block49920.hc1615299, hpExp := Block49920.hpExp615299, ht := by decide },
  { original := ⟨50141, by norm_num⟩, p := 615299, hp := Block49920.hp615299, r := 207303, t := 314030, hrt := by decide, hc1 := Block49920.hc1615299, hpExp := Block49920.hpExp615299, ht := by decide },
  { original := ⟨50142, by norm_num⟩, p := 615299, hp := Block49920.hp615299, r := 298587, t := 108849, hrt := by decide, hc1 := Block49920.hc1615299, hpExp := Block49920.hpExp615299, ht := by decide },
  { original := ⟨50143, by norm_num⟩, p := 615337, hp := Block49920.hp615337, r := 72334, t := 580722, hrt := by decide, hc1 := Block49920.hc1615337, hpExp := Block49920.hpExp615337, ht := by decide },
  { original := ⟨50144, by norm_num⟩, p := 615337, hp := Block49920.hp615337, r := 74880, t := 458321, hrt := by decide, hc1 := Block49920.hc1615337, hpExp := Block49920.hpExp615337, ht := by decide },
  { original := ⟨50145, by norm_num⟩, p := 615337, hp := Block49920.hp615337, r := 479458, t := 191631, hrt := by decide, hc1 := Block49920.hc1615337, hpExp := Block49920.hpExp615337, ht := by decide },
  { original := ⟨50146, by norm_num⟩, p := 615341, hp := Block49920.hp615341, r := 461523, t := 595467, hrt := by decide, hc1 := Block49920.hc1615341, hpExp := Block49920.hpExp615341, ht := by decide },
  { original := ⟨50147, by norm_num⟩, p := 615343, hp := Block49920.hp615343, r := 185094, t := 52974, hrt := by decide, hc1 := Block49920.hc1615343, hpExp := Block49920.hpExp615343, ht := by decide },
  { original := ⟨50148, by norm_num⟩, p := 615367, hp := Block49920.hp615367, r := 412774, t := 594423, hrt := by decide, hc1 := Block49920.hc1615367, hpExp := Block49920.hpExp615367, ht := by decide },
  { original := ⟨50149, by norm_num⟩, p := 615389, hp := Block49920.hp615389, r := 430593, t := 578193, hrt := by decide, hc1 := Block49920.hc1615389, hpExp := Block49920.hpExp615389, ht := by decide },
  { original := ⟨50150, by norm_num⟩, p := 615413, hp := Block49920.hp615413, r := 272085, t := 68564, hrt := by decide, hc1 := Block49920.hc1615413, hpExp := Block49920.hpExp615413, ht := by decide },
  { original := ⟨50151, by norm_num⟩, p := 615431, hp := Block49920.hp615431, r := 229749, t := 319, hrt := by decide, hc1 := Block49920.hc1615431, hpExp := Block49920.hpExp615431, ht := by decide },
  { original := ⟨50152, by norm_num⟩, p := 615473, hp := Block49920.hp615473, r := 255465, t := 612702, hrt := by decide, hc1 := Block49920.hc1615473, hpExp := Block49920.hpExp615473, ht := by decide },
  { original := ⟨50153, by norm_num⟩, p := 615473, hp := Block49920.hp615473, r := 260639, t := 259461, hrt := by decide, hc1 := Block49920.hc1615473, hpExp := Block49920.hpExp615473, ht := by decide },
  { original := ⟨50154, by norm_num⟩, p := 615473, hp := Block49920.hp615473, r := 458897, t := 358783, hrt := by decide, hc1 := Block49920.hc1615473, hpExp := Block49920.hpExp615473, ht := by decide },
  { original := ⟨50155, by norm_num⟩, p := 615491, hp := Block49920.hp615491, r := 90465, t := 44780, hrt := by decide, hc1 := Block49920.hc1615491, hpExp := Block49920.hpExp615491, ht := by decide },
  { original := ⟨50156, by norm_num⟩, p := 615493, hp := Block49920.hp615493, r := 399742, t := 375446, hrt := by decide, hc1 := Block49920.hc1615493, hpExp := Block49920.hpExp615493, ht := by decide },
  { original := ⟨50157, by norm_num⟩, p := 615497, hp := Block49920.hp615497, r := 85575, t := 539618, hrt := by decide, hc1 := Block49920.hc1615497, hpExp := Block49920.hpExp615497, ht := by decide },
  { original := ⟨50158, by norm_num⟩, p := 615509, hp := Block49920.hp615509, r := 78528, t := 297499, hrt := by decide, hc1 := Block49920.hc1615509, hpExp := Block49920.hpExp615509, ht := by decide },
  { original := ⟨50159, by norm_num⟩, p := 615521, hp := Block49920.hp615521, r := 308405, t := 135663, hrt := by decide, hc1 := Block49920.hc1615521, hpExp := Block49920.hpExp615521, ht := by decide },
  { original := ⟨50160, by norm_num⟩, p := 615539, hp := Block49920.hp615539, r := 248817, t := 517116, hrt := by decide, hc1 := Block49920.hc1615539, hpExp := Block49920.hpExp615539, ht := by decide },
  { original := ⟨50161, by norm_num⟩, p := 615607, hp := Block49920.hp615607, r := 460399, t := 123074, hrt := by decide, hc1 := Block49920.hc1615607, hpExp := Block49920.hpExp615607, ht := by decide },
  { original := ⟨50162, by norm_num⟩, p := 615617, hp := Block49920.hp615617, r := 580299, t := 196916, hrt := by decide, hc1 := Block49920.hc1615617, hpExp := Block49920.hpExp615617, ht := by decide },
  { original := ⟨50163, by norm_num⟩, p := 615623, hp := Block49920.hp615623, r := 294461, t := 373744, hrt := by decide, hc1 := Block49920.hc1615623, hpExp := Block49920.hpExp615623, ht := by decide },
  { original := ⟨50164, by norm_num⟩, p := 615661, hp := Block49920.hp615661, r := 115302, t := 563778, hrt := by decide, hc1 := Block49920.hc1615661, hpExp := Block49920.hpExp615661, ht := by decide },
  { original := ⟨50165, by norm_num⟩, p := 615677, hp := Block49920.hp615677, r := 600331, t := 453802, hrt := by decide, hc1 := Block49920.hc1615677, hpExp := Block49920.hpExp615677, ht := by decide },
  { original := ⟨50166, by norm_num⟩, p := 615679, hp := Block49920.hp615679, r := 378236, t := 601935, hrt := by decide, hc1 := Block49920.hc1615679, hpExp := Block49920.hpExp615679, ht := by decide },
  { original := ⟨50167, by norm_num⟩, p := 615709, hp := Block49920.hp615709, r := 338252, t := 605658, hrt := by decide, hc1 := Block49920.hc1615709, hpExp := Block49920.hpExp615709, ht := by decide },
  { original := ⟨50168, by norm_num⟩, p := 615709, hp := Block49920.hp615709, r := 421423, t := 52453, hrt := by decide, hc1 := Block49920.hc1615709, hpExp := Block49920.hpExp615709, ht := by decide },
  { original := ⟨50169, by norm_num⟩, p := 615709, hp := Block49920.hp615709, r := 599404, t := 573307, hrt := by decide, hc1 := Block49920.hc1615709, hpExp := Block49920.hpExp615709, ht := by decide },
  { original := ⟨50170, by norm_num⟩, p := 615721, hp := Block49920.hp615721, r := 27697, t := 63019, hrt := by decide, hc1 := Block49920.hc1615721, hpExp := Block49920.hpExp615721, ht := by decide },
  { original := ⟨50171, by norm_num⟩, p := 615731, hp := Block49920.hp615731, r := 303030, t := 464983, hrt := by decide, hc1 := Block49920.hc1615731, hpExp := Block49920.hpExp615731, ht := by decide },
  { original := ⟨50172, by norm_num⟩, p := 615731, hp := Block49920.hp615731, r := 399868, t := 327554, hrt := by decide, hc1 := Block49920.hc1615731, hpExp := Block49920.hpExp615731, ht := by decide },
  { original := ⟨50173, by norm_num⟩, p := 615731, hp := Block49920.hp615731, r := 464978, t := 438925, hrt := by decide, hc1 := Block49920.hc1615731, hpExp := Block49920.hpExp615731, ht := by decide },
  { original := ⟨50174, by norm_num⟩, p := 615749, hp := Block49920.hp615749, r := 8917, t := 361428, hrt := by decide, hc1 := Block49920.hc1615749, hpExp := Block49920.hpExp615749, ht := by decide },
  { original := ⟨50175, by norm_num⟩, p := 615749, hp := Block49920.hp615749, r := 181128, t := 381809, hrt := by decide, hc1 := Block49920.hc1615749, hpExp := Block49920.hpExp615749, ht := by decide },
  { original := ⟨50176, by norm_num⟩, p := 615749, hp := Block49920.hp615749, r := 410926, t := 488261, hrt := by decide, hc1 := Block49920.hc1615749, hpExp := Block49920.hpExp615749, ht := by decide },
  { original := ⟨50177, by norm_num⟩, p := 615761, hp := Block49920.hp615761, r := 513079, t := 259337, hrt := by decide, hc1 := Block49920.hc1615761, hpExp := Block49920.hpExp615761, ht := by decide },
  { original := ⟨50178, by norm_num⟩, p := 615773, hp := Block49920.hp615773, r := 91190, t := 593417, hrt := by decide, hc1 := Block49920.hc1615773, hpExp := Block49920.hpExp615773, ht := by decide },
  { original := ⟨50179, by norm_num⟩, p := 615793, hp := Block49920.hp615793, r := 241069, t := 106884, hrt := by decide, hc1 := Block49920.hc1615793, hpExp := Block49920.hpExp615793, ht := by decide },
  { original := ⟨50180, by norm_num⟩, p := 615799, hp := Block49920.hp615799, r := 567710, t := 603962, hrt := by decide, hc1 := Block49920.hc1615799, hpExp := Block49920.hpExp615799, ht := by decide },
  { original := ⟨50181, by norm_num⟩, p := 615821, hp := Block49920.hp615821, r := 601635, t := 121660, hrt := by decide, hc1 := Block49920.hc1615821, hpExp := Block49920.hpExp615821, ht := by decide },
  { original := ⟨50182, by norm_num⟩, p := 615827, hp := Block49920.hp615827, r := 238934, t := 78489, hrt := by decide, hc1 := Block49920.hc1615827, hpExp := Block49920.hpExp615827, ht := by decide },
  { original := ⟨50183, by norm_num⟩, p := 615829, hp := Block49920.hp615829, r := 323153, t := 158312, hrt := by decide, hc1 := Block49920.hc1615829, hpExp := Block49920.hpExp615829, ht := by decide },
  { original := ⟨50184, by norm_num⟩, p := 615833, hp := Block49920.hp615833, r := 568091, t := 217601, hrt := by decide, hc1 := Block49920.hc1615833, hpExp := Block49920.hpExp615833, ht := by decide },
  { original := ⟨50185, by norm_num⟩, p := 615869, hp := Block49920.hp615869, r := 225820, t := 57882, hrt := by decide, hc1 := Block49920.hc1615869, hpExp := Block49920.hpExp615869, ht := by decide },
  { original := ⟨50186, by norm_num⟩, p := 615883, hp := Block49920.hp615883, r := 233008, t := 213081, hrt := by decide, hc1 := Block49920.hc1615883, hpExp := Block49920.hpExp615883, ht := by decide },
  { original := ⟨50187, by norm_num⟩, p := 615887, hp := Block49920.hp615887, r := 55240, t := 309829, hrt := by decide, hc1 := Block49920.hc1615887, hpExp := Block49920.hpExp615887, ht := by decide },
  { original := ⟨50188, by norm_num⟩, p := 615907, hp := Block49920.hp615907, r := 125133, t := 177704, hrt := by decide, hc1 := Block49920.hc1615907, hpExp := Block49920.hpExp615907, ht := by decide },
  { original := ⟨50189, by norm_num⟩, p := 615919, hp := Block49920.hp615919, r := 300769, t := 7474, hrt := by decide, hc1 := Block49920.hc1615919, hpExp := Block49920.hpExp615919, ht := by decide },
  { original := ⟨50190, by norm_num⟩, p := 615941, hp := Block49920.hp615941, r := 309441, t := 594504, hrt := by decide, hc1 := Block49920.hc1615941, hpExp := Block49920.hpExp615941, ht := by decide },
  { original := ⟨50191, by norm_num⟩, p := 615971, hp := Block49920.hp615971, r := 582689, t := 201019, hrt := by decide, hc1 := Block49920.hc1615971, hpExp := Block49920.hpExp615971, ht := by decide },
  { original := ⟨50192, by norm_num⟩, p := 615997, hp := Block49920.hp615997, r := 384816, t := 359873, hrt := by decide, hc1 := Block49920.hc1615997, hpExp := Block49920.hpExp615997, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime49920 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert49920 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert49920_original : CertSeq 49920 cert49920 := by intro i; fin_cases i <;> rfl

theorem cert49920_rawRoot (i : Fin 256) : rawEval (cert49920 i).p (cert49920 i).r = 0 := by
  exact cert_rawRoot (cert49920 i)

@[simp] theorem prime49920_absNorm (i : Fin 256) :
    (prime49920 i).asIdeal.absNorm = (cert49920 i).p := by
  simp [prime49920]

@[simp] theorem prime49920_inertiaDeg (i : Fin 256) :
    (prime49920 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime49920]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert49920_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert49920_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime49920_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime49920_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
