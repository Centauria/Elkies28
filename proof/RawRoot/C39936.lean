import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block39936
theorem hp480209 : Nat.Prime 480209 := by norm_num
theorem hc1480209 : (K28Cubic.c1 : ZMod 480209) ≠ 0 := by decide
theorem hpExp480209 : ¬ 480209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480287 : Nat.Prime 480287 := by norm_num
theorem hc1480287 : (K28Cubic.c1 : ZMod 480287) ≠ 0 := by decide
theorem hpExp480287 : ¬ 480287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480299 : Nat.Prime 480299 := by norm_num
theorem hc1480299 : (K28Cubic.c1 : ZMod 480299) ≠ 0 := by decide
theorem hpExp480299 : ¬ 480299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480329 : Nat.Prime 480329 := by norm_num
theorem hc1480329 : (K28Cubic.c1 : ZMod 480329) ≠ 0 := by decide
theorem hpExp480329 : ¬ 480329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480341 : Nat.Prime 480341 := by norm_num
theorem hc1480341 : (K28Cubic.c1 : ZMod 480341) ≠ 0 := by decide
theorem hpExp480341 : ¬ 480341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480343 : Nat.Prime 480343 := by norm_num
theorem hc1480343 : (K28Cubic.c1 : ZMod 480343) ≠ 0 := by decide
theorem hpExp480343 : ¬ 480343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480367 : Nat.Prime 480367 := by norm_num
theorem hc1480367 : (K28Cubic.c1 : ZMod 480367) ≠ 0 := by decide
theorem hpExp480367 : ¬ 480367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480373 : Nat.Prime 480373 := by norm_num
theorem hc1480373 : (K28Cubic.c1 : ZMod 480373) ≠ 0 := by decide
theorem hpExp480373 : ¬ 480373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480379 : Nat.Prime 480379 := by norm_num
theorem hc1480379 : (K28Cubic.c1 : ZMod 480379) ≠ 0 := by decide
theorem hpExp480379 : ¬ 480379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480383 : Nat.Prime 480383 := by norm_num
theorem hc1480383 : (K28Cubic.c1 : ZMod 480383) ≠ 0 := by decide
theorem hpExp480383 : ¬ 480383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480419 : Nat.Prime 480419 := by norm_num
theorem hc1480419 : (K28Cubic.c1 : ZMod 480419) ≠ 0 := by decide
theorem hpExp480419 : ¬ 480419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480427 : Nat.Prime 480427 := by norm_num
theorem hc1480427 : (K28Cubic.c1 : ZMod 480427) ≠ 0 := by decide
theorem hpExp480427 : ¬ 480427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480449 : Nat.Prime 480449 := by norm_num
theorem hc1480449 : (K28Cubic.c1 : ZMod 480449) ≠ 0 := by decide
theorem hpExp480449 : ¬ 480449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480451 : Nat.Prime 480451 := by norm_num
theorem hc1480451 : (K28Cubic.c1 : ZMod 480451) ≠ 0 := by decide
theorem hpExp480451 : ¬ 480451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480461 : Nat.Prime 480461 := by norm_num
theorem hc1480461 : (K28Cubic.c1 : ZMod 480461) ≠ 0 := by decide
theorem hpExp480461 : ¬ 480461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480463 : Nat.Prime 480463 := by norm_num
theorem hc1480463 : (K28Cubic.c1 : ZMod 480463) ≠ 0 := by decide
theorem hpExp480463 : ¬ 480463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480503 : Nat.Prime 480503 := by norm_num
theorem hc1480503 : (K28Cubic.c1 : ZMod 480503) ≠ 0 := by decide
theorem hpExp480503 : ¬ 480503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480509 : Nat.Prime 480509 := by norm_num
theorem hc1480509 : (K28Cubic.c1 : ZMod 480509) ≠ 0 := by decide
theorem hpExp480509 : ¬ 480509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480517 : Nat.Prime 480517 := by norm_num
theorem hc1480517 : (K28Cubic.c1 : ZMod 480517) ≠ 0 := by decide
theorem hpExp480517 : ¬ 480517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480527 : Nat.Prime 480527 := by norm_num
theorem hc1480527 : (K28Cubic.c1 : ZMod 480527) ≠ 0 := by decide
theorem hpExp480527 : ¬ 480527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480541 : Nat.Prime 480541 := by norm_num
theorem hc1480541 : (K28Cubic.c1 : ZMod 480541) ≠ 0 := by decide
theorem hpExp480541 : ¬ 480541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480553 : Nat.Prime 480553 := by norm_num
theorem hc1480553 : (K28Cubic.c1 : ZMod 480553) ≠ 0 := by decide
theorem hpExp480553 : ¬ 480553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480563 : Nat.Prime 480563 := by norm_num
theorem hc1480563 : (K28Cubic.c1 : ZMod 480563) ≠ 0 := by decide
theorem hpExp480563 : ¬ 480563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480569 : Nat.Prime 480569 := by norm_num
theorem hc1480569 : (K28Cubic.c1 : ZMod 480569) ≠ 0 := by decide
theorem hpExp480569 : ¬ 480569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480587 : Nat.Prime 480587 := by norm_num
theorem hc1480587 : (K28Cubic.c1 : ZMod 480587) ≠ 0 := by decide
theorem hpExp480587 : ¬ 480587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480647 : Nat.Prime 480647 := by norm_num
theorem hc1480647 : (K28Cubic.c1 : ZMod 480647) ≠ 0 := by decide
theorem hpExp480647 : ¬ 480647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480661 : Nat.Prime 480661 := by norm_num
theorem hc1480661 : (K28Cubic.c1 : ZMod 480661) ≠ 0 := by decide
theorem hpExp480661 : ¬ 480661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480713 : Nat.Prime 480713 := by norm_num
theorem hc1480713 : (K28Cubic.c1 : ZMod 480713) ≠ 0 := by decide
theorem hpExp480713 : ¬ 480713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480731 : Nat.Prime 480731 := by norm_num
theorem hc1480731 : (K28Cubic.c1 : ZMod 480731) ≠ 0 := by decide
theorem hpExp480731 : ¬ 480731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480773 : Nat.Prime 480773 := by norm_num
theorem hc1480773 : (K28Cubic.c1 : ZMod 480773) ≠ 0 := by decide
theorem hpExp480773 : ¬ 480773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480827 : Nat.Prime 480827 := by norm_num
theorem hc1480827 : (K28Cubic.c1 : ZMod 480827) ≠ 0 := by decide
theorem hpExp480827 : ¬ 480827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480839 : Nat.Prime 480839 := by norm_num
theorem hc1480839 : (K28Cubic.c1 : ZMod 480839) ≠ 0 := by decide
theorem hpExp480839 : ¬ 480839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480881 : Nat.Prime 480881 := by norm_num
theorem hc1480881 : (K28Cubic.c1 : ZMod 480881) ≠ 0 := by decide
theorem hpExp480881 : ¬ 480881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480911 : Nat.Prime 480911 := by norm_num
theorem hc1480911 : (K28Cubic.c1 : ZMod 480911) ≠ 0 := by decide
theorem hpExp480911 : ¬ 480911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480937 : Nat.Prime 480937 := by norm_num
theorem hc1480937 : (K28Cubic.c1 : ZMod 480937) ≠ 0 := by decide
theorem hpExp480937 : ¬ 480937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480941 : Nat.Prime 480941 := by norm_num
theorem hc1480941 : (K28Cubic.c1 : ZMod 480941) ≠ 0 := by decide
theorem hpExp480941 : ¬ 480941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480959 : Nat.Prime 480959 := by norm_num
theorem hc1480959 : (K28Cubic.c1 : ZMod 480959) ≠ 0 := by decide
theorem hpExp480959 : ¬ 480959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480967 : Nat.Prime 480967 := by norm_num
theorem hc1480967 : (K28Cubic.c1 : ZMod 480967) ≠ 0 := by decide
theorem hpExp480967 : ¬ 480967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480979 : Nat.Prime 480979 := by norm_num
theorem hc1480979 : (K28Cubic.c1 : ZMod 480979) ≠ 0 := by decide
theorem hpExp480979 : ¬ 480979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480989 : Nat.Prime 480989 := by norm_num
theorem hc1480989 : (K28Cubic.c1 : ZMod 480989) ≠ 0 := by decide
theorem hpExp480989 : ¬ 480989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481001 : Nat.Prime 481001 := by norm_num
theorem hc1481001 : (K28Cubic.c1 : ZMod 481001) ≠ 0 := by decide
theorem hpExp481001 : ¬ 481001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481003 : Nat.Prime 481003 := by norm_num
theorem hc1481003 : (K28Cubic.c1 : ZMod 481003) ≠ 0 := by decide
theorem hpExp481003 : ¬ 481003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481009 : Nat.Prime 481009 := by norm_num
theorem hc1481009 : (K28Cubic.c1 : ZMod 481009) ≠ 0 := by decide
theorem hpExp481009 : ¬ 481009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481021 : Nat.Prime 481021 := by norm_num
theorem hc1481021 : (K28Cubic.c1 : ZMod 481021) ≠ 0 := by decide
theorem hpExp481021 : ¬ 481021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481043 : Nat.Prime 481043 := by norm_num
theorem hc1481043 : (K28Cubic.c1 : ZMod 481043) ≠ 0 := by decide
theorem hpExp481043 : ¬ 481043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481051 : Nat.Prime 481051 := by norm_num
theorem hc1481051 : (K28Cubic.c1 : ZMod 481051) ≠ 0 := by decide
theorem hpExp481051 : ¬ 481051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481087 : Nat.Prime 481087 := by norm_num
theorem hc1481087 : (K28Cubic.c1 : ZMod 481087) ≠ 0 := by decide
theorem hpExp481087 : ¬ 481087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481097 : Nat.Prime 481097 := by norm_num
theorem hc1481097 : (K28Cubic.c1 : ZMod 481097) ≠ 0 := by decide
theorem hpExp481097 : ¬ 481097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481109 : Nat.Prime 481109 := by norm_num
theorem hc1481109 : (K28Cubic.c1 : ZMod 481109) ≠ 0 := by decide
theorem hpExp481109 : ¬ 481109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481123 : Nat.Prime 481123 := by norm_num
theorem hc1481123 : (K28Cubic.c1 : ZMod 481123) ≠ 0 := by decide
theorem hpExp481123 : ¬ 481123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481133 : Nat.Prime 481133 := by norm_num
theorem hc1481133 : (K28Cubic.c1 : ZMod 481133) ≠ 0 := by decide
theorem hpExp481133 : ¬ 481133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481141 : Nat.Prime 481141 := by norm_num
theorem hc1481141 : (K28Cubic.c1 : ZMod 481141) ≠ 0 := by decide
theorem hpExp481141 : ¬ 481141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481147 : Nat.Prime 481147 := by norm_num
theorem hc1481147 : (K28Cubic.c1 : ZMod 481147) ≠ 0 := by decide
theorem hpExp481147 : ¬ 481147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481153 : Nat.Prime 481153 := by norm_num
theorem hc1481153 : (K28Cubic.c1 : ZMod 481153) ≠ 0 := by decide
theorem hpExp481153 : ¬ 481153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481157 : Nat.Prime 481157 := by norm_num
theorem hc1481157 : (K28Cubic.c1 : ZMod 481157) ≠ 0 := by decide
theorem hpExp481157 : ¬ 481157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481181 : Nat.Prime 481181 := by norm_num
theorem hc1481181 : (K28Cubic.c1 : ZMod 481181) ≠ 0 := by decide
theorem hpExp481181 : ¬ 481181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481211 : Nat.Prime 481211 := by norm_num
theorem hc1481211 : (K28Cubic.c1 : ZMod 481211) ≠ 0 := by decide
theorem hpExp481211 : ¬ 481211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481231 : Nat.Prime 481231 := by norm_num
theorem hc1481231 : (K28Cubic.c1 : ZMod 481231) ≠ 0 := by decide
theorem hpExp481231 : ¬ 481231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481249 : Nat.Prime 481249 := by norm_num
theorem hc1481249 : (K28Cubic.c1 : ZMod 481249) ≠ 0 := by decide
theorem hpExp481249 : ¬ 481249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481297 : Nat.Prime 481297 := by norm_num
theorem hc1481297 : (K28Cubic.c1 : ZMod 481297) ≠ 0 := by decide
theorem hpExp481297 : ¬ 481297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481303 : Nat.Prime 481303 := by norm_num
theorem hc1481303 : (K28Cubic.c1 : ZMod 481303) ≠ 0 := by decide
theorem hpExp481303 : ¬ 481303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481343 : Nat.Prime 481343 := by norm_num
theorem hc1481343 : (K28Cubic.c1 : ZMod 481343) ≠ 0 := by decide
theorem hpExp481343 : ¬ 481343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481373 : Nat.Prime 481373 := by norm_num
theorem hc1481373 : (K28Cubic.c1 : ZMod 481373) ≠ 0 := by decide
theorem hpExp481373 : ¬ 481373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481387 : Nat.Prime 481387 := by norm_num
theorem hc1481387 : (K28Cubic.c1 : ZMod 481387) ≠ 0 := by decide
theorem hpExp481387 : ¬ 481387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481409 : Nat.Prime 481409 := by norm_num
theorem hc1481409 : (K28Cubic.c1 : ZMod 481409) ≠ 0 := by decide
theorem hpExp481409 : ¬ 481409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481433 : Nat.Prime 481433 := by norm_num
theorem hc1481433 : (K28Cubic.c1 : ZMod 481433) ≠ 0 := by decide
theorem hpExp481433 : ¬ 481433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481447 : Nat.Prime 481447 := by norm_num
theorem hc1481447 : (K28Cubic.c1 : ZMod 481447) ≠ 0 := by decide
theorem hpExp481447 : ¬ 481447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481513 : Nat.Prime 481513 := by norm_num
theorem hc1481513 : (K28Cubic.c1 : ZMod 481513) ≠ 0 := by decide
theorem hpExp481513 : ¬ 481513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481549 : Nat.Prime 481549 := by norm_num
theorem hc1481549 : (K28Cubic.c1 : ZMod 481549) ≠ 0 := by decide
theorem hpExp481549 : ¬ 481549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481571 : Nat.Prime 481571 := by norm_num
theorem hc1481571 : (K28Cubic.c1 : ZMod 481571) ≠ 0 := by decide
theorem hpExp481571 : ¬ 481571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481577 : Nat.Prime 481577 := by norm_num
theorem hc1481577 : (K28Cubic.c1 : ZMod 481577) ≠ 0 := by decide
theorem hpExp481577 : ¬ 481577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481589 : Nat.Prime 481589 := by norm_num
theorem hc1481589 : (K28Cubic.c1 : ZMod 481589) ≠ 0 := by decide
theorem hpExp481589 : ¬ 481589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481633 : Nat.Prime 481633 := by norm_num
theorem hc1481633 : (K28Cubic.c1 : ZMod 481633) ≠ 0 := by decide
theorem hpExp481633 : ¬ 481633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481639 : Nat.Prime 481639 := by norm_num
theorem hc1481639 : (K28Cubic.c1 : ZMod 481639) ≠ 0 := by decide
theorem hpExp481639 : ¬ 481639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481651 : Nat.Prime 481651 := by norm_num
theorem hc1481651 : (K28Cubic.c1 : ZMod 481651) ≠ 0 := by decide
theorem hpExp481651 : ¬ 481651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481667 : Nat.Prime 481667 := by norm_num
theorem hc1481667 : (K28Cubic.c1 : ZMod 481667) ≠ 0 := by decide
theorem hpExp481667 : ¬ 481667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481681 : Nat.Prime 481681 := by norm_num
theorem hc1481681 : (K28Cubic.c1 : ZMod 481681) ≠ 0 := by decide
theorem hpExp481681 : ¬ 481681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481697 : Nat.Prime 481697 := by norm_num
theorem hc1481697 : (K28Cubic.c1 : ZMod 481697) ≠ 0 := by decide
theorem hpExp481697 : ¬ 481697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481699 : Nat.Prime 481699 := by norm_num
theorem hc1481699 : (K28Cubic.c1 : ZMod 481699) ≠ 0 := by decide
theorem hpExp481699 : ¬ 481699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481753 : Nat.Prime 481753 := by norm_num
theorem hc1481753 : (K28Cubic.c1 : ZMod 481753) ≠ 0 := by decide
theorem hpExp481753 : ¬ 481753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481801 : Nat.Prime 481801 := by norm_num
theorem hc1481801 : (K28Cubic.c1 : ZMod 481801) ≠ 0 := by decide
theorem hpExp481801 : ¬ 481801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481807 : Nat.Prime 481807 := by norm_num
theorem hc1481807 : (K28Cubic.c1 : ZMod 481807) ≠ 0 := by decide
theorem hpExp481807 : ¬ 481807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481843 : Nat.Prime 481843 := by norm_num
theorem hc1481843 : (K28Cubic.c1 : ZMod 481843) ≠ 0 := by decide
theorem hpExp481843 : ¬ 481843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481847 : Nat.Prime 481847 := by norm_num
theorem hc1481847 : (K28Cubic.c1 : ZMod 481847) ≠ 0 := by decide
theorem hpExp481847 : ¬ 481847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481867 : Nat.Prime 481867 := by norm_num
theorem hc1481867 : (K28Cubic.c1 : ZMod 481867) ≠ 0 := by decide
theorem hpExp481867 : ¬ 481867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481883 : Nat.Prime 481883 := by norm_num
theorem hc1481883 : (K28Cubic.c1 : ZMod 481883) ≠ 0 := by decide
theorem hpExp481883 : ¬ 481883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481939 : Nat.Prime 481939 := by norm_num
theorem hc1481939 : (K28Cubic.c1 : ZMod 481939) ≠ 0 := by decide
theorem hpExp481939 : ¬ 481939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481963 : Nat.Prime 481963 := by norm_num
theorem hc1481963 : (K28Cubic.c1 : ZMod 481963) ≠ 0 := by decide
theorem hpExp481963 : ¬ 481963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp481997 : Nat.Prime 481997 := by norm_num
theorem hc1481997 : (K28Cubic.c1 : ZMod 481997) ≠ 0 := by decide
theorem hpExp481997 : ¬ 481997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 481997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482021 : Nat.Prime 482021 := by norm_num
theorem hc1482021 : (K28Cubic.c1 : ZMod 482021) ≠ 0 := by decide
theorem hpExp482021 : ¬ 482021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482033 : Nat.Prime 482033 := by norm_num
theorem hc1482033 : (K28Cubic.c1 : ZMod 482033) ≠ 0 := by decide
theorem hpExp482033 : ¬ 482033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482071 : Nat.Prime 482071 := by norm_num
theorem hc1482071 : (K28Cubic.c1 : ZMod 482071) ≠ 0 := by decide
theorem hpExp482071 : ¬ 482071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482093 : Nat.Prime 482093 := by norm_num
theorem hc1482093 : (K28Cubic.c1 : ZMod 482093) ≠ 0 := by decide
theorem hpExp482093 : ¬ 482093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482099 : Nat.Prime 482099 := by norm_num
theorem hc1482099 : (K28Cubic.c1 : ZMod 482099) ≠ 0 := by decide
theorem hpExp482099 : ¬ 482099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482117 : Nat.Prime 482117 := by norm_num
theorem hc1482117 : (K28Cubic.c1 : ZMod 482117) ≠ 0 := by decide
theorem hpExp482117 : ¬ 482117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482179 : Nat.Prime 482179 := by norm_num
theorem hc1482179 : (K28Cubic.c1 : ZMod 482179) ≠ 0 := by decide
theorem hpExp482179 : ¬ 482179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482203 : Nat.Prime 482203 := by norm_num
theorem hc1482203 : (K28Cubic.c1 : ZMod 482203) ≠ 0 := by decide
theorem hpExp482203 : ¬ 482203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482233 : Nat.Prime 482233 := by norm_num
theorem hc1482233 : (K28Cubic.c1 : ZMod 482233) ≠ 0 := by decide
theorem hpExp482233 : ¬ 482233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482243 : Nat.Prime 482243 := by norm_num
theorem hc1482243 : (K28Cubic.c1 : ZMod 482243) ≠ 0 := by decide
theorem hpExp482243 : ¬ 482243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482309 : Nat.Prime 482309 := by norm_num
theorem hc1482309 : (K28Cubic.c1 : ZMod 482309) ≠ 0 := by decide
theorem hpExp482309 : ¬ 482309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482347 : Nat.Prime 482347 := by norm_num
theorem hc1482347 : (K28Cubic.c1 : ZMod 482347) ≠ 0 := by decide
theorem hpExp482347 : ¬ 482347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482359 : Nat.Prime 482359 := by norm_num
theorem hc1482359 : (K28Cubic.c1 : ZMod 482359) ≠ 0 := by decide
theorem hpExp482359 : ¬ 482359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482371 : Nat.Prime 482371 := by norm_num
theorem hc1482371 : (K28Cubic.c1 : ZMod 482371) ≠ 0 := by decide
theorem hpExp482371 : ¬ 482371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482387 : Nat.Prime 482387 := by norm_num
theorem hc1482387 : (K28Cubic.c1 : ZMod 482387) ≠ 0 := by decide
theorem hpExp482387 : ¬ 482387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482399 : Nat.Prime 482399 := by norm_num
theorem hc1482399 : (K28Cubic.c1 : ZMod 482399) ≠ 0 := by decide
theorem hpExp482399 : ¬ 482399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482401 : Nat.Prime 482401 := by norm_num
theorem hc1482401 : (K28Cubic.c1 : ZMod 482401) ≠ 0 := by decide
theorem hpExp482401 : ¬ 482401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482413 : Nat.Prime 482413 := by norm_num
theorem hc1482413 : (K28Cubic.c1 : ZMod 482413) ≠ 0 := by decide
theorem hpExp482413 : ¬ 482413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482423 : Nat.Prime 482423 := by norm_num
theorem hc1482423 : (K28Cubic.c1 : ZMod 482423) ≠ 0 := by decide
theorem hpExp482423 : ¬ 482423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482437 : Nat.Prime 482437 := by norm_num
theorem hc1482437 : (K28Cubic.c1 : ZMod 482437) ≠ 0 := by decide
theorem hpExp482437 : ¬ 482437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482483 : Nat.Prime 482483 := by norm_num
theorem hc1482483 : (K28Cubic.c1 : ZMod 482483) ≠ 0 := by decide
theorem hpExp482483 : ¬ 482483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482501 : Nat.Prime 482501 := by norm_num
theorem hc1482501 : (K28Cubic.c1 : ZMod 482501) ≠ 0 := by decide
theorem hpExp482501 : ¬ 482501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482507 : Nat.Prime 482507 := by norm_num
theorem hc1482507 : (K28Cubic.c1 : ZMod 482507) ≠ 0 := by decide
theorem hpExp482507 : ¬ 482507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482513 : Nat.Prime 482513 := by norm_num
theorem hc1482513 : (K28Cubic.c1 : ZMod 482513) ≠ 0 := by decide
theorem hpExp482513 : ¬ 482513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482519 : Nat.Prime 482519 := by norm_num
theorem hc1482519 : (K28Cubic.c1 : ZMod 482519) ≠ 0 := by decide
theorem hpExp482519 : ¬ 482519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482593 : Nat.Prime 482593 := by norm_num
theorem hc1482593 : (K28Cubic.c1 : ZMod 482593) ≠ 0 := by decide
theorem hpExp482593 : ¬ 482593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482621 : Nat.Prime 482621 := by norm_num
theorem hc1482621 : (K28Cubic.c1 : ZMod 482621) ≠ 0 := by decide
theorem hpExp482621 : ¬ 482621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482659 : Nat.Prime 482659 := by norm_num
theorem hc1482659 : (K28Cubic.c1 : ZMod 482659) ≠ 0 := by decide
theorem hpExp482659 : ¬ 482659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482663 : Nat.Prime 482663 := by norm_num
theorem hc1482663 : (K28Cubic.c1 : ZMod 482663) ≠ 0 := by decide
theorem hpExp482663 : ¬ 482663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482683 : Nat.Prime 482683 := by norm_num
theorem hc1482683 : (K28Cubic.c1 : ZMod 482683) ≠ 0 := by decide
theorem hpExp482683 : ¬ 482683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482687 : Nat.Prime 482687 := by norm_num
theorem hc1482687 : (K28Cubic.c1 : ZMod 482687) ≠ 0 := by decide
theorem hpExp482687 : ¬ 482687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482707 : Nat.Prime 482707 := by norm_num
theorem hc1482707 : (K28Cubic.c1 : ZMod 482707) ≠ 0 := by decide
theorem hpExp482707 : ¬ 482707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482711 : Nat.Prime 482711 := by norm_num
theorem hc1482711 : (K28Cubic.c1 : ZMod 482711) ≠ 0 := by decide
theorem hpExp482711 : ¬ 482711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482717 : Nat.Prime 482717 := by norm_num
theorem hc1482717 : (K28Cubic.c1 : ZMod 482717) ≠ 0 := by decide
theorem hpExp482717 : ¬ 482717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482719 : Nat.Prime 482719 := by norm_num
theorem hc1482719 : (K28Cubic.c1 : ZMod 482719) ≠ 0 := by decide
theorem hpExp482719 : ¬ 482719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482743 : Nat.Prime 482743 := by norm_num
theorem hc1482743 : (K28Cubic.c1 : ZMod 482743) ≠ 0 := by decide
theorem hpExp482743 : ¬ 482743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482759 : Nat.Prime 482759 := by norm_num
theorem hc1482759 : (K28Cubic.c1 : ZMod 482759) ≠ 0 := by decide
theorem hpExp482759 : ¬ 482759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482773 : Nat.Prime 482773 := by norm_num
theorem hc1482773 : (K28Cubic.c1 : ZMod 482773) ≠ 0 := by decide
theorem hpExp482773 : ¬ 482773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482789 : Nat.Prime 482789 := by norm_num
theorem hc1482789 : (K28Cubic.c1 : ZMod 482789) ≠ 0 := by decide
theorem hpExp482789 : ¬ 482789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482803 : Nat.Prime 482803 := by norm_num
theorem hc1482803 : (K28Cubic.c1 : ZMod 482803) ≠ 0 := by decide
theorem hpExp482803 : ¬ 482803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482819 : Nat.Prime 482819 := by norm_num
theorem hc1482819 : (K28Cubic.c1 : ZMod 482819) ≠ 0 := by decide
theorem hpExp482819 : ¬ 482819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482827 : Nat.Prime 482827 := by norm_num
theorem hc1482827 : (K28Cubic.c1 : ZMod 482827) ≠ 0 := by decide
theorem hpExp482827 : ¬ 482827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482837 : Nat.Prime 482837 := by norm_num
theorem hc1482837 : (K28Cubic.c1 : ZMod 482837) ≠ 0 := by decide
theorem hpExp482837 : ¬ 482837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482861 : Nat.Prime 482861 := by norm_num
theorem hc1482861 : (K28Cubic.c1 : ZMod 482861) ≠ 0 := by decide
theorem hpExp482861 : ¬ 482861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482873 : Nat.Prime 482873 := by norm_num
theorem hc1482873 : (K28Cubic.c1 : ZMod 482873) ≠ 0 := by decide
theorem hpExp482873 : ¬ 482873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482897 : Nat.Prime 482897 := by norm_num
theorem hc1482897 : (K28Cubic.c1 : ZMod 482897) ≠ 0 := by decide
theorem hpExp482897 : ¬ 482897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482899 : Nat.Prime 482899 := by norm_num
theorem hc1482899 : (K28Cubic.c1 : ZMod 482899) ≠ 0 := by decide
theorem hpExp482899 : ¬ 482899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482917 : Nat.Prime 482917 := by norm_num
theorem hc1482917 : (K28Cubic.c1 : ZMod 482917) ≠ 0 := by decide
theorem hpExp482917 : ¬ 482917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482941 : Nat.Prime 482941 := by norm_num
theorem hc1482941 : (K28Cubic.c1 : ZMod 482941) ≠ 0 := by decide
theorem hpExp482941 : ¬ 482941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482947 : Nat.Prime 482947 := by norm_num
theorem hc1482947 : (K28Cubic.c1 : ZMod 482947) ≠ 0 := by decide
theorem hpExp482947 : ¬ 482947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp482971 : Nat.Prime 482971 := by norm_num
theorem hc1482971 : (K28Cubic.c1 : ZMod 482971) ≠ 0 := by decide
theorem hpExp482971 : ¬ 482971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 482971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483017 : Nat.Prime 483017 := by norm_num
theorem hc1483017 : (K28Cubic.c1 : ZMod 483017) ≠ 0 := by decide
theorem hpExp483017 : ¬ 483017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483031 : Nat.Prime 483031 := by norm_num
theorem hc1483031 : (K28Cubic.c1 : ZMod 483031) ≠ 0 := by decide
theorem hpExp483031 : ¬ 483031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483061 : Nat.Prime 483061 := by norm_num
theorem hc1483061 : (K28Cubic.c1 : ZMod 483061) ≠ 0 := by decide
theorem hpExp483061 : ¬ 483061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483071 : Nat.Prime 483071 := by norm_num
theorem hc1483071 : (K28Cubic.c1 : ZMod 483071) ≠ 0 := by decide
theorem hpExp483071 : ¬ 483071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483127 : Nat.Prime 483127 := by norm_num
theorem hc1483127 : (K28Cubic.c1 : ZMod 483127) ≠ 0 := by decide
theorem hpExp483127 : ¬ 483127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483139 : Nat.Prime 483139 := by norm_num
theorem hc1483139 : (K28Cubic.c1 : ZMod 483139) ≠ 0 := by decide
theorem hpExp483139 : ¬ 483139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483163 : Nat.Prime 483163 := by norm_num
theorem hc1483163 : (K28Cubic.c1 : ZMod 483163) ≠ 0 := by decide
theorem hpExp483163 : ¬ 483163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483167 : Nat.Prime 483167 := by norm_num
theorem hc1483167 : (K28Cubic.c1 : ZMod 483167) ≠ 0 := by decide
theorem hpExp483167 : ¬ 483167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483179 : Nat.Prime 483179 := by norm_num
theorem hc1483179 : (K28Cubic.c1 : ZMod 483179) ≠ 0 := by decide
theorem hpExp483179 : ¬ 483179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483209 : Nat.Prime 483209 := by norm_num
theorem hc1483209 : (K28Cubic.c1 : ZMod 483209) ≠ 0 := by decide
theorem hpExp483209 : ¬ 483209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483211 : Nat.Prime 483211 := by norm_num
theorem hc1483211 : (K28Cubic.c1 : ZMod 483211) ≠ 0 := by decide
theorem hpExp483211 : ¬ 483211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483221 : Nat.Prime 483221 := by norm_num
theorem hc1483221 : (K28Cubic.c1 : ZMod 483221) ≠ 0 := by decide
theorem hpExp483221 : ¬ 483221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483229 : Nat.Prime 483229 := by norm_num
theorem hc1483229 : (K28Cubic.c1 : ZMod 483229) ≠ 0 := by decide
theorem hpExp483229 : ¬ 483229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483233 : Nat.Prime 483233 := by norm_num
theorem hc1483233 : (K28Cubic.c1 : ZMod 483233) ≠ 0 := by decide
theorem hpExp483233 : ¬ 483233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483239 : Nat.Prime 483239 := by norm_num
theorem hc1483239 : (K28Cubic.c1 : ZMod 483239) ≠ 0 := by decide
theorem hpExp483239 : ¬ 483239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483247 : Nat.Prime 483247 := by norm_num
theorem hc1483247 : (K28Cubic.c1 : ZMod 483247) ≠ 0 := by decide
theorem hpExp483247 : ¬ 483247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483251 : Nat.Prime 483251 := by norm_num
theorem hc1483251 : (K28Cubic.c1 : ZMod 483251) ≠ 0 := by decide
theorem hpExp483251 : ¬ 483251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483281 : Nat.Prime 483281 := by norm_num
theorem hc1483281 : (K28Cubic.c1 : ZMod 483281) ≠ 0 := by decide
theorem hpExp483281 : ¬ 483281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483289 : Nat.Prime 483289 := by norm_num
theorem hc1483289 : (K28Cubic.c1 : ZMod 483289) ≠ 0 := by decide
theorem hpExp483289 : ¬ 483289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483317 : Nat.Prime 483317 := by norm_num
theorem hc1483317 : (K28Cubic.c1 : ZMod 483317) ≠ 0 := by decide
theorem hpExp483317 : ¬ 483317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483323 : Nat.Prime 483323 := by norm_num
theorem hc1483323 : (K28Cubic.c1 : ZMod 483323) ≠ 0 := by decide
theorem hpExp483323 : ¬ 483323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483337 : Nat.Prime 483337 := by norm_num
theorem hc1483337 : (K28Cubic.c1 : ZMod 483337) ≠ 0 := by decide
theorem hpExp483337 : ¬ 483337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483347 : Nat.Prime 483347 := by norm_num
theorem hc1483347 : (K28Cubic.c1 : ZMod 483347) ≠ 0 := by decide
theorem hpExp483347 : ¬ 483347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483367 : Nat.Prime 483367 := by norm_num
theorem hc1483367 : (K28Cubic.c1 : ZMod 483367) ≠ 0 := by decide
theorem hpExp483367 : ¬ 483367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483389 : Nat.Prime 483389 := by norm_num
theorem hc1483389 : (K28Cubic.c1 : ZMod 483389) ≠ 0 := by decide
theorem hpExp483389 : ¬ 483389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483397 : Nat.Prime 483397 := by norm_num
theorem hc1483397 : (K28Cubic.c1 : ZMod 483397) ≠ 0 := by decide
theorem hpExp483397 : ¬ 483397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483407 : Nat.Prime 483407 := by norm_num
theorem hc1483407 : (K28Cubic.c1 : ZMod 483407) ≠ 0 := by decide
theorem hpExp483407 : ¬ 483407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483409 : Nat.Prime 483409 := by norm_num
theorem hc1483409 : (K28Cubic.c1 : ZMod 483409) ≠ 0 := by decide
theorem hpExp483409 : ¬ 483409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block39936

/-- Raw-root certificates 39936 through 40191; original columns are stored explicitly. -/
def cert39936 : Fin 256 → RootCert := ![
  { original := ⟨39953, by norm_num⟩, p := 480209, hp := Block39936.hp480209, r := 117719, t := 460942, hrt := by decide, hc1 := Block39936.hc1480209, hpExp := Block39936.hpExp480209, ht := by decide },
  { original := ⟨39954, by norm_num⟩, p := 480287, hp := Block39936.hp480287, r := 154470, t := 454479, hrt := by decide, hc1 := Block39936.hc1480287, hpExp := Block39936.hpExp480287, ht := by decide },
  { original := ⟨39955, by norm_num⟩, p := 480299, hp := Block39936.hp480299, r := 393689, t := 7429, hrt := by decide, hc1 := Block39936.hc1480299, hpExp := Block39936.hpExp480299, ht := by decide },
  { original := ⟨39956, by norm_num⟩, p := 480329, hp := Block39936.hp480329, r := 36473, t := 262539, hrt := by decide, hc1 := Block39936.hc1480329, hpExp := Block39936.hpExp480329, ht := by decide },
  { original := ⟨39957, by norm_num⟩, p := 480329, hp := Block39936.hp480329, r := 220844, t := 373702, hrt := by decide, hc1 := Block39936.hc1480329, hpExp := Block39936.hpExp480329, ht := by decide },
  { original := ⟨39958, by norm_num⟩, p := 480329, hp := Block39936.hp480329, r := 385538, t := 324417, hrt := by decide, hc1 := Block39936.hc1480329, hpExp := Block39936.hpExp480329, ht := by decide },
  { original := ⟨39959, by norm_num⟩, p := 480341, hp := Block39936.hp480341, r := 139153, t := 476959, hrt := by decide, hc1 := Block39936.hc1480341, hpExp := Block39936.hpExp480341, ht := by decide },
  { original := ⟨39960, by norm_num⟩, p := 480343, hp := Block39936.hp480343, r := 157272, t := 52405, hrt := by decide, hc1 := Block39936.hc1480343, hpExp := Block39936.hpExp480343, ht := by decide },
  { original := ⟨39961, by norm_num⟩, p := 480367, hp := Block39936.hp480367, r := 321931, t := 320957, hrt := by decide, hc1 := Block39936.hc1480367, hpExp := Block39936.hpExp480367, ht := by decide },
  { original := ⟨39962, by norm_num⟩, p := 480373, hp := Block39936.hp480373, r := 365792, t := 166064, hrt := by decide, hc1 := Block39936.hc1480373, hpExp := Block39936.hpExp480373, ht := by decide },
  { original := ⟨39963, by norm_num⟩, p := 480379, hp := Block39936.hp480379, r := 74496, t := 294927, hrt := by decide, hc1 := Block39936.hc1480379, hpExp := Block39936.hpExp480379, ht := by decide },
  { original := ⟨39964, by norm_num⟩, p := 480379, hp := Block39936.hp480379, r := 110733, t := 141567, hrt := by decide, hc1 := Block39936.hc1480379, hpExp := Block39936.hpExp480379, ht := by decide },
  { original := ⟨39965, by norm_num⟩, p := 480379, hp := Block39936.hp480379, r := 331134, t := 43885, hrt := by decide, hc1 := Block39936.hc1480379, hpExp := Block39936.hpExp480379, ht := by decide },
  { original := ⟨39966, by norm_num⟩, p := 480383, hp := Block39936.hp480383, r := 174156, t := 23106, hrt := by decide, hc1 := Block39936.hc1480383, hpExp := Block39936.hpExp480383, ht := by decide },
  { original := ⟨39967, by norm_num⟩, p := 480383, hp := Block39936.hp480383, r := 237614, t := 113520, hrt := by decide, hc1 := Block39936.hc1480383, hpExp := Block39936.hpExp480383, ht := by decide },
  { original := ⟨39968, by norm_num⟩, p := 480383, hp := Block39936.hp480383, r := 290905, t := 343757, hrt := by decide, hc1 := Block39936.hc1480383, hpExp := Block39936.hpExp480383, ht := by decide },
  { original := ⟨39969, by norm_num⟩, p := 480419, hp := Block39936.hp480419, r := 446295, t := 448975, hrt := by decide, hc1 := Block39936.hc1480419, hpExp := Block39936.hpExp480419, ht := by decide },
  { original := ⟨39970, by norm_num⟩, p := 480427, hp := Block39936.hp480427, r := 57188, t := 4773, hrt := by decide, hc1 := Block39936.hc1480427, hpExp := Block39936.hpExp480427, ht := by decide },
  { original := ⟨39971, by norm_num⟩, p := 480449, hp := Block39936.hp480449, r := 418228, t := 129228, hrt := by decide, hc1 := Block39936.hc1480449, hpExp := Block39936.hpExp480449, ht := by decide },
  { original := ⟨39972, by norm_num⟩, p := 480451, hp := Block39936.hp480451, r := 63886, t := 244276, hrt := by decide, hc1 := Block39936.hc1480451, hpExp := Block39936.hpExp480451, ht := by decide },
  { original := ⟨39973, by norm_num⟩, p := 480461, hp := Block39936.hp480461, r := 64099, t := 137759, hrt := by decide, hc1 := Block39936.hc1480461, hpExp := Block39936.hpExp480461, ht := by decide },
  { original := ⟨39974, by norm_num⟩, p := 480461, hp := Block39936.hp480461, r := 130265, t := 383724, hrt := by decide, hc1 := Block39936.hc1480461, hpExp := Block39936.hpExp480461, ht := by decide },
  { original := ⟨39975, by norm_num⟩, p := 480461, hp := Block39936.hp480461, r := 238155, t := 439439, hrt := by decide, hc1 := Block39936.hc1480461, hpExp := Block39936.hpExp480461, ht := by decide },
  { original := ⟨39976, by norm_num⟩, p := 480463, hp := Block39936.hp480463, r := 170892, t := 421823, hrt := by decide, hc1 := Block39936.hc1480463, hpExp := Block39936.hpExp480463, ht := by decide },
  { original := ⟨39977, by norm_num⟩, p := 480503, hp := Block39936.hp480503, r := 308343, t := 239381, hrt := by decide, hc1 := Block39936.hc1480503, hpExp := Block39936.hpExp480503, ht := by decide },
  { original := ⟨39978, by norm_num⟩, p := 480509, hp := Block39936.hp480509, r := 95953, t := 294200, hrt := by decide, hc1 := Block39936.hc1480509, hpExp := Block39936.hpExp480509, ht := by decide },
  { original := ⟨39979, by norm_num⟩, p := 480517, hp := Block39936.hp480517, r := 62079, t := 392570, hrt := by decide, hc1 := Block39936.hc1480517, hpExp := Block39936.hpExp480517, ht := by decide },
  { original := ⟨39980, by norm_num⟩, p := 480517, hp := Block39936.hp480517, r := 72649, t := 357545, hrt := by decide, hc1 := Block39936.hc1480517, hpExp := Block39936.hpExp480517, ht := by decide },
  { original := ⟨39981, by norm_num⟩, p := 480517, hp := Block39936.hp480517, r := 380171, t := 210919, hrt := by decide, hc1 := Block39936.hc1480517, hpExp := Block39936.hpExp480517, ht := by decide },
  { original := ⟨39982, by norm_num⟩, p := 480527, hp := Block39936.hp480527, r := 154316, t := 421226, hrt := by decide, hc1 := Block39936.hc1480527, hpExp := Block39936.hpExp480527, ht := by decide },
  { original := ⟨39983, by norm_num⟩, p := 480541, hp := Block39936.hp480541, r := 289848, t := 132736, hrt := by decide, hc1 := Block39936.hc1480541, hpExp := Block39936.hpExp480541, ht := by decide },
  { original := ⟨39984, by norm_num⟩, p := 480553, hp := Block39936.hp480553, r := 123720, t := 311502, hrt := by decide, hc1 := Block39936.hc1480553, hpExp := Block39936.hpExp480553, ht := by decide },
  { original := ⟨39985, by norm_num⟩, p := 480563, hp := Block39936.hp480563, r := 369103, t := 118084, hrt := by decide, hc1 := Block39936.hc1480563, hpExp := Block39936.hpExp480563, ht := by decide },
  { original := ⟨39986, by norm_num⟩, p := 480569, hp := Block39936.hp480569, r := 244430, t := 229337, hrt := by decide, hc1 := Block39936.hc1480569, hpExp := Block39936.hpExp480569, ht := by decide },
  { original := ⟨39987, by norm_num⟩, p := 480587, hp := Block39936.hp480587, r := 22164, t := 391658, hrt := by decide, hc1 := Block39936.hc1480587, hpExp := Block39936.hpExp480587, ht := by decide },
  { original := ⟨39988, by norm_num⟩, p := 480587, hp := Block39936.hp480587, r := 119832, t := 207083, hrt := by decide, hc1 := Block39936.hc1480587, hpExp := Block39936.hpExp480587, ht := by decide },
  { original := ⟨39989, by norm_num⟩, p := 480587, hp := Block39936.hp480587, r := 401242, t := 362433, hrt := by decide, hc1 := Block39936.hc1480587, hpExp := Block39936.hpExp480587, ht := by decide },
  { original := ⟨39990, by norm_num⟩, p := 480647, hp := Block39936.hp480647, r := 223776, t := 425833, hrt := by decide, hc1 := Block39936.hc1480647, hpExp := Block39936.hpExp480647, ht := by decide },
  { original := ⟨39991, by norm_num⟩, p := 480647, hp := Block39936.hp480647, r := 256724, t := 265524, hrt := by decide, hc1 := Block39936.hc1480647, hpExp := Block39936.hpExp480647, ht := by decide },
  { original := ⟨39992, by norm_num⟩, p := 480647, hp := Block39936.hp480647, r := 408602, t := 269937, hrt := by decide, hc1 := Block39936.hc1480647, hpExp := Block39936.hpExp480647, ht := by decide },
  { original := ⟨39993, by norm_num⟩, p := 480661, hp := Block39936.hp480661, r := 109454, t := 370369, hrt := by decide, hc1 := Block39936.hc1480661, hpExp := Block39936.hpExp480661, ht := by decide },
  { original := ⟨39994, by norm_num⟩, p := 480713, hp := Block39936.hp480713, r := 110555, t := 198848, hrt := by decide, hc1 := Block39936.hc1480713, hpExp := Block39936.hpExp480713, ht := by decide },
  { original := ⟨39995, by norm_num⟩, p := 480731, hp := Block39936.hp480731, r := 103351, t := 319639, hrt := by decide, hc1 := Block39936.hc1480731, hpExp := Block39936.hpExp480731, ht := by decide },
  { original := ⟨39996, by norm_num⟩, p := 480731, hp := Block39936.hp480731, r := 148631, t := 440862, hrt := by decide, hc1 := Block39936.hc1480731, hpExp := Block39936.hpExp480731, ht := by decide },
  { original := ⟨39997, by norm_num⟩, p := 480731, hp := Block39936.hp480731, r := 182136, t := 200961, hrt := by decide, hc1 := Block39936.hc1480731, hpExp := Block39936.hpExp480731, ht := by decide },
  { original := ⟨39998, by norm_num⟩, p := 480773, hp := Block39936.hp480773, r := 465968, t := 64362, hrt := by decide, hc1 := Block39936.hc1480773, hpExp := Block39936.hpExp480773, ht := by decide },
  { original := ⟨39999, by norm_num⟩, p := 480827, hp := Block39936.hp480827, r := 192321, t := 331689, hrt := by decide, hc1 := Block39936.hc1480827, hpExp := Block39936.hpExp480827, ht := by decide },
  { original := ⟨40000, by norm_num⟩, p := 480827, hp := Block39936.hp480827, r := 250813, t := 259103, hrt := by decide, hc1 := Block39936.hc1480827, hpExp := Block39936.hpExp480827, ht := by decide },
  { original := ⟨40001, by norm_num⟩, p := 480827, hp := Block39936.hp480827, r := 456288, t := 370862, hrt := by decide, hc1 := Block39936.hc1480827, hpExp := Block39936.hpExp480827, ht := by decide },
  { original := ⟨40002, by norm_num⟩, p := 480839, hp := Block39936.hp480839, r := 173309, t := 472424, hrt := by decide, hc1 := Block39936.hc1480839, hpExp := Block39936.hpExp480839, ht := by decide },
  { original := ⟨40003, by norm_num⟩, p := 480881, hp := Block39936.hp480881, r := 301896, t := 32230, hrt := by decide, hc1 := Block39936.hc1480881, hpExp := Block39936.hpExp480881, ht := by decide },
  { original := ⟨40004, by norm_num⟩, p := 480911, hp := Block39936.hp480911, r := 320085, t := 112560, hrt := by decide, hc1 := Block39936.hc1480911, hpExp := Block39936.hpExp480911, ht := by decide },
  { original := ⟨40005, by norm_num⟩, p := 480937, hp := Block39936.hp480937, r := 16432, t := 34496, hrt := by decide, hc1 := Block39936.hc1480937, hpExp := Block39936.hpExp480937, ht := by decide },
  { original := ⟨40006, by norm_num⟩, p := 480941, hp := Block39936.hp480941, r := 238453, t := 304626, hrt := by decide, hc1 := Block39936.hc1480941, hpExp := Block39936.hpExp480941, ht := by decide },
  { original := ⟨40007, by norm_num⟩, p := 480959, hp := Block39936.hp480959, r := 106921, t := 3228, hrt := by decide, hc1 := Block39936.hc1480959, hpExp := Block39936.hpExp480959, ht := by decide },
  { original := ⟨40008, by norm_num⟩, p := 480967, hp := Block39936.hp480967, r := 42655, t := 34862, hrt := by decide, hc1 := Block39936.hc1480967, hpExp := Block39936.hpExp480967, ht := by decide },
  { original := ⟨40009, by norm_num⟩, p := 480979, hp := Block39936.hp480979, r := 201481, t := 103086, hrt := by decide, hc1 := Block39936.hc1480979, hpExp := Block39936.hpExp480979, ht := by decide },
  { original := ⟨40010, by norm_num⟩, p := 480989, hp := Block39936.hp480989, r := 144304, t := 182688, hrt := by decide, hc1 := Block39936.hc1480989, hpExp := Block39936.hpExp480989, ht := by decide },
  { original := ⟨40011, by norm_num⟩, p := 480989, hp := Block39936.hp480989, r := 224045, t := 415110, hrt := by decide, hc1 := Block39936.hc1480989, hpExp := Block39936.hpExp480989, ht := by decide },
  { original := ⟨40012, by norm_num⟩, p := 480989, hp := Block39936.hp480989, r := 231103, t := 364180, hrt := by decide, hc1 := Block39936.hc1480989, hpExp := Block39936.hpExp480989, ht := by decide },
  { original := ⟨40013, by norm_num⟩, p := 481001, hp := Block39936.hp481001, r := 87733, t := 155675, hrt := by decide, hc1 := Block39936.hc1481001, hpExp := Block39936.hpExp481001, ht := by decide },
  { original := ⟨40014, by norm_num⟩, p := 481003, hp := Block39936.hp481003, r := 232267, t := 269927, hrt := by decide, hc1 := Block39936.hc1481003, hpExp := Block39936.hpExp481003, ht := by decide },
  { original := ⟨40015, by norm_num⟩, p := 481009, hp := Block39936.hp481009, r := 66038, t := 309525, hrt := by decide, hc1 := Block39936.hc1481009, hpExp := Block39936.hpExp481009, ht := by decide },
  { original := ⟨40016, by norm_num⟩, p := 481021, hp := Block39936.hp481021, r := 148193, t := 25162, hrt := by decide, hc1 := Block39936.hc1481021, hpExp := Block39936.hpExp481021, ht := by decide },
  { original := ⟨40017, by norm_num⟩, p := 481043, hp := Block39936.hp481043, r := 182243, t := 286528, hrt := by decide, hc1 := Block39936.hc1481043, hpExp := Block39936.hpExp481043, ht := by decide },
  { original := ⟨40018, by norm_num⟩, p := 481051, hp := Block39936.hp481051, r := 172566, t := 19732, hrt := by decide, hc1 := Block39936.hc1481051, hpExp := Block39936.hpExp481051, ht := by decide },
  { original := ⟨40019, by norm_num⟩, p := 481051, hp := Block39936.hp481051, r := 295275, t := 10097, hrt := by decide, hc1 := Block39936.hc1481051, hpExp := Block39936.hpExp481051, ht := by decide },
  { original := ⟨40020, by norm_num⟩, p := 481051, hp := Block39936.hp481051, r := 436097, t := 451222, hrt := by decide, hc1 := Block39936.hc1481051, hpExp := Block39936.hpExp481051, ht := by decide },
  { original := ⟨40021, by norm_num⟩, p := 481087, hp := Block39936.hp481087, r := 421063, t := 202357, hrt := by decide, hc1 := Block39936.hc1481087, hpExp := Block39936.hpExp481087, ht := by decide },
  { original := ⟨40022, by norm_num⟩, p := 481097, hp := Block39936.hp481097, r := 318273, t := 261364, hrt := by decide, hc1 := Block39936.hc1481097, hpExp := Block39936.hpExp481097, ht := by decide },
  { original := ⟨40023, by norm_num⟩, p := 481097, hp := Block39936.hp481097, r := 319510, t := 381406, hrt := by decide, hc1 := Block39936.hc1481097, hpExp := Block39936.hpExp481097, ht := by decide },
  { original := ⟨40024, by norm_num⟩, p := 481097, hp := Block39936.hp481097, r := 425918, t := 319424, hrt := by decide, hc1 := Block39936.hc1481097, hpExp := Block39936.hpExp481097, ht := by decide },
  { original := ⟨40025, by norm_num⟩, p := 481109, hp := Block39936.hp481109, r := 346836, t := 196353, hrt := by decide, hc1 := Block39936.hc1481109, hpExp := Block39936.hpExp481109, ht := by decide },
  { original := ⟨40026, by norm_num⟩, p := 481123, hp := Block39936.hp481123, r := 440844, t := 155795, hrt := by decide, hc1 := Block39936.hc1481123, hpExp := Block39936.hpExp481123, ht := by decide },
  { original := ⟨40027, by norm_num⟩, p := 481133, hp := Block39936.hp481133, r := 96118, t := 277544, hrt := by decide, hc1 := Block39936.hc1481133, hpExp := Block39936.hpExp481133, ht := by decide },
  { original := ⟨40028, by norm_num⟩, p := 481141, hp := Block39936.hp481141, r := 21586, t := 156160, hrt := by decide, hc1 := Block39936.hc1481141, hpExp := Block39936.hpExp481141, ht := by decide },
  { original := ⟨40029, by norm_num⟩, p := 481147, hp := Block39936.hp481147, r := 277339, t := 35088, hrt := by decide, hc1 := Block39936.hc1481147, hpExp := Block39936.hpExp481147, ht := by decide },
  { original := ⟨40030, by norm_num⟩, p := 481153, hp := Block39936.hp481153, r := 475809, t := 381628, hrt := by decide, hc1 := Block39936.hc1481153, hpExp := Block39936.hpExp481153, ht := by decide },
  { original := ⟨40031, by norm_num⟩, p := 481157, hp := Block39936.hp481157, r := 199935, t := 155195, hrt := by decide, hc1 := Block39936.hc1481157, hpExp := Block39936.hpExp481157, ht := by decide },
  { original := ⟨40032, by norm_num⟩, p := 481181, hp := Block39936.hp481181, r := 13182, t := 271879, hrt := by decide, hc1 := Block39936.hc1481181, hpExp := Block39936.hpExp481181, ht := by decide },
  { original := ⟨40033, by norm_num⟩, p := 481181, hp := Block39936.hp481181, r := 89032, t := 400356, hrt := by decide, hc1 := Block39936.hc1481181, hpExp := Block39936.hpExp481181, ht := by decide },
  { original := ⟨40034, by norm_num⟩, p := 481181, hp := Block39936.hp481181, r := 113793, t := 290127, hrt := by decide, hc1 := Block39936.hc1481181, hpExp := Block39936.hpExp481181, ht := by decide },
  { original := ⟨40035, by norm_num⟩, p := 481211, hp := Block39936.hp481211, r := 403256, t := 276895, hrt := by decide, hc1 := Block39936.hc1481211, hpExp := Block39936.hpExp481211, ht := by decide },
  { original := ⟨40036, by norm_num⟩, p := 481231, hp := Block39936.hp481231, r := 147870, t := 82698, hrt := by decide, hc1 := Block39936.hc1481231, hpExp := Block39936.hpExp481231, ht := by decide },
  { original := ⟨40037, by norm_num⟩, p := 481231, hp := Block39936.hp481231, r := 240888, t := 86308, hrt := by decide, hc1 := Block39936.hc1481231, hpExp := Block39936.hpExp481231, ht := by decide },
  { original := ⟨40038, by norm_num⟩, p := 481231, hp := Block39936.hp481231, r := 418437, t := 312225, hrt := by decide, hc1 := Block39936.hc1481231, hpExp := Block39936.hpExp481231, ht := by decide },
  { original := ⟨40039, by norm_num⟩, p := 481249, hp := Block39936.hp481249, r := 224558, t := 363347, hrt := by decide, hc1 := Block39936.hc1481249, hpExp := Block39936.hpExp481249, ht := by decide },
  { original := ⟨40040, by norm_num⟩, p := 481297, hp := Block39936.hp481297, r := 1177, t := 355417, hrt := by decide, hc1 := Block39936.hc1481297, hpExp := Block39936.hpExp481297, ht := by decide },
  { original := ⟨40041, by norm_num⟩, p := 481303, hp := Block39936.hp481303, r := 369418, t := 447591, hrt := by decide, hc1 := Block39936.hc1481303, hpExp := Block39936.hpExp481303, ht := by decide },
  { original := ⟨40042, by norm_num⟩, p := 481343, hp := Block39936.hp481343, r := 16608, t := 149877, hrt := by decide, hc1 := Block39936.hc1481343, hpExp := Block39936.hpExp481343, ht := by decide },
  { original := ⟨40043, by norm_num⟩, p := 481373, hp := Block39936.hp481373, r := 69744, t := 480600, hrt := by decide, hc1 := Block39936.hc1481373, hpExp := Block39936.hpExp481373, ht := by decide },
  { original := ⟨40044, by norm_num⟩, p := 481373, hp := Block39936.hp481373, r := 144054, t := 217694, hrt := by decide, hc1 := Block39936.hc1481373, hpExp := Block39936.hpExp481373, ht := by decide },
  { original := ⟨40045, by norm_num⟩, p := 481373, hp := Block39936.hp481373, r := 390572, t := 264452, hrt := by decide, hc1 := Block39936.hc1481373, hpExp := Block39936.hpExp481373, ht := by decide },
  { original := ⟨40046, by norm_num⟩, p := 481387, hp := Block39936.hp481387, r := 2623, t := 102740, hrt := by decide, hc1 := Block39936.hc1481387, hpExp := Block39936.hpExp481387, ht := by decide },
  { original := ⟨40047, by norm_num⟩, p := 481409, hp := Block39936.hp481409, r := 17755, t := 176232, hrt := by decide, hc1 := Block39936.hc1481409, hpExp := Block39936.hpExp481409, ht := by decide },
  { original := ⟨40048, by norm_num⟩, p := 481433, hp := Block39936.hp481433, r := 189272, t := 102060, hrt := by decide, hc1 := Block39936.hc1481433, hpExp := Block39936.hpExp481433, ht := by decide },
  { original := ⟨40049, by norm_num⟩, p := 481447, hp := Block39936.hp481447, r := 320413, t := 469291, hrt := by decide, hc1 := Block39936.hc1481447, hpExp := Block39936.hpExp481447, ht := by decide },
  { original := ⟨40050, by norm_num⟩, p := 481513, hp := Block39936.hp481513, r := 83630, t := 32262, hrt := by decide, hc1 := Block39936.hc1481513, hpExp := Block39936.hpExp481513, ht := by decide },
  { original := ⟨40051, by norm_num⟩, p := 481549, hp := Block39936.hp481549, r := 430839, t := 348470, hrt := by decide, hc1 := Block39936.hc1481549, hpExp := Block39936.hpExp481549, ht := by decide },
  { original := ⟨40052, by norm_num⟩, p := 481571, hp := Block39936.hp481571, r := 465920, t := 44571, hrt := by decide, hc1 := Block39936.hc1481571, hpExp := Block39936.hpExp481571, ht := by decide },
  { original := ⟨40053, by norm_num⟩, p := 481577, hp := Block39936.hp481577, r := 50933, t := 362611, hrt := by decide, hc1 := Block39936.hc1481577, hpExp := Block39936.hpExp481577, ht := by decide },
  { original := ⟨40054, by norm_num⟩, p := 481577, hp := Block39936.hp481577, r := 221524, t := 208950, hrt := by decide, hc1 := Block39936.hc1481577, hpExp := Block39936.hpExp481577, ht := by decide },
  { original := ⟨40055, by norm_num⟩, p := 481577, hp := Block39936.hp481577, r := 350375, t := 391593, hrt := by decide, hc1 := Block39936.hc1481577, hpExp := Block39936.hpExp481577, ht := by decide },
  { original := ⟨40056, by norm_num⟩, p := 481589, hp := Block39936.hp481589, r := 462867, t := 239344, hrt := by decide, hc1 := Block39936.hc1481589, hpExp := Block39936.hpExp481589, ht := by decide },
  { original := ⟨40057, by norm_num⟩, p := 481633, hp := Block39936.hp481633, r := 1543, t := 56527, hrt := by decide, hc1 := Block39936.hc1481633, hpExp := Block39936.hpExp481633, ht := by decide },
  { original := ⟨40058, by norm_num⟩, p := 481639, hp := Block39936.hp481639, r := 154427, t := 65220, hrt := by decide, hc1 := Block39936.hc1481639, hpExp := Block39936.hpExp481639, ht := by decide },
  { original := ⟨40059, by norm_num⟩, p := 481651, hp := Block39936.hp481651, r := 77196, t := 455182, hrt := by decide, hc1 := Block39936.hc1481651, hpExp := Block39936.hpExp481651, ht := by decide },
  { original := ⟨40060, by norm_num⟩, p := 481651, hp := Block39936.hp481651, r := 160173, t := 248980, hrt := by decide, hc1 := Block39936.hc1481651, hpExp := Block39936.hpExp481651, ht := by decide },
  { original := ⟨40061, by norm_num⟩, p := 481651, hp := Block39936.hp481651, r := 405312, t := 259140, hrt := by decide, hc1 := Block39936.hc1481651, hpExp := Block39936.hpExp481651, ht := by decide },
  { original := ⟨40062, by norm_num⟩, p := 481667, hp := Block39936.hp481667, r := 378551, t := 480241, hrt := by decide, hc1 := Block39936.hc1481667, hpExp := Block39936.hpExp481667, ht := by decide },
  { original := ⟨40063, by norm_num⟩, p := 481681, hp := Block39936.hp481681, r := 100305, t := 76431, hrt := by decide, hc1 := Block39936.hc1481681, hpExp := Block39936.hpExp481681, ht := by decide },
  { original := ⟨40064, by norm_num⟩, p := 481697, hp := Block39936.hp481697, r := 332428, t := 326423, hrt := by decide, hc1 := Block39936.hc1481697, hpExp := Block39936.hpExp481697, ht := by decide },
  { original := ⟨40065, by norm_num⟩, p := 481699, hp := Block39936.hp481699, r := 223647, t := 289604, hrt := by decide, hc1 := Block39936.hc1481699, hpExp := Block39936.hpExp481699, ht := by decide },
  { original := ⟨40066, by norm_num⟩, p := 481699, hp := Block39936.hp481699, r := 292293, t := 257543, hrt := by decide, hc1 := Block39936.hc1481699, hpExp := Block39936.hpExp481699, ht := by decide },
  { original := ⟨40067, by norm_num⟩, p := 481699, hp := Block39936.hp481699, r := 322760, t := 416251, hrt := by decide, hc1 := Block39936.hc1481699, hpExp := Block39936.hpExp481699, ht := by decide },
  { original := ⟨40068, by norm_num⟩, p := 481753, hp := Block39936.hp481753, r := 263173, t := 259985, hrt := by decide, hc1 := Block39936.hc1481753, hpExp := Block39936.hpExp481753, ht := by decide },
  { original := ⟨40069, by norm_num⟩, p := 481801, hp := Block39936.hp481801, r := 131701, t := 342609, hrt := by decide, hc1 := Block39936.hc1481801, hpExp := Block39936.hpExp481801, ht := by decide },
  { original := ⟨40070, by norm_num⟩, p := 481807, hp := Block39936.hp481807, r := 392715, t := 408689, hrt := by decide, hc1 := Block39936.hc1481807, hpExp := Block39936.hpExp481807, ht := by decide },
  { original := ⟨40071, by norm_num⟩, p := 481843, hp := Block39936.hp481843, r := 244797, t := 7979, hrt := by decide, hc1 := Block39936.hc1481843, hpExp := Block39936.hpExp481843, ht := by decide },
  { original := ⟨40072, by norm_num⟩, p := 481847, hp := Block39936.hp481847, r := 413621, t := 208911, hrt := by decide, hc1 := Block39936.hc1481847, hpExp := Block39936.hpExp481847, ht := by decide },
  { original := ⟨40073, by norm_num⟩, p := 481867, hp := Block39936.hp481867, r := 233504, t := 17259, hrt := by decide, hc1 := Block39936.hc1481867, hpExp := Block39936.hpExp481867, ht := by decide },
  { original := ⟨40074, by norm_num⟩, p := 481883, hp := Block39936.hp481883, r := 334566, t := 273189, hrt := by decide, hc1 := Block39936.hc1481883, hpExp := Block39936.hpExp481883, ht := by decide },
  { original := ⟨40075, by norm_num⟩, p := 481939, hp := Block39936.hp481939, r := 132762, t := 320377, hrt := by decide, hc1 := Block39936.hc1481939, hpExp := Block39936.hpExp481939, ht := by decide },
  { original := ⟨40076, by norm_num⟩, p := 481963, hp := Block39936.hp481963, r := 386864, t := 188350, hrt := by decide, hc1 := Block39936.hc1481963, hpExp := Block39936.hpExp481963, ht := by decide },
  { original := ⟨40077, by norm_num⟩, p := 481997, hp := Block39936.hp481997, r := 112735, t := 347779, hrt := by decide, hc1 := Block39936.hc1481997, hpExp := Block39936.hpExp481997, ht := by decide },
  { original := ⟨40078, by norm_num⟩, p := 482021, hp := Block39936.hp482021, r := 416367, t := 275587, hrt := by decide, hc1 := Block39936.hc1482021, hpExp := Block39936.hpExp482021, ht := by decide },
  { original := ⟨40079, by norm_num⟩, p := 482033, hp := Block39936.hp482033, r := 1844, t := 472254, hrt := by decide, hc1 := Block39936.hc1482033, hpExp := Block39936.hpExp482033, ht := by decide },
  { original := ⟨40080, by norm_num⟩, p := 482071, hp := Block39936.hp482071, r := 287635, t := 435839, hrt := by decide, hc1 := Block39936.hc1482071, hpExp := Block39936.hpExp482071, ht := by decide },
  { original := ⟨40081, by norm_num⟩, p := 482093, hp := Block39936.hp482093, r := 30201, t := 54765, hrt := by decide, hc1 := Block39936.hc1482093, hpExp := Block39936.hpExp482093, ht := by decide },
  { original := ⟨40082, by norm_num⟩, p := 482093, hp := Block39936.hp482093, r := 95708, t := 177841, hrt := by decide, hc1 := Block39936.hc1482093, hpExp := Block39936.hpExp482093, ht := by decide },
  { original := ⟨40083, by norm_num⟩, p := 482093, hp := Block39936.hp482093, r := 130653, t := 249487, hrt := by decide, hc1 := Block39936.hc1482093, hpExp := Block39936.hpExp482093, ht := by decide },
  { original := ⟨40084, by norm_num⟩, p := 482099, hp := Block39936.hp482099, r := 16757, t := 185870, hrt := by decide, hc1 := Block39936.hc1482099, hpExp := Block39936.hpExp482099, ht := by decide },
  { original := ⟨40085, by norm_num⟩, p := 482117, hp := Block39936.hp482117, r := 16839, t := 273055, hrt := by decide, hc1 := Block39936.hc1482117, hpExp := Block39936.hpExp482117, ht := by decide },
  { original := ⟨40086, by norm_num⟩, p := 482179, hp := Block39936.hp482179, r := 82392, t := 402309, hrt := by decide, hc1 := Block39936.hc1482179, hpExp := Block39936.hpExp482179, ht := by decide },
  { original := ⟨40087, by norm_num⟩, p := 482179, hp := Block39936.hp482179, r := 90511, t := 375167, hrt := by decide, hc1 := Block39936.hc1482179, hpExp := Block39936.hpExp482179, ht := by decide },
  { original := ⟨40088, by norm_num⟩, p := 482179, hp := Block39936.hp482179, r := 97215, t := 186882, hrt := by decide, hc1 := Block39936.hc1482179, hpExp := Block39936.hpExp482179, ht := by decide },
  { original := ⟨40089, by norm_num⟩, p := 482203, hp := Block39936.hp482203, r := 61148, t := 21224, hrt := by decide, hc1 := Block39936.hc1482203, hpExp := Block39936.hpExp482203, ht := by decide },
  { original := ⟨40090, by norm_num⟩, p := 482203, hp := Block39936.hp482203, r := 197015, t := 430143, hrt := by decide, hc1 := Block39936.hc1482203, hpExp := Block39936.hpExp482203, ht := by decide },
  { original := ⟨40091, by norm_num⟩, p := 482203, hp := Block39936.hp482203, r := 353005, t := 30836, hrt := by decide, hc1 := Block39936.hc1482203, hpExp := Block39936.hpExp482203, ht := by decide },
  { original := ⟨40092, by norm_num⟩, p := 482233, hp := Block39936.hp482233, r := 432866, t := 24209, hrt := by decide, hc1 := Block39936.hc1482233, hpExp := Block39936.hpExp482233, ht := by decide },
  { original := ⟨40093, by norm_num⟩, p := 482243, hp := Block39936.hp482243, r := 104566, t := 315710, hrt := by decide, hc1 := Block39936.hc1482243, hpExp := Block39936.hpExp482243, ht := by decide },
  { original := ⟨40094, by norm_num⟩, p := 482309, hp := Block39936.hp482309, r := 102258, t := 128056, hrt := by decide, hc1 := Block39936.hc1482309, hpExp := Block39936.hpExp482309, ht := by decide },
  { original := ⟨40095, by norm_num⟩, p := 482347, hp := Block39936.hp482347, r := 7960, t := 144110, hrt := by decide, hc1 := Block39936.hc1482347, hpExp := Block39936.hpExp482347, ht := by decide },
  { original := ⟨40096, by norm_num⟩, p := 482347, hp := Block39936.hp482347, r := 82656, t := 284659, hrt := by decide, hc1 := Block39936.hc1482347, hpExp := Block39936.hpExp482347, ht := by decide },
  { original := ⟨40097, by norm_num⟩, p := 482347, hp := Block39936.hp482347, r := 245011, t := 53578, hrt := by decide, hc1 := Block39936.hc1482347, hpExp := Block39936.hpExp482347, ht := by decide },
  { original := ⟨40098, by norm_num⟩, p := 482359, hp := Block39936.hp482359, r := 414615, t := 69156, hrt := by decide, hc1 := Block39936.hc1482359, hpExp := Block39936.hpExp482359, ht := by decide },
  { original := ⟨40099, by norm_num⟩, p := 482371, hp := Block39936.hp482371, r := 71345, t := 465468, hrt := by decide, hc1 := Block39936.hc1482371, hpExp := Block39936.hpExp482371, ht := by decide },
  { original := ⟨40100, by norm_num⟩, p := 482387, hp := Block39936.hp482387, r := 10771, t := 396718, hrt := by decide, hc1 := Block39936.hc1482387, hpExp := Block39936.hpExp482387, ht := by decide },
  { original := ⟨40101, by norm_num⟩, p := 482399, hp := Block39936.hp482399, r := 2030, t := 180708, hrt := by decide, hc1 := Block39936.hc1482399, hpExp := Block39936.hpExp482399, ht := by decide },
  { original := ⟨40102, by norm_num⟩, p := 482399, hp := Block39936.hp482399, r := 390455, t := 134077, hrt := by decide, hc1 := Block39936.hc1482399, hpExp := Block39936.hpExp482399, ht := by decide },
  { original := ⟨40103, by norm_num⟩, p := 482399, hp := Block39936.hp482399, r := 457979, t := 167614, hrt := by decide, hc1 := Block39936.hc1482399, hpExp := Block39936.hpExp482399, ht := by decide },
  { original := ⟨40104, by norm_num⟩, p := 482401, hp := Block39936.hp482401, r := 458827, t := 166038, hrt := by decide, hc1 := Block39936.hc1482401, hpExp := Block39936.hpExp482401, ht := by decide },
  { original := ⟨40105, by norm_num⟩, p := 482413, hp := Block39936.hp482413, r := 143, t := 300523, hrt := by decide, hc1 := Block39936.hc1482413, hpExp := Block39936.hpExp482413, ht := by decide },
  { original := ⟨40106, by norm_num⟩, p := 482413, hp := Block39936.hp482413, r := 94190, t := 300803, hrt := by decide, hc1 := Block39936.hc1482413, hpExp := Block39936.hpExp482413, ht := by decide },
  { original := ⟨40107, by norm_num⟩, p := 482413, hp := Block39936.hp482413, r := 404065, t := 363500, hrt := by decide, hc1 := Block39936.hc1482413, hpExp := Block39936.hpExp482413, ht := by decide },
  { original := ⟨40108, by norm_num⟩, p := 482423, hp := Block39936.hp482423, r := 141698, t := 387947, hrt := by decide, hc1 := Block39936.hc1482423, hpExp := Block39936.hpExp482423, ht := by decide },
  { original := ⟨40109, by norm_num⟩, p := 482423, hp := Block39936.hp482423, r := 295021, t := 366897, hrt := by decide, hc1 := Block39936.hc1482423, hpExp := Block39936.hpExp482423, ht := by decide },
  { original := ⟨40110, by norm_num⟩, p := 482423, hp := Block39936.hp482423, r := 372235, t := 210002, hrt := by decide, hc1 := Block39936.hc1482423, hpExp := Block39936.hpExp482423, ht := by decide },
  { original := ⟨40111, by norm_num⟩, p := 482437, hp := Block39936.hp482437, r := 126928, t := 86352, hrt := by decide, hc1 := Block39936.hc1482437, hpExp := Block39936.hpExp482437, ht := by decide },
  { original := ⟨40112, by norm_num⟩, p := 482483, hp := Block39936.hp482483, r := 96466, t := 469882, hrt := by decide, hc1 := Block39936.hc1482483, hpExp := Block39936.hpExp482483, ht := by decide },
  { original := ⟨40113, by norm_num⟩, p := 482483, hp := Block39936.hp482483, r := 127949, t := 212296, hrt := by decide, hc1 := Block39936.hc1482483, hpExp := Block39936.hpExp482483, ht := by decide },
  { original := ⟨40114, by norm_num⟩, p := 482483, hp := Block39936.hp482483, r := 351346, t := 282788, hrt := by decide, hc1 := Block39936.hc1482483, hpExp := Block39936.hpExp482483, ht := by decide },
  { original := ⟨40115, by norm_num⟩, p := 482501, hp := Block39936.hp482501, r := 10995, t := 354537, hrt := by decide, hc1 := Block39936.hc1482501, hpExp := Block39936.hpExp482501, ht := by decide },
  { original := ⟨40116, by norm_num⟩, p := 482507, hp := Block39936.hp482507, r := 111551, t := 343711, hrt := by decide, hc1 := Block39936.hc1482507, hpExp := Block39936.hpExp482507, ht := by decide },
  { original := ⟨40117, by norm_num⟩, p := 482513, hp := Block39936.hp482513, r := 48061, t := 272844, hrt := by decide, hc1 := Block39936.hc1482513, hpExp := Block39936.hpExp482513, ht := by decide },
  { original := ⟨40118, by norm_num⟩, p := 482519, hp := Block39936.hp482519, r := 191, t := 469758, hrt := by decide, hc1 := Block39936.hc1482519, hpExp := Block39936.hpExp482519, ht := by decide },
  { original := ⟨40119, by norm_num⟩, p := 482519, hp := Block39936.hp482519, r := 35416, t := 458073, hrt := by decide, hc1 := Block39936.hc1482519, hpExp := Block39936.hpExp482519, ht := by decide },
  { original := ⟨40120, by norm_num⟩, p := 482519, hp := Block39936.hp482519, r := 133249, t := 37207, hrt := by decide, hc1 := Block39936.hc1482519, hpExp := Block39936.hpExp482519, ht := by decide },
  { original := ⟨40121, by norm_num⟩, p := 482593, hp := Block39936.hp482593, r := 232164, t := 460217, hrt := by decide, hc1 := Block39936.hc1482593, hpExp := Block39936.hpExp482593, ht := by decide },
  { original := ⟨40122, by norm_num⟩, p := 482621, hp := Block39936.hp482621, r := 66582, t := 225255, hrt := by decide, hc1 := Block39936.hc1482621, hpExp := Block39936.hpExp482621, ht := by decide },
  { original := ⟨40123, by norm_num⟩, p := 482621, hp := Block39936.hp482621, r := 118440, t := 425756, hrt := by decide, hc1 := Block39936.hc1482621, hpExp := Block39936.hpExp482621, ht := by decide },
  { original := ⟨40124, by norm_num⟩, p := 482621, hp := Block39936.hp482621, r := 275710, t := 314231, hrt := by decide, hc1 := Block39936.hc1482621, hpExp := Block39936.hpExp482621, ht := by decide },
  { original := ⟨40125, by norm_num⟩, p := 482659, hp := Block39936.hp482659, r := 151829, t := 44134, hrt := by decide, hc1 := Block39936.hc1482659, hpExp := Block39936.hpExp482659, ht := by decide },
  { original := ⟨40126, by norm_num⟩, p := 482659, hp := Block39936.hp482659, r := 262049, t := 90845, hrt := by decide, hc1 := Block39936.hc1482659, hpExp := Block39936.hpExp482659, ht := by decide },
  { original := ⟨40127, by norm_num⟩, p := 482659, hp := Block39936.hp482659, r := 351840, t := 347680, hrt := by decide, hc1 := Block39936.hc1482659, hpExp := Block39936.hpExp482659, ht := by decide },
  { original := ⟨40128, by norm_num⟩, p := 482663, hp := Block39936.hp482663, r := 309671, t := 29241, hrt := by decide, hc1 := Block39936.hc1482663, hpExp := Block39936.hpExp482663, ht := by decide },
  { original := ⟨40129, by norm_num⟩, p := 482663, hp := Block39936.hp482663, r := 390059, t := 293797, hrt := by decide, hc1 := Block39936.hc1482663, hpExp := Block39936.hpExp482663, ht := by decide },
  { original := ⟨40130, by norm_num⟩, p := 482663, hp := Block39936.hp482663, r := 443751, t := 159625, hrt := by decide, hc1 := Block39936.hc1482663, hpExp := Block39936.hpExp482663, ht := by decide },
  { original := ⟨40131, by norm_num⟩, p := 482683, hp := Block39936.hp482683, r := 82522, t := 271631, hrt := by decide, hc1 := Block39936.hc1482683, hpExp := Block39936.hpExp482683, ht := by decide },
  { original := ⟨40132, by norm_num⟩, p := 482687, hp := Block39936.hp482687, r := 173869, t := 128396, hrt := by decide, hc1 := Block39936.hc1482687, hpExp := Block39936.hpExp482687, ht := by decide },
  { original := ⟨40133, by norm_num⟩, p := 482687, hp := Block39936.hp482687, r := 308840, t := 192556, hrt := by decide, hc1 := Block39936.hc1482687, hpExp := Block39936.hpExp482687, ht := by decide },
  { original := ⟨40134, by norm_num⟩, p := 482687, hp := Block39936.hp482687, r := 426914, t := 161735, hrt := by decide, hc1 := Block39936.hc1482687, hpExp := Block39936.hpExp482687, ht := by decide },
  { original := ⟨40135, by norm_num⟩, p := 482707, hp := Block39936.hp482707, r := 405543, t := 67213, hrt := by decide, hc1 := Block39936.hc1482707, hpExp := Block39936.hpExp482707, ht := by decide },
  { original := ⟨40136, by norm_num⟩, p := 482711, hp := Block39936.hp482711, r := 141499, t := 477168, hrt := by decide, hc1 := Block39936.hc1482711, hpExp := Block39936.hpExp482711, ht := by decide },
  { original := ⟨40137, by norm_num⟩, p := 482717, hp := Block39936.hp482717, r := 310536, t := 115441, hrt := by decide, hc1 := Block39936.hc1482717, hpExp := Block39936.hpExp482717, ht := by decide },
  { original := ⟨40138, by norm_num⟩, p := 482717, hp := Block39936.hp482717, r := 473021, t := 60359, hrt := by decide, hc1 := Block39936.hc1482717, hpExp := Block39936.hpExp482717, ht := by decide },
  { original := ⟨40139, by norm_num⟩, p := 482717, hp := Block39936.hp482717, r := 479097, t := 306917, hrt := by decide, hc1 := Block39936.hc1482717, hpExp := Block39936.hpExp482717, ht := by decide },
  { original := ⟨40140, by norm_num⟩, p := 482719, hp := Block39936.hp482719, r := 22325, t := 303173, hrt := by decide, hc1 := Block39936.hc1482719, hpExp := Block39936.hpExp482719, ht := by decide },
  { original := ⟨40141, by norm_num⟩, p := 482719, hp := Block39936.hp482719, r := 434663, t := 185287, hrt := by decide, hc1 := Block39936.hc1482719, hpExp := Block39936.hpExp482719, ht := by decide },
  { original := ⟨40142, by norm_num⟩, p := 482719, hp := Block39936.hp482719, r := 465783, t := 476978, hrt := by decide, hc1 := Block39936.hc1482719, hpExp := Block39936.hpExp482719, ht := by decide },
  { original := ⟨40143, by norm_num⟩, p := 482743, hp := Block39936.hp482743, r := 464695, t := 214890, hrt := by decide, hc1 := Block39936.hc1482743, hpExp := Block39936.hpExp482743, ht := by decide },
  { original := ⟨40144, by norm_num⟩, p := 482759, hp := Block39936.hp482759, r := 326394, t := 303116, hrt := by decide, hc1 := Block39936.hc1482759, hpExp := Block39936.hpExp482759, ht := by decide },
  { original := ⟨40145, by norm_num⟩, p := 482773, hp := Block39936.hp482773, r := 452391, t := 23684, hrt := by decide, hc1 := Block39936.hc1482773, hpExp := Block39936.hpExp482773, ht := by decide },
  { original := ⟨40146, by norm_num⟩, p := 482789, hp := Block39936.hp482789, r := 12226, t := 94959, hrt := by decide, hc1 := Block39936.hc1482789, hpExp := Block39936.hpExp482789, ht := by decide },
  { original := ⟨40147, by norm_num⟩, p := 482789, hp := Block39936.hp482789, r := 80472, t := 214847, hrt := by decide, hc1 := Block39936.hc1482789, hpExp := Block39936.hpExp482789, ht := by decide },
  { original := ⟨40148, by norm_num⟩, p := 482789, hp := Block39936.hp482789, r := 474998, t := 172983, hrt := by decide, hc1 := Block39936.hc1482789, hpExp := Block39936.hpExp482789, ht := by decide },
  { original := ⟨40149, by norm_num⟩, p := 482803, hp := Block39936.hp482803, r := 353362, t := 95872, hrt := by decide, hc1 := Block39936.hc1482803, hpExp := Block39936.hpExp482803, ht := by decide },
  { original := ⟨40150, by norm_num⟩, p := 482819, hp := Block39936.hp482819, r := 148920, t := 222314, hrt := by decide, hc1 := Block39936.hc1482819, hpExp := Block39936.hpExp482819, ht := by decide },
  { original := ⟨40151, by norm_num⟩, p := 482827, hp := Block39936.hp482827, r := 221747, t := 304523, hrt := by decide, hc1 := Block39936.hc1482827, hpExp := Block39936.hpExp482827, ht := by decide },
  { original := ⟨40152, by norm_num⟩, p := 482837, hp := Block39936.hp482837, r := 333823, t := 121839, hrt := by decide, hc1 := Block39936.hc1482837, hpExp := Block39936.hpExp482837, ht := by decide },
  { original := ⟨40153, by norm_num⟩, p := 482861, hp := Block39936.hp482861, r := 124847, t := 149815, hrt := by decide, hc1 := Block39936.hc1482861, hpExp := Block39936.hpExp482861, ht := by decide },
  { original := ⟨40154, by norm_num⟩, p := 482873, hp := Block39936.hp482873, r := 86997, t := 196735, hrt := by decide, hc1 := Block39936.hc1482873, hpExp := Block39936.hpExp482873, ht := by decide },
  { original := ⟨40155, by norm_num⟩, p := 482873, hp := Block39936.hp482873, r := 354316, t := 41389, hrt := by decide, hc1 := Block39936.hc1482873, hpExp := Block39936.hpExp482873, ht := by decide },
  { original := ⟨40156, by norm_num⟩, p := 482873, hp := Block39936.hp482873, r := 415867, t := 244749, hrt := by decide, hc1 := Block39936.hc1482873, hpExp := Block39936.hpExp482873, ht := by decide },
  { original := ⟨40157, by norm_num⟩, p := 482897, hp := Block39936.hp482897, r := 73608, t := 135668, hrt := by decide, hc1 := Block39936.hc1482897, hpExp := Block39936.hpExp482897, ht := by decide },
  { original := ⟨40158, by norm_num⟩, p := 482899, hp := Block39936.hp482899, r := 122216, t := 115420, hrt := by decide, hc1 := Block39936.hc1482899, hpExp := Block39936.hpExp482899, ht := by decide },
  { original := ⟨40159, by norm_num⟩, p := 482917, hp := Block39936.hp482917, r := 120780, t := 183824, hrt := by decide, hc1 := Block39936.hc1482917, hpExp := Block39936.hpExp482917, ht := by decide },
  { original := ⟨40160, by norm_num⟩, p := 482941, hp := Block39936.hp482941, r := 170072, t := 60297, hrt := by decide, hc1 := Block39936.hc1482941, hpExp := Block39936.hpExp482941, ht := by decide },
  { original := ⟨40161, by norm_num⟩, p := 482947, hp := Block39936.hp482947, r := 305584, t := 18310, hrt := by decide, hc1 := Block39936.hc1482947, hpExp := Block39936.hpExp482947, ht := by decide },
  { original := ⟨40162, by norm_num⟩, p := 482971, hp := Block39936.hp482971, r := 147824, t := 439761, hrt := by decide, hc1 := Block39936.hc1482971, hpExp := Block39936.hpExp482971, ht := by decide },
  { original := ⟨40163, by norm_num⟩, p := 482971, hp := Block39936.hp482971, r := 358828, t := 457181, hrt := by decide, hc1 := Block39936.hc1482971, hpExp := Block39936.hpExp482971, ht := by decide },
  { original := ⟨40164, by norm_num⟩, p := 482971, hp := Block39936.hp482971, r := 379693, t := 69000, hrt := by decide, hc1 := Block39936.hc1482971, hpExp := Block39936.hpExp482971, ht := by decide },
  { original := ⟨40165, by norm_num⟩, p := 483017, hp := Block39936.hp483017, r := 294009, t := 455697, hrt := by decide, hc1 := Block39936.hc1483017, hpExp := Block39936.hpExp483017, ht := by decide },
  { original := ⟨40166, by norm_num⟩, p := 483031, hp := Block39936.hp483031, r := 222890, t := 55752, hrt := by decide, hc1 := Block39936.hc1483031, hpExp := Block39936.hpExp483031, ht := by decide },
  { original := ⟨40167, by norm_num⟩, p := 483061, hp := Block39936.hp483061, r := 197820, t := 166872, hrt := by decide, hc1 := Block39936.hc1483061, hpExp := Block39936.hpExp483061, ht := by decide },
  { original := ⟨40168, by norm_num⟩, p := 483061, hp := Block39936.hp483061, r := 273187, t := 278437, hrt := by decide, hc1 := Block39936.hc1483061, hpExp := Block39936.hpExp483061, ht := by decide },
  { original := ⟨40169, by norm_num⟩, p := 483061, hp := Block39936.hp483061, r := 458758, t := 37752, hrt := by decide, hc1 := Block39936.hc1483061, hpExp := Block39936.hpExp483061, ht := by decide },
  { original := ⟨40170, by norm_num⟩, p := 483071, hp := Block39936.hp483071, r := 126282, t := 195805, hrt := by decide, hc1 := Block39936.hc1483071, hpExp := Block39936.hpExp483071, ht := by decide },
  { original := ⟨40171, by norm_num⟩, p := 483071, hp := Block39936.hp483071, r := 287703, t := 390622, hrt := by decide, hc1 := Block39936.hc1483071, hpExp := Block39936.hpExp483071, ht := by decide },
  { original := ⟨40172, by norm_num⟩, p := 483071, hp := Block39936.hp483071, r := 464183, t := 379715, hrt := by decide, hc1 := Block39936.hc1483071, hpExp := Block39936.hpExp483071, ht := by decide },
  { original := ⟨40173, by norm_num⟩, p := 483127, hp := Block39936.hp483127, r := 178600, t := 385107, hrt := by decide, hc1 := Block39936.hc1483127, hpExp := Block39936.hpExp483127, ht := by decide },
  { original := ⟨40174, by norm_num⟩, p := 483127, hp := Block39936.hp483127, r := 215704, t := 31515, hrt := by decide, hc1 := Block39936.hc1483127, hpExp := Block39936.hpExp483127, ht := by decide },
  { original := ⟨40175, by norm_num⟩, p := 483127, hp := Block39936.hp483127, r := 383437, t := 66505, hrt := by decide, hc1 := Block39936.hc1483127, hpExp := Block39936.hpExp483127, ht := by decide },
  { original := ⟨40176, by norm_num⟩, p := 483139, hp := Block39936.hp483139, r := 12734, t := 43461, hrt := by decide, hc1 := Block39936.hc1483139, hpExp := Block39936.hpExp483139, ht := by decide },
  { original := ⟨40177, by norm_num⟩, p := 483139, hp := Block39936.hp483139, r := 64435, t := 74237, hrt := by decide, hc1 := Block39936.hc1483139, hpExp := Block39936.hpExp483139, ht := by decide },
  { original := ⟨40178, by norm_num⟩, p := 483139, hp := Block39936.hp483139, r := 321482, t := 365441, hrt := by decide, hc1 := Block39936.hc1483139, hpExp := Block39936.hpExp483139, ht := by decide },
  { original := ⟨40179, by norm_num⟩, p := 483163, hp := Block39936.hp483163, r := 366366, t := 368360, hrt := by decide, hc1 := Block39936.hc1483163, hpExp := Block39936.hpExp483163, ht := by decide },
  { original := ⟨40180, by norm_num⟩, p := 483167, hp := Block39936.hp483167, r := 30842, t := 163928, hrt := by decide, hc1 := Block39936.hc1483167, hpExp := Block39936.hpExp483167, ht := by decide },
  { original := ⟨40181, by norm_num⟩, p := 483179, hp := Block39936.hp483179, r := 256576, t := 161628, hrt := by decide, hc1 := Block39936.hc1483179, hpExp := Block39936.hpExp483179, ht := by decide },
  { original := ⟨40182, by norm_num⟩, p := 483209, hp := Block39936.hp483209, r := 73001, t := 238534, hrt := by decide, hc1 := Block39936.hc1483209, hpExp := Block39936.hpExp483209, ht := by decide },
  { original := ⟨40183, by norm_num⟩, p := 483211, hp := Block39936.hp483211, r := 326448, t := 271809, hrt := by decide, hc1 := Block39936.hc1483211, hpExp := Block39936.hpExp483211, ht := by decide },
  { original := ⟨40184, by norm_num⟩, p := 483221, hp := Block39936.hp483221, r := 281491, t := 8957, hrt := by decide, hc1 := Block39936.hc1483221, hpExp := Block39936.hpExp483221, ht := by decide },
  { original := ⟨40185, by norm_num⟩, p := 483229, hp := Block39936.hp483229, r := 120411, t := 317119, hrt := by decide, hc1 := Block39936.hc1483229, hpExp := Block39936.hpExp483229, ht := by decide },
  { original := ⟨40186, by norm_num⟩, p := 483229, hp := Block39936.hp483229, r := 316493, t := 50107, hrt := by decide, hc1 := Block39936.hc1483229, hpExp := Block39936.hpExp483229, ht := by decide },
  { original := ⟨40187, by norm_num⟩, p := 483229, hp := Block39936.hp483229, r := 386779, t := 116003, hrt := by decide, hc1 := Block39936.hc1483229, hpExp := Block39936.hpExp483229, ht := by decide },
  { original := ⟨40188, by norm_num⟩, p := 483233, hp := Block39936.hp483233, r := 188483, t := 123323, hrt := by decide, hc1 := Block39936.hc1483233, hpExp := Block39936.hpExp483233, ht := by decide },
  { original := ⟨40189, by norm_num⟩, p := 483233, hp := Block39936.hp483233, r := 246189, t := 50976, hrt := by decide, hc1 := Block39936.hc1483233, hpExp := Block39936.hpExp483233, ht := by decide },
  { original := ⟨40190, by norm_num⟩, p := 483233, hp := Block39936.hp483233, r := 334621, t := 308934, hrt := by decide, hc1 := Block39936.hc1483233, hpExp := Block39936.hpExp483233, ht := by decide },
  { original := ⟨40191, by norm_num⟩, p := 483239, hp := Block39936.hp483239, r := 252769, t := 295077, hrt := by decide, hc1 := Block39936.hc1483239, hpExp := Block39936.hpExp483239, ht := by decide },
  { original := ⟨40192, by norm_num⟩, p := 483247, hp := Block39936.hp483247, r := 297283, t := 14214, hrt := by decide, hc1 := Block39936.hc1483247, hpExp := Block39936.hpExp483247, ht := by decide },
  { original := ⟨40193, by norm_num⟩, p := 483247, hp := Block39936.hp483247, r := 305640, t := 182327, hrt := by decide, hc1 := Block39936.hc1483247, hpExp := Block39936.hpExp483247, ht := by decide },
  { original := ⟨40194, by norm_num⟩, p := 483247, hp := Block39936.hp483247, r := 464375, t := 286706, hrt := by decide, hc1 := Block39936.hc1483247, hpExp := Block39936.hpExp483247, ht := by decide },
  { original := ⟨40195, by norm_num⟩, p := 483251, hp := Block39936.hp483251, r := 42375, t := 120380, hrt := by decide, hc1 := Block39936.hc1483251, hpExp := Block39936.hpExp483251, ht := by decide },
  { original := ⟨40196, by norm_num⟩, p := 483281, hp := Block39936.hp483281, r := 405815, t := 275331, hrt := by decide, hc1 := Block39936.hc1483281, hpExp := Block39936.hpExp483281, ht := by decide },
  { original := ⟨40197, by norm_num⟩, p := 483289, hp := Block39936.hp483289, r := 347753, t := 58136, hrt := by decide, hc1 := Block39936.hc1483289, hpExp := Block39936.hpExp483289, ht := by decide },
  { original := ⟨40198, by norm_num⟩, p := 483317, hp := Block39936.hp483317, r := 160738, t := 247907, hrt := by decide, hc1 := Block39936.hc1483317, hpExp := Block39936.hpExp483317, ht := by decide },
  { original := ⟨40199, by norm_num⟩, p := 483323, hp := Block39936.hp483323, r := 391846, t := 213237, hrt := by decide, hc1 := Block39936.hc1483323, hpExp := Block39936.hpExp483323, ht := by decide },
  { original := ⟨40200, by norm_num⟩, p := 483337, hp := Block39936.hp483337, r := 193318, t := 321266, hrt := by decide, hc1 := Block39936.hc1483337, hpExp := Block39936.hpExp483337, ht := by decide },
  { original := ⟨40201, by norm_num⟩, p := 483347, hp := Block39936.hp483347, r := 299124, t := 161236, hrt := by decide, hc1 := Block39936.hc1483347, hpExp := Block39936.hpExp483347, ht := by decide },
  { original := ⟨40202, by norm_num⟩, p := 483367, hp := Block39936.hp483367, r := 461309, t := 179014, hrt := by decide, hc1 := Block39936.hc1483367, hpExp := Block39936.hpExp483367, ht := by decide },
  { original := ⟨40203, by norm_num⟩, p := 483389, hp := Block39936.hp483389, r := 229682, t := 51802, hrt := by decide, hc1 := Block39936.hc1483389, hpExp := Block39936.hpExp483389, ht := by decide },
  { original := ⟨40204, by norm_num⟩, p := 483397, hp := Block39936.hp483397, r := 480332, t := 409094, hrt := by decide, hc1 := Block39936.hc1483397, hpExp := Block39936.hpExp483397, ht := by decide },
  { original := ⟨40205, by norm_num⟩, p := 483407, hp := Block39936.hp483407, r := 23091, t := 297875, hrt := by decide, hc1 := Block39936.hc1483407, hpExp := Block39936.hpExp483407, ht := by decide },
  { original := ⟨40206, by norm_num⟩, p := 483407, hp := Block39936.hp483407, r := 361899, t := 228825, hrt := by decide, hc1 := Block39936.hc1483407, hpExp := Block39936.hpExp483407, ht := by decide },
  { original := ⟨40207, by norm_num⟩, p := 483407, hp := Block39936.hp483407, r := 434909, t := 440114, hrt := by decide, hc1 := Block39936.hc1483407, hpExp := Block39936.hpExp483407, ht := by decide },
  { original := ⟨40208, by norm_num⟩, p := 483409, hp := Block39936.hp483409, r := 255393, t := 186966, hrt := by decide, hc1 := Block39936.hc1483409, hpExp := Block39936.hpExp483409, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime39936 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert39936 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert39936_original : CertSeq 39936 cert39936 := by intro i; fin_cases i <;> rfl

theorem cert39936_rawRoot (i : Fin 256) : rawEval (cert39936 i).p (cert39936 i).r = 0 := by
  exact cert_rawRoot (cert39936 i)

@[simp] theorem prime39936_absNorm (i : Fin 256) :
    (prime39936 i).asIdeal.absNorm = (cert39936 i).p := by
  simp [prime39936]

@[simp] theorem prime39936_inertiaDeg (i : Fin 256) :
    (prime39936 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime39936]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert39936_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert39936_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime39936_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime39936_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
