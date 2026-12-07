import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block52224
theorem hp644239 : Nat.Prime 644239 := by norm_num
theorem hc1644239 : (K28Cubic.c1 : ZMod 644239) ≠ 0 := by decide
theorem hpExp644239 : ¬ 644239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644257 : Nat.Prime 644257 := by norm_num
theorem hc1644257 : (K28Cubic.c1 : ZMod 644257) ≠ 0 := by decide
theorem hpExp644257 : ¬ 644257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644261 : Nat.Prime 644261 := by norm_num
theorem hc1644261 : (K28Cubic.c1 : ZMod 644261) ≠ 0 := by decide
theorem hpExp644261 : ¬ 644261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644291 : Nat.Prime 644291 := by norm_num
theorem hc1644291 : (K28Cubic.c1 : ZMod 644291) ≠ 0 := by decide
theorem hpExp644291 : ¬ 644291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644297 : Nat.Prime 644297 := by norm_num
theorem hc1644297 : (K28Cubic.c1 : ZMod 644297) ≠ 0 := by decide
theorem hpExp644297 : ¬ 644297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644327 : Nat.Prime 644327 := by norm_num
theorem hc1644327 : (K28Cubic.c1 : ZMod 644327) ≠ 0 := by decide
theorem hpExp644327 : ¬ 644327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644341 : Nat.Prime 644341 := by norm_num
theorem hc1644341 : (K28Cubic.c1 : ZMod 644341) ≠ 0 := by decide
theorem hpExp644341 : ¬ 644341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644353 : Nat.Prime 644353 := by norm_num
theorem hc1644353 : (K28Cubic.c1 : ZMod 644353) ≠ 0 := by decide
theorem hpExp644353 : ¬ 644353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644359 : Nat.Prime 644359 := by norm_num
theorem hc1644359 : (K28Cubic.c1 : ZMod 644359) ≠ 0 := by decide
theorem hpExp644359 : ¬ 644359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644363 : Nat.Prime 644363 := by norm_num
theorem hc1644363 : (K28Cubic.c1 : ZMod 644363) ≠ 0 := by decide
theorem hpExp644363 : ¬ 644363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644377 : Nat.Prime 644377 := by norm_num
theorem hc1644377 : (K28Cubic.c1 : ZMod 644377) ≠ 0 := by decide
theorem hpExp644377 : ¬ 644377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644383 : Nat.Prime 644383 := by norm_num
theorem hc1644383 : (K28Cubic.c1 : ZMod 644383) ≠ 0 := by decide
theorem hpExp644383 : ¬ 644383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644411 : Nat.Prime 644411 := by norm_num
theorem hc1644411 : (K28Cubic.c1 : ZMod 644411) ≠ 0 := by decide
theorem hpExp644411 : ¬ 644411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644447 : Nat.Prime 644447 := by norm_num
theorem hc1644447 : (K28Cubic.c1 : ZMod 644447) ≠ 0 := by decide
theorem hpExp644447 : ¬ 644447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644491 : Nat.Prime 644491 := by norm_num
theorem hc1644491 : (K28Cubic.c1 : ZMod 644491) ≠ 0 := by decide
theorem hpExp644491 : ¬ 644491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644507 : Nat.Prime 644507 := by norm_num
theorem hc1644507 : (K28Cubic.c1 : ZMod 644507) ≠ 0 := by decide
theorem hpExp644507 : ¬ 644507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644513 : Nat.Prime 644513 := by norm_num
theorem hc1644513 : (K28Cubic.c1 : ZMod 644513) ≠ 0 := by decide
theorem hpExp644513 : ¬ 644513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644519 : Nat.Prime 644519 := by norm_num
theorem hc1644519 : (K28Cubic.c1 : ZMod 644519) ≠ 0 := by decide
theorem hpExp644519 : ¬ 644519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644531 : Nat.Prime 644531 := by norm_num
theorem hc1644531 : (K28Cubic.c1 : ZMod 644531) ≠ 0 := by decide
theorem hpExp644531 : ¬ 644531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644549 : Nat.Prime 644549 := by norm_num
theorem hc1644549 : (K28Cubic.c1 : ZMod 644549) ≠ 0 := by decide
theorem hpExp644549 : ¬ 644549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644557 : Nat.Prime 644557 := by norm_num
theorem hc1644557 : (K28Cubic.c1 : ZMod 644557) ≠ 0 := by decide
theorem hpExp644557 : ¬ 644557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644563 : Nat.Prime 644563 := by norm_num
theorem hc1644563 : (K28Cubic.c1 : ZMod 644563) ≠ 0 := by decide
theorem hpExp644563 : ¬ 644563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644569 : Nat.Prime 644569 := by norm_num
theorem hc1644569 : (K28Cubic.c1 : ZMod 644569) ≠ 0 := by decide
theorem hpExp644569 : ¬ 644569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644593 : Nat.Prime 644593 := by norm_num
theorem hc1644593 : (K28Cubic.c1 : ZMod 644593) ≠ 0 := by decide
theorem hpExp644593 : ¬ 644593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644599 : Nat.Prime 644599 := by norm_num
theorem hc1644599 : (K28Cubic.c1 : ZMod 644599) ≠ 0 := by decide
theorem hpExp644599 : ¬ 644599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644617 : Nat.Prime 644617 := by norm_num
theorem hc1644617 : (K28Cubic.c1 : ZMod 644617) ≠ 0 := by decide
theorem hpExp644617 : ¬ 644617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644647 : Nat.Prime 644647 := by norm_num
theorem hc1644647 : (K28Cubic.c1 : ZMod 644647) ≠ 0 := by decide
theorem hpExp644647 : ¬ 644647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644653 : Nat.Prime 644653 := by norm_num
theorem hc1644653 : (K28Cubic.c1 : ZMod 644653) ≠ 0 := by decide
theorem hpExp644653 : ¬ 644653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644669 : Nat.Prime 644669 := by norm_num
theorem hc1644669 : (K28Cubic.c1 : ZMod 644669) ≠ 0 := by decide
theorem hpExp644669 : ¬ 644669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644671 : Nat.Prime 644671 := by norm_num
theorem hc1644671 : (K28Cubic.c1 : ZMod 644671) ≠ 0 := by decide
theorem hpExp644671 : ¬ 644671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644687 : Nat.Prime 644687 := by norm_num
theorem hc1644687 : (K28Cubic.c1 : ZMod 644687) ≠ 0 := by decide
theorem hpExp644687 : ¬ 644687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644701 : Nat.Prime 644701 := by norm_num
theorem hc1644701 : (K28Cubic.c1 : ZMod 644701) ≠ 0 := by decide
theorem hpExp644701 : ¬ 644701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644717 : Nat.Prime 644717 := by norm_num
theorem hc1644717 : (K28Cubic.c1 : ZMod 644717) ≠ 0 := by decide
theorem hpExp644717 : ¬ 644717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644729 : Nat.Prime 644729 := by norm_num
theorem hc1644729 : (K28Cubic.c1 : ZMod 644729) ≠ 0 := by decide
theorem hpExp644729 : ¬ 644729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644731 : Nat.Prime 644731 := by norm_num
theorem hc1644731 : (K28Cubic.c1 : ZMod 644731) ≠ 0 := by decide
theorem hpExp644731 : ¬ 644731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644753 : Nat.Prime 644753 := by norm_num
theorem hc1644753 : (K28Cubic.c1 : ZMod 644753) ≠ 0 := by decide
theorem hpExp644753 : ¬ 644753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644783 : Nat.Prime 644783 := by norm_num
theorem hc1644783 : (K28Cubic.c1 : ZMod 644783) ≠ 0 := by decide
theorem hpExp644783 : ¬ 644783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644789 : Nat.Prime 644789 := by norm_num
theorem hc1644789 : (K28Cubic.c1 : ZMod 644789) ≠ 0 := by decide
theorem hpExp644789 : ¬ 644789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644801 : Nat.Prime 644801 := by norm_num
theorem hc1644801 : (K28Cubic.c1 : ZMod 644801) ≠ 0 := by decide
theorem hpExp644801 : ¬ 644801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644837 : Nat.Prime 644837 := by norm_num
theorem hc1644837 : (K28Cubic.c1 : ZMod 644837) ≠ 0 := by decide
theorem hpExp644837 : ¬ 644837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644863 : Nat.Prime 644863 := by norm_num
theorem hc1644863 : (K28Cubic.c1 : ZMod 644863) ≠ 0 := by decide
theorem hpExp644863 : ¬ 644863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644899 : Nat.Prime 644899 := by norm_num
theorem hc1644899 : (K28Cubic.c1 : ZMod 644899) ≠ 0 := by decide
theorem hpExp644899 : ¬ 644899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644909 : Nat.Prime 644909 := by norm_num
theorem hc1644909 : (K28Cubic.c1 : ZMod 644909) ≠ 0 := by decide
theorem hpExp644909 : ¬ 644909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644911 : Nat.Prime 644911 := by norm_num
theorem hc1644911 : (K28Cubic.c1 : ZMod 644911) ≠ 0 := by decide
theorem hpExp644911 : ¬ 644911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644951 : Nat.Prime 644951 := by norm_num
theorem hc1644951 : (K28Cubic.c1 : ZMod 644951) ≠ 0 := by decide
theorem hpExp644951 : ¬ 644951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644977 : Nat.Prime 644977 := by norm_num
theorem hc1644977 : (K28Cubic.c1 : ZMod 644977) ≠ 0 := by decide
theorem hpExp644977 : ¬ 644977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644999 : Nat.Prime 644999 := by norm_num
theorem hc1644999 : (K28Cubic.c1 : ZMod 644999) ≠ 0 := by decide
theorem hpExp644999 : ¬ 644999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645013 : Nat.Prime 645013 := by norm_num
theorem hc1645013 : (K28Cubic.c1 : ZMod 645013) ≠ 0 := by decide
theorem hpExp645013 : ¬ 645013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645019 : Nat.Prime 645019 := by norm_num
theorem hc1645019 : (K28Cubic.c1 : ZMod 645019) ≠ 0 := by decide
theorem hpExp645019 : ¬ 645019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645023 : Nat.Prime 645023 := by norm_num
theorem hc1645023 : (K28Cubic.c1 : ZMod 645023) ≠ 0 := by decide
theorem hpExp645023 : ¬ 645023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645041 : Nat.Prime 645041 := by norm_num
theorem hc1645041 : (K28Cubic.c1 : ZMod 645041) ≠ 0 := by decide
theorem hpExp645041 : ¬ 645041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645049 : Nat.Prime 645049 := by norm_num
theorem hc1645049 : (K28Cubic.c1 : ZMod 645049) ≠ 0 := by decide
theorem hpExp645049 : ¬ 645049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645077 : Nat.Prime 645077 := by norm_num
theorem hc1645077 : (K28Cubic.c1 : ZMod 645077) ≠ 0 := by decide
theorem hpExp645077 : ¬ 645077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645083 : Nat.Prime 645083 := by norm_num
theorem hc1645083 : (K28Cubic.c1 : ZMod 645083) ≠ 0 := by decide
theorem hpExp645083 : ¬ 645083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645091 : Nat.Prime 645091 := by norm_num
theorem hc1645091 : (K28Cubic.c1 : ZMod 645091) ≠ 0 := by decide
theorem hpExp645091 : ¬ 645091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645097 : Nat.Prime 645097 := by norm_num
theorem hc1645097 : (K28Cubic.c1 : ZMod 645097) ≠ 0 := by decide
theorem hpExp645097 : ¬ 645097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645149 : Nat.Prime 645149 := by norm_num
theorem hc1645149 : (K28Cubic.c1 : ZMod 645149) ≠ 0 := by decide
theorem hpExp645149 : ¬ 645149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645179 : Nat.Prime 645179 := by norm_num
theorem hc1645179 : (K28Cubic.c1 : ZMod 645179) ≠ 0 := by decide
theorem hpExp645179 : ¬ 645179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645313 : Nat.Prime 645313 := by norm_num
theorem hc1645313 : (K28Cubic.c1 : ZMod 645313) ≠ 0 := by decide
theorem hpExp645313 : ¬ 645313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645353 : Nat.Prime 645353 := by norm_num
theorem hc1645353 : (K28Cubic.c1 : ZMod 645353) ≠ 0 := by decide
theorem hpExp645353 : ¬ 645353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645367 : Nat.Prime 645367 := by norm_num
theorem hc1645367 : (K28Cubic.c1 : ZMod 645367) ≠ 0 := by decide
theorem hpExp645367 : ¬ 645367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645397 : Nat.Prime 645397 := by norm_num
theorem hc1645397 : (K28Cubic.c1 : ZMod 645397) ≠ 0 := by decide
theorem hpExp645397 : ¬ 645397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645419 : Nat.Prime 645419 := by norm_num
theorem hc1645419 : (K28Cubic.c1 : ZMod 645419) ≠ 0 := by decide
theorem hpExp645419 : ¬ 645419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645431 : Nat.Prime 645431 := by norm_num
theorem hc1645431 : (K28Cubic.c1 : ZMod 645431) ≠ 0 := by decide
theorem hpExp645431 : ¬ 645431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645433 : Nat.Prime 645433 := by norm_num
theorem hc1645433 : (K28Cubic.c1 : ZMod 645433) ≠ 0 := by decide
theorem hpExp645433 : ¬ 645433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645443 : Nat.Prime 645443 := by norm_num
theorem hc1645443 : (K28Cubic.c1 : ZMod 645443) ≠ 0 := by decide
theorem hpExp645443 : ¬ 645443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645467 : Nat.Prime 645467 := by norm_num
theorem hc1645467 : (K28Cubic.c1 : ZMod 645467) ≠ 0 := by decide
theorem hpExp645467 : ¬ 645467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645481 : Nat.Prime 645481 := by norm_num
theorem hc1645481 : (K28Cubic.c1 : ZMod 645481) ≠ 0 := by decide
theorem hpExp645481 : ¬ 645481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645497 : Nat.Prime 645497 := by norm_num
theorem hc1645497 : (K28Cubic.c1 : ZMod 645497) ≠ 0 := by decide
theorem hpExp645497 : ¬ 645497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645503 : Nat.Prime 645503 := by norm_num
theorem hc1645503 : (K28Cubic.c1 : ZMod 645503) ≠ 0 := by decide
theorem hpExp645503 : ¬ 645503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645521 : Nat.Prime 645521 := by norm_num
theorem hc1645521 : (K28Cubic.c1 : ZMod 645521) ≠ 0 := by decide
theorem hpExp645521 : ¬ 645521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645527 : Nat.Prime 645527 := by norm_num
theorem hc1645527 : (K28Cubic.c1 : ZMod 645527) ≠ 0 := by decide
theorem hpExp645527 : ¬ 645527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645577 : Nat.Prime 645577 := by norm_num
theorem hc1645577 : (K28Cubic.c1 : ZMod 645577) ≠ 0 := by decide
theorem hpExp645577 : ¬ 645577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645581 : Nat.Prime 645581 := by norm_num
theorem hc1645581 : (K28Cubic.c1 : ZMod 645581) ≠ 0 := by decide
theorem hpExp645581 : ¬ 645581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645583 : Nat.Prime 645583 := by norm_num
theorem hc1645583 : (K28Cubic.c1 : ZMod 645583) ≠ 0 := by decide
theorem hpExp645583 : ¬ 645583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645599 : Nat.Prime 645599 := by norm_num
theorem hc1645599 : (K28Cubic.c1 : ZMod 645599) ≠ 0 := by decide
theorem hpExp645599 : ¬ 645599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645611 : Nat.Prime 645611 := by norm_num
theorem hc1645611 : (K28Cubic.c1 : ZMod 645611) ≠ 0 := by decide
theorem hpExp645611 : ¬ 645611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645629 : Nat.Prime 645629 := by norm_num
theorem hc1645629 : (K28Cubic.c1 : ZMod 645629) ≠ 0 := by decide
theorem hpExp645629 : ¬ 645629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645641 : Nat.Prime 645641 := by norm_num
theorem hc1645641 : (K28Cubic.c1 : ZMod 645641) ≠ 0 := by decide
theorem hpExp645641 : ¬ 645641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645647 : Nat.Prime 645647 := by norm_num
theorem hc1645647 : (K28Cubic.c1 : ZMod 645647) ≠ 0 := by decide
theorem hpExp645647 : ¬ 645647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645649 : Nat.Prime 645649 := by norm_num
theorem hc1645649 : (K28Cubic.c1 : ZMod 645649) ≠ 0 := by decide
theorem hpExp645649 : ¬ 645649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645661 : Nat.Prime 645661 := by norm_num
theorem hc1645661 : (K28Cubic.c1 : ZMod 645661) ≠ 0 := by decide
theorem hpExp645661 : ¬ 645661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645683 : Nat.Prime 645683 := by norm_num
theorem hc1645683 : (K28Cubic.c1 : ZMod 645683) ≠ 0 := by decide
theorem hpExp645683 : ¬ 645683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645691 : Nat.Prime 645691 := by norm_num
theorem hc1645691 : (K28Cubic.c1 : ZMod 645691) ≠ 0 := by decide
theorem hpExp645691 : ¬ 645691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645703 : Nat.Prime 645703 := by norm_num
theorem hc1645703 : (K28Cubic.c1 : ZMod 645703) ≠ 0 := by decide
theorem hpExp645703 : ¬ 645703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645713 : Nat.Prime 645713 := by norm_num
theorem hc1645713 : (K28Cubic.c1 : ZMod 645713) ≠ 0 := by decide
theorem hpExp645713 : ¬ 645713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645727 : Nat.Prime 645727 := by norm_num
theorem hc1645727 : (K28Cubic.c1 : ZMod 645727) ≠ 0 := by decide
theorem hpExp645727 : ¬ 645727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645737 : Nat.Prime 645737 := by norm_num
theorem hc1645737 : (K28Cubic.c1 : ZMod 645737) ≠ 0 := by decide
theorem hpExp645737 : ¬ 645737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645751 : Nat.Prime 645751 := by norm_num
theorem hc1645751 : (K28Cubic.c1 : ZMod 645751) ≠ 0 := by decide
theorem hpExp645751 : ¬ 645751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645763 : Nat.Prime 645763 := by norm_num
theorem hc1645763 : (K28Cubic.c1 : ZMod 645763) ≠ 0 := by decide
theorem hpExp645763 : ¬ 645763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645803 : Nat.Prime 645803 := by norm_num
theorem hc1645803 : (K28Cubic.c1 : ZMod 645803) ≠ 0 := by decide
theorem hpExp645803 : ¬ 645803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645833 : Nat.Prime 645833 := by norm_num
theorem hc1645833 : (K28Cubic.c1 : ZMod 645833) ≠ 0 := by decide
theorem hpExp645833 : ¬ 645833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645857 : Nat.Prime 645857 := by norm_num
theorem hc1645857 : (K28Cubic.c1 : ZMod 645857) ≠ 0 := by decide
theorem hpExp645857 : ¬ 645857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645877 : Nat.Prime 645877 := by norm_num
theorem hc1645877 : (K28Cubic.c1 : ZMod 645877) ≠ 0 := by decide
theorem hpExp645877 : ¬ 645877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645889 : Nat.Prime 645889 := by norm_num
theorem hc1645889 : (K28Cubic.c1 : ZMod 645889) ≠ 0 := by decide
theorem hpExp645889 : ¬ 645889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645893 : Nat.Prime 645893 := by norm_num
theorem hc1645893 : (K28Cubic.c1 : ZMod 645893) ≠ 0 := by decide
theorem hpExp645893 : ¬ 645893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645901 : Nat.Prime 645901 := by norm_num
theorem hc1645901 : (K28Cubic.c1 : ZMod 645901) ≠ 0 := by decide
theorem hpExp645901 : ¬ 645901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645907 : Nat.Prime 645907 := by norm_num
theorem hc1645907 : (K28Cubic.c1 : ZMod 645907) ≠ 0 := by decide
theorem hpExp645907 : ¬ 645907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645937 : Nat.Prime 645937 := by norm_num
theorem hc1645937 : (K28Cubic.c1 : ZMod 645937) ≠ 0 := by decide
theorem hpExp645937 : ¬ 645937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645941 : Nat.Prime 645941 := by norm_num
theorem hc1645941 : (K28Cubic.c1 : ZMod 645941) ≠ 0 := by decide
theorem hpExp645941 : ¬ 645941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp645979 : Nat.Prime 645979 := by norm_num
theorem hc1645979 : (K28Cubic.c1 : ZMod 645979) ≠ 0 := by decide
theorem hpExp645979 : ¬ 645979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 645979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646027 : Nat.Prime 646027 := by norm_num
theorem hc1646027 : (K28Cubic.c1 : ZMod 646027) ≠ 0 := by decide
theorem hpExp646027 : ¬ 646027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646067 : Nat.Prime 646067 := by norm_num
theorem hc1646067 : (K28Cubic.c1 : ZMod 646067) ≠ 0 := by decide
theorem hpExp646067 : ¬ 646067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646099 : Nat.Prime 646099 := by norm_num
theorem hc1646099 : (K28Cubic.c1 : ZMod 646099) ≠ 0 := by decide
theorem hpExp646099 : ¬ 646099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646147 : Nat.Prime 646147 := by norm_num
theorem hc1646147 : (K28Cubic.c1 : ZMod 646147) ≠ 0 := by decide
theorem hpExp646147 : ¬ 646147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646157 : Nat.Prime 646157 := by norm_num
theorem hc1646157 : (K28Cubic.c1 : ZMod 646157) ≠ 0 := by decide
theorem hpExp646157 : ¬ 646157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646159 : Nat.Prime 646159 := by norm_num
theorem hc1646159 : (K28Cubic.c1 : ZMod 646159) ≠ 0 := by decide
theorem hpExp646159 : ¬ 646159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646169 : Nat.Prime 646169 := by norm_num
theorem hc1646169 : (K28Cubic.c1 : ZMod 646169) ≠ 0 := by decide
theorem hpExp646169 : ¬ 646169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646181 : Nat.Prime 646181 := by norm_num
theorem hc1646181 : (K28Cubic.c1 : ZMod 646181) ≠ 0 := by decide
theorem hpExp646181 : ¬ 646181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646199 : Nat.Prime 646199 := by norm_num
theorem hc1646199 : (K28Cubic.c1 : ZMod 646199) ≠ 0 := by decide
theorem hpExp646199 : ¬ 646199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646237 : Nat.Prime 646237 := by norm_num
theorem hc1646237 : (K28Cubic.c1 : ZMod 646237) ≠ 0 := by decide
theorem hpExp646237 : ¬ 646237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646259 : Nat.Prime 646259 := by norm_num
theorem hc1646259 : (K28Cubic.c1 : ZMod 646259) ≠ 0 := by decide
theorem hpExp646259 : ¬ 646259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646267 : Nat.Prime 646267 := by norm_num
theorem hc1646267 : (K28Cubic.c1 : ZMod 646267) ≠ 0 := by decide
theorem hpExp646267 : ¬ 646267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646271 : Nat.Prime 646271 := by norm_num
theorem hc1646271 : (K28Cubic.c1 : ZMod 646271) ≠ 0 := by decide
theorem hpExp646271 : ¬ 646271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646273 : Nat.Prime 646273 := by norm_num
theorem hc1646273 : (K28Cubic.c1 : ZMod 646273) ≠ 0 := by decide
theorem hpExp646273 : ¬ 646273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646301 : Nat.Prime 646301 := by norm_num
theorem hc1646301 : (K28Cubic.c1 : ZMod 646301) ≠ 0 := by decide
theorem hpExp646301 : ¬ 646301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646307 : Nat.Prime 646307 := by norm_num
theorem hc1646307 : (K28Cubic.c1 : ZMod 646307) ≠ 0 := by decide
theorem hpExp646307 : ¬ 646307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646309 : Nat.Prime 646309 := by norm_num
theorem hc1646309 : (K28Cubic.c1 : ZMod 646309) ≠ 0 := by decide
theorem hpExp646309 : ¬ 646309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646397 : Nat.Prime 646397 := by norm_num
theorem hc1646397 : (K28Cubic.c1 : ZMod 646397) ≠ 0 := by decide
theorem hpExp646397 : ¬ 646397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646411 : Nat.Prime 646411 := by norm_num
theorem hc1646411 : (K28Cubic.c1 : ZMod 646411) ≠ 0 := by decide
theorem hpExp646411 : ¬ 646411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646421 : Nat.Prime 646421 := by norm_num
theorem hc1646421 : (K28Cubic.c1 : ZMod 646421) ≠ 0 := by decide
theorem hpExp646421 : ¬ 646421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646453 : Nat.Prime 646453 := by norm_num
theorem hc1646453 : (K28Cubic.c1 : ZMod 646453) ≠ 0 := by decide
theorem hpExp646453 : ¬ 646453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646519 : Nat.Prime 646519 := by norm_num
theorem hc1646519 : (K28Cubic.c1 : ZMod 646519) ≠ 0 := by decide
theorem hpExp646519 : ¬ 646519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646523 : Nat.Prime 646523 := by norm_num
theorem hc1646523 : (K28Cubic.c1 : ZMod 646523) ≠ 0 := by decide
theorem hpExp646523 : ¬ 646523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646537 : Nat.Prime 646537 := by norm_num
theorem hc1646537 : (K28Cubic.c1 : ZMod 646537) ≠ 0 := by decide
theorem hpExp646537 : ¬ 646537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646543 : Nat.Prime 646543 := by norm_num
theorem hc1646543 : (K28Cubic.c1 : ZMod 646543) ≠ 0 := by decide
theorem hpExp646543 : ¬ 646543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646549 : Nat.Prime 646549 := by norm_num
theorem hc1646549 : (K28Cubic.c1 : ZMod 646549) ≠ 0 := by decide
theorem hpExp646549 : ¬ 646549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646571 : Nat.Prime 646571 := by norm_num
theorem hc1646571 : (K28Cubic.c1 : ZMod 646571) ≠ 0 := by decide
theorem hpExp646571 : ¬ 646571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646573 : Nat.Prime 646573 := by norm_num
theorem hc1646573 : (K28Cubic.c1 : ZMod 646573) ≠ 0 := by decide
theorem hpExp646573 : ¬ 646573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646609 : Nat.Prime 646609 := by norm_num
theorem hc1646609 : (K28Cubic.c1 : ZMod 646609) ≠ 0 := by decide
theorem hpExp646609 : ¬ 646609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646619 : Nat.Prime 646619 := by norm_num
theorem hc1646619 : (K28Cubic.c1 : ZMod 646619) ≠ 0 := by decide
theorem hpExp646619 : ¬ 646619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646631 : Nat.Prime 646631 := by norm_num
theorem hc1646631 : (K28Cubic.c1 : ZMod 646631) ≠ 0 := by decide
theorem hpExp646631 : ¬ 646631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646643 : Nat.Prime 646643 := by norm_num
theorem hc1646643 : (K28Cubic.c1 : ZMod 646643) ≠ 0 := by decide
theorem hpExp646643 : ¬ 646643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646687 : Nat.Prime 646687 := by norm_num
theorem hc1646687 : (K28Cubic.c1 : ZMod 646687) ≠ 0 := by decide
theorem hpExp646687 : ¬ 646687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646771 : Nat.Prime 646771 := by norm_num
theorem hc1646771 : (K28Cubic.c1 : ZMod 646771) ≠ 0 := by decide
theorem hpExp646771 : ¬ 646771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646831 : Nat.Prime 646831 := by norm_num
theorem hc1646831 : (K28Cubic.c1 : ZMod 646831) ≠ 0 := by decide
theorem hpExp646831 : ¬ 646831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646859 : Nat.Prime 646859 := by norm_num
theorem hc1646859 : (K28Cubic.c1 : ZMod 646859) ≠ 0 := by decide
theorem hpExp646859 : ¬ 646859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646873 : Nat.Prime 646873 := by norm_num
theorem hc1646873 : (K28Cubic.c1 : ZMod 646873) ≠ 0 := by decide
theorem hpExp646873 : ¬ 646873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646883 : Nat.Prime 646883 := by norm_num
theorem hc1646883 : (K28Cubic.c1 : ZMod 646883) ≠ 0 := by decide
theorem hpExp646883 : ¬ 646883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646889 : Nat.Prime 646889 := by norm_num
theorem hc1646889 : (K28Cubic.c1 : ZMod 646889) ≠ 0 := by decide
theorem hpExp646889 : ¬ 646889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646897 : Nat.Prime 646897 := by norm_num
theorem hc1646897 : (K28Cubic.c1 : ZMod 646897) ≠ 0 := by decide
theorem hpExp646897 : ¬ 646897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646913 : Nat.Prime 646913 := by norm_num
theorem hc1646913 : (K28Cubic.c1 : ZMod 646913) ≠ 0 := by decide
theorem hpExp646913 : ¬ 646913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646937 : Nat.Prime 646937 := by norm_num
theorem hc1646937 : (K28Cubic.c1 : ZMod 646937) ≠ 0 := by decide
theorem hpExp646937 : ¬ 646937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646957 : Nat.Prime 646957 := by norm_num
theorem hc1646957 : (K28Cubic.c1 : ZMod 646957) ≠ 0 := by decide
theorem hpExp646957 : ¬ 646957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646979 : Nat.Prime 646979 := by norm_num
theorem hc1646979 : (K28Cubic.c1 : ZMod 646979) ≠ 0 := by decide
theorem hpExp646979 : ¬ 646979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646981 : Nat.Prime 646981 := by norm_num
theorem hc1646981 : (K28Cubic.c1 : ZMod 646981) ≠ 0 := by decide
theorem hpExp646981 : ¬ 646981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp646991 : Nat.Prime 646991 := by norm_num
theorem hc1646991 : (K28Cubic.c1 : ZMod 646991) ≠ 0 := by decide
theorem hpExp646991 : ¬ 646991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 646991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647033 : Nat.Prime 647033 := by norm_num
theorem hc1647033 : (K28Cubic.c1 : ZMod 647033) ≠ 0 := by decide
theorem hpExp647033 : ¬ 647033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647047 : Nat.Prime 647047 := by norm_num
theorem hc1647047 : (K28Cubic.c1 : ZMod 647047) ≠ 0 := by decide
theorem hpExp647047 : ¬ 647047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647057 : Nat.Prime 647057 := by norm_num
theorem hc1647057 : (K28Cubic.c1 : ZMod 647057) ≠ 0 := by decide
theorem hpExp647057 : ¬ 647057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647069 : Nat.Prime 647069 := by norm_num
theorem hc1647069 : (K28Cubic.c1 : ZMod 647069) ≠ 0 := by decide
theorem hpExp647069 : ¬ 647069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647081 : Nat.Prime 647081 := by norm_num
theorem hc1647081 : (K28Cubic.c1 : ZMod 647081) ≠ 0 := by decide
theorem hpExp647081 : ¬ 647081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647099 : Nat.Prime 647099 := by norm_num
theorem hc1647099 : (K28Cubic.c1 : ZMod 647099) ≠ 0 := by decide
theorem hpExp647099 : ¬ 647099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647111 : Nat.Prime 647111 := by norm_num
theorem hc1647111 : (K28Cubic.c1 : ZMod 647111) ≠ 0 := by decide
theorem hpExp647111 : ¬ 647111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647113 : Nat.Prime 647113 := by norm_num
theorem hc1647113 : (K28Cubic.c1 : ZMod 647113) ≠ 0 := by decide
theorem hpExp647113 : ¬ 647113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647131 : Nat.Prime 647131 := by norm_num
theorem hc1647131 : (K28Cubic.c1 : ZMod 647131) ≠ 0 := by decide
theorem hpExp647131 : ¬ 647131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647147 : Nat.Prime 647147 := by norm_num
theorem hc1647147 : (K28Cubic.c1 : ZMod 647147) ≠ 0 := by decide
theorem hpExp647147 : ¬ 647147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647161 : Nat.Prime 647161 := by norm_num
theorem hc1647161 : (K28Cubic.c1 : ZMod 647161) ≠ 0 := by decide
theorem hpExp647161 : ¬ 647161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647189 : Nat.Prime 647189 := by norm_num
theorem hc1647189 : (K28Cubic.c1 : ZMod 647189) ≠ 0 := by decide
theorem hpExp647189 : ¬ 647189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647209 : Nat.Prime 647209 := by norm_num
theorem hc1647209 : (K28Cubic.c1 : ZMod 647209) ≠ 0 := by decide
theorem hpExp647209 : ¬ 647209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647219 : Nat.Prime 647219 := by norm_num
theorem hc1647219 : (K28Cubic.c1 : ZMod 647219) ≠ 0 := by decide
theorem hpExp647219 : ¬ 647219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647263 : Nat.Prime 647263 := by norm_num
theorem hc1647263 : (K28Cubic.c1 : ZMod 647263) ≠ 0 := by decide
theorem hpExp647263 : ¬ 647263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647293 : Nat.Prime 647293 := by norm_num
theorem hc1647293 : (K28Cubic.c1 : ZMod 647293) ≠ 0 := by decide
theorem hpExp647293 : ¬ 647293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647303 : Nat.Prime 647303 := by norm_num
theorem hc1647303 : (K28Cubic.c1 : ZMod 647303) ≠ 0 := by decide
theorem hpExp647303 : ¬ 647303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647327 : Nat.Prime 647327 := by norm_num
theorem hc1647327 : (K28Cubic.c1 : ZMod 647327) ≠ 0 := by decide
theorem hpExp647327 : ¬ 647327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp647341 : Nat.Prime 647341 := by norm_num
theorem hc1647341 : (K28Cubic.c1 : ZMod 647341) ≠ 0 := by decide
theorem hpExp647341 : ¬ 647341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block52224

/-- Raw-root certificates 52224 through 52479; original columns are stored explicitly. -/
def cert52224 : Fin 256 → RootCert := ![
  { original := ⟨52241, by norm_num⟩, p := 644239, hp := Block52224.hp644239, r := 393367, t := 484260, hrt := by decide, hc1 := Block52224.hc1644239, hpExp := Block52224.hpExp644239, ht := by decide },
  { original := ⟨52242, by norm_num⟩, p := 644257, hp := Block52224.hp644257, r := 532714, t := 106521, hrt := by decide, hc1 := Block52224.hc1644257, hpExp := Block52224.hpExp644257, ht := by decide },
  { original := ⟨52243, by norm_num⟩, p := 644261, hp := Block52224.hp644261, r := 218679, t := 64454, hrt := by decide, hc1 := Block52224.hc1644261, hpExp := Block52224.hpExp644261, ht := by decide },
  { original := ⟨52244, by norm_num⟩, p := 644291, hp := Block52224.hp644291, r := 550400, t := 96830, hrt := by decide, hc1 := Block52224.hc1644291, hpExp := Block52224.hpExp644291, ht := by decide },
  { original := ⟨52245, by norm_num⟩, p := 644297, hp := Block52224.hp644297, r := 45697, t := 593934, hrt := by decide, hc1 := Block52224.hc1644297, hpExp := Block52224.hpExp644297, ht := by decide },
  { original := ⟨52246, by norm_num⟩, p := 644297, hp := Block52224.hp644297, r := 540598, t := 158907, hrt := by decide, hc1 := Block52224.hc1644297, hpExp := Block52224.hpExp644297, ht := by decide },
  { original := ⟨52247, by norm_num⟩, p := 644297, hp := Block52224.hp644297, r := 542898, t := 535753, hrt := by decide, hc1 := Block52224.hc1644297, hpExp := Block52224.hpExp644297, ht := by decide },
  { original := ⟨52248, by norm_num⟩, p := 644327, hp := Block52224.hp644327, r := 277320, t := 209460, hrt := by decide, hc1 := Block52224.hc1644327, hpExp := Block52224.hpExp644327, ht := by decide },
  { original := ⟨52249, by norm_num⟩, p := 644341, hp := Block52224.hp644341, r := 557912, t := 40336, hrt := by decide, hc1 := Block52224.hc1644341, hpExp := Block52224.hpExp644341, ht := by decide },
  { original := ⟨52250, by norm_num⟩, p := 644353, hp := Block52224.hp644353, r := 438841, t := 350976, hrt := by decide, hc1 := Block52224.hc1644353, hpExp := Block52224.hpExp644353, ht := by decide },
  { original := ⟨52251, by norm_num⟩, p := 644353, hp := Block52224.hp644353, r := 481128, t := 171349, hrt := by decide, hc1 := Block52224.hc1644353, hpExp := Block52224.hpExp644353, ht := by decide },
  { original := ⟨52252, by norm_num⟩, p := 644353, hp := Block52224.hp644353, r := 608045, t := 122028, hrt := by decide, hc1 := Block52224.hc1644353, hpExp := Block52224.hpExp644353, ht := by decide },
  { original := ⟨52253, by norm_num⟩, p := 644359, hp := Block52224.hp644359, r := 605357, t := 456873, hrt := by decide, hc1 := Block52224.hc1644359, hpExp := Block52224.hpExp644359, ht := by decide },
  { original := ⟨52254, by norm_num⟩, p := 644363, hp := Block52224.hp644363, r := 171397, t := 621446, hrt := by decide, hc1 := Block52224.hc1644363, hpExp := Block52224.hpExp644363, ht := by decide },
  { original := ⟨52255, by norm_num⟩, p := 644377, hp := Block52224.hp644377, r := 239373, t := 571600, hrt := by decide, hc1 := Block52224.hc1644377, hpExp := Block52224.hpExp644377, ht := by decide },
  { original := ⟨52256, by norm_num⟩, p := 644383, hp := Block52224.hp644383, r := 83260, t := 371008, hrt := by decide, hc1 := Block52224.hc1644383, hpExp := Block52224.hpExp644383, ht := by decide },
  { original := ⟨52257, by norm_num⟩, p := 644411, hp := Block52224.hp644411, r := 133981, t := 623822, hrt := by decide, hc1 := Block52224.hc1644411, hpExp := Block52224.hpExp644411, ht := by decide },
  { original := ⟨52258, by norm_num⟩, p := 644411, hp := Block52224.hp644411, r := 294323, t := 18797, hrt := by decide, hc1 := Block52224.hc1644411, hpExp := Block52224.hpExp644411, ht := by decide },
  { original := ⟨52259, by norm_num⟩, p := 644411, hp := Block52224.hp644411, r := 460634, t := 1792, hrt := by decide, hc1 := Block52224.hc1644411, hpExp := Block52224.hpExp644411, ht := by decide },
  { original := ⟨52260, by norm_num⟩, p := 644447, hp := Block52224.hp644447, r := 318153, t := 62595, hrt := by decide, hc1 := Block52224.hc1644447, hpExp := Block52224.hpExp644447, ht := by decide },
  { original := ⟨52261, by norm_num⟩, p := 644447, hp := Block52224.hp644447, r := 405978, t := 620454, hrt := by decide, hc1 := Block52224.hc1644447, hpExp := Block52224.hpExp644447, ht := by decide },
  { original := ⟨52262, by norm_num⟩, p := 644447, hp := Block52224.hp644447, r := 553789, t := 605845, hrt := by decide, hc1 := Block52224.hc1644447, hpExp := Block52224.hpExp644447, ht := by decide },
  { original := ⟨52263, by norm_num⟩, p := 644491, hp := Block52224.hp644491, r := 534988, t := 368526, hrt := by decide, hc1 := Block52224.hc1644491, hpExp := Block52224.hpExp644491, ht := by decide },
  { original := ⟨52264, by norm_num⟩, p := 644507, hp := Block52224.hp644507, r := 315112, t := 370938, hrt := by decide, hc1 := Block52224.hc1644507, hpExp := Block52224.hpExp644507, ht := by decide },
  { original := ⟨52265, by norm_num⟩, p := 644513, hp := Block52224.hp644513, r := 524472, t := 526610, hrt := by decide, hc1 := Block52224.hc1644513, hpExp := Block52224.hpExp644513, ht := by decide },
  { original := ⟨52266, by norm_num⟩, p := 644519, hp := Block52224.hp644519, r := 156665, t := 333035, hrt := by decide, hc1 := Block52224.hc1644519, hpExp := Block52224.hpExp644519, ht := by decide },
  { original := ⟨52267, by norm_num⟩, p := 644531, hp := Block52224.hp644531, r := 193615, t := 558551, hrt := by decide, hc1 := Block52224.hc1644531, hpExp := Block52224.hpExp644531, ht := by decide },
  { original := ⟨52268, by norm_num⟩, p := 644531, hp := Block52224.hp644531, r := 528785, t := 273769, hrt := by decide, hc1 := Block52224.hc1644531, hpExp := Block52224.hpExp644531, ht := by decide },
  { original := ⟨52269, by norm_num⟩, p := 644531, hp := Block52224.hp644531, r := 543700, t := 456742, hrt := by decide, hc1 := Block52224.hc1644531, hpExp := Block52224.hpExp644531, ht := by decide },
  { original := ⟨52270, by norm_num⟩, p := 644549, hp := Block52224.hp644549, r := 136940, t := 67596, hrt := by decide, hc1 := Block52224.hc1644549, hpExp := Block52224.hpExp644549, ht := by decide },
  { original := ⟨52271, by norm_num⟩, p := 644549, hp := Block52224.hp644549, r := 230673, t := 382174, hrt := by decide, hc1 := Block52224.hc1644549, hpExp := Block52224.hpExp644549, ht := by decide },
  { original := ⟨52272, by norm_num⟩, p := 644549, hp := Block52224.hp644549, r := 392701, t := 194779, hrt := by decide, hc1 := Block52224.hc1644549, hpExp := Block52224.hpExp644549, ht := by decide },
  { original := ⟨52273, by norm_num⟩, p := 644557, hp := Block52224.hp644557, r := 12829, t := 371542, hrt := by decide, hc1 := Block52224.hc1644557, hpExp := Block52224.hpExp644557, ht := by decide },
  { original := ⟨52274, by norm_num⟩, p := 644557, hp := Block52224.hp644557, r := 172380, t := 622761, hrt := by decide, hc1 := Block52224.hc1644557, hpExp := Block52224.hpExp644557, ht := by decide },
  { original := ⟨52275, by norm_num⟩, p := 644557, hp := Block52224.hp644557, r := 407586, t := 294811, hrt := by decide, hc1 := Block52224.hc1644557, hpExp := Block52224.hpExp644557, ht := by decide },
  { original := ⟨52276, by norm_num⟩, p := 644563, hp := Block52224.hp644563, r := 126066, t := 396666, hrt := by decide, hc1 := Block52224.hc1644563, hpExp := Block52224.hpExp644563, ht := by decide },
  { original := ⟨52277, by norm_num⟩, p := 644569, hp := Block52224.hp644569, r := 219574, t := 427553, hrt := by decide, hc1 := Block52224.hc1644569, hpExp := Block52224.hpExp644569, ht := by decide },
  { original := ⟨52278, by norm_num⟩, p := 644593, hp := Block52224.hp644593, r := 328437, t := 340328, hrt := by decide, hc1 := Block52224.hc1644593, hpExp := Block52224.hpExp644593, ht := by decide },
  { original := ⟨52279, by norm_num⟩, p := 644599, hp := Block52224.hp644599, r := 237778, t := 215951, hrt := by decide, hc1 := Block52224.hc1644599, hpExp := Block52224.hpExp644599, ht := by decide },
  { original := ⟨52280, by norm_num⟩, p := 644617, hp := Block52224.hp644617, r := 223282, t := 159989, hrt := by decide, hc1 := Block52224.hc1644617, hpExp := Block52224.hpExp644617, ht := by decide },
  { original := ⟨52281, by norm_num⟩, p := 644647, hp := Block52224.hp644647, r := 439099, t := 394186, hrt := by decide, hc1 := Block52224.hc1644647, hpExp := Block52224.hpExp644647, ht := by decide },
  { original := ⟨52282, by norm_num⟩, p := 644653, hp := Block52224.hp644653, r := 282250, t := 523461, hrt := by decide, hc1 := Block52224.hc1644653, hpExp := Block52224.hpExp644653, ht := by decide },
  { original := ⟨52283, by norm_num⟩, p := 644669, hp := Block52224.hp644669, r := 269556, t := 345139, hrt := by decide, hc1 := Block52224.hc1644669, hpExp := Block52224.hpExp644669, ht := by decide },
  { original := ⟨52284, by norm_num⟩, p := 644669, hp := Block52224.hp644669, r := 353153, t := 422758, hrt := by decide, hc1 := Block52224.hc1644669, hpExp := Block52224.hpExp644669, ht := by decide },
  { original := ⟨52285, by norm_num⟩, p := 644669, hp := Block52224.hp644669, r := 573347, t := 521441, hrt := by decide, hc1 := Block52224.hc1644669, hpExp := Block52224.hpExp644669, ht := by decide },
  { original := ⟨52286, by norm_num⟩, p := 644671, hp := Block52224.hp644671, r := 25171, t := 181918, hrt := by decide, hc1 := Block52224.hc1644671, hpExp := Block52224.hpExp644671, ht := by decide },
  { original := ⟨52287, by norm_num⟩, p := 644687, hp := Block52224.hp644687, r := 166385, t := 250296, hrt := by decide, hc1 := Block52224.hc1644687, hpExp := Block52224.hpExp644687, ht := by decide },
  { original := ⟨52288, by norm_num⟩, p := 644687, hp := Block52224.hp644687, r := 246617, t := 479778, hrt := by decide, hc1 := Block52224.hc1644687, hpExp := Block52224.hpExp644687, ht := by decide },
  { original := ⟨52289, by norm_num⟩, p := 644687, hp := Block52224.hp644687, r := 581635, t := 559300, hrt := by decide, hc1 := Block52224.hc1644687, hpExp := Block52224.hpExp644687, ht := by decide },
  { original := ⟨52290, by norm_num⟩, p := 644701, hp := Block52224.hp644701, r := 122504, t := 468847, hrt := by decide, hc1 := Block52224.hc1644701, hpExp := Block52224.hpExp644701, ht := by decide },
  { original := ⟨52291, by norm_num⟩, p := 644717, hp := Block52224.hp644717, r := 38015, t := 509494, hrt := by decide, hc1 := Block52224.hc1644717, hpExp := Block52224.hpExp644717, ht := by decide },
  { original := ⟨52292, by norm_num⟩, p := 644717, hp := Block52224.hp644717, r := 344376, t := 209929, hrt := by decide, hc1 := Block52224.hc1644717, hpExp := Block52224.hpExp644717, ht := by decide },
  { original := ⟨52293, by norm_num⟩, p := 644717, hp := Block52224.hp644717, r := 586743, t := 570011, hrt := by decide, hc1 := Block52224.hc1644717, hpExp := Block52224.hpExp644717, ht := by decide },
  { original := ⟨52294, by norm_num⟩, p := 644729, hp := Block52224.hp644729, r := 53577, t := 157357, hrt := by decide, hc1 := Block52224.hc1644729, hpExp := Block52224.hpExp644729, ht := by decide },
  { original := ⟨52295, by norm_num⟩, p := 644731, hp := Block52224.hp644731, r := 253946, t := 425547, hrt := by decide, hc1 := Block52224.hc1644731, hpExp := Block52224.hpExp644731, ht := by decide },
  { original := ⟨52296, by norm_num⟩, p := 644753, hp := Block52224.hp644753, r := 194717, t := 12951, hrt := by decide, hc1 := Block52224.hc1644753, hpExp := Block52224.hpExp644753, ht := by decide },
  { original := ⟨52297, by norm_num⟩, p := 644783, hp := Block52224.hp644783, r := 241754, t := 193726, hrt := by decide, hc1 := Block52224.hc1644783, hpExp := Block52224.hpExp644783, ht := by decide },
  { original := ⟨52298, by norm_num⟩, p := 644783, hp := Block52224.hp644783, r := 560509, t := 225697, hrt := by decide, hc1 := Block52224.hc1644783, hpExp := Block52224.hpExp644783, ht := by decide },
  { original := ⟨52299, by norm_num⟩, p := 644783, hp := Block52224.hp644783, r := 580826, t := 225360, hrt := by decide, hc1 := Block52224.hc1644783, hpExp := Block52224.hpExp644783, ht := by decide },
  { original := ⟨52300, by norm_num⟩, p := 644789, hp := Block52224.hp644789, r := 251770, t := 81015, hrt := by decide, hc1 := Block52224.hc1644789, hpExp := Block52224.hpExp644789, ht := by decide },
  { original := ⟨52301, by norm_num⟩, p := 644789, hp := Block52224.hp644789, r := 449296, t := 166199, hrt := by decide, hc1 := Block52224.hc1644789, hpExp := Block52224.hpExp644789, ht := by decide },
  { original := ⟨52302, by norm_num⟩, p := 644789, hp := Block52224.hp644789, r := 633869, t := 397575, hrt := by decide, hc1 := Block52224.hc1644789, hpExp := Block52224.hpExp644789, ht := by decide },
  { original := ⟨52303, by norm_num⟩, p := 644801, hp := Block52224.hp644801, r := 266716, t := 265082, hrt := by decide, hc1 := Block52224.hc1644801, hpExp := Block52224.hpExp644801, ht := by decide },
  { original := ⟨52304, by norm_num⟩, p := 644837, hp := Block52224.hp644837, r := 191133, t := 383321, hrt := by decide, hc1 := Block52224.hc1644837, hpExp := Block52224.hpExp644837, ht := by decide },
  { original := ⟨52305, by norm_num⟩, p := 644863, hp := Block52224.hp644863, r := 461003, t := 177964, hrt := by decide, hc1 := Block52224.hc1644863, hpExp := Block52224.hpExp644863, ht := by decide },
  { original := ⟨52306, by norm_num⟩, p := 644899, hp := Block52224.hp644899, r := 107614, t := 530343, hrt := by decide, hc1 := Block52224.hc1644899, hpExp := Block52224.hpExp644899, ht := by decide },
  { original := ⟨52307, by norm_num⟩, p := 644909, hp := Block52224.hp644909, r := 89286, t := 567183, hrt := by decide, hc1 := Block52224.hc1644909, hpExp := Block52224.hpExp644909, ht := by decide },
  { original := ⟨52308, by norm_num⟩, p := 644911, hp := Block52224.hp644911, r := 158104, t := 145973, hrt := by decide, hc1 := Block52224.hc1644911, hpExp := Block52224.hpExp644911, ht := by decide },
  { original := ⟨52309, by norm_num⟩, p := 644911, hp := Block52224.hp644911, r := 252129, t := 260786, hrt := by decide, hc1 := Block52224.hc1644911, hpExp := Block52224.hpExp644911, ht := by decide },
  { original := ⟨52310, by norm_num⟩, p := 644911, hp := Block52224.hp644911, r := 415288, t := 238152, hrt := by decide, hc1 := Block52224.hc1644911, hpExp := Block52224.hpExp644911, ht := by decide },
  { original := ⟨52311, by norm_num⟩, p := 644951, hp := Block52224.hp644951, r := 332476, t := 429785, hrt := by decide, hc1 := Block52224.hc1644951, hpExp := Block52224.hpExp644951, ht := by decide },
  { original := ⟨52312, by norm_num⟩, p := 644977, hp := Block52224.hp644977, r := 69, t := 392186, hrt := by decide, hc1 := Block52224.hc1644977, hpExp := Block52224.hpExp644977, ht := by decide },
  { original := ⟨52313, by norm_num⟩, p := 644977, hp := Block52224.hp644977, r := 9853, t := 391546, hrt := by decide, hc1 := Block52224.hc1644977, hpExp := Block52224.hpExp644977, ht := by decide },
  { original := ⟨52314, by norm_num⟩, p := 644977, hp := Block52224.hp644977, r := 546412, t := 506222, hrt := by decide, hc1 := Block52224.hc1644977, hpExp := Block52224.hpExp644977, ht := by decide },
  { original := ⟨52315, by norm_num⟩, p := 644999, hp := Block52224.hp644999, r := 61009, t := 502066, hrt := by decide, hc1 := Block52224.hc1644999, hpExp := Block52224.hpExp644999, ht := by decide },
  { original := ⟨52316, by norm_num⟩, p := 644999, hp := Block52224.hp644999, r := 210869, t := 201024, hrt := by decide, hc1 := Block52224.hc1644999, hpExp := Block52224.hpExp644999, ht := by decide },
  { original := ⟨52317, by norm_num⟩, p := 644999, hp := Block52224.hp644999, r := 342810, t := 586908, hrt := by decide, hc1 := Block52224.hc1644999, hpExp := Block52224.hpExp644999, ht := by decide },
  { original := ⟨52318, by norm_num⟩, p := 645013, hp := Block52224.hp645013, r := 71858, t := 176314, hrt := by decide, hc1 := Block52224.hc1645013, hpExp := Block52224.hpExp645013, ht := by decide },
  { original := ⟨52319, by norm_num⟩, p := 645013, hp := Block52224.hp645013, r := 259819, t := 430345, hrt := by decide, hc1 := Block52224.hc1645013, hpExp := Block52224.hpExp645013, ht := by decide },
  { original := ⟨52320, by norm_num⟩, p := 645013, hp := Block52224.hp645013, r := 604664, t := 38354, hrt := by decide, hc1 := Block52224.hc1645013, hpExp := Block52224.hpExp645013, ht := by decide },
  { original := ⟨52321, by norm_num⟩, p := 645019, hp := Block52224.hp645019, r := 30871, t := 83998, hrt := by decide, hc1 := Block52224.hc1645019, hpExp := Block52224.hpExp645019, ht := by decide },
  { original := ⟨52322, by norm_num⟩, p := 645019, hp := Block52224.hp645019, r := 139848, t := 307259, hrt := by decide, hc1 := Block52224.hc1645019, hpExp := Block52224.hpExp645019, ht := by decide },
  { original := ⟨52323, by norm_num⟩, p := 645019, hp := Block52224.hp645019, r := 185945, t := 253762, hrt := by decide, hc1 := Block52224.hc1645019, hpExp := Block52224.hpExp645019, ht := by decide },
  { original := ⟨52324, by norm_num⟩, p := 645023, hp := Block52224.hp645023, r := 55494, t := 126820, hrt := by decide, hc1 := Block52224.hc1645023, hpExp := Block52224.hpExp645023, ht := by decide },
  { original := ⟨52325, by norm_num⟩, p := 645041, hp := Block52224.hp645041, r := 210357, t := 205192, hrt := by decide, hc1 := Block52224.hc1645041, hpExp := Block52224.hpExp645041, ht := by decide },
  { original := ⟨52326, by norm_num⟩, p := 645049, hp := Block52224.hp645049, r := 422024, t := 42666, hrt := by decide, hc1 := Block52224.hc1645049, hpExp := Block52224.hpExp645049, ht := by decide },
  { original := ⟨52327, by norm_num⟩, p := 645077, hp := Block52224.hp645077, r := 247474, t := 34998, hrt := by decide, hc1 := Block52224.hc1645077, hpExp := Block52224.hpExp645077, ht := by decide },
  { original := ⟨52328, by norm_num⟩, p := 645077, hp := Block52224.hp645077, r := 403792, t := 542832, hrt := by decide, hc1 := Block52224.hc1645077, hpExp := Block52224.hpExp645077, ht := by decide },
  { original := ⟨52329, by norm_num⟩, p := 645077, hp := Block52224.hp645077, r := 583990, t := 67247, hrt := by decide, hc1 := Block52224.hc1645077, hpExp := Block52224.hpExp645077, ht := by decide },
  { original := ⟨52330, by norm_num⟩, p := 645083, hp := Block52224.hp645083, r := 255554, t := 220127, hrt := by decide, hc1 := Block52224.hc1645083, hpExp := Block52224.hpExp645083, ht := by decide },
  { original := ⟨52331, by norm_num⟩, p := 645091, hp := Block52224.hp645091, r := 108722, t := 569902, hrt := by decide, hc1 := Block52224.hc1645091, hpExp := Block52224.hpExp645091, ht := by decide },
  { original := ⟨52332, by norm_num⟩, p := 645097, hp := Block52224.hp645097, r := 165887, t := 27837, hrt := by decide, hc1 := Block52224.hc1645097, hpExp := Block52224.hpExp645097, ht := by decide },
  { original := ⟨52333, by norm_num⟩, p := 645097, hp := Block52224.hp645097, r := 311350, t := 310797, hrt := by decide, hc1 := Block52224.hc1645097, hpExp := Block52224.hpExp645097, ht := by decide },
  { original := ⟨52334, by norm_num⟩, p := 645097, hp := Block52224.hp645097, r := 442049, t := 306463, hrt := by decide, hc1 := Block52224.hc1645097, hpExp := Block52224.hpExp645097, ht := by decide },
  { original := ⟨52335, by norm_num⟩, p := 645149, hp := Block52224.hp645149, r := 45336, t := 286957, hrt := by decide, hc1 := Block52224.hc1645149, hpExp := Block52224.hpExp645149, ht := by decide },
  { original := ⟨52336, by norm_num⟩, p := 645179, hp := Block52224.hp645179, r := 616372, t := 480649, hrt := by decide, hc1 := Block52224.hc1645179, hpExp := Block52224.hpExp645179, ht := by decide },
  { original := ⟨52337, by norm_num⟩, p := 645313, hp := Block52224.hp645313, r := 301935, t := 311549, hrt := by decide, hc1 := Block52224.hc1645313, hpExp := Block52224.hpExp645313, ht := by decide },
  { original := ⟨52338, by norm_num⟩, p := 645313, hp := Block52224.hp645313, r := 435917, t := 7682, hrt := by decide, hc1 := Block52224.hc1645313, hpExp := Block52224.hpExp645313, ht := by decide },
  { original := ⟨52339, by norm_num⟩, p := 645313, hp := Block52224.hp645313, r := 454214, t := 326082, hrt := by decide, hc1 := Block52224.hc1645313, hpExp := Block52224.hpExp645313, ht := by decide },
  { original := ⟨52340, by norm_num⟩, p := 645353, hp := Block52224.hp645353, r := 617837, t := 312012, hrt := by decide, hc1 := Block52224.hc1645353, hpExp := Block52224.hpExp645353, ht := by decide },
  { original := ⟨52341, by norm_num⟩, p := 645367, hp := Block52224.hp645367, r := 536413, t := 400685, hrt := by decide, hc1 := Block52224.hc1645367, hpExp := Block52224.hpExp645367, ht := by decide },
  { original := ⟨52342, by norm_num⟩, p := 645397, hp := Block52224.hp645397, r := 166084, t := 328573, hrt := by decide, hc1 := Block52224.hc1645397, hpExp := Block52224.hpExp645397, ht := by decide },
  { original := ⟨52343, by norm_num⟩, p := 645419, hp := Block52224.hp645419, r := 285036, t := 156861, hrt := by decide, hc1 := Block52224.hc1645419, hpExp := Block52224.hpExp645419, ht := by decide },
  { original := ⟨52344, by norm_num⟩, p := 645431, hp := Block52224.hp645431, r := 220733, t := 129698, hrt := by decide, hc1 := Block52224.hc1645431, hpExp := Block52224.hpExp645431, ht := by decide },
  { original := ⟨52345, by norm_num⟩, p := 645431, hp := Block52224.hp645431, r := 230416, t := 380150, hrt := by decide, hc1 := Block52224.hc1645431, hpExp := Block52224.hpExp645431, ht := by decide },
  { original := ⟨52346, by norm_num⟩, p := 645431, hp := Block52224.hp645431, r := 364686, t := 135583, hrt := by decide, hc1 := Block52224.hc1645431, hpExp := Block52224.hpExp645431, ht := by decide },
  { original := ⟨52347, by norm_num⟩, p := 645433, hp := Block52224.hp645433, r := 185462, t := 550487, hrt := by decide, hc1 := Block52224.hc1645433, hpExp := Block52224.hpExp645433, ht := by decide },
  { original := ⟨52348, by norm_num⟩, p := 645443, hp := Block52224.hp645443, r := 108143, t := 230153, hrt := by decide, hc1 := Block52224.hc1645443, hpExp := Block52224.hpExp645443, ht := by decide },
  { original := ⟨52349, by norm_num⟩, p := 645443, hp := Block52224.hp645443, r := 132788, t := 105187, hrt := by decide, hc1 := Block52224.hc1645443, hpExp := Block52224.hpExp645443, ht := by decide },
  { original := ⟨52350, by norm_num⟩, p := 645443, hp := Block52224.hp645443, r := 270081, t := 310103, hrt := by decide, hc1 := Block52224.hc1645443, hpExp := Block52224.hpExp645443, ht := by decide },
  { original := ⟨52351, by norm_num⟩, p := 645467, hp := Block52224.hp645467, r := 86264, t := 368255, hrt := by decide, hc1 := Block52224.hc1645467, hpExp := Block52224.hpExp645467, ht := by decide },
  { original := ⟨52352, by norm_num⟩, p := 645467, hp := Block52224.hp645467, r := 147900, t := 517243, hrt := by decide, hc1 := Block52224.hc1645467, hpExp := Block52224.hpExp645467, ht := by decide },
  { original := ⟨52353, by norm_num⟩, p := 645467, hp := Block52224.hp645467, r := 315958, t := 405436, hrt := by decide, hc1 := Block52224.hc1645467, hpExp := Block52224.hpExp645467, ht := by decide },
  { original := ⟨52354, by norm_num⟩, p := 645481, hp := Block52224.hp645481, r := 174107, t := 202371, hrt := by decide, hc1 := Block52224.hc1645481, hpExp := Block52224.hpExp645481, ht := by decide },
  { original := ⟨52355, by norm_num⟩, p := 645481, hp := Block52224.hp645481, r := 531943, t := 221024, hrt := by decide, hc1 := Block52224.hc1645481, hpExp := Block52224.hpExp645481, ht := by decide },
  { original := ⟨52356, by norm_num⟩, p := 645481, hp := Block52224.hp645481, r := 626128, t := 222086, hrt := by decide, hc1 := Block52224.hc1645481, hpExp := Block52224.hpExp645481, ht := by decide },
  { original := ⟨52357, by norm_num⟩, p := 645497, hp := Block52224.hp645497, r := 191984, t := 461393, hrt := by decide, hc1 := Block52224.hc1645497, hpExp := Block52224.hpExp645497, ht := by decide },
  { original := ⟨52358, by norm_num⟩, p := 645503, hp := Block52224.hp645503, r := 602475, t := 458184, hrt := by decide, hc1 := Block52224.hc1645503, hpExp := Block52224.hpExp645503, ht := by decide },
  { original := ⟨52359, by norm_num⟩, p := 645521, hp := Block52224.hp645521, r := 378486, t := 337738, hrt := by decide, hc1 := Block52224.hc1645521, hpExp := Block52224.hpExp645521, ht := by decide },
  { original := ⟨52360, by norm_num⟩, p := 645527, hp := Block52224.hp645527, r := 13315, t := 416675, hrt := by decide, hc1 := Block52224.hc1645527, hpExp := Block52224.hpExp645527, ht := by decide },
  { original := ⟨52361, by norm_num⟩, p := 645527, hp := Block52224.hp645527, r := 275535, t := 608950, hrt := by decide, hc1 := Block52224.hc1645527, hpExp := Block52224.hpExp645527, ht := by decide },
  { original := ⟨52362, by norm_num⟩, p := 645527, hp := Block52224.hp645527, r := 462514, t := 265429, hrt := by decide, hc1 := Block52224.hc1645527, hpExp := Block52224.hpExp645527, ht := by decide },
  { original := ⟨52363, by norm_num⟩, p := 645577, hp := Block52224.hp645577, r := 3769, t := 139381, hrt := by decide, hc1 := Block52224.hc1645577, hpExp := Block52224.hpExp645577, ht := by decide },
  { original := ⟨52364, by norm_num⟩, p := 645577, hp := Block52224.hp645577, r := 102076, t := 560320, hrt := by decide, hc1 := Block52224.hc1645577, hpExp := Block52224.hpExp645577, ht := by decide },
  { original := ⟨52365, by norm_num⟩, p := 645577, hp := Block52224.hp645577, r := 403584, t := 591453, hrt := by decide, hc1 := Block52224.hc1645577, hpExp := Block52224.hpExp645577, ht := by decide },
  { original := ⟨52366, by norm_num⟩, p := 645581, hp := Block52224.hp645581, r := 270325, t := 403568, hrt := by decide, hc1 := Block52224.hc1645581, hpExp := Block52224.hpExp645581, ht := by decide },
  { original := ⟨52367, by norm_num⟩, p := 645583, hp := Block52224.hp645583, r := 42453, t := 327550, hrt := by decide, hc1 := Block52224.hc1645583, hpExp := Block52224.hpExp645583, ht := by decide },
  { original := ⟨52368, by norm_num⟩, p := 645583, hp := Block52224.hp645583, r := 222357, t := 639082, hrt := by decide, hc1 := Block52224.hc1645583, hpExp := Block52224.hpExp645583, ht := by decide },
  { original := ⟨52369, by norm_num⟩, p := 645583, hp := Block52224.hp645583, r := 299979, t := 324534, hrt := by decide, hc1 := Block52224.hc1645583, hpExp := Block52224.hpExp645583, ht := by decide },
  { original := ⟨52370, by norm_num⟩, p := 645599, hp := Block52224.hp645599, r := 259897, t := 339754, hrt := by decide, hc1 := Block52224.hc1645599, hpExp := Block52224.hpExp645599, ht := by decide },
  { original := ⟨52371, by norm_num⟩, p := 645611, hp := Block52224.hp645611, r := 631058, t := 13743, hrt := by decide, hc1 := Block52224.hc1645611, hpExp := Block52224.hpExp645611, ht := by decide },
  { original := ⟨52372, by norm_num⟩, p := 645629, hp := Block52224.hp645629, r := 187538, t := 520795, hrt := by decide, hc1 := Block52224.hc1645629, hpExp := Block52224.hpExp645629, ht := by decide },
  { original := ⟨52373, by norm_num⟩, p := 645641, hp := Block52224.hp645641, r := 79019, t := 420014, hrt := by decide, hc1 := Block52224.hc1645641, hpExp := Block52224.hpExp645641, ht := by decide },
  { original := ⟨52374, by norm_num⟩, p := 645647, hp := Block52224.hp645647, r := 226420, t := 245108, hrt := by decide, hc1 := Block52224.hc1645647, hpExp := Block52224.hpExp645647, ht := by decide },
  { original := ⟨52375, by norm_num⟩, p := 645649, hp := Block52224.hp645649, r := 286579, t := 597081, hrt := by decide, hc1 := Block52224.hc1645649, hpExp := Block52224.hpExp645649, ht := by decide },
  { original := ⟨52376, by norm_num⟩, p := 645661, hp := Block52224.hp645661, r := 213080, t := 421604, hrt := by decide, hc1 := Block52224.hc1645661, hpExp := Block52224.hpExp645661, ht := by decide },
  { original := ⟨52377, by norm_num⟩, p := 645683, hp := Block52224.hp645683, r := 540198, t := 388916, hrt := by decide, hc1 := Block52224.hc1645683, hpExp := Block52224.hpExp645683, ht := by decide },
  { original := ⟨52378, by norm_num⟩, p := 645691, hp := Block52224.hp645691, r := 146727, t := 521851, hrt := by decide, hc1 := Block52224.hc1645691, hpExp := Block52224.hpExp645691, ht := by decide },
  { original := ⟨52379, by norm_num⟩, p := 645691, hp := Block52224.hp645691, r := 308454, t := 95893, hrt := by decide, hc1 := Block52224.hc1645691, hpExp := Block52224.hpExp645691, ht := by decide },
  { original := ⟨52380, by norm_num⟩, p := 645691, hp := Block52224.hp645691, r := 610480, t := 27947, hrt := by decide, hc1 := Block52224.hc1645691, hpExp := Block52224.hpExp645691, ht := by decide },
  { original := ⟨52381, by norm_num⟩, p := 645703, hp := Block52224.hp645703, r := 637505, t := 232822, hrt := by decide, hc1 := Block52224.hc1645703, hpExp := Block52224.hpExp645703, ht := by decide },
  { original := ⟨52382, by norm_num⟩, p := 645713, hp := Block52224.hp645713, r := 494867, t := 353230, hrt := by decide, hc1 := Block52224.hc1645713, hpExp := Block52224.hpExp645713, ht := by decide },
  { original := ⟨52383, by norm_num⟩, p := 645727, hp := Block52224.hp645727, r := 561763, t := 51952, hrt := by decide, hc1 := Block52224.hc1645727, hpExp := Block52224.hpExp645727, ht := by decide },
  { original := ⟨52384, by norm_num⟩, p := 645737, hp := Block52224.hp645737, r := 451201, t := 75653, hrt := by decide, hc1 := Block52224.hc1645737, hpExp := Block52224.hpExp645737, ht := by decide },
  { original := ⟨52385, by norm_num⟩, p := 645751, hp := Block52224.hp645751, r := 413059, t := 518705, hrt := by decide, hc1 := Block52224.hc1645751, hpExp := Block52224.hpExp645751, ht := by decide },
  { original := ⟨52386, by norm_num⟩, p := 645763, hp := Block52224.hp645763, r := 264778, t := 41152, hrt := by decide, hc1 := Block52224.hc1645763, hpExp := Block52224.hpExp645763, ht := by decide },
  { original := ⟨52387, by norm_num⟩, p := 645803, hp := Block52224.hp645803, r := 84545, t := 512086, hrt := by decide, hc1 := Block52224.hc1645803, hpExp := Block52224.hpExp645803, ht := by decide },
  { original := ⟨52388, by norm_num⟩, p := 645833, hp := Block52224.hp645833, r := 477955, t := 551671, hrt := by decide, hc1 := Block52224.hc1645833, hpExp := Block52224.hpExp645833, ht := by decide },
  { original := ⟨52389, by norm_num⟩, p := 645833, hp := Block52224.hp645833, r := 487893, t := 174907, hrt := by decide, hc1 := Block52224.hc1645833, hpExp := Block52224.hpExp645833, ht := by decide },
  { original := ⟨52390, by norm_num⟩, p := 645833, hp := Block52224.hp645833, r := 547885, t := 565088, hrt := by decide, hc1 := Block52224.hc1645833, hpExp := Block52224.hpExp645833, ht := by decide },
  { original := ⟨52391, by norm_num⟩, p := 645857, hp := Block52224.hp645857, r := 605127, t := 315297, hrt := by decide, hc1 := Block52224.hc1645857, hpExp := Block52224.hpExp645857, ht := by decide },
  { original := ⟨52392, by norm_num⟩, p := 645877, hp := Block52224.hp645877, r := 153805, t := 402339, hrt := by decide, hc1 := Block52224.hc1645877, hpExp := Block52224.hpExp645877, ht := by decide },
  { original := ⟨52393, by norm_num⟩, p := 645877, hp := Block52224.hp645877, r := 440470, t := 233296, hrt := by decide, hc1 := Block52224.hc1645877, hpExp := Block52224.hpExp645877, ht := by decide },
  { original := ⟨52394, by norm_num⟩, p := 645877, hp := Block52224.hp645877, r := 505595, t := 10242, hrt := by decide, hc1 := Block52224.hc1645877, hpExp := Block52224.hpExp645877, ht := by decide },
  { original := ⟨52395, by norm_num⟩, p := 645889, hp := Block52224.hp645889, r := 317949, t := 466903, hrt := by decide, hc1 := Block52224.hc1645889, hpExp := Block52224.hpExp645889, ht := by decide },
  { original := ⟨52396, by norm_num⟩, p := 645889, hp := Block52224.hp645889, r := 390541, t := 485294, hrt := by decide, hc1 := Block52224.hc1645889, hpExp := Block52224.hpExp645889, ht := by decide },
  { original := ⟨52397, by norm_num⟩, p := 645889, hp := Block52224.hp645889, r := 641444, t := 339581, hrt := by decide, hc1 := Block52224.hc1645889, hpExp := Block52224.hpExp645889, ht := by decide },
  { original := ⟨52398, by norm_num⟩, p := 645893, hp := Block52224.hp645893, r := 518508, t := 615200, hrt := by decide, hc1 := Block52224.hc1645893, hpExp := Block52224.hpExp645893, ht := by decide },
  { original := ⟨52399, by norm_num⟩, p := 645901, hp := Block52224.hp645901, r := 520925, t := 510364, hrt := by decide, hc1 := Block52224.hc1645901, hpExp := Block52224.hpExp645901, ht := by decide },
  { original := ⟨52400, by norm_num⟩, p := 645907, hp := Block52224.hp645907, r := 546618, t := 438090, hrt := by decide, hc1 := Block52224.hc1645907, hpExp := Block52224.hpExp645907, ht := by decide },
  { original := ⟨52401, by norm_num⟩, p := 645937, hp := Block52224.hp645937, r := 128572, t := 260430, hrt := by decide, hc1 := Block52224.hc1645937, hpExp := Block52224.hpExp645937, ht := by decide },
  { original := ⟨52402, by norm_num⟩, p := 645937, hp := Block52224.hp645937, r := 459351, t := 231787, hrt := by decide, hc1 := Block52224.hc1645937, hpExp := Block52224.hpExp645937, ht := by decide },
  { original := ⟨52403, by norm_num⟩, p := 645937, hp := Block52224.hp645937, r := 604637, t := 153720, hrt := by decide, hc1 := Block52224.hc1645937, hpExp := Block52224.hpExp645937, ht := by decide },
  { original := ⟨52404, by norm_num⟩, p := 645941, hp := Block52224.hp645941, r := 378755, t := 202050, hrt := by decide, hc1 := Block52224.hc1645941, hpExp := Block52224.hpExp645941, ht := by decide },
  { original := ⟨52405, by norm_num⟩, p := 645979, hp := Block52224.hp645979, r := 471291, t := 567917, hrt := by decide, hc1 := Block52224.hc1645979, hpExp := Block52224.hpExp645979, ht := by decide },
  { original := ⟨52406, by norm_num⟩, p := 646027, hp := Block52224.hp646027, r := 25850, t := 56002, hrt := by decide, hc1 := Block52224.hc1646027, hpExp := Block52224.hpExp646027, ht := by decide },
  { original := ⟨52407, by norm_num⟩, p := 646027, hp := Block52224.hp646027, r := 101917, t := 406335, hrt := by decide, hc1 := Block52224.hc1646027, hpExp := Block52224.hpExp646027, ht := by decide },
  { original := ⟨52408, by norm_num⟩, p := 646027, hp := Block52224.hp646027, r := 463788, t := 183690, hrt := by decide, hc1 := Block52224.hc1646027, hpExp := Block52224.hpExp646027, ht := by decide },
  { original := ⟨52409, by norm_num⟩, p := 646067, hp := Block52224.hp646067, r := 314709, t := 79254, hrt := by decide, hc1 := Block52224.hc1646067, hpExp := Block52224.hpExp646067, ht := by decide },
  { original := ⟨52410, by norm_num⟩, p := 646099, hp := Block52224.hp646099, r := 162476, t := 96576, hrt := by decide, hc1 := Block52224.hc1646099, hpExp := Block52224.hpExp646099, ht := by decide },
  { original := ⟨52411, by norm_num⟩, p := 646147, hp := Block52224.hp646147, r := 442397, t := 42939, hrt := by decide, hc1 := Block52224.hc1646147, hpExp := Block52224.hpExp646147, ht := by decide },
  { original := ⟨52412, by norm_num⟩, p := 646157, hp := Block52224.hp646157, r := 469381, t := 70609, hrt := by decide, hc1 := Block52224.hc1646157, hpExp := Block52224.hpExp646157, ht := by decide },
  { original := ⟨52413, by norm_num⟩, p := 646159, hp := Block52224.hp646159, r := 286800, t := 133602, hrt := by decide, hc1 := Block52224.hc1646159, hpExp := Block52224.hpExp646159, ht := by decide },
  { original := ⟨52414, by norm_num⟩, p := 646169, hp := Block52224.hp646169, r := 38363, t := 529202, hrt := by decide, hc1 := Block52224.hc1646169, hpExp := Block52224.hpExp646169, ht := by decide },
  { original := ⟨52415, by norm_num⟩, p := 646169, hp := Block52224.hp646169, r := 149312, t := 452602, hrt := by decide, hc1 := Block52224.hc1646169, hpExp := Block52224.hpExp646169, ht := by decide },
  { original := ⟨52416, by norm_num⟩, p := 646169, hp := Block52224.hp646169, r := 422335, t := 310534, hrt := by decide, hc1 := Block52224.hc1646169, hpExp := Block52224.hpExp646169, ht := by decide },
  { original := ⟨52417, by norm_num⟩, p := 646181, hp := Block52224.hp646181, r := 559459, t := 60453, hrt := by decide, hc1 := Block52224.hc1646181, hpExp := Block52224.hpExp646181, ht := by decide },
  { original := ⟨52418, by norm_num⟩, p := 646199, hp := Block52224.hp646199, r := 131645, t := 387740, hrt := by decide, hc1 := Block52224.hc1646199, hpExp := Block52224.hpExp646199, ht := by decide },
  { original := ⟨52419, by norm_num⟩, p := 646237, hp := Block52224.hp646237, r := 73172, t := 408993, hrt := by decide, hc1 := Block52224.hc1646237, hpExp := Block52224.hpExp646237, ht := by decide },
  { original := ⟨52420, by norm_num⟩, p := 646237, hp := Block52224.hp646237, r := 199070, t := 469071, hrt := by decide, hc1 := Block52224.hc1646237, hpExp := Block52224.hpExp646237, ht := by decide },
  { original := ⟨52421, by norm_num⟩, p := 646237, hp := Block52224.hp646237, r := 613621, t := 414410, hrt := by decide, hc1 := Block52224.hc1646237, hpExp := Block52224.hpExp646237, ht := by decide },
  { original := ⟨52422, by norm_num⟩, p := 646259, hp := Block52224.hp646259, r := 150447, t := 169742, hrt := by decide, hc1 := Block52224.hc1646259, hpExp := Block52224.hpExp646259, ht := by decide },
  { original := ⟨52423, by norm_num⟩, p := 646259, hp := Block52224.hp646259, r := 438507, t := 36432, hrt := by decide, hc1 := Block52224.hc1646259, hpExp := Block52224.hpExp646259, ht := by decide },
  { original := ⟨52424, by norm_num⟩, p := 646259, hp := Block52224.hp646259, r := 598183, t := 440085, hrt := by decide, hc1 := Block52224.hc1646259, hpExp := Block52224.hpExp646259, ht := by decide },
  { original := ⟨52425, by norm_num⟩, p := 646267, hp := Block52224.hp646267, r := 507313, t := 309881, hrt := by decide, hc1 := Block52224.hc1646267, hpExp := Block52224.hpExp646267, ht := by decide },
  { original := ⟨52426, by norm_num⟩, p := 646271, hp := Block52224.hp646271, r := 266574, t := 127656, hrt := by decide, hc1 := Block52224.hc1646271, hpExp := Block52224.hpExp646271, ht := by decide },
  { original := ⟨52427, by norm_num⟩, p := 646273, hp := Block52224.hp646273, r := 130422, t := 125713, hrt := by decide, hc1 := Block52224.hc1646273, hpExp := Block52224.hpExp646273, ht := by decide },
  { original := ⟨52428, by norm_num⟩, p := 646301, hp := Block52224.hp646301, r := 204011, t := 83361, hrt := by decide, hc1 := Block52224.hc1646301, hpExp := Block52224.hpExp646301, ht := by decide },
  { original := ⟨52429, by norm_num⟩, p := 646307, hp := Block52224.hp646307, r := 122852, t := 516683, hrt := by decide, hc1 := Block52224.hc1646307, hpExp := Block52224.hpExp646307, ht := by decide },
  { original := ⟨52430, by norm_num⟩, p := 646309, hp := Block52224.hp646309, r := 314608, t := 78952, hrt := by decide, hc1 := Block52224.hc1646309, hpExp := Block52224.hpExp646309, ht := by decide },
  { original := ⟨52431, by norm_num⟩, p := 646397, hp := Block52224.hp646397, r := 294127, t := 262559, hrt := by decide, hc1 := Block52224.hc1646397, hpExp := Block52224.hpExp646397, ht := by decide },
  { original := ⟨52432, by norm_num⟩, p := 646411, hp := Block52224.hp646411, r := 381404, t := 227285, hrt := by decide, hc1 := Block52224.hc1646411, hpExp := Block52224.hpExp646411, ht := by decide },
  { original := ⟨52433, by norm_num⟩, p := 646421, hp := Block52224.hp646421, r := 25646, t := 240551, hrt := by decide, hc1 := Block52224.hc1646421, hpExp := Block52224.hpExp646421, ht := by decide },
  { original := ⟨52434, by norm_num⟩, p := 646421, hp := Block52224.hp646421, r := 176469, t := 460089, hrt := by decide, hc1 := Block52224.hc1646421, hpExp := Block52224.hpExp646421, ht := by decide },
  { original := ⟨52435, by norm_num⟩, p := 646421, hp := Block52224.hp646421, r := 321512, t := 592202, hrt := by decide, hc1 := Block52224.hc1646421, hpExp := Block52224.hpExp646421, ht := by decide },
  { original := ⟨52436, by norm_num⟩, p := 646453, hp := Block52224.hp646453, r := 13778, t := 571975, hrt := by decide, hc1 := Block52224.hc1646453, hpExp := Block52224.hpExp646453, ht := by decide },
  { original := ⟨52437, by norm_num⟩, p := 646453, hp := Block52224.hp646453, r := 109440, t := 183154, hrt := by decide, hc1 := Block52224.hc1646453, hpExp := Block52224.hpExp646453, ht := by decide },
  { original := ⟨52438, by norm_num⟩, p := 646453, hp := Block52224.hp646453, r := 323393, t := 537777, hrt := by decide, hc1 := Block52224.hc1646453, hpExp := Block52224.hpExp646453, ht := by decide },
  { original := ⟨52439, by norm_num⟩, p := 646519, hp := Block52224.hp646519, r := 593005, t := 593747, hrt := by decide, hc1 := Block52224.hc1646519, hpExp := Block52224.hpExp646519, ht := by decide },
  { original := ⟨52440, by norm_num⟩, p := 646523, hp := Block52224.hp646523, r := 468867, t := 331872, hrt := by decide, hc1 := Block52224.hc1646523, hpExp := Block52224.hpExp646523, ht := by decide },
  { original := ⟨52441, by norm_num⟩, p := 646537, hp := Block52224.hp646537, r := 411379, t := 101532, hrt := by decide, hc1 := Block52224.hc1646537, hpExp := Block52224.hpExp646537, ht := by decide },
  { original := ⟨52442, by norm_num⟩, p := 646543, hp := Block52224.hp646543, r := 567971, t := 221585, hrt := by decide, hc1 := Block52224.hc1646543, hpExp := Block52224.hpExp646543, ht := by decide },
  { original := ⟨52443, by norm_num⟩, p := 646549, hp := Block52224.hp646549, r := 359470, t := 565255, hrt := by decide, hc1 := Block52224.hc1646549, hpExp := Block52224.hpExp646549, ht := by decide },
  { original := ⟨52444, by norm_num⟩, p := 646571, hp := Block52224.hp646571, r := 273715, t := 519471, hrt := by decide, hc1 := Block52224.hc1646571, hpExp := Block52224.hpExp646571, ht := by decide },
  { original := ⟨52445, by norm_num⟩, p := 646573, hp := Block52224.hp646573, r := 234806, t := 187781, hrt := by decide, hc1 := Block52224.hc1646573, hpExp := Block52224.hpExp646573, ht := by decide },
  { original := ⟨52446, by norm_num⟩, p := 646609, hp := Block52224.hp646609, r := 645834, t := 494643, hrt := by decide, hc1 := Block52224.hc1646609, hpExp := Block52224.hpExp646609, ht := by decide },
  { original := ⟨52447, by norm_num⟩, p := 646619, hp := Block52224.hp646619, r := 319850, t := 224199, hrt := by decide, hc1 := Block52224.hc1646619, hpExp := Block52224.hpExp646619, ht := by decide },
  { original := ⟨52448, by norm_num⟩, p := 646631, hp := Block52224.hp646631, r := 78630, t := 215526, hrt := by decide, hc1 := Block52224.hc1646631, hpExp := Block52224.hpExp646631, ht := by decide },
  { original := ⟨52449, by norm_num⟩, p := 646631, hp := Block52224.hp646631, r := 259934, t := 324377, hrt := by decide, hc1 := Block52224.hc1646631, hpExp := Block52224.hpExp646631, ht := by decide },
  { original := ⟨52450, by norm_num⟩, p := 646631, hp := Block52224.hp646631, r := 339448, t := 106728, hrt := by decide, hc1 := Block52224.hc1646631, hpExp := Block52224.hpExp646631, ht := by decide },
  { original := ⟨52451, by norm_num⟩, p := 646643, hp := Block52224.hp646643, r := 478597, t := 48427, hrt := by decide, hc1 := Block52224.hc1646643, hpExp := Block52224.hpExp646643, ht := by decide },
  { original := ⟨52452, by norm_num⟩, p := 646687, hp := Block52224.hp646687, r := 345157, t := 272595, hrt := by decide, hc1 := Block52224.hc1646687, hpExp := Block52224.hpExp646687, ht := by decide },
  { original := ⟨52453, by norm_num⟩, p := 646771, hp := Block52224.hp646771, r := 355265, t := 440158, hrt := by decide, hc1 := Block52224.hc1646771, hpExp := Block52224.hpExp646771, ht := by decide },
  { original := ⟨52454, by norm_num⟩, p := 646831, hp := Block52224.hp646831, r := 645474, t := 203421, hrt := by decide, hc1 := Block52224.hc1646831, hpExp := Block52224.hpExp646831, ht := by decide },
  { original := ⟨52455, by norm_num⟩, p := 646859, hp := Block52224.hp646859, r := 467733, t := 214324, hrt := by decide, hc1 := Block52224.hc1646859, hpExp := Block52224.hpExp646859, ht := by decide },
  { original := ⟨52456, by norm_num⟩, p := 646873, hp := Block52224.hp646873, r := 13329, t := 521940, hrt := by decide, hc1 := Block52224.hc1646873, hpExp := Block52224.hpExp646873, ht := by decide },
  { original := ⟨52457, by norm_num⟩, p := 646883, hp := Block52224.hp646883, r := 156689, t := 562026, hrt := by decide, hc1 := Block52224.hc1646883, hpExp := Block52224.hpExp646883, ht := by decide },
  { original := ⟨52458, by norm_num⟩, p := 646889, hp := Block52224.hp646889, r := 186820, t := 487833, hrt := by decide, hc1 := Block52224.hc1646889, hpExp := Block52224.hpExp646889, ht := by decide },
  { original := ⟨52459, by norm_num⟩, p := 646889, hp := Block52224.hp646889, r := 300975, t := 468945, hrt := by decide, hc1 := Block52224.hc1646889, hpExp := Block52224.hpExp646889, ht := by decide },
  { original := ⟨52460, by norm_num⟩, p := 646889, hp := Block52224.hp646889, r := 539107, t := 337000, hrt := by decide, hc1 := Block52224.hc1646889, hpExp := Block52224.hpExp646889, ht := by decide },
  { original := ⟨52461, by norm_num⟩, p := 646897, hp := Block52224.hp646897, r := 488558, t := 427422, hrt := by decide, hc1 := Block52224.hc1646897, hpExp := Block52224.hpExp646897, ht := by decide },
  { original := ⟨52462, by norm_num⟩, p := 646913, hp := Block52224.hp646913, r := 161642, t := 50371, hrt := by decide, hc1 := Block52224.hc1646913, hpExp := Block52224.hpExp646913, ht := by decide },
  { original := ⟨52463, by norm_num⟩, p := 646913, hp := Block52224.hp646913, r := 495665, t := 19818, hrt := by decide, hc1 := Block52224.hc1646913, hpExp := Block52224.hpExp646913, ht := by decide },
  { original := ⟨52464, by norm_num⟩, p := 646913, hp := Block52224.hp646913, r := 604341, t := 576724, hrt := by decide, hc1 := Block52224.hc1646913, hpExp := Block52224.hpExp646913, ht := by decide },
  { original := ⟨52465, by norm_num⟩, p := 646937, hp := Block52224.hp646937, r := 9596, t := 311757, hrt := by decide, hc1 := Block52224.hc1646937, hpExp := Block52224.hpExp646937, ht := by decide },
  { original := ⟨52466, by norm_num⟩, p := 646937, hp := Block52224.hp646937, r := 303116, t := 555482, hrt := by decide, hc1 := Block52224.hc1646937, hpExp := Block52224.hpExp646937, ht := by decide },
  { original := ⟨52467, by norm_num⟩, p := 646937, hp := Block52224.hp646937, r := 521866, t := 426635, hrt := by decide, hc1 := Block52224.hc1646937, hpExp := Block52224.hpExp646937, ht := by decide },
  { original := ⟨52468, by norm_num⟩, p := 646957, hp := Block52224.hp646957, r := 196593, t := 77171, hrt := by decide, hc1 := Block52224.hc1646957, hpExp := Block52224.hpExp646957, ht := by decide },
  { original := ⟨52469, by norm_num⟩, p := 646957, hp := Block52224.hp646957, r := 326081, t := 551287, hrt := by decide, hc1 := Block52224.hc1646957, hpExp := Block52224.hpExp646957, ht := by decide },
  { original := ⟨52470, by norm_num⟩, p := 646957, hp := Block52224.hp646957, r := 621691, t := 18499, hrt := by decide, hc1 := Block52224.hc1646957, hpExp := Block52224.hpExp646957, ht := by decide },
  { original := ⟨52471, by norm_num⟩, p := 646979, hp := Block52224.hp646979, r := 488680, t := 398405, hrt := by decide, hc1 := Block52224.hc1646979, hpExp := Block52224.hpExp646979, ht := by decide },
  { original := ⟨52472, by norm_num⟩, p := 646981, hp := Block52224.hp646981, r := 612985, t := 335960, hrt := by decide, hc1 := Block52224.hc1646981, hpExp := Block52224.hpExp646981, ht := by decide },
  { original := ⟨52473, by norm_num⟩, p := 646991, hp := Block52224.hp646991, r := 307707, t := 189563, hrt := by decide, hc1 := Block52224.hc1646991, hpExp := Block52224.hpExp646991, ht := by decide },
  { original := ⟨52474, by norm_num⟩, p := 647033, hp := Block52224.hp647033, r := 227570, t := 369533, hrt := by decide, hc1 := Block52224.hc1647033, hpExp := Block52224.hpExp647033, ht := by decide },
  { original := ⟨52475, by norm_num⟩, p := 647047, hp := Block52224.hp647047, r := 32883, t := 224720, hrt := by decide, hc1 := Block52224.hc1647047, hpExp := Block52224.hpExp647047, ht := by decide },
  { original := ⟨52476, by norm_num⟩, p := 647057, hp := Block52224.hp647057, r := 262974, t := 387093, hrt := by decide, hc1 := Block52224.hc1647057, hpExp := Block52224.hpExp647057, ht := by decide },
  { original := ⟨52477, by norm_num⟩, p := 647069, hp := Block52224.hp647069, r := 502821, t := 240404, hrt := by decide, hc1 := Block52224.hc1647069, hpExp := Block52224.hpExp647069, ht := by decide },
  { original := ⟨52478, by norm_num⟩, p := 647081, hp := Block52224.hp647081, r := 75567, t := 121192, hrt := by decide, hc1 := Block52224.hc1647081, hpExp := Block52224.hpExp647081, ht := by decide },
  { original := ⟨52479, by norm_num⟩, p := 647099, hp := Block52224.hp647099, r := 277636, t := 420986, hrt := by decide, hc1 := Block52224.hc1647099, hpExp := Block52224.hpExp647099, ht := by decide },
  { original := ⟨52480, by norm_num⟩, p := 647111, hp := Block52224.hp647111, r := 402249, t := 109122, hrt := by decide, hc1 := Block52224.hc1647111, hpExp := Block52224.hpExp647111, ht := by decide },
  { original := ⟨52481, by norm_num⟩, p := 647113, hp := Block52224.hp647113, r := 420939, t := 397691, hrt := by decide, hc1 := Block52224.hc1647113, hpExp := Block52224.hpExp647113, ht := by decide },
  { original := ⟨52482, by norm_num⟩, p := 647131, hp := Block52224.hp647131, r := 255426, t := 500646, hrt := by decide, hc1 := Block52224.hc1647131, hpExp := Block52224.hpExp647131, ht := by decide },
  { original := ⟨52483, by norm_num⟩, p := 647147, hp := Block52224.hp647147, r := 119605, t := 242907, hrt := by decide, hc1 := Block52224.hc1647147, hpExp := Block52224.hpExp647147, ht := by decide },
  { original := ⟨52484, by norm_num⟩, p := 647147, hp := Block52224.hp647147, r := 295004, t := 388609, hrt := by decide, hc1 := Block52224.hc1647147, hpExp := Block52224.hpExp647147, ht := by decide },
  { original := ⟨52485, by norm_num⟩, p := 647147, hp := Block52224.hp647147, r := 469932, t := 15631, hrt := by decide, hc1 := Block52224.hc1647147, hpExp := Block52224.hpExp647147, ht := by decide },
  { original := ⟨52486, by norm_num⟩, p := 647161, hp := Block52224.hp647161, r := 182810, t := 370283, hrt := by decide, hc1 := Block52224.hc1647161, hpExp := Block52224.hpExp647161, ht := by decide },
  { original := ⟨52487, by norm_num⟩, p := 647189, hp := Block52224.hp647189, r := 131032, t := 620015, hrt := by decide, hc1 := Block52224.hc1647189, hpExp := Block52224.hpExp647189, ht := by decide },
  { original := ⟨52488, by norm_num⟩, p := 647209, hp := Block52224.hp647209, r := 62742, t := 380635, hrt := by decide, hc1 := Block52224.hc1647209, hpExp := Block52224.hpExp647209, ht := by decide },
  { original := ⟨52489, by norm_num⟩, p := 647219, hp := Block52224.hp647219, r := 509725, t := 178764, hrt := by decide, hc1 := Block52224.hc1647219, hpExp := Block52224.hpExp647219, ht := by decide },
  { original := ⟨52490, by norm_num⟩, p := 647263, hp := Block52224.hp647263, r := 560109, t := 438776, hrt := by decide, hc1 := Block52224.hc1647263, hpExp := Block52224.hpExp647263, ht := by decide },
  { original := ⟨52491, by norm_num⟩, p := 647293, hp := Block52224.hp647293, r := 533901, t := 139679, hrt := by decide, hc1 := Block52224.hc1647293, hpExp := Block52224.hpExp647293, ht := by decide },
  { original := ⟨52492, by norm_num⟩, p := 647303, hp := Block52224.hp647303, r := 496737, t := 573390, hrt := by decide, hc1 := Block52224.hc1647303, hpExp := Block52224.hpExp647303, ht := by decide },
  { original := ⟨52493, by norm_num⟩, p := 647327, hp := Block52224.hp647327, r := 380362, t := 605977, hrt := by decide, hc1 := Block52224.hc1647327, hpExp := Block52224.hpExp647327, ht := by decide },
  { original := ⟨52494, by norm_num⟩, p := 647341, hp := Block52224.hp647341, r := 198872, t := 621921, hrt := by decide, hc1 := Block52224.hc1647341, hpExp := Block52224.hpExp647341, ht := by decide },
  { original := ⟨52495, by norm_num⟩, p := 647341, hp := Block52224.hp647341, r := 401469, t := 217701, hrt := by decide, hc1 := Block52224.hc1647341, hpExp := Block52224.hpExp647341, ht := by decide },
  { original := ⟨52496, by norm_num⟩, p := 647341, hp := Block52224.hp647341, r := 536019, t := 455060, hrt := by decide, hc1 := Block52224.hc1647341, hpExp := Block52224.hpExp647341, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime52224 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert52224 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert52224_original : CertSeq 52224 cert52224 := by intro i; fin_cases i <;> rfl

theorem cert52224_rawRoot (i : Fin 256) : rawEval (cert52224 i).p (cert52224 i).r = 0 := by
  exact cert_rawRoot (cert52224 i)

@[simp] theorem prime52224_absNorm (i : Fin 256) :
    (prime52224 i).asIdeal.absNorm = (cert52224 i).p := by
  simp [prime52224]

@[simp] theorem prime52224_inertiaDeg (i : Fin 256) :
    (prime52224 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime52224]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert52224_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert52224_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime52224_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime52224_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
