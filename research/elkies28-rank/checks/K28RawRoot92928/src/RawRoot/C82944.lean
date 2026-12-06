import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block82944
theorem hp1062001 : Nat.Prime 1062001 := by norm_num
theorem hc11062001 : (K28Cubic.c1 : ZMod 1062001) ≠ 0 := by decide
theorem hpExp1062001 : ¬ 1062001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062031 : Nat.Prime 1062031 := by norm_num
theorem hc11062031 : (K28Cubic.c1 : ZMod 1062031) ≠ 0 := by decide
theorem hpExp1062031 : ¬ 1062031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062073 : Nat.Prime 1062073 := by norm_num
theorem hc11062073 : (K28Cubic.c1 : ZMod 1062073) ≠ 0 := by decide
theorem hpExp1062073 : ¬ 1062073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062121 : Nat.Prime 1062121 := by norm_num
theorem hc11062121 : (K28Cubic.c1 : ZMod 1062121) ≠ 0 := by decide
theorem hpExp1062121 : ¬ 1062121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062169 : Nat.Prime 1062169 := by norm_num
theorem hc11062169 : (K28Cubic.c1 : ZMod 1062169) ≠ 0 := by decide
theorem hpExp1062169 : ¬ 1062169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062197 : Nat.Prime 1062197 := by norm_num
theorem hc11062197 : (K28Cubic.c1 : ZMod 1062197) ≠ 0 := by decide
theorem hpExp1062197 : ¬ 1062197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062251 : Nat.Prime 1062251 := by norm_num
theorem hc11062251 : (K28Cubic.c1 : ZMod 1062251) ≠ 0 := by decide
theorem hpExp1062251 : ¬ 1062251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062263 : Nat.Prime 1062263 := by norm_num
theorem hc11062263 : (K28Cubic.c1 : ZMod 1062263) ≠ 0 := by decide
theorem hpExp1062263 : ¬ 1062263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062343 : Nat.Prime 1062343 := by norm_num
theorem hc11062343 : (K28Cubic.c1 : ZMod 1062343) ≠ 0 := by decide
theorem hpExp1062343 : ¬ 1062343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062349 : Nat.Prime 1062349 := by norm_num
theorem hc11062349 : (K28Cubic.c1 : ZMod 1062349) ≠ 0 := by decide
theorem hpExp1062349 : ¬ 1062349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062361 : Nat.Prime 1062361 := by norm_num
theorem hc11062361 : (K28Cubic.c1 : ZMod 1062361) ≠ 0 := by decide
theorem hpExp1062361 : ¬ 1062361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062367 : Nat.Prime 1062367 := by norm_num
theorem hc11062367 : (K28Cubic.c1 : ZMod 1062367) ≠ 0 := by decide
theorem hpExp1062367 : ¬ 1062367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062379 : Nat.Prime 1062379 := by norm_num
theorem hc11062379 : (K28Cubic.c1 : ZMod 1062379) ≠ 0 := by decide
theorem hpExp1062379 : ¬ 1062379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062407 : Nat.Prime 1062407 := by norm_num
theorem hc11062407 : (K28Cubic.c1 : ZMod 1062407) ≠ 0 := by decide
theorem hpExp1062407 : ¬ 1062407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062409 : Nat.Prime 1062409 := by norm_num
theorem hc11062409 : (K28Cubic.c1 : ZMod 1062409) ≠ 0 := by decide
theorem hpExp1062409 : ¬ 1062409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062469 : Nat.Prime 1062469 := by norm_num
theorem hc11062469 : (K28Cubic.c1 : ZMod 1062469) ≠ 0 := by decide
theorem hpExp1062469 : ¬ 1062469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062521 : Nat.Prime 1062521 := by norm_num
theorem hc11062521 : (K28Cubic.c1 : ZMod 1062521) ≠ 0 := by decide
theorem hpExp1062521 : ¬ 1062521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062547 : Nat.Prime 1062547 := by norm_num
theorem hc11062547 : (K28Cubic.c1 : ZMod 1062547) ≠ 0 := by decide
theorem hpExp1062547 : ¬ 1062547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062557 : Nat.Prime 1062557 := by norm_num
theorem hc11062557 : (K28Cubic.c1 : ZMod 1062557) ≠ 0 := by decide
theorem hpExp1062557 : ¬ 1062557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062563 : Nat.Prime 1062563 := by norm_num
theorem hc11062563 : (K28Cubic.c1 : ZMod 1062563) ≠ 0 := by decide
theorem hpExp1062563 : ¬ 1062563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062599 : Nat.Prime 1062599 := by norm_num
theorem hc11062599 : (K28Cubic.c1 : ZMod 1062599) ≠ 0 := by decide
theorem hpExp1062599 : ¬ 1062599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062643 : Nat.Prime 1062643 := by norm_num
theorem hc11062643 : (K28Cubic.c1 : ZMod 1062643) ≠ 0 := by decide
theorem hpExp1062643 : ¬ 1062643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062671 : Nat.Prime 1062671 := by norm_num
theorem hc11062671 : (K28Cubic.c1 : ZMod 1062671) ≠ 0 := by decide
theorem hpExp1062671 : ¬ 1062671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062673 : Nat.Prime 1062673 := by norm_num
theorem hc11062673 : (K28Cubic.c1 : ZMod 1062673) ≠ 0 := by decide
theorem hpExp1062673 : ¬ 1062673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062683 : Nat.Prime 1062683 := by norm_num
theorem hc11062683 : (K28Cubic.c1 : ZMod 1062683) ≠ 0 := by decide
theorem hpExp1062683 : ¬ 1062683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062697 : Nat.Prime 1062697 := by norm_num
theorem hc11062697 : (K28Cubic.c1 : ZMod 1062697) ≠ 0 := by decide
theorem hpExp1062697 : ¬ 1062697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062701 : Nat.Prime 1062701 := by norm_num
theorem hc11062701 : (K28Cubic.c1 : ZMod 1062701) ≠ 0 := by decide
theorem hpExp1062701 : ¬ 1062701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062731 : Nat.Prime 1062731 := by norm_num
theorem hc11062731 : (K28Cubic.c1 : ZMod 1062731) ≠ 0 := by decide
theorem hpExp1062731 : ¬ 1062731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062779 : Nat.Prime 1062779 := by norm_num
theorem hc11062779 : (K28Cubic.c1 : ZMod 1062779) ≠ 0 := by decide
theorem hpExp1062779 : ¬ 1062779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062781 : Nat.Prime 1062781 := by norm_num
theorem hc11062781 : (K28Cubic.c1 : ZMod 1062781) ≠ 0 := by decide
theorem hpExp1062781 : ¬ 1062781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062793 : Nat.Prime 1062793 := by norm_num
theorem hc11062793 : (K28Cubic.c1 : ZMod 1062793) ≠ 0 := by decide
theorem hpExp1062793 : ¬ 1062793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062847 : Nat.Prime 1062847 := by norm_num
theorem hc11062847 : (K28Cubic.c1 : ZMod 1062847) ≠ 0 := by decide
theorem hpExp1062847 : ¬ 1062847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062869 : Nat.Prime 1062869 := by norm_num
theorem hc11062869 : (K28Cubic.c1 : ZMod 1062869) ≠ 0 := by decide
theorem hpExp1062869 : ¬ 1062869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062871 : Nat.Prime 1062871 := by norm_num
theorem hc11062871 : (K28Cubic.c1 : ZMod 1062871) ≠ 0 := by decide
theorem hpExp1062871 : ¬ 1062871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062877 : Nat.Prime 1062877 := by norm_num
theorem hc11062877 : (K28Cubic.c1 : ZMod 1062877) ≠ 0 := by decide
theorem hpExp1062877 : ¬ 1062877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062907 : Nat.Prime 1062907 := by norm_num
theorem hc11062907 : (K28Cubic.c1 : ZMod 1062907) ≠ 0 := by decide
theorem hpExp1062907 : ¬ 1062907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062911 : Nat.Prime 1062911 := by norm_num
theorem hc11062911 : (K28Cubic.c1 : ZMod 1062911) ≠ 0 := by decide
theorem hpExp1062911 : ¬ 1062911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062931 : Nat.Prime 1062931 := by norm_num
theorem hc11062931 : (K28Cubic.c1 : ZMod 1062931) ≠ 0 := by decide
theorem hpExp1062931 : ¬ 1062931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062977 : Nat.Prime 1062977 := by norm_num
theorem hc11062977 : (K28Cubic.c1 : ZMod 1062977) ≠ 0 := by decide
theorem hpExp1062977 : ¬ 1062977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062979 : Nat.Prime 1062979 := by norm_num
theorem hc11062979 : (K28Cubic.c1 : ZMod 1062979) ≠ 0 := by decide
theorem hpExp1062979 : ¬ 1062979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1062989 : Nat.Prime 1062989 := by norm_num
theorem hc11062989 : (K28Cubic.c1 : ZMod 1062989) ≠ 0 := by decide
theorem hpExp1062989 : ¬ 1062989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1062989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063009 : Nat.Prime 1063009 := by norm_num
theorem hc11063009 : (K28Cubic.c1 : ZMod 1063009) ≠ 0 := by decide
theorem hpExp1063009 : ¬ 1063009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063033 : Nat.Prime 1063033 := by norm_num
theorem hc11063033 : (K28Cubic.c1 : ZMod 1063033) ≠ 0 := by decide
theorem hpExp1063033 : ¬ 1063033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063043 : Nat.Prime 1063043 := by norm_num
theorem hc11063043 : (K28Cubic.c1 : ZMod 1063043) ≠ 0 := by decide
theorem hpExp1063043 : ¬ 1063043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063067 : Nat.Prime 1063067 := by norm_num
theorem hc11063067 : (K28Cubic.c1 : ZMod 1063067) ≠ 0 := by decide
theorem hpExp1063067 : ¬ 1063067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063087 : Nat.Prime 1063087 := by norm_num
theorem hc11063087 : (K28Cubic.c1 : ZMod 1063087) ≠ 0 := by decide
theorem hpExp1063087 : ¬ 1063087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063109 : Nat.Prime 1063109 := by norm_num
theorem hc11063109 : (K28Cubic.c1 : ZMod 1063109) ≠ 0 := by decide
theorem hpExp1063109 : ¬ 1063109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063123 : Nat.Prime 1063123 := by norm_num
theorem hc11063123 : (K28Cubic.c1 : ZMod 1063123) ≠ 0 := by decide
theorem hpExp1063123 : ¬ 1063123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063157 : Nat.Prime 1063157 := by norm_num
theorem hc11063157 : (K28Cubic.c1 : ZMod 1063157) ≠ 0 := by decide
theorem hpExp1063157 : ¬ 1063157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063189 : Nat.Prime 1063189 := by norm_num
theorem hc11063189 : (K28Cubic.c1 : ZMod 1063189) ≠ 0 := by decide
theorem hpExp1063189 : ¬ 1063189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063201 : Nat.Prime 1063201 := by norm_num
theorem hc11063201 : (K28Cubic.c1 : ZMod 1063201) ≠ 0 := by decide
theorem hpExp1063201 : ¬ 1063201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063213 : Nat.Prime 1063213 := by norm_num
theorem hc11063213 : (K28Cubic.c1 : ZMod 1063213) ≠ 0 := by decide
theorem hpExp1063213 : ¬ 1063213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063219 : Nat.Prime 1063219 := by norm_num
theorem hc11063219 : (K28Cubic.c1 : ZMod 1063219) ≠ 0 := by decide
theorem hpExp1063219 : ¬ 1063219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063243 : Nat.Prime 1063243 := by norm_num
theorem hc11063243 : (K28Cubic.c1 : ZMod 1063243) ≠ 0 := by decide
theorem hpExp1063243 : ¬ 1063243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063273 : Nat.Prime 1063273 := by norm_num
theorem hc11063273 : (K28Cubic.c1 : ZMod 1063273) ≠ 0 := by decide
theorem hpExp1063273 : ¬ 1063273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063399 : Nat.Prime 1063399 := by norm_num
theorem hc11063399 : (K28Cubic.c1 : ZMod 1063399) ≠ 0 := by decide
theorem hpExp1063399 : ¬ 1063399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063409 : Nat.Prime 1063409 := by norm_num
theorem hc11063409 : (K28Cubic.c1 : ZMod 1063409) ≠ 0 := by decide
theorem hpExp1063409 : ¬ 1063409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063453 : Nat.Prime 1063453 := by norm_num
theorem hc11063453 : (K28Cubic.c1 : ZMod 1063453) ≠ 0 := by decide
theorem hpExp1063453 : ¬ 1063453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063471 : Nat.Prime 1063471 := by norm_num
theorem hc11063471 : (K28Cubic.c1 : ZMod 1063471) ≠ 0 := by decide
theorem hpExp1063471 : ¬ 1063471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063477 : Nat.Prime 1063477 := by norm_num
theorem hc11063477 : (K28Cubic.c1 : ZMod 1063477) ≠ 0 := by decide
theorem hpExp1063477 : ¬ 1063477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063483 : Nat.Prime 1063483 := by norm_num
theorem hc11063483 : (K28Cubic.c1 : ZMod 1063483) ≠ 0 := by decide
theorem hpExp1063483 : ¬ 1063483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063523 : Nat.Prime 1063523 := by norm_num
theorem hc11063523 : (K28Cubic.c1 : ZMod 1063523) ≠ 0 := by decide
theorem hpExp1063523 : ¬ 1063523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063529 : Nat.Prime 1063529 := by norm_num
theorem hc11063529 : (K28Cubic.c1 : ZMod 1063529) ≠ 0 := by decide
theorem hpExp1063529 : ¬ 1063529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063547 : Nat.Prime 1063547 := by norm_num
theorem hc11063547 : (K28Cubic.c1 : ZMod 1063547) ≠ 0 := by decide
theorem hpExp1063547 : ¬ 1063547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063553 : Nat.Prime 1063553 := by norm_num
theorem hc11063553 : (K28Cubic.c1 : ZMod 1063553) ≠ 0 := by decide
theorem hpExp1063553 : ¬ 1063553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063597 : Nat.Prime 1063597 := by norm_num
theorem hc11063597 : (K28Cubic.c1 : ZMod 1063597) ≠ 0 := by decide
theorem hpExp1063597 : ¬ 1063597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063609 : Nat.Prime 1063609 := by norm_num
theorem hc11063609 : (K28Cubic.c1 : ZMod 1063609) ≠ 0 := by decide
theorem hpExp1063609 : ¬ 1063609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063613 : Nat.Prime 1063613 := by norm_num
theorem hc11063613 : (K28Cubic.c1 : ZMod 1063613) ≠ 0 := by decide
theorem hpExp1063613 : ¬ 1063613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063637 : Nat.Prime 1063637 := by norm_num
theorem hc11063637 : (K28Cubic.c1 : ZMod 1063637) ≠ 0 := by decide
theorem hpExp1063637 : ¬ 1063637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063649 : Nat.Prime 1063649 := by norm_num
theorem hc11063649 : (K28Cubic.c1 : ZMod 1063649) ≠ 0 := by decide
theorem hpExp1063649 : ¬ 1063649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063693 : Nat.Prime 1063693 := by norm_num
theorem hc11063693 : (K28Cubic.c1 : ZMod 1063693) ≠ 0 := by decide
theorem hpExp1063693 : ¬ 1063693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063729 : Nat.Prime 1063729 := by norm_num
theorem hc11063729 : (K28Cubic.c1 : ZMod 1063729) ≠ 0 := by decide
theorem hpExp1063729 : ¬ 1063729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063739 : Nat.Prime 1063739 := by norm_num
theorem hc11063739 : (K28Cubic.c1 : ZMod 1063739) ≠ 0 := by decide
theorem hpExp1063739 : ¬ 1063739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063747 : Nat.Prime 1063747 := by norm_num
theorem hc11063747 : (K28Cubic.c1 : ZMod 1063747) ≠ 0 := by decide
theorem hpExp1063747 : ¬ 1063747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063771 : Nat.Prime 1063771 := by norm_num
theorem hc11063771 : (K28Cubic.c1 : ZMod 1063771) ≠ 0 := by decide
theorem hpExp1063771 : ¬ 1063771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063781 : Nat.Prime 1063781 := by norm_num
theorem hc11063781 : (K28Cubic.c1 : ZMod 1063781) ≠ 0 := by decide
theorem hpExp1063781 : ¬ 1063781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063813 : Nat.Prime 1063813 := by norm_num
theorem hc11063813 : (K28Cubic.c1 : ZMod 1063813) ≠ 0 := by decide
theorem hpExp1063813 : ¬ 1063813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063823 : Nat.Prime 1063823 := by norm_num
theorem hc11063823 : (K28Cubic.c1 : ZMod 1063823) ≠ 0 := by decide
theorem hpExp1063823 : ¬ 1063823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063831 : Nat.Prime 1063831 := by norm_num
theorem hc11063831 : (K28Cubic.c1 : ZMod 1063831) ≠ 0 := by decide
theorem hpExp1063831 : ¬ 1063831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063837 : Nat.Prime 1063837 := by norm_num
theorem hc11063837 : (K28Cubic.c1 : ZMod 1063837) ≠ 0 := by decide
theorem hpExp1063837 : ¬ 1063837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063849 : Nat.Prime 1063849 := by norm_num
theorem hc11063849 : (K28Cubic.c1 : ZMod 1063849) ≠ 0 := by decide
theorem hpExp1063849 : ¬ 1063849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063871 : Nat.Prime 1063871 := by norm_num
theorem hc11063871 : (K28Cubic.c1 : ZMod 1063871) ≠ 0 := by decide
theorem hpExp1063871 : ¬ 1063871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063873 : Nat.Prime 1063873 := by norm_num
theorem hc11063873 : (K28Cubic.c1 : ZMod 1063873) ≠ 0 := by decide
theorem hpExp1063873 : ¬ 1063873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063891 : Nat.Prime 1063891 := by norm_num
theorem hc11063891 : (K28Cubic.c1 : ZMod 1063891) ≠ 0 := by decide
theorem hpExp1063891 : ¬ 1063891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063903 : Nat.Prime 1063903 := by norm_num
theorem hc11063903 : (K28Cubic.c1 : ZMod 1063903) ≠ 0 := by decide
theorem hpExp1063903 : ¬ 1063903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063913 : Nat.Prime 1063913 := by norm_num
theorem hc11063913 : (K28Cubic.c1 : ZMod 1063913) ≠ 0 := by decide
theorem hpExp1063913 : ¬ 1063913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063919 : Nat.Prime 1063919 := by norm_num
theorem hc11063919 : (K28Cubic.c1 : ZMod 1063919) ≠ 0 := by decide
theorem hpExp1063919 : ¬ 1063919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063961 : Nat.Prime 1063961 := by norm_num
theorem hc11063961 : (K28Cubic.c1 : ZMod 1063961) ≠ 0 := by decide
theorem hpExp1063961 : ¬ 1063961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063963 : Nat.Prime 1063963 := by norm_num
theorem hc11063963 : (K28Cubic.c1 : ZMod 1063963) ≠ 0 := by decide
theorem hpExp1063963 : ¬ 1063963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063967 : Nat.Prime 1063967 := by norm_num
theorem hc11063967 : (K28Cubic.c1 : ZMod 1063967) ≠ 0 := by decide
theorem hpExp1063967 : ¬ 1063967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063969 : Nat.Prime 1063969 := by norm_num
theorem hc11063969 : (K28Cubic.c1 : ZMod 1063969) ≠ 0 := by decide
theorem hpExp1063969 : ¬ 1063969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1063999 : Nat.Prime 1063999 := by norm_num
theorem hc11063999 : (K28Cubic.c1 : ZMod 1063999) ≠ 0 := by decide
theorem hpExp1063999 : ¬ 1063999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064029 : Nat.Prime 1064029 := by norm_num
theorem hc11064029 : (K28Cubic.c1 : ZMod 1064029) ≠ 0 := by decide
theorem hpExp1064029 : ¬ 1064029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064069 : Nat.Prime 1064069 := by norm_num
theorem hc11064069 : (K28Cubic.c1 : ZMod 1064069) ≠ 0 := by decide
theorem hpExp1064069 : ¬ 1064069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064087 : Nat.Prime 1064087 := by norm_num
theorem hc11064087 : (K28Cubic.c1 : ZMod 1064087) ≠ 0 := by decide
theorem hpExp1064087 : ¬ 1064087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064117 : Nat.Prime 1064117 := by norm_num
theorem hc11064117 : (K28Cubic.c1 : ZMod 1064117) ≠ 0 := by decide
theorem hpExp1064117 : ¬ 1064117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064153 : Nat.Prime 1064153 := by norm_num
theorem hc11064153 : (K28Cubic.c1 : ZMod 1064153) ≠ 0 := by decide
theorem hpExp1064153 : ¬ 1064153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064159 : Nat.Prime 1064159 := by norm_num
theorem hc11064159 : (K28Cubic.c1 : ZMod 1064159) ≠ 0 := by decide
theorem hpExp1064159 : ¬ 1064159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064179 : Nat.Prime 1064179 := by norm_num
theorem hc11064179 : (K28Cubic.c1 : ZMod 1064179) ≠ 0 := by decide
theorem hpExp1064179 : ¬ 1064179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064191 : Nat.Prime 1064191 := by norm_num
theorem hc11064191 : (K28Cubic.c1 : ZMod 1064191) ≠ 0 := by decide
theorem hpExp1064191 : ¬ 1064191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064197 : Nat.Prime 1064197 := by norm_num
theorem hc11064197 : (K28Cubic.c1 : ZMod 1064197) ≠ 0 := by decide
theorem hpExp1064197 : ¬ 1064197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064243 : Nat.Prime 1064243 := by norm_num
theorem hc11064243 : (K28Cubic.c1 : ZMod 1064243) ≠ 0 := by decide
theorem hpExp1064243 : ¬ 1064243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064257 : Nat.Prime 1064257 := by norm_num
theorem hc11064257 : (K28Cubic.c1 : ZMod 1064257) ≠ 0 := by decide
theorem hpExp1064257 : ¬ 1064257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064263 : Nat.Prime 1064263 := by norm_num
theorem hc11064263 : (K28Cubic.c1 : ZMod 1064263) ≠ 0 := by decide
theorem hpExp1064263 : ¬ 1064263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064269 : Nat.Prime 1064269 := by norm_num
theorem hc11064269 : (K28Cubic.c1 : ZMod 1064269) ≠ 0 := by decide
theorem hpExp1064269 : ¬ 1064269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064311 : Nat.Prime 1064311 := by norm_num
theorem hc11064311 : (K28Cubic.c1 : ZMod 1064311) ≠ 0 := by decide
theorem hpExp1064311 : ¬ 1064311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064317 : Nat.Prime 1064317 := by norm_num
theorem hc11064317 : (K28Cubic.c1 : ZMod 1064317) ≠ 0 := by decide
theorem hpExp1064317 : ¬ 1064317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064321 : Nat.Prime 1064321 := by norm_num
theorem hc11064321 : (K28Cubic.c1 : ZMod 1064321) ≠ 0 := by decide
theorem hpExp1064321 : ¬ 1064321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064339 : Nat.Prime 1064339 := by norm_num
theorem hc11064339 : (K28Cubic.c1 : ZMod 1064339) ≠ 0 := by decide
theorem hpExp1064339 : ¬ 1064339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064359 : Nat.Prime 1064359 := by norm_num
theorem hc11064359 : (K28Cubic.c1 : ZMod 1064359) ≠ 0 := by decide
theorem hpExp1064359 : ¬ 1064359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064383 : Nat.Prime 1064383 := by norm_num
theorem hc11064383 : (K28Cubic.c1 : ZMod 1064383) ≠ 0 := by decide
theorem hpExp1064383 : ¬ 1064383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064411 : Nat.Prime 1064411 := by norm_num
theorem hc11064411 : (K28Cubic.c1 : ZMod 1064411) ≠ 0 := by decide
theorem hpExp1064411 : ¬ 1064411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064467 : Nat.Prime 1064467 := by norm_num
theorem hc11064467 : (K28Cubic.c1 : ZMod 1064467) ≠ 0 := by decide
theorem hpExp1064467 : ¬ 1064467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064471 : Nat.Prime 1064471 := by norm_num
theorem hc11064471 : (K28Cubic.c1 : ZMod 1064471) ≠ 0 := by decide
theorem hpExp1064471 : ¬ 1064471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064473 : Nat.Prime 1064473 := by norm_num
theorem hc11064473 : (K28Cubic.c1 : ZMod 1064473) ≠ 0 := by decide
theorem hpExp1064473 : ¬ 1064473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064519 : Nat.Prime 1064519 := by norm_num
theorem hc11064519 : (K28Cubic.c1 : ZMod 1064519) ≠ 0 := by decide
theorem hpExp1064519 : ¬ 1064519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064521 : Nat.Prime 1064521 := by norm_num
theorem hc11064521 : (K28Cubic.c1 : ZMod 1064521) ≠ 0 := by decide
theorem hpExp1064521 : ¬ 1064521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064587 : Nat.Prime 1064587 := by norm_num
theorem hc11064587 : (K28Cubic.c1 : ZMod 1064587) ≠ 0 := by decide
theorem hpExp1064587 : ¬ 1064587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064629 : Nat.Prime 1064629 := by norm_num
theorem hc11064629 : (K28Cubic.c1 : ZMod 1064629) ≠ 0 := by decide
theorem hpExp1064629 : ¬ 1064629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064653 : Nat.Prime 1064653 := by norm_num
theorem hc11064653 : (K28Cubic.c1 : ZMod 1064653) ≠ 0 := by decide
theorem hpExp1064653 : ¬ 1064653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064669 : Nat.Prime 1064669 := by norm_num
theorem hc11064669 : (K28Cubic.c1 : ZMod 1064669) ≠ 0 := by decide
theorem hpExp1064669 : ¬ 1064669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064689 : Nat.Prime 1064689 := by norm_num
theorem hc11064689 : (K28Cubic.c1 : ZMod 1064689) ≠ 0 := by decide
theorem hpExp1064689 : ¬ 1064689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064699 : Nat.Prime 1064699 := by norm_num
theorem hc11064699 : (K28Cubic.c1 : ZMod 1064699) ≠ 0 := by decide
theorem hpExp1064699 : ¬ 1064699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064731 : Nat.Prime 1064731 := by norm_num
theorem hc11064731 : (K28Cubic.c1 : ZMod 1064731) ≠ 0 := by decide
theorem hpExp1064731 : ¬ 1064731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064737 : Nat.Prime 1064737 := by norm_num
theorem hc11064737 : (K28Cubic.c1 : ZMod 1064737) ≠ 0 := by decide
theorem hpExp1064737 : ¬ 1064737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064801 : Nat.Prime 1064801 := by norm_num
theorem hc11064801 : (K28Cubic.c1 : ZMod 1064801) ≠ 0 := by decide
theorem hpExp1064801 : ¬ 1064801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064813 : Nat.Prime 1064813 := by norm_num
theorem hc11064813 : (K28Cubic.c1 : ZMod 1064813) ≠ 0 := by decide
theorem hpExp1064813 : ¬ 1064813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064873 : Nat.Prime 1064873 := by norm_num
theorem hc11064873 : (K28Cubic.c1 : ZMod 1064873) ≠ 0 := by decide
theorem hpExp1064873 : ¬ 1064873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064911 : Nat.Prime 1064911 := by norm_num
theorem hc11064911 : (K28Cubic.c1 : ZMod 1064911) ≠ 0 := by decide
theorem hpExp1064911 : ¬ 1064911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064933 : Nat.Prime 1064933 := by norm_num
theorem hc11064933 : (K28Cubic.c1 : ZMod 1064933) ≠ 0 := by decide
theorem hpExp1064933 : ¬ 1064933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064939 : Nat.Prime 1064939 := by norm_num
theorem hc11064939 : (K28Cubic.c1 : ZMod 1064939) ≠ 0 := by decide
theorem hpExp1064939 : ¬ 1064939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064941 : Nat.Prime 1064941 := by norm_num
theorem hc11064941 : (K28Cubic.c1 : ZMod 1064941) ≠ 0 := by decide
theorem hpExp1064941 : ¬ 1064941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064953 : Nat.Prime 1064953 := by norm_num
theorem hc11064953 : (K28Cubic.c1 : ZMod 1064953) ≠ 0 := by decide
theorem hpExp1064953 : ¬ 1064953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064957 : Nat.Prime 1064957 := by norm_num
theorem hc11064957 : (K28Cubic.c1 : ZMod 1064957) ≠ 0 := by decide
theorem hpExp1064957 : ¬ 1064957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064977 : Nat.Prime 1064977 := by norm_num
theorem hc11064977 : (K28Cubic.c1 : ZMod 1064977) ≠ 0 := by decide
theorem hpExp1064977 : ¬ 1064977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1064989 : Nat.Prime 1064989 := by norm_num
theorem hc11064989 : (K28Cubic.c1 : ZMod 1064989) ≠ 0 := by decide
theorem hpExp1064989 : ¬ 1064989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1064989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065011 : Nat.Prime 1065011 := by norm_num
theorem hc11065011 : (K28Cubic.c1 : ZMod 1065011) ≠ 0 := by decide
theorem hpExp1065011 : ¬ 1065011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065019 : Nat.Prime 1065019 := by norm_num
theorem hc11065019 : (K28Cubic.c1 : ZMod 1065019) ≠ 0 := by decide
theorem hpExp1065019 : ¬ 1065019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065037 : Nat.Prime 1065037 := by norm_num
theorem hc11065037 : (K28Cubic.c1 : ZMod 1065037) ≠ 0 := by decide
theorem hpExp1065037 : ¬ 1065037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065041 : Nat.Prime 1065041 := by norm_num
theorem hc11065041 : (K28Cubic.c1 : ZMod 1065041) ≠ 0 := by decide
theorem hpExp1065041 : ¬ 1065041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065047 : Nat.Prime 1065047 := by norm_num
theorem hc11065047 : (K28Cubic.c1 : ZMod 1065047) ≠ 0 := by decide
theorem hpExp1065047 : ¬ 1065047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065059 : Nat.Prime 1065059 := by norm_num
theorem hc11065059 : (K28Cubic.c1 : ZMod 1065059) ≠ 0 := by decide
theorem hpExp1065059 : ¬ 1065059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065073 : Nat.Prime 1065073 := by norm_num
theorem hc11065073 : (K28Cubic.c1 : ZMod 1065073) ≠ 0 := by decide
theorem hpExp1065073 : ¬ 1065073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065089 : Nat.Prime 1065089 := by norm_num
theorem hc11065089 : (K28Cubic.c1 : ZMod 1065089) ≠ 0 := by decide
theorem hpExp1065089 : ¬ 1065089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065091 : Nat.Prime 1065091 := by norm_num
theorem hc11065091 : (K28Cubic.c1 : ZMod 1065091) ≠ 0 := by decide
theorem hpExp1065091 : ¬ 1065091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065109 : Nat.Prime 1065109 := by norm_num
theorem hc11065109 : (K28Cubic.c1 : ZMod 1065109) ≠ 0 := by decide
theorem hpExp1065109 : ¬ 1065109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065133 : Nat.Prime 1065133 := by norm_num
theorem hc11065133 : (K28Cubic.c1 : ZMod 1065133) ≠ 0 := by decide
theorem hpExp1065133 : ¬ 1065133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065137 : Nat.Prime 1065137 := by norm_num
theorem hc11065137 : (K28Cubic.c1 : ZMod 1065137) ≠ 0 := by decide
theorem hpExp1065137 : ¬ 1065137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065173 : Nat.Prime 1065173 := by norm_num
theorem hc11065173 : (K28Cubic.c1 : ZMod 1065173) ≠ 0 := by decide
theorem hpExp1065173 : ¬ 1065173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065217 : Nat.Prime 1065217 := by norm_num
theorem hc11065217 : (K28Cubic.c1 : ZMod 1065217) ≠ 0 := by decide
theorem hpExp1065217 : ¬ 1065217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065263 : Nat.Prime 1065263 := by norm_num
theorem hc11065263 : (K28Cubic.c1 : ZMod 1065263) ≠ 0 := by decide
theorem hpExp1065263 : ¬ 1065263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065269 : Nat.Prime 1065269 := by norm_num
theorem hc11065269 : (K28Cubic.c1 : ZMod 1065269) ≠ 0 := by decide
theorem hpExp1065269 : ¬ 1065269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065277 : Nat.Prime 1065277 := by norm_num
theorem hc11065277 : (K28Cubic.c1 : ZMod 1065277) ≠ 0 := by decide
theorem hpExp1065277 : ¬ 1065277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065283 : Nat.Prime 1065283 := by norm_num
theorem hc11065283 : (K28Cubic.c1 : ZMod 1065283) ≠ 0 := by decide
theorem hpExp1065283 : ¬ 1065283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065307 : Nat.Prime 1065307 := by norm_num
theorem hc11065307 : (K28Cubic.c1 : ZMod 1065307) ≠ 0 := by decide
theorem hpExp1065307 : ¬ 1065307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065313 : Nat.Prime 1065313 := by norm_num
theorem hc11065313 : (K28Cubic.c1 : ZMod 1065313) ≠ 0 := by decide
theorem hpExp1065313 : ¬ 1065313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065343 : Nat.Prime 1065343 := by norm_num
theorem hc11065343 : (K28Cubic.c1 : ZMod 1065343) ≠ 0 := by decide
theorem hpExp1065343 : ¬ 1065343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065347 : Nat.Prime 1065347 := by norm_num
theorem hc11065347 : (K28Cubic.c1 : ZMod 1065347) ≠ 0 := by decide
theorem hpExp1065347 : ¬ 1065347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065391 : Nat.Prime 1065391 := by norm_num
theorem hc11065391 : (K28Cubic.c1 : ZMod 1065391) ≠ 0 := by decide
theorem hpExp1065391 : ¬ 1065391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065409 : Nat.Prime 1065409 := by norm_num
theorem hc11065409 : (K28Cubic.c1 : ZMod 1065409) ≠ 0 := by decide
theorem hpExp1065409 : ¬ 1065409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065469 : Nat.Prime 1065469 := by norm_num
theorem hc11065469 : (K28Cubic.c1 : ZMod 1065469) ≠ 0 := by decide
theorem hpExp1065469 : ¬ 1065469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065479 : Nat.Prime 1065479 := by norm_num
theorem hc11065479 : (K28Cubic.c1 : ZMod 1065479) ≠ 0 := by decide
theorem hpExp1065479 : ¬ 1065479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065511 : Nat.Prime 1065511 := by norm_num
theorem hc11065511 : (K28Cubic.c1 : ZMod 1065511) ≠ 0 := by decide
theorem hpExp1065511 : ¬ 1065511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065527 : Nat.Prime 1065527 := by norm_num
theorem hc11065527 : (K28Cubic.c1 : ZMod 1065527) ≠ 0 := by decide
theorem hpExp1065527 : ¬ 1065527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065529 : Nat.Prime 1065529 := by norm_num
theorem hc11065529 : (K28Cubic.c1 : ZMod 1065529) ≠ 0 := by decide
theorem hpExp1065529 : ¬ 1065529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1065557 : Nat.Prime 1065557 := by norm_num
theorem hc11065557 : (K28Cubic.c1 : ZMod 1065557) ≠ 0 := by decide
theorem hpExp1065557 : ¬ 1065557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1065557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block82944

/-- Raw-root certificates 82944 through 83199; original columns are stored explicitly. -/
def cert82944 : Fin 256 → RootCert := ![
  { original := ⟨82961, by norm_num⟩, p := 1062001, hp := Block82944.hp1062001, r := 174604, t := 38328, hrt := by decide, hc1 := Block82944.hc11062001, hpExp := Block82944.hpExp1062001, ht := by decide },
  { original := ⟨82962, by norm_num⟩, p := 1062001, hp := Block82944.hp1062001, r := 403229, t := 223338, hrt := by decide, hc1 := Block82944.hc11062001, hpExp := Block82944.hpExp1062001, ht := by decide },
  { original := ⟨82963, by norm_num⟩, p := 1062001, hp := Block82944.hp1062001, r := 485656, t := 800335, hrt := by decide, hc1 := Block82944.hc11062001, hpExp := Block82944.hpExp1062001, ht := by decide },
  { original := ⟨82964, by norm_num⟩, p := 1062031, hp := Block82944.hp1062031, r := 278646, t := 1056614, hrt := by decide, hc1 := Block82944.hc11062031, hpExp := Block82944.hpExp1062031, ht := by decide },
  { original := ⟨82965, by norm_num⟩, p := 1062073, hp := Block82944.hp1062073, r := 122698, t := 139790, hrt := by decide, hc1 := Block82944.hc11062073, hpExp := Block82944.hpExp1062073, ht := by decide },
  { original := ⟨82966, by norm_num⟩, p := 1062073, hp := Block82944.hp1062073, r := 213533, t := 130235, hrt := by decide, hc1 := Block82944.hc11062073, hpExp := Block82944.hpExp1062073, ht := by decide },
  { original := ⟨82967, by norm_num⟩, p := 1062073, hp := Block82944.hp1062073, r := 820731, t := 792048, hrt := by decide, hc1 := Block82944.hc11062073, hpExp := Block82944.hpExp1062073, ht := by decide },
  { original := ⟨82968, by norm_num⟩, p := 1062121, hp := Block82944.hp1062121, r := 31042, t := 690184, hrt := by decide, hc1 := Block82944.hc11062121, hpExp := Block82944.hpExp1062121, ht := by decide },
  { original := ⟨82969, by norm_num⟩, p := 1062169, hp := Block82944.hp1062169, r := 109325, t := 160782, hrt := by decide, hc1 := Block82944.hc11062169, hpExp := Block82944.hpExp1062169, ht := by decide },
  { original := ⟨82970, by norm_num⟩, p := 1062197, hp := Block82944.hp1062197, r := 194976, t := 607585, hrt := by decide, hc1 := Block82944.hc11062197, hpExp := Block82944.hpExp1062197, ht := by decide },
  { original := ⟨82971, by norm_num⟩, p := 1062197, hp := Block82944.hp1062197, r := 428603, t := 549183, hrt := by decide, hc1 := Block82944.hc11062197, hpExp := Block82944.hpExp1062197, ht := by decide },
  { original := ⟨82972, by norm_num⟩, p := 1062197, hp := Block82944.hp1062197, r := 673659, t := 967626, hrt := by decide, hc1 := Block82944.hc11062197, hpExp := Block82944.hpExp1062197, ht := by decide },
  { original := ⟨82973, by norm_num⟩, p := 1062251, hp := Block82944.hp1062251, r := 9092, t := 651375, hrt := by decide, hc1 := Block82944.hc11062251, hpExp := Block82944.hpExp1062251, ht := by decide },
  { original := ⟨82974, by norm_num⟩, p := 1062251, hp := Block82944.hp1062251, r := 691892, t := 320193, hrt := by decide, hc1 := Block82944.hc11062251, hpExp := Block82944.hpExp1062251, ht := by decide },
  { original := ⟨82975, by norm_num⟩, p := 1062251, hp := Block82944.hp1062251, r := 876769, t := 90683, hrt := by decide, hc1 := Block82944.hc11062251, hpExp := Block82944.hpExp1062251, ht := by decide },
  { original := ⟨82976, by norm_num⟩, p := 1062263, hp := Block82944.hp1062263, r := 28994, t := 544233, hrt := by decide, hc1 := Block82944.hc11062263, hpExp := Block82944.hpExp1062263, ht := by decide },
  { original := ⟨82977, by norm_num⟩, p := 1062343, hp := Block82944.hp1062343, r := 310961, t := 1008318, hrt := by decide, hc1 := Block82944.hc11062343, hpExp := Block82944.hpExp1062343, ht := by decide },
  { original := ⟨82978, by norm_num⟩, p := 1062349, hp := Block82944.hp1062349, r := 989467, t := 136674, hrt := by decide, hc1 := Block82944.hc11062349, hpExp := Block82944.hpExp1062349, ht := by decide },
  { original := ⟨82979, by norm_num⟩, p := 1062361, hp := Block82944.hp1062361, r := 995048, t := 46628, hrt := by decide, hc1 := Block82944.hc11062361, hpExp := Block82944.hpExp1062361, ht := by decide },
  { original := ⟨82980, by norm_num⟩, p := 1062367, hp := Block82944.hp1062367, r := 650689, t := 236029, hrt := by decide, hc1 := Block82944.hc11062367, hpExp := Block82944.hpExp1062367, ht := by decide },
  { original := ⟨82981, by norm_num⟩, p := 1062379, hp := Block82944.hp1062379, r := 174132, t := 309295, hrt := by decide, hc1 := Block82944.hc11062379, hpExp := Block82944.hpExp1062379, ht := by decide },
  { original := ⟨82982, by norm_num⟩, p := 1062379, hp := Block82944.hp1062379, r := 284867, t := 1039737, hrt := by decide, hc1 := Block82944.hc11062379, hpExp := Block82944.hpExp1062379, ht := by decide },
  { original := ⟨82983, by norm_num⟩, p := 1062379, hp := Block82944.hp1062379, r := 814604, t := 775726, hrt := by decide, hc1 := Block82944.hc11062379, hpExp := Block82944.hpExp1062379, ht := by decide },
  { original := ⟨82984, by norm_num⟩, p := 1062407, hp := Block82944.hp1062407, r := 270959, t := 3595, hrt := by decide, hc1 := Block82944.hc11062407, hpExp := Block82944.hpExp1062407, ht := by decide },
  { original := ⟨82985, by norm_num⟩, p := 1062409, hp := Block82944.hp1062409, r := 857055, t := 880097, hrt := by decide, hc1 := Block82944.hc11062409, hpExp := Block82944.hpExp1062409, ht := by decide },
  { original := ⟨82986, by norm_num⟩, p := 1062469, hp := Block82944.hp1062469, r := 296321, t := 474010, hrt := by decide, hc1 := Block82944.hc11062469, hpExp := Block82944.hpExp1062469, ht := by decide },
  { original := ⟨82987, by norm_num⟩, p := 1062521, hp := Block82944.hp1062521, r := 21364, t := 301738, hrt := by decide, hc1 := Block82944.hc11062521, hpExp := Block82944.hpExp1062521, ht := by decide },
  { original := ⟨82988, by norm_num⟩, p := 1062547, hp := Block82944.hp1062547, r := 413715, t := 1026476, hrt := by decide, hc1 := Block82944.hc11062547, hpExp := Block82944.hpExp1062547, ht := by decide },
  { original := ⟨82989, by norm_num⟩, p := 1062557, hp := Block82944.hp1062557, r := 391514, t := 1009552, hrt := by decide, hc1 := Block82944.hc11062557, hpExp := Block82944.hpExp1062557, ht := by decide },
  { original := ⟨82990, by norm_num⟩, p := 1062563, hp := Block82944.hp1062563, r := 910954, t := 60972, hrt := by decide, hc1 := Block82944.hc11062563, hpExp := Block82944.hpExp1062563, ht := by decide },
  { original := ⟨82991, by norm_num⟩, p := 1062599, hp := Block82944.hp1062599, r := 816691, t := 408176, hrt := by decide, hc1 := Block82944.hc11062599, hpExp := Block82944.hpExp1062599, ht := by decide },
  { original := ⟨82992, by norm_num⟩, p := 1062599, hp := Block82944.hp1062599, r := 937182, t := 415354, hrt := by decide, hc1 := Block82944.hc11062599, hpExp := Block82944.hpExp1062599, ht := by decide },
  { original := ⟨82993, by norm_num⟩, p := 1062599, hp := Block82944.hp1062599, r := 1048440, t := 239069, hrt := by decide, hc1 := Block82944.hc11062599, hpExp := Block82944.hpExp1062599, ht := by decide },
  { original := ⟨82994, by norm_num⟩, p := 1062643, hp := Block82944.hp1062643, r := 1055722, t := 98397, hrt := by decide, hc1 := Block82944.hc11062643, hpExp := Block82944.hpExp1062643, ht := by decide },
  { original := ⟨82995, by norm_num⟩, p := 1062671, hp := Block82944.hp1062671, r := 193949, t := 264577, hrt := by decide, hc1 := Block82944.hc11062671, hpExp := Block82944.hpExp1062671, ht := by decide },
  { original := ⟨82996, by norm_num⟩, p := 1062673, hp := Block82944.hp1062673, r := 203488, t := 1023510, hrt := by decide, hc1 := Block82944.hc11062673, hpExp := Block82944.hpExp1062673, ht := by decide },
  { original := ⟨82997, by norm_num⟩, p := 1062683, hp := Block82944.hp1062683, r := 147605, t := 279122, hrt := by decide, hc1 := Block82944.hc11062683, hpExp := Block82944.hpExp1062683, ht := by decide },
  { original := ⟨82998, by norm_num⟩, p := 1062697, hp := Block82944.hp1062697, r := 158914, t := 81794, hrt := by decide, hc1 := Block82944.hc11062697, hpExp := Block82944.hpExp1062697, ht := by decide },
  { original := ⟨82999, by norm_num⟩, p := 1062697, hp := Block82944.hp1062697, r := 177254, t := 225491, hrt := by decide, hc1 := Block82944.hc11062697, hpExp := Block82944.hpExp1062697, ht := by decide },
  { original := ⟨83000, by norm_num⟩, p := 1062697, hp := Block82944.hp1062697, r := 861213, t := 755412, hrt := by decide, hc1 := Block82944.hc11062697, hpExp := Block82944.hpExp1062697, ht := by decide },
  { original := ⟨83001, by norm_num⟩, p := 1062701, hp := Block82944.hp1062701, r := 484145, t := 456820, hrt := by decide, hc1 := Block82944.hc11062701, hpExp := Block82944.hpExp1062701, ht := by decide },
  { original := ⟨83002, by norm_num⟩, p := 1062701, hp := Block82944.hp1062701, r := 492729, t := 488096, hrt := by decide, hc1 := Block82944.hc11062701, hpExp := Block82944.hpExp1062701, ht := by decide },
  { original := ⟨83003, by norm_num⟩, p := 1062701, hp := Block82944.hp1062701, r := 633154, t := 117785, hrt := by decide, hc1 := Block82944.hc11062701, hpExp := Block82944.hpExp1062701, ht := by decide },
  { original := ⟨83004, by norm_num⟩, p := 1062731, hp := Block82944.hp1062731, r := 267153, t := 758718, hrt := by decide, hc1 := Block82944.hc11062731, hpExp := Block82944.hpExp1062731, ht := by decide },
  { original := ⟨83005, by norm_num⟩, p := 1062731, hp := Block82944.hp1062731, r := 677205, t := 694293, hrt := by decide, hc1 := Block82944.hc11062731, hpExp := Block82944.hpExp1062731, ht := by decide },
  { original := ⟨83006, by norm_num⟩, p := 1062731, hp := Block82944.hp1062731, r := 804447, t := 672451, hrt := by decide, hc1 := Block82944.hc11062731, hpExp := Block82944.hpExp1062731, ht := by decide },
  { original := ⟨83007, by norm_num⟩, p := 1062779, hp := Block82944.hp1062779, r := 679494, t := 741519, hrt := by decide, hc1 := Block82944.hc11062779, hpExp := Block82944.hpExp1062779, ht := by decide },
  { original := ⟨83008, by norm_num⟩, p := 1062779, hp := Block82944.hp1062779, r := 933368, t := 495961, hrt := by decide, hc1 := Block82944.hc11062779, hpExp := Block82944.hpExp1062779, ht := by decide },
  { original := ⟨83009, by norm_num⟩, p := 1062779, hp := Block82944.hp1062779, r := 1049463, t := 888078, hrt := by decide, hc1 := Block82944.hc11062779, hpExp := Block82944.hpExp1062779, ht := by decide },
  { original := ⟨83010, by norm_num⟩, p := 1062781, hp := Block82944.hp1062781, r := 96329, t := 930169, hrt := by decide, hc1 := Block82944.hc11062781, hpExp := Block82944.hpExp1062781, ht := by decide },
  { original := ⟨83011, by norm_num⟩, p := 1062793, hp := Block82944.hp1062793, r := 138742, t := 248500, hrt := by decide, hc1 := Block82944.hc11062793, hpExp := Block82944.hpExp1062793, ht := by decide },
  { original := ⟨83012, by norm_num⟩, p := 1062793, hp := Block82944.hp1062793, r := 431998, t := 624901, hrt := by decide, hc1 := Block82944.hc11062793, hpExp := Block82944.hpExp1062793, ht := by decide },
  { original := ⟨83013, by norm_num⟩, p := 1062793, hp := Block82944.hp1062793, r := 548897, t := 189392, hrt := by decide, hc1 := Block82944.hc11062793, hpExp := Block82944.hpExp1062793, ht := by decide },
  { original := ⟨83014, by norm_num⟩, p := 1062847, hp := Block82944.hp1062847, r := 365513, t := 639, hrt := by decide, hc1 := Block82944.hc11062847, hpExp := Block82944.hpExp1062847, ht := by decide },
  { original := ⟨83015, by norm_num⟩, p := 1062869, hp := Block82944.hp1062869, r := 656565, t := 54614, hrt := by decide, hc1 := Block82944.hc11062869, hpExp := Block82944.hpExp1062869, ht := by decide },
  { original := ⟨83016, by norm_num⟩, p := 1062871, hp := Block82944.hp1062871, r := 101614, t := 839538, hrt := by decide, hc1 := Block82944.hc11062871, hpExp := Block82944.hpExp1062871, ht := by decide },
  { original := ⟨83017, by norm_num⟩, p := 1062871, hp := Block82944.hp1062871, r := 259868, t := 762216, hrt := by decide, hc1 := Block82944.hc11062871, hpExp := Block82944.hpExp1062871, ht := by decide },
  { original := ⟨83018, by norm_num⟩, p := 1062871, hp := Block82944.hp1062871, r := 613450, t := 523988, hrt := by decide, hc1 := Block82944.hc11062871, hpExp := Block82944.hpExp1062871, ht := by decide },
  { original := ⟨83019, by norm_num⟩, p := 1062877, hp := Block82944.hp1062877, r := 183892, t := 824397, hrt := by decide, hc1 := Block82944.hc11062877, hpExp := Block82944.hpExp1062877, ht := by decide },
  { original := ⟨83020, by norm_num⟩, p := 1062907, hp := Block82944.hp1062907, r := 603708, t := 193647, hrt := by decide, hc1 := Block82944.hc11062907, hpExp := Block82944.hpExp1062907, ht := by decide },
  { original := ⟨83021, by norm_num⟩, p := 1062911, hp := Block82944.hp1062911, r := 597811, t := 333426, hrt := by decide, hc1 := Block82944.hc11062911, hpExp := Block82944.hpExp1062911, ht := by decide },
  { original := ⟨83022, by norm_num⟩, p := 1062931, hp := Block82944.hp1062931, r := 955596, t := 539734, hrt := by decide, hc1 := Block82944.hc11062931, hpExp := Block82944.hpExp1062931, ht := by decide },
  { original := ⟨83023, by norm_num⟩, p := 1062977, hp := Block82944.hp1062977, r := 964257, t := 113032, hrt := by decide, hc1 := Block82944.hc11062977, hpExp := Block82944.hpExp1062977, ht := by decide },
  { original := ⟨83024, by norm_num⟩, p := 1062979, hp := Block82944.hp1062979, r := 123702, t := 53253, hrt := by decide, hc1 := Block82944.hc11062979, hpExp := Block82944.hpExp1062979, ht := by decide },
  { original := ⟨83025, by norm_num⟩, p := 1062989, hp := Block82944.hp1062989, r := 1061743, t := 476518, hrt := by decide, hc1 := Block82944.hc11062989, hpExp := Block82944.hpExp1062989, ht := by decide },
  { original := ⟨83026, by norm_num⟩, p := 1063009, hp := Block82944.hp1063009, r := 900558, t := 19408, hrt := by decide, hc1 := Block82944.hc11063009, hpExp := Block82944.hpExp1063009, ht := by decide },
  { original := ⟨83027, by norm_num⟩, p := 1063033, hp := Block82944.hp1063033, r := 26344, t := 352520, hrt := by decide, hc1 := Block82944.hc11063033, hpExp := Block82944.hpExp1063033, ht := by decide },
  { original := ⟨83028, by norm_num⟩, p := 1063033, hp := Block82944.hp1063033, r := 149007, t := 1017421, hrt := by decide, hc1 := Block82944.hc11063033, hpExp := Block82944.hpExp1063033, ht := by decide },
  { original := ⟨83029, by norm_num⟩, p := 1063033, hp := Block82944.hp1063033, r := 927858, t := 756125, hrt := by decide, hc1 := Block82944.hc11063033, hpExp := Block82944.hpExp1063033, ht := by decide },
  { original := ⟨83030, by norm_num⟩, p := 1063043, hp := Block82944.hp1063043, r := 346297, t := 1018767, hrt := by decide, hc1 := Block82944.hc11063043, hpExp := Block82944.hpExp1063043, ht := by decide },
  { original := ⟨83031, by norm_num⟩, p := 1063067, hp := Block82944.hp1063067, r := 819985, t := 620063, hrt := by decide, hc1 := Block82944.hc11063067, hpExp := Block82944.hpExp1063067, ht := by decide },
  { original := ⟨83032, by norm_num⟩, p := 1063087, hp := Block82944.hp1063087, r := 360229, t := 788547, hrt := by decide, hc1 := Block82944.hc11063087, hpExp := Block82944.hpExp1063087, ht := by decide },
  { original := ⟨83033, by norm_num⟩, p := 1063109, hp := Block82944.hp1063109, r := 569264, t := 720248, hrt := by decide, hc1 := Block82944.hc11063109, hpExp := Block82944.hpExp1063109, ht := by decide },
  { original := ⟨83034, by norm_num⟩, p := 1063123, hp := Block82944.hp1063123, r := 744519, t := 874250, hrt := by decide, hc1 := Block82944.hc11063123, hpExp := Block82944.hpExp1063123, ht := by decide },
  { original := ⟨83035, by norm_num⟩, p := 1063157, hp := Block82944.hp1063157, r := 44569, t := 565424, hrt := by decide, hc1 := Block82944.hc11063157, hpExp := Block82944.hpExp1063157, ht := by decide },
  { original := ⟨83036, by norm_num⟩, p := 1063157, hp := Block82944.hp1063157, r := 798698, t := 8446, hrt := by decide, hc1 := Block82944.hc11063157, hpExp := Block82944.hpExp1063157, ht := by decide },
  { original := ⟨83037, by norm_num⟩, p := 1063157, hp := Block82944.hp1063157, r := 1051480, t := 489287, hrt := by decide, hc1 := Block82944.hc11063157, hpExp := Block82944.hpExp1063157, ht := by decide },
  { original := ⟨83038, by norm_num⟩, p := 1063189, hp := Block82944.hp1063189, r := 879833, t := 781751, hrt := by decide, hc1 := Block82944.hc11063189, hpExp := Block82944.hpExp1063189, ht := by decide },
  { original := ⟨83039, by norm_num⟩, p := 1063201, hp := Block82944.hp1063201, r := 211310, t := 930568, hrt := by decide, hc1 := Block82944.hc11063201, hpExp := Block82944.hpExp1063201, ht := by decide },
  { original := ⟨83040, by norm_num⟩, p := 1063213, hp := Block82944.hp1063213, r := 482354, t := 1008293, hrt := by decide, hc1 := Block82944.hc11063213, hpExp := Block82944.hpExp1063213, ht := by decide },
  { original := ⟨83041, by norm_num⟩, p := 1063219, hp := Block82944.hp1063219, r := 69807, t := 668798, hrt := by decide, hc1 := Block82944.hc11063219, hpExp := Block82944.hpExp1063219, ht := by decide },
  { original := ⟨83042, by norm_num⟩, p := 1063219, hp := Block82944.hp1063219, r := 81096, t := 665367, hrt := by decide, hc1 := Block82944.hc11063219, hpExp := Block82944.hpExp1063219, ht := by decide },
  { original := ⟨83043, by norm_num⟩, p := 1063219, hp := Block82944.hp1063219, r := 329483, t := 792273, hrt := by decide, hc1 := Block82944.hc11063219, hpExp := Block82944.hpExp1063219, ht := by decide },
  { original := ⟨83044, by norm_num⟩, p := 1063243, hp := Block82944.hp1063243, r := 165758, t := 165817, hrt := by decide, hc1 := Block82944.hc11063243, hpExp := Block82944.hpExp1063243, ht := by decide },
  { original := ⟨83045, by norm_num⟩, p := 1063273, hp := Block82944.hp1063273, r := 192919, t := 735939, hrt := by decide, hc1 := Block82944.hc11063273, hpExp := Block82944.hpExp1063273, ht := by decide },
  { original := ⟨83046, by norm_num⟩, p := 1063399, hp := Block82944.hp1063399, r := 110009, t := 44723, hrt := by decide, hc1 := Block82944.hc11063399, hpExp := Block82944.hpExp1063399, ht := by decide },
  { original := ⟨83047, by norm_num⟩, p := 1063409, hp := Block82944.hp1063409, r := 11295, t := 112942, hrt := by decide, hc1 := Block82944.hc11063409, hpExp := Block82944.hpExp1063409, ht := by decide },
  { original := ⟨83048, by norm_num⟩, p := 1063409, hp := Block82944.hp1063409, r := 346590, t := 1057994, hrt := by decide, hc1 := Block82944.hc11063409, hpExp := Block82944.hpExp1063409, ht := by decide },
  { original := ⟨83049, by norm_num⟩, p := 1063409, hp := Block82944.hp1063409, r := 585370, t := 955882, hrt := by decide, hc1 := Block82944.hc11063409, hpExp := Block82944.hpExp1063409, ht := by decide },
  { original := ⟨83050, by norm_num⟩, p := 1063453, hp := Block82944.hp1063453, r := 35767, t := 454321, hrt := by decide, hc1 := Block82944.hc11063453, hpExp := Block82944.hpExp1063453, ht := by decide },
  { original := ⟨83051, by norm_num⟩, p := 1063471, hp := Block82944.hp1063471, r := 897306, t := 859564, hrt := by decide, hc1 := Block82944.hc11063471, hpExp := Block82944.hpExp1063471, ht := by decide },
  { original := ⟨83052, by norm_num⟩, p := 1063477, hp := Block82944.hp1063477, r := 911327, t := 982676, hrt := by decide, hc1 := Block82944.hc11063477, hpExp := Block82944.hpExp1063477, ht := by decide },
  { original := ⟨83053, by norm_num⟩, p := 1063483, hp := Block82944.hp1063483, r := 817639, t := 923166, hrt := by decide, hc1 := Block82944.hc11063483, hpExp := Block82944.hpExp1063483, ht := by decide },
  { original := ⟨83054, by norm_num⟩, p := 1063523, hp := Block82944.hp1063523, r := 360336, t := 87117, hrt := by decide, hc1 := Block82944.hc11063523, hpExp := Block82944.hpExp1063523, ht := by decide },
  { original := ⟨83055, by norm_num⟩, p := 1063523, hp := Block82944.hp1063523, r := 463042, t := 225535, hrt := by decide, hc1 := Block82944.hc11063523, hpExp := Block82944.hpExp1063523, ht := by decide },
  { original := ⟨83056, by norm_num⟩, p := 1063523, hp := Block82944.hp1063523, r := 670083, t := 750871, hrt := by decide, hc1 := Block82944.hc11063523, hpExp := Block82944.hpExp1063523, ht := by decide },
  { original := ⟨83057, by norm_num⟩, p := 1063529, hp := Block82944.hp1063529, r := 240208, t := 150663, hrt := by decide, hc1 := Block82944.hc11063529, hpExp := Block82944.hpExp1063529, ht := by decide },
  { original := ⟨83058, by norm_num⟩, p := 1063547, hp := Block82944.hp1063547, r := 704871, t := 135938, hrt := by decide, hc1 := Block82944.hc11063547, hpExp := Block82944.hpExp1063547, ht := by decide },
  { original := ⟨83059, by norm_num⟩, p := 1063553, hp := Block82944.hp1063553, r := 527728, t := 128093, hrt := by decide, hc1 := Block82944.hc11063553, hpExp := Block82944.hpExp1063553, ht := by decide },
  { original := ⟨83060, by norm_num⟩, p := 1063553, hp := Block82944.hp1063553, r := 799190, t := 515935, hrt := by decide, hc1 := Block82944.hc11063553, hpExp := Block82944.hpExp1063553, ht := by decide },
  { original := ⟨83061, by norm_num⟩, p := 1063553, hp := Block82944.hp1063553, r := 1033498, t := 419525, hrt := by decide, hc1 := Block82944.hc11063553, hpExp := Block82944.hpExp1063553, ht := by decide },
  { original := ⟨83062, by norm_num⟩, p := 1063597, hp := Block82944.hp1063597, r := 522078, t := 354542, hrt := by decide, hc1 := Block82944.hc11063597, hpExp := Block82944.hpExp1063597, ht := by decide },
  { original := ⟨83063, by norm_num⟩, p := 1063609, hp := Block82944.hp1063609, r := 342531, t := 774211, hrt := by decide, hc1 := Block82944.hc11063609, hpExp := Block82944.hpExp1063609, ht := by decide },
  { original := ⟨83064, by norm_num⟩, p := 1063613, hp := Block82944.hp1063613, r := 11507, t := 169808, hrt := by decide, hc1 := Block82944.hc11063613, hpExp := Block82944.hpExp1063613, ht := by decide },
  { original := ⟨83065, by norm_num⟩, p := 1063637, hp := Block82944.hp1063637, r := 255572, t := 7570, hrt := by decide, hc1 := Block82944.hc11063637, hpExp := Block82944.hpExp1063637, ht := by decide },
  { original := ⟨83066, by norm_num⟩, p := 1063649, hp := Block82944.hp1063649, r := 103154, t := 420622, hrt := by decide, hc1 := Block82944.hc11063649, hpExp := Block82944.hpExp1063649, ht := by decide },
  { original := ⟨83067, by norm_num⟩, p := 1063693, hp := Block82944.hp1063693, r := 88671, t := 337179, hrt := by decide, hc1 := Block82944.hc11063693, hpExp := Block82944.hpExp1063693, ht := by decide },
  { original := ⟨83068, by norm_num⟩, p := 1063729, hp := Block82944.hp1063729, r := 53617, t := 734369, hrt := by decide, hc1 := Block82944.hc11063729, hpExp := Block82944.hpExp1063729, ht := by decide },
  { original := ⟨83069, by norm_num⟩, p := 1063729, hp := Block82944.hp1063729, r := 356240, t := 862446, hrt := by decide, hc1 := Block82944.hc11063729, hpExp := Block82944.hpExp1063729, ht := by decide },
  { original := ⟨83070, by norm_num⟩, p := 1063729, hp := Block82944.hp1063729, r := 803780, t := 530643, hrt := by decide, hc1 := Block82944.hc11063729, hpExp := Block82944.hpExp1063729, ht := by decide },
  { original := ⟨83071, by norm_num⟩, p := 1063739, hp := Block82944.hp1063739, r := 209411, t := 356635, hrt := by decide, hc1 := Block82944.hc11063739, hpExp := Block82944.hpExp1063739, ht := by decide },
  { original := ⟨83072, by norm_num⟩, p := 1063747, hp := Block82944.hp1063747, r := 210838, t := 810453, hrt := by decide, hc1 := Block82944.hc11063747, hpExp := Block82944.hpExp1063747, ht := by decide },
  { original := ⟨83073, by norm_num⟩, p := 1063747, hp := Block82944.hp1063747, r := 921393, t := 999346, hrt := by decide, hc1 := Block82944.hc11063747, hpExp := Block82944.hpExp1063747, ht := by decide },
  { original := ⟨83074, by norm_num⟩, p := 1063747, hp := Block82944.hp1063747, r := 956134, t := 317695, hrt := by decide, hc1 := Block82944.hc11063747, hpExp := Block82944.hpExp1063747, ht := by decide },
  { original := ⟨83075, by norm_num⟩, p := 1063771, hp := Block82944.hp1063771, r := 243469, t := 403255, hrt := by decide, hc1 := Block82944.hc11063771, hpExp := Block82944.hpExp1063771, ht := by decide },
  { original := ⟨83076, by norm_num⟩, p := 1063781, hp := Block82944.hp1063781, r := 675261, t := 687502, hrt := by decide, hc1 := Block82944.hc11063781, hpExp := Block82944.hpExp1063781, ht := by decide },
  { original := ⟨83077, by norm_num⟩, p := 1063813, hp := Block82944.hp1063813, r := 542685, t := 897715, hrt := by decide, hc1 := Block82944.hc11063813, hpExp := Block82944.hpExp1063813, ht := by decide },
  { original := ⟨83078, by norm_num⟩, p := 1063813, hp := Block82944.hp1063813, r := 652307, t := 149156, hrt := by decide, hc1 := Block82944.hc11063813, hpExp := Block82944.hpExp1063813, ht := by decide },
  { original := ⟨83079, by norm_num⟩, p := 1063813, hp := Block82944.hp1063813, r := 906525, t := 16942, hrt := by decide, hc1 := Block82944.hc11063813, hpExp := Block82944.hpExp1063813, ht := by decide },
  { original := ⟨83080, by norm_num⟩, p := 1063823, hp := Block82944.hp1063823, r := 436449, t := 759630, hrt := by decide, hc1 := Block82944.hc11063823, hpExp := Block82944.hpExp1063823, ht := by decide },
  { original := ⟨83081, by norm_num⟩, p := 1063831, hp := Block82944.hp1063831, r := 127411, t := 90684, hrt := by decide, hc1 := Block82944.hc11063831, hpExp := Block82944.hpExp1063831, ht := by decide },
  { original := ⟨83082, by norm_num⟩, p := 1063831, hp := Block82944.hp1063831, r := 450415, t := 76731, hrt := by decide, hc1 := Block82944.hc11063831, hpExp := Block82944.hpExp1063831, ht := by decide },
  { original := ⟨83083, by norm_num⟩, p := 1063831, hp := Block82944.hp1063831, r := 708763, t := 896416, hrt := by decide, hc1 := Block82944.hc11063831, hpExp := Block82944.hpExp1063831, ht := by decide },
  { original := ⟨83084, by norm_num⟩, p := 1063837, hp := Block82944.hp1063837, r := 839461, t := 240643, hrt := by decide, hc1 := Block82944.hc11063837, hpExp := Block82944.hpExp1063837, ht := by decide },
  { original := ⟨83085, by norm_num⟩, p := 1063849, hp := Block82944.hp1063849, r := 64817, t := 112521, hrt := by decide, hc1 := Block82944.hc11063849, hpExp := Block82944.hpExp1063849, ht := by decide },
  { original := ⟨83086, by norm_num⟩, p := 1063849, hp := Block82944.hp1063849, r := 280340, t := 404075, hrt := by decide, hc1 := Block82944.hc11063849, hpExp := Block82944.hpExp1063849, ht := by decide },
  { original := ⟨83087, by norm_num⟩, p := 1063849, hp := Block82944.hp1063849, r := 630043, t := 547253, hrt := by decide, hc1 := Block82944.hc11063849, hpExp := Block82944.hpExp1063849, ht := by decide },
  { original := ⟨83088, by norm_num⟩, p := 1063871, hp := Block82944.hp1063871, r := 758316, t := 87134, hrt := by decide, hc1 := Block82944.hc11063871, hpExp := Block82944.hpExp1063871, ht := by decide },
  { original := ⟨83089, by norm_num⟩, p := 1063873, hp := Block82944.hp1063873, r := 372796, t := 1016843, hrt := by decide, hc1 := Block82944.hc11063873, hpExp := Block82944.hpExp1063873, ht := by decide },
  { original := ⟨83090, by norm_num⟩, p := 1063891, hp := Block82944.hp1063891, r := 11901, t := 530257, hrt := by decide, hc1 := Block82944.hc11063891, hpExp := Block82944.hpExp1063891, ht := by decide },
  { original := ⟨83091, by norm_num⟩, p := 1063891, hp := Block82944.hp1063891, r := 18491, t := 176715, hrt := by decide, hc1 := Block82944.hc11063891, hpExp := Block82944.hpExp1063891, ht := by decide },
  { original := ⟨83092, by norm_num⟩, p := 1063891, hp := Block82944.hp1063891, r := 842455, t := 356919, hrt := by decide, hc1 := Block82944.hc11063891, hpExp := Block82944.hpExp1063891, ht := by decide },
  { original := ⟨83093, by norm_num⟩, p := 1063903, hp := Block82944.hp1063903, r := 864810, t := 419455, hrt := by decide, hc1 := Block82944.hc11063903, hpExp := Block82944.hpExp1063903, ht := by decide },
  { original := ⟨83094, by norm_num⟩, p := 1063913, hp := Block82944.hp1063913, r := 598004, t := 869080, hrt := by decide, hc1 := Block82944.hc11063913, hpExp := Block82944.hpExp1063913, ht := by decide },
  { original := ⟨83095, by norm_num⟩, p := 1063919, hp := Block82944.hp1063919, r := 36649, t := 510054, hrt := by decide, hc1 := Block82944.hc11063919, hpExp := Block82944.hpExp1063919, ht := by decide },
  { original := ⟨83096, by norm_num⟩, p := 1063919, hp := Block82944.hp1063919, r := 817579, t := 252233, hrt := by decide, hc1 := Block82944.hc11063919, hpExp := Block82944.hpExp1063919, ht := by decide },
  { original := ⟨83097, by norm_num⟩, p := 1063919, hp := Block82944.hp1063919, r := 960303, t := 301632, hrt := by decide, hc1 := Block82944.hc11063919, hpExp := Block82944.hpExp1063919, ht := by decide },
  { original := ⟨83098, by norm_num⟩, p := 1063961, hp := Block82944.hp1063961, r := 172789, t := 1001846, hrt := by decide, hc1 := Block82944.hc11063961, hpExp := Block82944.hpExp1063961, ht := by decide },
  { original := ⟨83099, by norm_num⟩, p := 1063961, hp := Block82944.hp1063961, r := 295809, t := 566621, hrt := by decide, hc1 := Block82944.hc11063961, hpExp := Block82944.hpExp1063961, ht := by decide },
  { original := ⟨83100, by norm_num⟩, p := 1063961, hp := Block82944.hp1063961, r := 403210, t := 559455, hrt := by decide, hc1 := Block82944.hc11063961, hpExp := Block82944.hpExp1063961, ht := by decide },
  { original := ⟨83101, by norm_num⟩, p := 1063963, hp := Block82944.hp1063963, r := 525810, t := 626744, hrt := by decide, hc1 := Block82944.hc11063963, hpExp := Block82944.hpExp1063963, ht := by decide },
  { original := ⟨83102, by norm_num⟩, p := 1063963, hp := Block82944.hp1063963, r := 638538, t := 842099, hrt := by decide, hc1 := Block82944.hc11063963, hpExp := Block82944.hpExp1063963, ht := by decide },
  { original := ⟨83103, by norm_num⟩, p := 1063963, hp := Block82944.hp1063963, r := 674605, t := 659083, hrt := by decide, hc1 := Block82944.hc11063963, hpExp := Block82944.hpExp1063963, ht := by decide },
  { original := ⟨83104, by norm_num⟩, p := 1063967, hp := Block82944.hp1063967, r := 31150, t := 799504, hrt := by decide, hc1 := Block82944.hc11063967, hpExp := Block82944.hpExp1063967, ht := by decide },
  { original := ⟨83105, by norm_num⟩, p := 1063967, hp := Block82944.hp1063967, r := 226248, t := 748778, hrt := by decide, hc1 := Block82944.hc11063967, hpExp := Block82944.hpExp1063967, ht := by decide },
  { original := ⟨83106, by norm_num⟩, p := 1063967, hp := Block82944.hp1063967, r := 400850, t := 579652, hrt := by decide, hc1 := Block82944.hc11063967, hpExp := Block82944.hpExp1063967, ht := by decide },
  { original := ⟨83107, by norm_num⟩, p := 1063969, hp := Block82944.hp1063969, r := 317832, t := 178900, hrt := by decide, hc1 := Block82944.hc11063969, hpExp := Block82944.hpExp1063969, ht := by decide },
  { original := ⟨83108, by norm_num⟩, p := 1063999, hp := Block82944.hp1063999, r := 919070, t := 195521, hrt := by decide, hc1 := Block82944.hc11063999, hpExp := Block82944.hpExp1063999, ht := by decide },
  { original := ⟨83109, by norm_num⟩, p := 1064029, hp := Block82944.hp1064029, r := 365940, t := 948473, hrt := by decide, hc1 := Block82944.hc11064029, hpExp := Block82944.hpExp1064029, ht := by decide },
  { original := ⟨83110, by norm_num⟩, p := 1064029, hp := Block82944.hp1064029, r := 913271, t := 88511, hrt := by decide, hc1 := Block82944.hc11064029, hpExp := Block82944.hpExp1064029, ht := by decide },
  { original := ⟨83111, by norm_num⟩, p := 1064029, hp := Block82944.hp1064029, r := 1062912, t := 27045, hrt := by decide, hc1 := Block82944.hc11064029, hpExp := Block82944.hpExp1064029, ht := by decide },
  { original := ⟨83112, by norm_num⟩, p := 1064069, hp := Block82944.hp1064069, r := 1021208, t := 366509, hrt := by decide, hc1 := Block82944.hc11064069, hpExp := Block82944.hpExp1064069, ht := by decide },
  { original := ⟨83113, by norm_num⟩, p := 1064087, hp := Block82944.hp1064087, r := 389161, t := 430007, hrt := by decide, hc1 := Block82944.hc11064087, hpExp := Block82944.hpExp1064087, ht := by decide },
  { original := ⟨83114, by norm_num⟩, p := 1064117, hp := Block82944.hp1064117, r := 269115, t := 247737, hrt := by decide, hc1 := Block82944.hc11064117, hpExp := Block82944.hpExp1064117, ht := by decide },
  { original := ⟨83115, by norm_num⟩, p := 1064153, hp := Block82944.hp1064153, r := 88096, t := 601518, hrt := by decide, hc1 := Block82944.hc11064153, hpExp := Block82944.hpExp1064153, ht := by decide },
  { original := ⟨83116, by norm_num⟩, p := 1064153, hp := Block82944.hp1064153, r := 692790, t := 148482, hrt := by decide, hc1 := Block82944.hc11064153, hpExp := Block82944.hpExp1064153, ht := by decide },
  { original := ⟨83117, by norm_num⟩, p := 1064153, hp := Block82944.hp1064153, r := 1012126, t := 314153, hrt := by decide, hc1 := Block82944.hc11064153, hpExp := Block82944.hpExp1064153, ht := by decide },
  { original := ⟨83118, by norm_num⟩, p := 1064159, hp := Block82944.hp1064159, r := 137296, t := 576282, hrt := by decide, hc1 := Block82944.hc11064159, hpExp := Block82944.hpExp1064159, ht := by decide },
  { original := ⟨83119, by norm_num⟩, p := 1064179, hp := Block82944.hp1064179, r := 99845, t := 268580, hrt := by decide, hc1 := Block82944.hc11064179, hpExp := Block82944.hpExp1064179, ht := by decide },
  { original := ⟨83120, by norm_num⟩, p := 1064191, hp := Block82944.hp1064191, r := 136343, t := 1057753, hrt := by decide, hc1 := Block82944.hc11064191, hpExp := Block82944.hpExp1064191, ht := by decide },
  { original := ⟨83121, by norm_num⟩, p := 1064197, hp := Block82944.hp1064197, r := 389619, t := 374706, hrt := by decide, hc1 := Block82944.hc11064197, hpExp := Block82944.hpExp1064197, ht := by decide },
  { original := ⟨83122, by norm_num⟩, p := 1064243, hp := Block82944.hp1064243, r := 37504, t := 665726, hrt := by decide, hc1 := Block82944.hc11064243, hpExp := Block82944.hpExp1064243, ht := by decide },
  { original := ⟨83123, by norm_num⟩, p := 1064257, hp := Block82944.hp1064257, r := 296896, t := 572629, hrt := by decide, hc1 := Block82944.hc11064257, hpExp := Block82944.hpExp1064257, ht := by decide },
  { original := ⟨83124, by norm_num⟩, p := 1064263, hp := Block82944.hp1064263, r := 112890, t := 695051, hrt := by decide, hc1 := Block82944.hc11064263, hpExp := Block82944.hpExp1064263, ht := by decide },
  { original := ⟨83125, by norm_num⟩, p := 1064263, hp := Block82944.hp1064263, r := 234438, t := 451613, hrt := by decide, hc1 := Block82944.hc11064263, hpExp := Block82944.hpExp1064263, ht := by decide },
  { original := ⟨83126, by norm_num⟩, p := 1064263, hp := Block82944.hp1064263, r := 560404, t := 981862, hrt := by decide, hc1 := Block82944.hc11064263, hpExp := Block82944.hpExp1064263, ht := by decide },
  { original := ⟨83127, by norm_num⟩, p := 1064269, hp := Block82944.hp1064269, r := 146309, t := 56484, hrt := by decide, hc1 := Block82944.hc11064269, hpExp := Block82944.hpExp1064269, ht := by decide },
  { original := ⟨83128, by norm_num⟩, p := 1064269, hp := Block82944.hp1064269, r := 752596, t := 73025, hrt := by decide, hc1 := Block82944.hc11064269, hpExp := Block82944.hpExp1064269, ht := by decide },
  { original := ⟨83129, by norm_num⟩, p := 1064269, hp := Block82944.hp1064269, r := 804296, t := 934760, hrt := by decide, hc1 := Block82944.hc11064269, hpExp := Block82944.hpExp1064269, ht := by decide },
  { original := ⟨83130, by norm_num⟩, p := 1064311, hp := Block82944.hp1064311, r := 315436, t := 634755, hrt := by decide, hc1 := Block82944.hc11064311, hpExp := Block82944.hpExp1064311, ht := by decide },
  { original := ⟨83131, by norm_num⟩, p := 1064317, hp := Block82944.hp1064317, r := 635080, t := 1044645, hrt := by decide, hc1 := Block82944.hc11064317, hpExp := Block82944.hpExp1064317, ht := by decide },
  { original := ⟨83132, by norm_num⟩, p := 1064321, hp := Block82944.hp1064321, r := 439833, t := 1037401, hrt := by decide, hc1 := Block82944.hc11064321, hpExp := Block82944.hpExp1064321, ht := by decide },
  { original := ⟨83133, by norm_num⟩, p := 1064339, hp := Block82944.hp1064339, r := 641306, t := 723148, hrt := by decide, hc1 := Block82944.hc11064339, hpExp := Block82944.hpExp1064339, ht := by decide },
  { original := ⟨83134, by norm_num⟩, p := 1064359, hp := Block82944.hp1064359, r := 151051, t := 170247, hrt := by decide, hc1 := Block82944.hc11064359, hpExp := Block82944.hpExp1064359, ht := by decide },
  { original := ⟨83135, by norm_num⟩, p := 1064359, hp := Block82944.hp1064359, r := 834652, t := 925153, hrt := by decide, hc1 := Block82944.hc11064359, hpExp := Block82944.hpExp1064359, ht := by decide },
  { original := ⟨83136, by norm_num⟩, p := 1064359, hp := Block82944.hp1064359, r := 937229, t := 1033318, hrt := by decide, hc1 := Block82944.hc11064359, hpExp := Block82944.hpExp1064359, ht := by decide },
  { original := ⟨83137, by norm_num⟩, p := 1064383, hp := Block82944.hp1064383, r := 454530, t := 1063548, hrt := by decide, hc1 := Block82944.hc11064383, hpExp := Block82944.hpExp1064383, ht := by decide },
  { original := ⟨83138, by norm_num⟩, p := 1064411, hp := Block82944.hp1064411, r := 1060119, t := 768303, hrt := by decide, hc1 := Block82944.hc11064411, hpExp := Block82944.hpExp1064411, ht := by decide },
  { original := ⟨83139, by norm_num⟩, p := 1064467, hp := Block82944.hp1064467, r := 979858, t := 521811, hrt := by decide, hc1 := Block82944.hc11064467, hpExp := Block82944.hpExp1064467, ht := by decide },
  { original := ⟨83140, by norm_num⟩, p := 1064471, hp := Block82944.hp1064471, r := 560377, t := 42490, hrt := by decide, hc1 := Block82944.hc11064471, hpExp := Block82944.hpExp1064471, ht := by decide },
  { original := ⟨83141, by norm_num⟩, p := 1064473, hp := Block82944.hp1064473, r := 107272, t := 163147, hrt := by decide, hc1 := Block82944.hc11064473, hpExp := Block82944.hpExp1064473, ht := by decide },
  { original := ⟨83142, by norm_num⟩, p := 1064519, hp := Block82944.hp1064519, r := 1029018, t := 223205, hrt := by decide, hc1 := Block82944.hc11064519, hpExp := Block82944.hpExp1064519, ht := by decide },
  { original := ⟨83143, by norm_num⟩, p := 1064521, hp := Block82944.hp1064521, r := 781886, t := 577776, hrt := by decide, hc1 := Block82944.hc11064521, hpExp := Block82944.hpExp1064521, ht := by decide },
  { original := ⟨83144, by norm_num⟩, p := 1064587, hp := Block82944.hp1064587, r := 678552, t := 913029, hrt := by decide, hc1 := Block82944.hc11064587, hpExp := Block82944.hpExp1064587, ht := by decide },
  { original := ⟨83145, by norm_num⟩, p := 1064629, hp := Block82944.hp1064629, r := 924135, t := 462145, hrt := by decide, hc1 := Block82944.hc11064629, hpExp := Block82944.hpExp1064629, ht := by decide },
  { original := ⟨83146, by norm_num⟩, p := 1064653, hp := Block82944.hp1064653, r := 539841, t := 11614, hrt := by decide, hc1 := Block82944.hc11064653, hpExp := Block82944.hpExp1064653, ht := by decide },
  { original := ⟨83147, by norm_num⟩, p := 1064669, hp := Block82944.hp1064669, r := 126787, t := 696843, hrt := by decide, hc1 := Block82944.hc11064669, hpExp := Block82944.hpExp1064669, ht := by decide },
  { original := ⟨83148, by norm_num⟩, p := 1064689, hp := Block82944.hp1064689, r := 672193, t := 600665, hrt := by decide, hc1 := Block82944.hc11064689, hpExp := Block82944.hpExp1064689, ht := by decide },
  { original := ⟨83149, by norm_num⟩, p := 1064699, hp := Block82944.hp1064699, r := 727247, t := 706501, hrt := by decide, hc1 := Block82944.hc11064699, hpExp := Block82944.hpExp1064699, ht := by decide },
  { original := ⟨83150, by norm_num⟩, p := 1064731, hp := Block82944.hp1064731, r := 766759, t := 825802, hrt := by decide, hc1 := Block82944.hc11064731, hpExp := Block82944.hpExp1064731, ht := by decide },
  { original := ⟨83151, by norm_num⟩, p := 1064737, hp := Block82944.hp1064737, r := 724945, t := 727355, hrt := by decide, hc1 := Block82944.hc11064737, hpExp := Block82944.hpExp1064737, ht := by decide },
  { original := ⟨83152, by norm_num⟩, p := 1064801, hp := Block82944.hp1064801, r := 341170, t := 1021421, hrt := by decide, hc1 := Block82944.hc11064801, hpExp := Block82944.hpExp1064801, ht := by decide },
  { original := ⟨83153, by norm_num⟩, p := 1064813, hp := Block82944.hp1064813, r := 308191, t := 788418, hrt := by decide, hc1 := Block82944.hc11064813, hpExp := Block82944.hpExp1064813, ht := by decide },
  { original := ⟨83154, by norm_num⟩, p := 1064873, hp := Block82944.hp1064873, r := 567260, t := 74878, hrt := by decide, hc1 := Block82944.hc11064873, hpExp := Block82944.hpExp1064873, ht := by decide },
  { original := ⟨83155, by norm_num⟩, p := 1064911, hp := Block82944.hp1064911, r := 606305, t := 228465, hrt := by decide, hc1 := Block82944.hc11064911, hpExp := Block82944.hpExp1064911, ht := by decide },
  { original := ⟨83156, by norm_num⟩, p := 1064933, hp := Block82944.hp1064933, r := 221523, t := 442168, hrt := by decide, hc1 := Block82944.hc11064933, hpExp := Block82944.hpExp1064933, ht := by decide },
  { original := ⟨83157, by norm_num⟩, p := 1064939, hp := Block82944.hp1064939, r := 919836, t := 117156, hrt := by decide, hc1 := Block82944.hc11064939, hpExp := Block82944.hpExp1064939, ht := by decide },
  { original := ⟨83158, by norm_num⟩, p := 1064941, hp := Block82944.hp1064941, r := 630507, t := 695270, hrt := by decide, hc1 := Block82944.hc11064941, hpExp := Block82944.hpExp1064941, ht := by decide },
  { original := ⟨83159, by norm_num⟩, p := 1064953, hp := Block82944.hp1064953, r := 570965, t := 961705, hrt := by decide, hc1 := Block82944.hc11064953, hpExp := Block82944.hpExp1064953, ht := by decide },
  { original := ⟨83160, by norm_num⟩, p := 1064957, hp := Block82944.hp1064957, r := 728462, t := 213839, hrt := by decide, hc1 := Block82944.hc11064957, hpExp := Block82944.hpExp1064957, ht := by decide },
  { original := ⟨83161, by norm_num⟩, p := 1064977, hp := Block82944.hp1064977, r := 491799, t := 715987, hrt := by decide, hc1 := Block82944.hc11064977, hpExp := Block82944.hpExp1064977, ht := by decide },
  { original := ⟨83162, by norm_num⟩, p := 1064977, hp := Block82944.hp1064977, r := 653353, t := 415270, hrt := by decide, hc1 := Block82944.hc11064977, hpExp := Block82944.hpExp1064977, ht := by decide },
  { original := ⟨83163, by norm_num⟩, p := 1064977, hp := Block82944.hp1064977, r := 958371, t := 998697, hrt := by decide, hc1 := Block82944.hc11064977, hpExp := Block82944.hpExp1064977, ht := by decide },
  { original := ⟨83164, by norm_num⟩, p := 1064989, hp := Block82944.hp1064989, r := 174525, t := 1047870, hrt := by decide, hc1 := Block82944.hc11064989, hpExp := Block82944.hpExp1064989, ht := by decide },
  { original := ⟨83165, by norm_num⟩, p := 1065011, hp := Block82944.hp1065011, r := 204087, t := 1010862, hrt := by decide, hc1 := Block82944.hc11065011, hpExp := Block82944.hpExp1065011, ht := by decide },
  { original := ⟨83166, by norm_num⟩, p := 1065011, hp := Block82944.hp1065011, r := 274741, t := 985307, hrt := by decide, hc1 := Block82944.hc11065011, hpExp := Block82944.hpExp1065011, ht := by decide },
  { original := ⟨83167, by norm_num⟩, p := 1065011, hp := Block82944.hp1065011, r := 434582, t := 133853, hrt := by decide, hc1 := Block82944.hc11065011, hpExp := Block82944.hpExp1065011, ht := by decide },
  { original := ⟨83168, by norm_num⟩, p := 1065019, hp := Block82944.hp1065019, r := 881636, t := 65948, hrt := by decide, hc1 := Block82944.hc11065019, hpExp := Block82944.hpExp1065019, ht := by decide },
  { original := ⟨83169, by norm_num⟩, p := 1065037, hp := Block82944.hp1065037, r := 2530, t := 144017, hrt := by decide, hc1 := Block82944.hc11065037, hpExp := Block82944.hpExp1065037, ht := by decide },
  { original := ⟨83170, by norm_num⟩, p := 1065041, hp := Block82944.hp1065041, r := 879953, t := 867081, hrt := by decide, hc1 := Block82944.hc11065041, hpExp := Block82944.hpExp1065041, ht := by decide },
  { original := ⟨83171, by norm_num⟩, p := 1065047, hp := Block82944.hp1065047, r := 182693, t := 151707, hrt := by decide, hc1 := Block82944.hc11065047, hpExp := Block82944.hpExp1065047, ht := by decide },
  { original := ⟨83172, by norm_num⟩, p := 1065059, hp := Block82944.hp1065059, r := 599028, t := 844291, hrt := by decide, hc1 := Block82944.hc11065059, hpExp := Block82944.hpExp1065059, ht := by decide },
  { original := ⟨83173, by norm_num⟩, p := 1065073, hp := Block82944.hp1065073, r := 217880, t := 505673, hrt := by decide, hc1 := Block82944.hc11065073, hpExp := Block82944.hpExp1065073, ht := by decide },
  { original := ⟨83174, by norm_num⟩, p := 1065073, hp := Block82944.hp1065073, r := 602258, t := 399043, hrt := by decide, hc1 := Block82944.hc11065073, hpExp := Block82944.hpExp1065073, ht := by decide },
  { original := ⟨83175, by norm_num⟩, p := 1065073, hp := Block82944.hp1065073, r := 847418, t := 160357, hrt := by decide, hc1 := Block82944.hc11065073, hpExp := Block82944.hpExp1065073, ht := by decide },
  { original := ⟨83176, by norm_num⟩, p := 1065089, hp := Block82944.hp1065089, r := 263030, t := 185506, hrt := by decide, hc1 := Block82944.hc11065089, hpExp := Block82944.hpExp1065089, ht := by decide },
  { original := ⟨83177, by norm_num⟩, p := 1065091, hp := Block82944.hp1065091, r := 533002, t := 356299, hrt := by decide, hc1 := Block82944.hc11065091, hpExp := Block82944.hpExp1065091, ht := by decide },
  { original := ⟨83178, by norm_num⟩, p := 1065109, hp := Block82944.hp1065109, r := 544998, t := 299221, hrt := by decide, hc1 := Block82944.hc11065109, hpExp := Block82944.hpExp1065109, ht := by decide },
  { original := ⟨83179, by norm_num⟩, p := 1065133, hp := Block82944.hp1065133, r := 700953, t := 270400, hrt := by decide, hc1 := Block82944.hc11065133, hpExp := Block82944.hpExp1065133, ht := by decide },
  { original := ⟨83180, by norm_num⟩, p := 1065137, hp := Block82944.hp1065137, r := 479377, t := 835668, hrt := by decide, hc1 := Block82944.hc11065137, hpExp := Block82944.hpExp1065137, ht := by decide },
  { original := ⟨83181, by norm_num⟩, p := 1065137, hp := Block82944.hp1065137, r := 790715, t := 48908, hrt := by decide, hc1 := Block82944.hc11065137, hpExp := Block82944.hpExp1065137, ht := by decide },
  { original := ⟨83182, by norm_num⟩, p := 1065137, hp := Block82944.hp1065137, r := 950954, t := 180561, hrt := by decide, hc1 := Block82944.hc11065137, hpExp := Block82944.hpExp1065137, ht := by decide },
  { original := ⟨83183, by norm_num⟩, p := 1065173, hp := Block82944.hp1065173, r := 385334, t := 22649, hrt := by decide, hc1 := Block82944.hc11065173, hpExp := Block82944.hpExp1065173, ht := by decide },
  { original := ⟨83184, by norm_num⟩, p := 1065173, hp := Block82944.hp1065173, r := 760674, t := 1012378, hrt := by decide, hc1 := Block82944.hc11065173, hpExp := Block82944.hpExp1065173, ht := by decide },
  { original := ⟨83185, by norm_num⟩, p := 1065173, hp := Block82944.hp1065173, r := 776172, t := 30146, hrt := by decide, hc1 := Block82944.hc11065173, hpExp := Block82944.hpExp1065173, ht := by decide },
  { original := ⟨83186, by norm_num⟩, p := 1065217, hp := Block82944.hp1065217, r := 165750, t := 411392, hrt := by decide, hc1 := Block82944.hc11065217, hpExp := Block82944.hpExp1065217, ht := by decide },
  { original := ⟨83187, by norm_num⟩, p := 1065217, hp := Block82944.hp1065217, r := 705489, t := 315296, hrt := by decide, hc1 := Block82944.hc11065217, hpExp := Block82944.hpExp1065217, ht := by decide },
  { original := ⟨83188, by norm_num⟩, p := 1065217, hp := Block82944.hp1065217, r := 921146, t := 338529, hrt := by decide, hc1 := Block82944.hc11065217, hpExp := Block82944.hpExp1065217, ht := by decide },
  { original := ⟨83189, by norm_num⟩, p := 1065263, hp := Block82944.hp1065263, r := 126776, t := 686359, hrt := by decide, hc1 := Block82944.hc11065263, hpExp := Block82944.hpExp1065263, ht := by decide },
  { original := ⟨83190, by norm_num⟩, p := 1065263, hp := Block82944.hp1065263, r := 368525, t := 399663, hrt := by decide, hc1 := Block82944.hc11065263, hpExp := Block82944.hpExp1065263, ht := by decide },
  { original := ⟨83191, by norm_num⟩, p := 1065263, hp := Block82944.hp1065263, r := 789404, t := 1044504, hrt := by decide, hc1 := Block82944.hc11065263, hpExp := Block82944.hpExp1065263, ht := by decide },
  { original := ⟨83192, by norm_num⟩, p := 1065269, hp := Block82944.hp1065269, r := 233809, t := 829588, hrt := by decide, hc1 := Block82944.hc11065269, hpExp := Block82944.hpExp1065269, ht := by decide },
  { original := ⟨83193, by norm_num⟩, p := 1065277, hp := Block82944.hp1065277, r := 537177, t := 712749, hrt := by decide, hc1 := Block82944.hc11065277, hpExp := Block82944.hpExp1065277, ht := by decide },
  { original := ⟨83194, by norm_num⟩, p := 1065283, hp := Block82944.hp1065283, r := 796156, t := 455469, hrt := by decide, hc1 := Block82944.hc11065283, hpExp := Block82944.hpExp1065283, ht := by decide },
  { original := ⟨83195, by norm_num⟩, p := 1065307, hp := Block82944.hp1065307, r := 439137, t := 405608, hrt := by decide, hc1 := Block82944.hc11065307, hpExp := Block82944.hpExp1065307, ht := by decide },
  { original := ⟨83196, by norm_num⟩, p := 1065307, hp := Block82944.hp1065307, r := 577163, t := 637653, hrt := by decide, hc1 := Block82944.hc11065307, hpExp := Block82944.hpExp1065307, ht := by decide },
  { original := ⟨83197, by norm_num⟩, p := 1065307, hp := Block82944.hp1065307, r := 607487, t := 22046, hrt := by decide, hc1 := Block82944.hc11065307, hpExp := Block82944.hpExp1065307, ht := by decide },
  { original := ⟨83198, by norm_num⟩, p := 1065313, hp := Block82944.hp1065313, r := 129131, t := 500289, hrt := by decide, hc1 := Block82944.hc11065313, hpExp := Block82944.hpExp1065313, ht := by decide },
  { original := ⟨83199, by norm_num⟩, p := 1065313, hp := Block82944.hp1065313, r := 289994, t := 517630, hrt := by decide, hc1 := Block82944.hc11065313, hpExp := Block82944.hpExp1065313, ht := by decide },
  { original := ⟨83200, by norm_num⟩, p := 1065313, hp := Block82944.hp1065313, r := 381839, t := 47394, hrt := by decide, hc1 := Block82944.hc11065313, hpExp := Block82944.hpExp1065313, ht := by decide },
  { original := ⟨83201, by norm_num⟩, p := 1065343, hp := Block82944.hp1065343, r := 19974, t := 123423, hrt := by decide, hc1 := Block82944.hc11065343, hpExp := Block82944.hpExp1065343, ht := by decide },
  { original := ⟨83202, by norm_num⟩, p := 1065347, hp := Block82944.hp1065347, r := 659622, t := 256288, hrt := by decide, hc1 := Block82944.hc11065347, hpExp := Block82944.hpExp1065347, ht := by decide },
  { original := ⟨83203, by norm_num⟩, p := 1065391, hp := Block82944.hp1065391, r := 481291, t := 316308, hrt := by decide, hc1 := Block82944.hc11065391, hpExp := Block82944.hpExp1065391, ht := by decide },
  { original := ⟨83204, by norm_num⟩, p := 1065409, hp := Block82944.hp1065409, r := 421468, t := 451560, hrt := by decide, hc1 := Block82944.hc11065409, hpExp := Block82944.hpExp1065409, ht := by decide },
  { original := ⟨83205, by norm_num⟩, p := 1065469, hp := Block82944.hp1065469, r := 41940, t := 395428, hrt := by decide, hc1 := Block82944.hc11065469, hpExp := Block82944.hpExp1065469, ht := by decide },
  { original := ⟨83206, by norm_num⟩, p := 1065469, hp := Block82944.hp1065469, r := 665351, t := 595704, hrt := by decide, hc1 := Block82944.hc11065469, hpExp := Block82944.hpExp1065469, ht := by decide },
  { original := ⟨83207, by norm_num⟩, p := 1065469, hp := Block82944.hp1065469, r := 838010, t := 74337, hrt := by decide, hc1 := Block82944.hc11065469, hpExp := Block82944.hpExp1065469, ht := by decide },
  { original := ⟨83208, by norm_num⟩, p := 1065479, hp := Block82944.hp1065479, r := 126979, t := 278772, hrt := by decide, hc1 := Block82944.hc11065479, hpExp := Block82944.hpExp1065479, ht := by decide },
  { original := ⟨83209, by norm_num⟩, p := 1065511, hp := Block82944.hp1065511, r := 135728, t := 32277, hrt := by decide, hc1 := Block82944.hc11065511, hpExp := Block82944.hpExp1065511, ht := by decide },
  { original := ⟨83210, by norm_num⟩, p := 1065511, hp := Block82944.hp1065511, r := 226641, t := 701775, hrt := by decide, hc1 := Block82944.hc11065511, hpExp := Block82944.hpExp1065511, ht := by decide },
  { original := ⟨83211, by norm_num⟩, p := 1065511, hp := Block82944.hp1065511, r := 777709, t := 331459, hrt := by decide, hc1 := Block82944.hc11065511, hpExp := Block82944.hpExp1065511, ht := by decide },
  { original := ⟨83212, by norm_num⟩, p := 1065527, hp := Block82944.hp1065527, r := 660328, t := 926258, hrt := by decide, hc1 := Block82944.hc11065527, hpExp := Block82944.hpExp1065527, ht := by decide },
  { original := ⟨83213, by norm_num⟩, p := 1065529, hp := Block82944.hp1065529, r := 358434, t := 262020, hrt := by decide, hc1 := Block82944.hc11065529, hpExp := Block82944.hpExp1065529, ht := by decide },
  { original := ⟨83214, by norm_num⟩, p := 1065557, hp := Block82944.hp1065557, r := 115704, t := 653660, hrt := by decide, hc1 := Block82944.hc11065557, hpExp := Block82944.hpExp1065557, ht := by decide },
  { original := ⟨83215, by norm_num⟩, p := 1065557, hp := Block82944.hp1065557, r := 316018, t := 828385, hrt := by decide, hc1 := Block82944.hc11065557, hpExp := Block82944.hpExp1065557, ht := by decide },
  { original := ⟨83216, by norm_num⟩, p := 1065557, hp := Block82944.hp1065557, r := 972656, t := 649069, hrt := by decide, hc1 := Block82944.hc11065557, hpExp := Block82944.hpExp1065557, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime82944 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert82944 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert82944_original : CertSeq 82944 cert82944 := by intro i; fin_cases i <;> rfl

theorem cert82944_rawRoot (i : Fin 256) : rawEval (cert82944 i).p (cert82944 i).r = 0 := by
  exact cert_rawRoot (cert82944 i)

@[simp] theorem prime82944_absNorm (i : Fin 256) :
    (prime82944 i).asIdeal.absNorm = (cert82944 i).p := by
  simp [prime82944]

@[simp] theorem prime82944_inertiaDeg (i : Fin 256) :
    (prime82944 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime82944]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert82944_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert82944_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime82944_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime82944_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
