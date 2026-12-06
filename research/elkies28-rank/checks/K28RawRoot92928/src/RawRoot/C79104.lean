import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block79104
theorem hp1009199 : Nat.Prime 1009199 := by norm_num
theorem hc11009199 : (K28Cubic.c1 : ZMod 1009199) ≠ 0 := by decide
theorem hpExp1009199 : ¬ 1009199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009207 : Nat.Prime 1009207 := by norm_num
theorem hc11009207 : (K28Cubic.c1 : ZMod 1009207) ≠ 0 := by decide
theorem hpExp1009207 : ¬ 1009207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009237 : Nat.Prime 1009237 := by norm_num
theorem hc11009237 : (K28Cubic.c1 : ZMod 1009237) ≠ 0 := by decide
theorem hpExp1009237 : ¬ 1009237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009259 : Nat.Prime 1009259 := by norm_num
theorem hc11009259 : (K28Cubic.c1 : ZMod 1009259) ≠ 0 := by decide
theorem hpExp1009259 : ¬ 1009259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009289 : Nat.Prime 1009289 := by norm_num
theorem hc11009289 : (K28Cubic.c1 : ZMod 1009289) ≠ 0 := by decide
theorem hpExp1009289 : ¬ 1009289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009301 : Nat.Prime 1009301 := by norm_num
theorem hc11009301 : (K28Cubic.c1 : ZMod 1009301) ≠ 0 := by decide
theorem hpExp1009301 : ¬ 1009301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009303 : Nat.Prime 1009303 := by norm_num
theorem hc11009303 : (K28Cubic.c1 : ZMod 1009303) ≠ 0 := by decide
theorem hpExp1009303 : ¬ 1009303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009319 : Nat.Prime 1009319 := by norm_num
theorem hc11009319 : (K28Cubic.c1 : ZMod 1009319) ≠ 0 := by decide
theorem hpExp1009319 : ¬ 1009319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009343 : Nat.Prime 1009343 := by norm_num
theorem hc11009343 : (K28Cubic.c1 : ZMod 1009343) ≠ 0 := by decide
theorem hpExp1009343 : ¬ 1009343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009357 : Nat.Prime 1009357 := by norm_num
theorem hc11009357 : (K28Cubic.c1 : ZMod 1009357) ≠ 0 := by decide
theorem hpExp1009357 : ¬ 1009357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009361 : Nat.Prime 1009361 := by norm_num
theorem hc11009361 : (K28Cubic.c1 : ZMod 1009361) ≠ 0 := by decide
theorem hpExp1009361 : ¬ 1009361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009369 : Nat.Prime 1009369 := by norm_num
theorem hc11009369 : (K28Cubic.c1 : ZMod 1009369) ≠ 0 := by decide
theorem hpExp1009369 : ¬ 1009369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009373 : Nat.Prime 1009373 := by norm_num
theorem hc11009373 : (K28Cubic.c1 : ZMod 1009373) ≠ 0 := by decide
theorem hpExp1009373 : ¬ 1009373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009399 : Nat.Prime 1009399 := by norm_num
theorem hc11009399 : (K28Cubic.c1 : ZMod 1009399) ≠ 0 := by decide
theorem hpExp1009399 : ¬ 1009399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009417 : Nat.Prime 1009417 := by norm_num
theorem hc11009417 : (K28Cubic.c1 : ZMod 1009417) ≠ 0 := by decide
theorem hpExp1009417 : ¬ 1009417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009433 : Nat.Prime 1009433 := by norm_num
theorem hc11009433 : (K28Cubic.c1 : ZMod 1009433) ≠ 0 := by decide
theorem hpExp1009433 : ¬ 1009433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009439 : Nat.Prime 1009439 := by norm_num
theorem hc11009439 : (K28Cubic.c1 : ZMod 1009439) ≠ 0 := by decide
theorem hpExp1009439 : ¬ 1009439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009457 : Nat.Prime 1009457 := by norm_num
theorem hc11009457 : (K28Cubic.c1 : ZMod 1009457) ≠ 0 := by decide
theorem hpExp1009457 : ¬ 1009457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009483 : Nat.Prime 1009483 := by norm_num
theorem hc11009483 : (K28Cubic.c1 : ZMod 1009483) ≠ 0 := by decide
theorem hpExp1009483 : ¬ 1009483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009487 : Nat.Prime 1009487 := by norm_num
theorem hc11009487 : (K28Cubic.c1 : ZMod 1009487) ≠ 0 := by decide
theorem hpExp1009487 : ¬ 1009487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009499 : Nat.Prime 1009499 := by norm_num
theorem hc11009499 : (K28Cubic.c1 : ZMod 1009499) ≠ 0 := by decide
theorem hpExp1009499 : ¬ 1009499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009501 : Nat.Prime 1009501 := by norm_num
theorem hc11009501 : (K28Cubic.c1 : ZMod 1009501) ≠ 0 := by decide
theorem hpExp1009501 : ¬ 1009501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009531 : Nat.Prime 1009531 := by norm_num
theorem hc11009531 : (K28Cubic.c1 : ZMod 1009531) ≠ 0 := by decide
theorem hpExp1009531 : ¬ 1009531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009537 : Nat.Prime 1009537 := by norm_num
theorem hc11009537 : (K28Cubic.c1 : ZMod 1009537) ≠ 0 := by decide
theorem hpExp1009537 : ¬ 1009537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009559 : Nat.Prime 1009559 := by norm_num
theorem hc11009559 : (K28Cubic.c1 : ZMod 1009559) ≠ 0 := by decide
theorem hpExp1009559 : ¬ 1009559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009573 : Nat.Prime 1009573 := by norm_num
theorem hc11009573 : (K28Cubic.c1 : ZMod 1009573) ≠ 0 := by decide
theorem hpExp1009573 : ¬ 1009573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009609 : Nat.Prime 1009609 := by norm_num
theorem hc11009609 : (K28Cubic.c1 : ZMod 1009609) ≠ 0 := by decide
theorem hpExp1009609 : ¬ 1009609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009621 : Nat.Prime 1009621 := by norm_num
theorem hc11009621 : (K28Cubic.c1 : ZMod 1009621) ≠ 0 := by decide
theorem hpExp1009621 : ¬ 1009621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009637 : Nat.Prime 1009637 := by norm_num
theorem hc11009637 : (K28Cubic.c1 : ZMod 1009637) ≠ 0 := by decide
theorem hpExp1009637 : ¬ 1009637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009643 : Nat.Prime 1009643 := by norm_num
theorem hc11009643 : (K28Cubic.c1 : ZMod 1009643) ≠ 0 := by decide
theorem hpExp1009643 : ¬ 1009643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009649 : Nat.Prime 1009649 := by norm_num
theorem hc11009649 : (K28Cubic.c1 : ZMod 1009649) ≠ 0 := by decide
theorem hpExp1009649 : ¬ 1009649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009727 : Nat.Prime 1009727 := by norm_num
theorem hc11009727 : (K28Cubic.c1 : ZMod 1009727) ≠ 0 := by decide
theorem hpExp1009727 : ¬ 1009727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009741 : Nat.Prime 1009741 := by norm_num
theorem hc11009741 : (K28Cubic.c1 : ZMod 1009741) ≠ 0 := by decide
theorem hpExp1009741 : ¬ 1009741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009781 : Nat.Prime 1009781 := by norm_num
theorem hc11009781 : (K28Cubic.c1 : ZMod 1009781) ≠ 0 := by decide
theorem hpExp1009781 : ¬ 1009781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009807 : Nat.Prime 1009807 := by norm_num
theorem hc11009807 : (K28Cubic.c1 : ZMod 1009807) ≠ 0 := by decide
theorem hpExp1009807 : ¬ 1009807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009843 : Nat.Prime 1009843 := by norm_num
theorem hc11009843 : (K28Cubic.c1 : ZMod 1009843) ≠ 0 := by decide
theorem hpExp1009843 : ¬ 1009843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009873 : Nat.Prime 1009873 := by norm_num
theorem hc11009873 : (K28Cubic.c1 : ZMod 1009873) ≠ 0 := by decide
theorem hpExp1009873 : ¬ 1009873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009901 : Nat.Prime 1009901 := by norm_num
theorem hc11009901 : (K28Cubic.c1 : ZMod 1009901) ≠ 0 := by decide
theorem hpExp1009901 : ¬ 1009901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009909 : Nat.Prime 1009909 := by norm_num
theorem hc11009909 : (K28Cubic.c1 : ZMod 1009909) ≠ 0 := by decide
theorem hpExp1009909 : ¬ 1009909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009927 : Nat.Prime 1009927 := by norm_num
theorem hc11009927 : (K28Cubic.c1 : ZMod 1009927) ≠ 0 := by decide
theorem hpExp1009927 : ¬ 1009927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009937 : Nat.Prime 1009937 := by norm_num
theorem hc11009937 : (K28Cubic.c1 : ZMod 1009937) ≠ 0 := by decide
theorem hpExp1009937 : ¬ 1009937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009951 : Nat.Prime 1009951 := by norm_num
theorem hc11009951 : (K28Cubic.c1 : ZMod 1009951) ≠ 0 := by decide
theorem hpExp1009951 : ¬ 1009951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009963 : Nat.Prime 1009963 := by norm_num
theorem hc11009963 : (K28Cubic.c1 : ZMod 1009963) ≠ 0 := by decide
theorem hpExp1009963 : ¬ 1009963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009991 : Nat.Prime 1009991 := by norm_num
theorem hc11009991 : (K28Cubic.c1 : ZMod 1009991) ≠ 0 := by decide
theorem hpExp1009991 : ¬ 1009991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009993 : Nat.Prime 1009993 := by norm_num
theorem hc11009993 : (K28Cubic.c1 : ZMod 1009993) ≠ 0 := by decide
theorem hpExp1009993 : ¬ 1009993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009997 : Nat.Prime 1009997 := by norm_num
theorem hc11009997 : (K28Cubic.c1 : ZMod 1009997) ≠ 0 := by decide
theorem hpExp1009997 : ¬ 1009997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010033 : Nat.Prime 1010033 := by norm_num
theorem hc11010033 : (K28Cubic.c1 : ZMod 1010033) ≠ 0 := by decide
theorem hpExp1010033 : ¬ 1010033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010069 : Nat.Prime 1010069 := by norm_num
theorem hc11010069 : (K28Cubic.c1 : ZMod 1010069) ≠ 0 := by decide
theorem hpExp1010069 : ¬ 1010069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010081 : Nat.Prime 1010081 := by norm_num
theorem hc11010081 : (K28Cubic.c1 : ZMod 1010081) ≠ 0 := by decide
theorem hpExp1010081 : ¬ 1010081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010083 : Nat.Prime 1010083 := by norm_num
theorem hc11010083 : (K28Cubic.c1 : ZMod 1010083) ≠ 0 := by decide
theorem hpExp1010083 : ¬ 1010083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010129 : Nat.Prime 1010129 := by norm_num
theorem hc11010129 : (K28Cubic.c1 : ZMod 1010129) ≠ 0 := by decide
theorem hpExp1010129 : ¬ 1010129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010167 : Nat.Prime 1010167 := by norm_num
theorem hc11010167 : (K28Cubic.c1 : ZMod 1010167) ≠ 0 := by decide
theorem hpExp1010167 : ¬ 1010167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010179 : Nat.Prime 1010179 := by norm_num
theorem hc11010179 : (K28Cubic.c1 : ZMod 1010179) ≠ 0 := by decide
theorem hpExp1010179 : ¬ 1010179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010201 : Nat.Prime 1010201 := by norm_num
theorem hc11010201 : (K28Cubic.c1 : ZMod 1010201) ≠ 0 := by decide
theorem hpExp1010201 : ¬ 1010201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010203 : Nat.Prime 1010203 := by norm_num
theorem hc11010203 : (K28Cubic.c1 : ZMod 1010203) ≠ 0 := by decide
theorem hpExp1010203 : ¬ 1010203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010263 : Nat.Prime 1010263 := by norm_num
theorem hc11010263 : (K28Cubic.c1 : ZMod 1010263) ≠ 0 := by decide
theorem hpExp1010263 : ¬ 1010263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010291 : Nat.Prime 1010291 := by norm_num
theorem hc11010291 : (K28Cubic.c1 : ZMod 1010291) ≠ 0 := by decide
theorem hpExp1010291 : ¬ 1010291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010297 : Nat.Prime 1010297 := by norm_num
theorem hc11010297 : (K28Cubic.c1 : ZMod 1010297) ≠ 0 := by decide
theorem hpExp1010297 : ¬ 1010297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010329 : Nat.Prime 1010329 := by norm_num
theorem hc11010329 : (K28Cubic.c1 : ZMod 1010329) ≠ 0 := by decide
theorem hpExp1010329 : ¬ 1010329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010353 : Nat.Prime 1010353 := by norm_num
theorem hc11010353 : (K28Cubic.c1 : ZMod 1010353) ≠ 0 := by decide
theorem hpExp1010353 : ¬ 1010353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010381 : Nat.Prime 1010381 := by norm_num
theorem hc11010381 : (K28Cubic.c1 : ZMod 1010381) ≠ 0 := by decide
theorem hpExp1010381 : ¬ 1010381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010407 : Nat.Prime 1010407 := by norm_num
theorem hc11010407 : (K28Cubic.c1 : ZMod 1010407) ≠ 0 := by decide
theorem hpExp1010407 : ¬ 1010407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010419 : Nat.Prime 1010419 := by norm_num
theorem hc11010419 : (K28Cubic.c1 : ZMod 1010419) ≠ 0 := by decide
theorem hpExp1010419 : ¬ 1010419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010431 : Nat.Prime 1010431 := by norm_num
theorem hc11010431 : (K28Cubic.c1 : ZMod 1010431) ≠ 0 := by decide
theorem hpExp1010431 : ¬ 1010431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010461 : Nat.Prime 1010461 := by norm_num
theorem hc11010461 : (K28Cubic.c1 : ZMod 1010461) ≠ 0 := by decide
theorem hpExp1010461 : ¬ 1010461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010467 : Nat.Prime 1010467 := by norm_num
theorem hc11010467 : (K28Cubic.c1 : ZMod 1010467) ≠ 0 := by decide
theorem hpExp1010467 : ¬ 1010467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010473 : Nat.Prime 1010473 := by norm_num
theorem hc11010473 : (K28Cubic.c1 : ZMod 1010473) ≠ 0 := by decide
theorem hpExp1010473 : ¬ 1010473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010519 : Nat.Prime 1010519 := by norm_num
theorem hc11010519 : (K28Cubic.c1 : ZMod 1010519) ≠ 0 := by decide
theorem hpExp1010519 : ¬ 1010519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010579 : Nat.Prime 1010579 := by norm_num
theorem hc11010579 : (K28Cubic.c1 : ZMod 1010579) ≠ 0 := by decide
theorem hpExp1010579 : ¬ 1010579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010617 : Nat.Prime 1010617 := by norm_num
theorem hc11010617 : (K28Cubic.c1 : ZMod 1010617) ≠ 0 := by decide
theorem hpExp1010617 : ¬ 1010617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010623 : Nat.Prime 1010623 := by norm_num
theorem hc11010623 : (K28Cubic.c1 : ZMod 1010623) ≠ 0 := by decide
theorem hpExp1010623 : ¬ 1010623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010627 : Nat.Prime 1010627 := by norm_num
theorem hc11010627 : (K28Cubic.c1 : ZMod 1010627) ≠ 0 := by decide
theorem hpExp1010627 : ¬ 1010627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010671 : Nat.Prime 1010671 := by norm_num
theorem hc11010671 : (K28Cubic.c1 : ZMod 1010671) ≠ 0 := by decide
theorem hpExp1010671 : ¬ 1010671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010683 : Nat.Prime 1010683 := by norm_num
theorem hc11010683 : (K28Cubic.c1 : ZMod 1010683) ≠ 0 := by decide
theorem hpExp1010683 : ¬ 1010683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010687 : Nat.Prime 1010687 := by norm_num
theorem hc11010687 : (K28Cubic.c1 : ZMod 1010687) ≠ 0 := by decide
theorem hpExp1010687 : ¬ 1010687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010717 : Nat.Prime 1010717 := by norm_num
theorem hc11010717 : (K28Cubic.c1 : ZMod 1010717) ≠ 0 := by decide
theorem hpExp1010717 : ¬ 1010717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010719 : Nat.Prime 1010719 := by norm_num
theorem hc11010719 : (K28Cubic.c1 : ZMod 1010719) ≠ 0 := by decide
theorem hpExp1010719 : ¬ 1010719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010747 : Nat.Prime 1010747 := by norm_num
theorem hc11010747 : (K28Cubic.c1 : ZMod 1010747) ≠ 0 := by decide
theorem hpExp1010747 : ¬ 1010747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010753 : Nat.Prime 1010753 := by norm_num
theorem hc11010753 : (K28Cubic.c1 : ZMod 1010753) ≠ 0 := by decide
theorem hpExp1010753 : ¬ 1010753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010759 : Nat.Prime 1010759 := by norm_num
theorem hc11010759 : (K28Cubic.c1 : ZMod 1010759) ≠ 0 := by decide
theorem hpExp1010759 : ¬ 1010759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010771 : Nat.Prime 1010771 := by norm_num
theorem hc11010771 : (K28Cubic.c1 : ZMod 1010771) ≠ 0 := by decide
theorem hpExp1010771 : ¬ 1010771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010783 : Nat.Prime 1010783 := by norm_num
theorem hc11010783 : (K28Cubic.c1 : ZMod 1010783) ≠ 0 := by decide
theorem hpExp1010783 : ¬ 1010783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010797 : Nat.Prime 1010797 := by norm_num
theorem hc11010797 : (K28Cubic.c1 : ZMod 1010797) ≠ 0 := by decide
theorem hpExp1010797 : ¬ 1010797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010809 : Nat.Prime 1010809 := by norm_num
theorem hc11010809 : (K28Cubic.c1 : ZMod 1010809) ≠ 0 := by decide
theorem hpExp1010809 : ¬ 1010809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010833 : Nat.Prime 1010833 := by norm_num
theorem hc11010833 : (K28Cubic.c1 : ZMod 1010833) ≠ 0 := by decide
theorem hpExp1010833 : ¬ 1010833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010881 : Nat.Prime 1010881 := by norm_num
theorem hc11010881 : (K28Cubic.c1 : ZMod 1010881) ≠ 0 := by decide
theorem hpExp1010881 : ¬ 1010881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010897 : Nat.Prime 1010897 := by norm_num
theorem hc11010897 : (K28Cubic.c1 : ZMod 1010897) ≠ 0 := by decide
theorem hpExp1010897 : ¬ 1010897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010899 : Nat.Prime 1010899 := by norm_num
theorem hc11010899 : (K28Cubic.c1 : ZMod 1010899) ≠ 0 := by decide
theorem hpExp1010899 : ¬ 1010899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010929 : Nat.Prime 1010929 := by norm_num
theorem hc11010929 : (K28Cubic.c1 : ZMod 1010929) ≠ 0 := by decide
theorem hpExp1010929 : ¬ 1010929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1010981 : Nat.Prime 1010981 := by norm_num
theorem hc11010981 : (K28Cubic.c1 : ZMod 1010981) ≠ 0 := by decide
theorem hpExp1010981 : ¬ 1010981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1010981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011037 : Nat.Prime 1011037 := by norm_num
theorem hc11011037 : (K28Cubic.c1 : ZMod 1011037) ≠ 0 := by decide
theorem hpExp1011037 : ¬ 1011037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011067 : Nat.Prime 1011067 := by norm_num
theorem hc11011067 : (K28Cubic.c1 : ZMod 1011067) ≠ 0 := by decide
theorem hpExp1011067 : ¬ 1011067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011071 : Nat.Prime 1011071 := by norm_num
theorem hc11011071 : (K28Cubic.c1 : ZMod 1011071) ≠ 0 := by decide
theorem hpExp1011071 : ¬ 1011071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011077 : Nat.Prime 1011077 := by norm_num
theorem hc11011077 : (K28Cubic.c1 : ZMod 1011077) ≠ 0 := by decide
theorem hpExp1011077 : ¬ 1011077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011079 : Nat.Prime 1011079 := by norm_num
theorem hc11011079 : (K28Cubic.c1 : ZMod 1011079) ≠ 0 := by decide
theorem hpExp1011079 : ¬ 1011079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011091 : Nat.Prime 1011091 := by norm_num
theorem hc11011091 : (K28Cubic.c1 : ZMod 1011091) ≠ 0 := by decide
theorem hpExp1011091 : ¬ 1011091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011107 : Nat.Prime 1011107 := by norm_num
theorem hc11011107 : (K28Cubic.c1 : ZMod 1011107) ≠ 0 := by decide
theorem hpExp1011107 : ¬ 1011107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011137 : Nat.Prime 1011137 := by norm_num
theorem hc11011137 : (K28Cubic.c1 : ZMod 1011137) ≠ 0 := by decide
theorem hpExp1011137 : ¬ 1011137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011139 : Nat.Prime 1011139 := by norm_num
theorem hc11011139 : (K28Cubic.c1 : ZMod 1011139) ≠ 0 := by decide
theorem hpExp1011139 : ¬ 1011139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011163 : Nat.Prime 1011163 := by norm_num
theorem hc11011163 : (K28Cubic.c1 : ZMod 1011163) ≠ 0 := by decide
theorem hpExp1011163 : ¬ 1011163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011167 : Nat.Prime 1011167 := by norm_num
theorem hc11011167 : (K28Cubic.c1 : ZMod 1011167) ≠ 0 := by decide
theorem hpExp1011167 : ¬ 1011167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011217 : Nat.Prime 1011217 := by norm_num
theorem hc11011217 : (K28Cubic.c1 : ZMod 1011217) ≠ 0 := by decide
theorem hpExp1011217 : ¬ 1011217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011221 : Nat.Prime 1011221 := by norm_num
theorem hc11011221 : (K28Cubic.c1 : ZMod 1011221) ≠ 0 := by decide
theorem hpExp1011221 : ¬ 1011221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011229 : Nat.Prime 1011229 := by norm_num
theorem hc11011229 : (K28Cubic.c1 : ZMod 1011229) ≠ 0 := by decide
theorem hpExp1011229 : ¬ 1011229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011271 : Nat.Prime 1011271 := by norm_num
theorem hc11011271 : (K28Cubic.c1 : ZMod 1011271) ≠ 0 := by decide
theorem hpExp1011271 : ¬ 1011271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011277 : Nat.Prime 1011277 := by norm_num
theorem hc11011277 : (K28Cubic.c1 : ZMod 1011277) ≠ 0 := by decide
theorem hpExp1011277 : ¬ 1011277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011281 : Nat.Prime 1011281 := by norm_num
theorem hc11011281 : (K28Cubic.c1 : ZMod 1011281) ≠ 0 := by decide
theorem hpExp1011281 : ¬ 1011281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011289 : Nat.Prime 1011289 := by norm_num
theorem hc11011289 : (K28Cubic.c1 : ZMod 1011289) ≠ 0 := by decide
theorem hpExp1011289 : ¬ 1011289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011331 : Nat.Prime 1011331 := by norm_num
theorem hc11011331 : (K28Cubic.c1 : ZMod 1011331) ≠ 0 := by decide
theorem hpExp1011331 : ¬ 1011331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011343 : Nat.Prime 1011343 := by norm_num
theorem hc11011343 : (K28Cubic.c1 : ZMod 1011343) ≠ 0 := by decide
theorem hpExp1011343 : ¬ 1011343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011349 : Nat.Prime 1011349 := by norm_num
theorem hc11011349 : (K28Cubic.c1 : ZMod 1011349) ≠ 0 := by decide
theorem hpExp1011349 : ¬ 1011349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011371 : Nat.Prime 1011371 := by norm_num
theorem hc11011371 : (K28Cubic.c1 : ZMod 1011371) ≠ 0 := by decide
theorem hpExp1011371 : ¬ 1011371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011377 : Nat.Prime 1011377 := by norm_num
theorem hc11011377 : (K28Cubic.c1 : ZMod 1011377) ≠ 0 := by decide
theorem hpExp1011377 : ¬ 1011377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011391 : Nat.Prime 1011391 := by norm_num
theorem hc11011391 : (K28Cubic.c1 : ZMod 1011391) ≠ 0 := by decide
theorem hpExp1011391 : ¬ 1011391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011443 : Nat.Prime 1011443 := by norm_num
theorem hc11011443 : (K28Cubic.c1 : ZMod 1011443) ≠ 0 := by decide
theorem hpExp1011443 : ¬ 1011443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011509 : Nat.Prime 1011509 := by norm_num
theorem hc11011509 : (K28Cubic.c1 : ZMod 1011509) ≠ 0 := by decide
theorem hpExp1011509 : ¬ 1011509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011539 : Nat.Prime 1011539 := by norm_num
theorem hc11011539 : (K28Cubic.c1 : ZMod 1011539) ≠ 0 := by decide
theorem hpExp1011539 : ¬ 1011539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011553 : Nat.Prime 1011553 := by norm_num
theorem hc11011553 : (K28Cubic.c1 : ZMod 1011553) ≠ 0 := by decide
theorem hpExp1011553 : ¬ 1011553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011559 : Nat.Prime 1011559 := by norm_num
theorem hc11011559 : (K28Cubic.c1 : ZMod 1011559) ≠ 0 := by decide
theorem hpExp1011559 : ¬ 1011559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011583 : Nat.Prime 1011583 := by norm_num
theorem hc11011583 : (K28Cubic.c1 : ZMod 1011583) ≠ 0 := by decide
theorem hpExp1011583 : ¬ 1011583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011587 : Nat.Prime 1011587 := by norm_num
theorem hc11011587 : (K28Cubic.c1 : ZMod 1011587) ≠ 0 := by decide
theorem hpExp1011587 : ¬ 1011587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011589 : Nat.Prime 1011589 := by norm_num
theorem hc11011589 : (K28Cubic.c1 : ZMod 1011589) ≠ 0 := by decide
theorem hpExp1011589 : ¬ 1011589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011599 : Nat.Prime 1011599 := by norm_num
theorem hc11011599 : (K28Cubic.c1 : ZMod 1011599) ≠ 0 := by decide
theorem hpExp1011599 : ¬ 1011599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011601 : Nat.Prime 1011601 := by norm_num
theorem hc11011601 : (K28Cubic.c1 : ZMod 1011601) ≠ 0 := by decide
theorem hpExp1011601 : ¬ 1011601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011631 : Nat.Prime 1011631 := by norm_num
theorem hc11011631 : (K28Cubic.c1 : ZMod 1011631) ≠ 0 := by decide
theorem hpExp1011631 : ¬ 1011631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011641 : Nat.Prime 1011641 := by norm_num
theorem hc11011641 : (K28Cubic.c1 : ZMod 1011641) ≠ 0 := by decide
theorem hpExp1011641 : ¬ 1011641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011649 : Nat.Prime 1011649 := by norm_num
theorem hc11011649 : (K28Cubic.c1 : ZMod 1011649) ≠ 0 := by decide
theorem hpExp1011649 : ¬ 1011649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011697 : Nat.Prime 1011697 := by norm_num
theorem hc11011697 : (K28Cubic.c1 : ZMod 1011697) ≠ 0 := by decide
theorem hpExp1011697 : ¬ 1011697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011733 : Nat.Prime 1011733 := by norm_num
theorem hc11011733 : (K28Cubic.c1 : ZMod 1011733) ≠ 0 := by decide
theorem hpExp1011733 : ¬ 1011733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011737 : Nat.Prime 1011737 := by norm_num
theorem hc11011737 : (K28Cubic.c1 : ZMod 1011737) ≠ 0 := by decide
theorem hpExp1011737 : ¬ 1011737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011763 : Nat.Prime 1011763 := by norm_num
theorem hc11011763 : (K28Cubic.c1 : ZMod 1011763) ≠ 0 := by decide
theorem hpExp1011763 : ¬ 1011763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011779 : Nat.Prime 1011779 := by norm_num
theorem hc11011779 : (K28Cubic.c1 : ZMod 1011779) ≠ 0 := by decide
theorem hpExp1011779 : ¬ 1011779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011797 : Nat.Prime 1011797 := by norm_num
theorem hc11011797 : (K28Cubic.c1 : ZMod 1011797) ≠ 0 := by decide
theorem hpExp1011797 : ¬ 1011797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011799 : Nat.Prime 1011799 := by norm_num
theorem hc11011799 : (K28Cubic.c1 : ZMod 1011799) ≠ 0 := by decide
theorem hpExp1011799 : ¬ 1011799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011827 : Nat.Prime 1011827 := by norm_num
theorem hc11011827 : (K28Cubic.c1 : ZMod 1011827) ≠ 0 := by decide
theorem hpExp1011827 : ¬ 1011827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011889 : Nat.Prime 1011889 := by norm_num
theorem hc11011889 : (K28Cubic.c1 : ZMod 1011889) ≠ 0 := by decide
theorem hpExp1011889 : ¬ 1011889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011917 : Nat.Prime 1011917 := by norm_num
theorem hc11011917 : (K28Cubic.c1 : ZMod 1011917) ≠ 0 := by decide
theorem hpExp1011917 : ¬ 1011917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011937 : Nat.Prime 1011937 := by norm_num
theorem hc11011937 : (K28Cubic.c1 : ZMod 1011937) ≠ 0 := by decide
theorem hpExp1011937 : ¬ 1011937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011947 : Nat.Prime 1011947 := by norm_num
theorem hc11011947 : (K28Cubic.c1 : ZMod 1011947) ≠ 0 := by decide
theorem hpExp1011947 : ¬ 1011947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011961 : Nat.Prime 1011961 := by norm_num
theorem hc11011961 : (K28Cubic.c1 : ZMod 1011961) ≠ 0 := by decide
theorem hpExp1011961 : ¬ 1011961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011973 : Nat.Prime 1011973 := by norm_num
theorem hc11011973 : (K28Cubic.c1 : ZMod 1011973) ≠ 0 := by decide
theorem hpExp1011973 : ¬ 1011973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1011979 : Nat.Prime 1011979 := by norm_num
theorem hc11011979 : (K28Cubic.c1 : ZMod 1011979) ≠ 0 := by decide
theorem hpExp1011979 : ¬ 1011979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1011979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012007 : Nat.Prime 1012007 := by norm_num
theorem hc11012007 : (K28Cubic.c1 : ZMod 1012007) ≠ 0 := by decide
theorem hpExp1012007 : ¬ 1012007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012009 : Nat.Prime 1012009 := by norm_num
theorem hc11012009 : (K28Cubic.c1 : ZMod 1012009) ≠ 0 := by decide
theorem hpExp1012009 : ¬ 1012009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012031 : Nat.Prime 1012031 := by norm_num
theorem hc11012031 : (K28Cubic.c1 : ZMod 1012031) ≠ 0 := by decide
theorem hpExp1012031 : ¬ 1012031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012043 : Nat.Prime 1012043 := by norm_num
theorem hc11012043 : (K28Cubic.c1 : ZMod 1012043) ≠ 0 := by decide
theorem hpExp1012043 : ¬ 1012043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012079 : Nat.Prime 1012079 := by norm_num
theorem hc11012079 : (K28Cubic.c1 : ZMod 1012079) ≠ 0 := by decide
theorem hpExp1012079 : ¬ 1012079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012097 : Nat.Prime 1012097 := by norm_num
theorem hc11012097 : (K28Cubic.c1 : ZMod 1012097) ≠ 0 := by decide
theorem hpExp1012097 : ¬ 1012097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012183 : Nat.Prime 1012183 := by norm_num
theorem hc11012183 : (K28Cubic.c1 : ZMod 1012183) ≠ 0 := by decide
theorem hpExp1012183 : ¬ 1012183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012189 : Nat.Prime 1012189 := by norm_num
theorem hc11012189 : (K28Cubic.c1 : ZMod 1012189) ≠ 0 := by decide
theorem hpExp1012189 : ¬ 1012189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012201 : Nat.Prime 1012201 := by norm_num
theorem hc11012201 : (K28Cubic.c1 : ZMod 1012201) ≠ 0 := by decide
theorem hpExp1012201 : ¬ 1012201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012213 : Nat.Prime 1012213 := by norm_num
theorem hc11012213 : (K28Cubic.c1 : ZMod 1012213) ≠ 0 := by decide
theorem hpExp1012213 : ¬ 1012213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012229 : Nat.Prime 1012229 := by norm_num
theorem hc11012229 : (K28Cubic.c1 : ZMod 1012229) ≠ 0 := by decide
theorem hpExp1012229 : ¬ 1012229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012241 : Nat.Prime 1012241 := by norm_num
theorem hc11012241 : (K28Cubic.c1 : ZMod 1012241) ≠ 0 := by decide
theorem hpExp1012241 : ¬ 1012241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012259 : Nat.Prime 1012259 := by norm_num
theorem hc11012259 : (K28Cubic.c1 : ZMod 1012259) ≠ 0 := by decide
theorem hpExp1012259 : ¬ 1012259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012267 : Nat.Prime 1012267 := by norm_num
theorem hc11012267 : (K28Cubic.c1 : ZMod 1012267) ≠ 0 := by decide
theorem hpExp1012267 : ¬ 1012267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012289 : Nat.Prime 1012289 := by norm_num
theorem hc11012289 : (K28Cubic.c1 : ZMod 1012289) ≠ 0 := by decide
theorem hpExp1012289 : ¬ 1012289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012307 : Nat.Prime 1012307 := by norm_num
theorem hc11012307 : (K28Cubic.c1 : ZMod 1012307) ≠ 0 := by decide
theorem hpExp1012307 : ¬ 1012307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012369 : Nat.Prime 1012369 := by norm_num
theorem hc11012369 : (K28Cubic.c1 : ZMod 1012369) ≠ 0 := by decide
theorem hpExp1012369 : ¬ 1012369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012373 : Nat.Prime 1012373 := by norm_num
theorem hc11012373 : (K28Cubic.c1 : ZMod 1012373) ≠ 0 := by decide
theorem hpExp1012373 : ¬ 1012373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012399 : Nat.Prime 1012399 := by norm_num
theorem hc11012399 : (K28Cubic.c1 : ZMod 1012399) ≠ 0 := by decide
theorem hpExp1012399 : ¬ 1012399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012423 : Nat.Prime 1012423 := by norm_num
theorem hc11012423 : (K28Cubic.c1 : ZMod 1012423) ≠ 0 := by decide
theorem hpExp1012423 : ¬ 1012423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012433 : Nat.Prime 1012433 := by norm_num
theorem hc11012433 : (K28Cubic.c1 : ZMod 1012433) ≠ 0 := by decide
theorem hpExp1012433 : ¬ 1012433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012447 : Nat.Prime 1012447 := by norm_num
theorem hc11012447 : (K28Cubic.c1 : ZMod 1012447) ≠ 0 := by decide
theorem hpExp1012447 : ¬ 1012447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012481 : Nat.Prime 1012481 := by norm_num
theorem hc11012481 : (K28Cubic.c1 : ZMod 1012481) ≠ 0 := by decide
theorem hpExp1012481 : ¬ 1012481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012507 : Nat.Prime 1012507 := by norm_num
theorem hc11012507 : (K28Cubic.c1 : ZMod 1012507) ≠ 0 := by decide
theorem hpExp1012507 : ¬ 1012507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012513 : Nat.Prime 1012513 := by norm_num
theorem hc11012513 : (K28Cubic.c1 : ZMod 1012513) ≠ 0 := by decide
theorem hpExp1012513 : ¬ 1012513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012519 : Nat.Prime 1012519 := by norm_num
theorem hc11012519 : (K28Cubic.c1 : ZMod 1012519) ≠ 0 := by decide
theorem hpExp1012519 : ¬ 1012519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012523 : Nat.Prime 1012523 := by norm_num
theorem hc11012523 : (K28Cubic.c1 : ZMod 1012523) ≠ 0 := by decide
theorem hpExp1012523 : ¬ 1012523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012547 : Nat.Prime 1012547 := by norm_num
theorem hc11012547 : (K28Cubic.c1 : ZMod 1012547) ≠ 0 := by decide
theorem hpExp1012547 : ¬ 1012547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012573 : Nat.Prime 1012573 := by norm_num
theorem hc11012573 : (K28Cubic.c1 : ZMod 1012573) ≠ 0 := by decide
theorem hpExp1012573 : ¬ 1012573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012591 : Nat.Prime 1012591 := by norm_num
theorem hc11012591 : (K28Cubic.c1 : ZMod 1012591) ≠ 0 := by decide
theorem hpExp1012591 : ¬ 1012591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012597 : Nat.Prime 1012597 := by norm_num
theorem hc11012597 : (K28Cubic.c1 : ZMod 1012597) ≠ 0 := by decide
theorem hpExp1012597 : ¬ 1012597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012601 : Nat.Prime 1012601 := by norm_num
theorem hc11012601 : (K28Cubic.c1 : ZMod 1012601) ≠ 0 := by decide
theorem hpExp1012601 : ¬ 1012601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012619 : Nat.Prime 1012619 := by norm_num
theorem hc11012619 : (K28Cubic.c1 : ZMod 1012619) ≠ 0 := by decide
theorem hpExp1012619 : ¬ 1012619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012633 : Nat.Prime 1012633 := by norm_num
theorem hc11012633 : (K28Cubic.c1 : ZMod 1012633) ≠ 0 := by decide
theorem hpExp1012633 : ¬ 1012633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012657 : Nat.Prime 1012657 := by norm_num
theorem hc11012657 : (K28Cubic.c1 : ZMod 1012657) ≠ 0 := by decide
theorem hpExp1012657 : ¬ 1012657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012699 : Nat.Prime 1012699 := by norm_num
theorem hc11012699 : (K28Cubic.c1 : ZMod 1012699) ≠ 0 := by decide
theorem hpExp1012699 : ¬ 1012699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012703 : Nat.Prime 1012703 := by norm_num
theorem hc11012703 : (K28Cubic.c1 : ZMod 1012703) ≠ 0 := by decide
theorem hpExp1012703 : ¬ 1012703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012717 : Nat.Prime 1012717 := by norm_num
theorem hc11012717 : (K28Cubic.c1 : ZMod 1012717) ≠ 0 := by decide
theorem hpExp1012717 : ¬ 1012717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012721 : Nat.Prime 1012721 := by norm_num
theorem hc11012721 : (K28Cubic.c1 : ZMod 1012721) ≠ 0 := by decide
theorem hpExp1012721 : ¬ 1012721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1012733 : Nat.Prime 1012733 := by norm_num
theorem hc11012733 : (K28Cubic.c1 : ZMod 1012733) ≠ 0 := by decide
theorem hpExp1012733 : ¬ 1012733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1012733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block79104

/-- Raw-root certificates 79104 through 79359; original columns are stored explicitly. -/
def cert79104 : Fin 256 → RootCert := ![
  { original := ⟨79121, by norm_num⟩, p := 1009199, hp := Block79104.hp1009199, r := 531379, t := 98938, hrt := by decide, hc1 := Block79104.hc11009199, hpExp := Block79104.hpExp1009199, ht := by decide },
  { original := ⟨79122, by norm_num⟩, p := 1009199, hp := Block79104.hp1009199, r := 870679, t := 305035, hrt := by decide, hc1 := Block79104.hc11009199, hpExp := Block79104.hpExp1009199, ht := by decide },
  { original := ⟨79123, by norm_num⟩, p := 1009207, hp := Block79104.hp1009207, r := 82448, t := 503563, hrt := by decide, hc1 := Block79104.hc11009207, hpExp := Block79104.hpExp1009207, ht := by decide },
  { original := ⟨79124, by norm_num⟩, p := 1009237, hp := Block79104.hp1009237, r := 129368, t := 4392, hrt := by decide, hc1 := Block79104.hc11009237, hpExp := Block79104.hpExp1009237, ht := by decide },
  { original := ⟨79125, by norm_num⟩, p := 1009259, hp := Block79104.hp1009259, r := 394877, t := 369061, hrt := by decide, hc1 := Block79104.hc11009259, hpExp := Block79104.hpExp1009259, ht := by decide },
  { original := ⟨79126, by norm_num⟩, p := 1009259, hp := Block79104.hp1009259, r := 423126, t := 999285, hrt := by decide, hc1 := Block79104.hc11009259, hpExp := Block79104.hpExp1009259, ht := by decide },
  { original := ⟨79127, by norm_num⟩, p := 1009259, hp := Block79104.hp1009259, r := 816910, t := 650172, hrt := by decide, hc1 := Block79104.hc11009259, hpExp := Block79104.hpExp1009259, ht := by decide },
  { original := ⟨79128, by norm_num⟩, p := 1009289, hp := Block79104.hp1009289, r := 26506, t := 763718, hrt := by decide, hc1 := Block79104.hc11009289, hpExp := Block79104.hpExp1009289, ht := by decide },
  { original := ⟨79129, by norm_num⟩, p := 1009301, hp := Block79104.hp1009301, r := 456356, t := 699525, hrt := by decide, hc1 := Block79104.hc11009301, hpExp := Block79104.hpExp1009301, ht := by decide },
  { original := ⟨79130, by norm_num⟩, p := 1009303, hp := Block79104.hp1009303, r := 595690, t := 789225, hrt := by decide, hc1 := Block79104.hc11009303, hpExp := Block79104.hpExp1009303, ht := by decide },
  { original := ⟨79131, by norm_num⟩, p := 1009319, hp := Block79104.hp1009319, r := 228566, t := 778257, hrt := by decide, hc1 := Block79104.hc11009319, hpExp := Block79104.hpExp1009319, ht := by decide },
  { original := ⟨79132, by norm_num⟩, p := 1009319, hp := Block79104.hp1009319, r := 619946, t := 248116, hrt := by decide, hc1 := Block79104.hc11009319, hpExp := Block79104.hpExp1009319, ht := by decide },
  { original := ⟨79133, by norm_num⟩, p := 1009319, hp := Block79104.hp1009319, r := 836989, t := 992265, hrt := by decide, hc1 := Block79104.hc11009319, hpExp := Block79104.hpExp1009319, ht := by decide },
  { original := ⟨79134, by norm_num⟩, p := 1009343, hp := Block79104.hp1009343, r := 725135, t := 408637, hrt := by decide, hc1 := Block79104.hc11009343, hpExp := Block79104.hpExp1009343, ht := by decide },
  { original := ⟨79135, by norm_num⟩, p := 1009357, hp := Block79104.hp1009357, r := 193420, t := 864883, hrt := by decide, hc1 := Block79104.hc11009357, hpExp := Block79104.hpExp1009357, ht := by decide },
  { original := ⟨79136, by norm_num⟩, p := 1009361, hp := Block79104.hp1009361, r := 132358, t := 284676, hrt := by decide, hc1 := Block79104.hc11009361, hpExp := Block79104.hpExp1009361, ht := by decide },
  { original := ⟨79137, by norm_num⟩, p := 1009369, hp := Block79104.hp1009369, r := 290238, t := 138301, hrt := by decide, hc1 := Block79104.hc11009369, hpExp := Block79104.hpExp1009369, ht := by decide },
  { original := ⟨79138, by norm_num⟩, p := 1009373, hp := Block79104.hp1009373, r := 326136, t := 274928, hrt := by decide, hc1 := Block79104.hc11009373, hpExp := Block79104.hpExp1009373, ht := by decide },
  { original := ⟨79139, by norm_num⟩, p := 1009399, hp := Block79104.hp1009399, r := 79949, t := 183000, hrt := by decide, hc1 := Block79104.hc11009399, hpExp := Block79104.hpExp1009399, ht := by decide },
  { original := ⟨79140, by norm_num⟩, p := 1009417, hp := Block79104.hp1009417, r := 912852, t := 562076, hrt := by decide, hc1 := Block79104.hc11009417, hpExp := Block79104.hpExp1009417, ht := by decide },
  { original := ⟨79141, by norm_num⟩, p := 1009433, hp := Block79104.hp1009433, r := 253476, t := 424489, hrt := by decide, hc1 := Block79104.hc11009433, hpExp := Block79104.hpExp1009433, ht := by decide },
  { original := ⟨79142, by norm_num⟩, p := 1009439, hp := Block79104.hp1009439, r := 955216, t := 998420, hrt := by decide, hc1 := Block79104.hc11009439, hpExp := Block79104.hpExp1009439, ht := by decide },
  { original := ⟨79143, by norm_num⟩, p := 1009457, hp := Block79104.hp1009457, r := 657995, t := 442630, hrt := by decide, hc1 := Block79104.hc11009457, hpExp := Block79104.hpExp1009457, ht := by decide },
  { original := ⟨79144, by norm_num⟩, p := 1009483, hp := Block79104.hp1009483, r := 634524, t := 644785, hrt := by decide, hc1 := Block79104.hc11009483, hpExp := Block79104.hpExp1009483, ht := by decide },
  { original := ⟨79145, by norm_num⟩, p := 1009487, hp := Block79104.hp1009487, r := 200428, t := 396795, hrt := by decide, hc1 := Block79104.hc11009487, hpExp := Block79104.hpExp1009487, ht := by decide },
  { original := ⟨79146, by norm_num⟩, p := 1009499, hp := Block79104.hp1009499, r := 1553, t := 681773, hrt := by decide, hc1 := Block79104.hc11009499, hpExp := Block79104.hpExp1009499, ht := by decide },
  { original := ⟨79147, by norm_num⟩, p := 1009501, hp := Block79104.hp1009501, r := 292754, t := 352834, hrt := by decide, hc1 := Block79104.hc11009501, hpExp := Block79104.hpExp1009501, ht := by decide },
  { original := ⟨79148, by norm_num⟩, p := 1009531, hp := Block79104.hp1009531, r := 988051, t := 416130, hrt := by decide, hc1 := Block79104.hc11009531, hpExp := Block79104.hpExp1009531, ht := by decide },
  { original := ⟨79149, by norm_num⟩, p := 1009537, hp := Block79104.hp1009537, r := 887695, t := 613881, hrt := by decide, hc1 := Block79104.hc11009537, hpExp := Block79104.hpExp1009537, ht := by decide },
  { original := ⟨79150, by norm_num⟩, p := 1009559, hp := Block79104.hp1009559, r := 671656, t := 743501, hrt := by decide, hc1 := Block79104.hc11009559, hpExp := Block79104.hpExp1009559, ht := by decide },
  { original := ⟨79151, by norm_num⟩, p := 1009573, hp := Block79104.hp1009573, r := 742624, t := 726829, hrt := by decide, hc1 := Block79104.hc11009573, hpExp := Block79104.hpExp1009573, ht := by decide },
  { original := ⟨79152, by norm_num⟩, p := 1009609, hp := Block79104.hp1009609, r := 815022, t := 68351, hrt := by decide, hc1 := Block79104.hc11009609, hpExp := Block79104.hpExp1009609, ht := by decide },
  { original := ⟨79153, by norm_num⟩, p := 1009621, hp := Block79104.hp1009621, r := 935355, t := 259438, hrt := by decide, hc1 := Block79104.hc11009621, hpExp := Block79104.hpExp1009621, ht := by decide },
  { original := ⟨79154, by norm_num⟩, p := 1009637, hp := Block79104.hp1009637, r := 64425, t := 926691, hrt := by decide, hc1 := Block79104.hc11009637, hpExp := Block79104.hpExp1009637, ht := by decide },
  { original := ⟨79155, by norm_num⟩, p := 1009643, hp := Block79104.hp1009643, r := 243222, t := 644198, hrt := by decide, hc1 := Block79104.hc11009643, hpExp := Block79104.hpExp1009643, ht := by decide },
  { original := ⟨79156, by norm_num⟩, p := 1009649, hp := Block79104.hp1009649, r := 736540, t := 427751, hrt := by decide, hc1 := Block79104.hc11009649, hpExp := Block79104.hpExp1009649, ht := by decide },
  { original := ⟨79157, by norm_num⟩, p := 1009727, hp := Block79104.hp1009727, r := 178687, t := 587994, hrt := by decide, hc1 := Block79104.hc11009727, hpExp := Block79104.hpExp1009727, ht := by decide },
  { original := ⟨79158, by norm_num⟩, p := 1009727, hp := Block79104.hp1009727, r := 235807, t := 900412, hrt := by decide, hc1 := Block79104.hc11009727, hpExp := Block79104.hpExp1009727, ht := by decide },
  { original := ⟨79159, by norm_num⟩, p := 1009727, hp := Block79104.hp1009727, r := 856240, t := 531048, hrt := by decide, hc1 := Block79104.hc11009727, hpExp := Block79104.hpExp1009727, ht := by decide },
  { original := ⟨79160, by norm_num⟩, p := 1009741, hp := Block79104.hp1009741, r := 347452, t := 925335, hrt := by decide, hc1 := Block79104.hc11009741, hpExp := Block79104.hpExp1009741, ht := by decide },
  { original := ⟨79161, by norm_num⟩, p := 1009781, hp := Block79104.hp1009781, r := 533058, t := 825467, hrt := by decide, hc1 := Block79104.hc11009781, hpExp := Block79104.hpExp1009781, ht := by decide },
  { original := ⟨79162, by norm_num⟩, p := 1009781, hp := Block79104.hp1009781, r := 605906, t := 66224, hrt := by decide, hc1 := Block79104.hc11009781, hpExp := Block79104.hpExp1009781, ht := by decide },
  { original := ⟨79163, by norm_num⟩, p := 1009781, hp := Block79104.hp1009781, r := 948066, t := 118090, hrt := by decide, hc1 := Block79104.hc11009781, hpExp := Block79104.hpExp1009781, ht := by decide },
  { original := ⟨79164, by norm_num⟩, p := 1009807, hp := Block79104.hp1009807, r := 290447, t := 399430, hrt := by decide, hc1 := Block79104.hc11009807, hpExp := Block79104.hpExp1009807, ht := by decide },
  { original := ⟨79165, by norm_num⟩, p := 1009807, hp := Block79104.hp1009807, r := 623883, t := 479359, hrt := by decide, hc1 := Block79104.hc11009807, hpExp := Block79104.hpExp1009807, ht := by decide },
  { original := ⟨79166, by norm_num⟩, p := 1009807, hp := Block79104.hp1009807, r := 816240, t := 131018, hrt := by decide, hc1 := Block79104.hc11009807, hpExp := Block79104.hpExp1009807, ht := by decide },
  { original := ⟨79167, by norm_num⟩, p := 1009843, hp := Block79104.hp1009843, r := 490591, t := 143500, hrt := by decide, hc1 := Block79104.hc11009843, hpExp := Block79104.hpExp1009843, ht := by decide },
  { original := ⟨79168, by norm_num⟩, p := 1009873, hp := Block79104.hp1009873, r := 521269, t := 419146, hrt := by decide, hc1 := Block79104.hc11009873, hpExp := Block79104.hpExp1009873, ht := by decide },
  { original := ⟨79169, by norm_num⟩, p := 1009873, hp := Block79104.hp1009873, r := 567610, t := 955136, hrt := by decide, hc1 := Block79104.hc11009873, hpExp := Block79104.hpExp1009873, ht := by decide },
  { original := ⟨79170, by norm_num⟩, p := 1009873, hp := Block79104.hp1009873, r := 607278, t := 645464, hrt := by decide, hc1 := Block79104.hc11009873, hpExp := Block79104.hpExp1009873, ht := by decide },
  { original := ⟨79171, by norm_num⟩, p := 1009901, hp := Block79104.hp1009901, r := 679537, t := 459941, hrt := by decide, hc1 := Block79104.hc11009901, hpExp := Block79104.hpExp1009901, ht := by decide },
  { original := ⟨79172, by norm_num⟩, p := 1009909, hp := Block79104.hp1009909, r := 141144, t := 762063, hrt := by decide, hc1 := Block79104.hc11009909, hpExp := Block79104.hpExp1009909, ht := by decide },
  { original := ⟨79173, by norm_num⟩, p := 1009927, hp := Block79104.hp1009927, r := 911105, t := 390919, hrt := by decide, hc1 := Block79104.hc11009927, hpExp := Block79104.hpExp1009927, ht := by decide },
  { original := ⟨79174, by norm_num⟩, p := 1009937, hp := Block79104.hp1009937, r := 430362, t := 505831, hrt := by decide, hc1 := Block79104.hc11009937, hpExp := Block79104.hpExp1009937, ht := by decide },
  { original := ⟨79175, by norm_num⟩, p := 1009951, hp := Block79104.hp1009951, r := 890996, t := 296029, hrt := by decide, hc1 := Block79104.hc11009951, hpExp := Block79104.hpExp1009951, ht := by decide },
  { original := ⟨79176, by norm_num⟩, p := 1009963, hp := Block79104.hp1009963, r := 180359, t := 980724, hrt := by decide, hc1 := Block79104.hc11009963, hpExp := Block79104.hpExp1009963, ht := by decide },
  { original := ⟨79177, by norm_num⟩, p := 1009963, hp := Block79104.hp1009963, r := 855992, t := 286274, hrt := by decide, hc1 := Block79104.hc11009963, hpExp := Block79104.hpExp1009963, ht := by decide },
  { original := ⟨79178, by norm_num⟩, p := 1009963, hp := Block79104.hp1009963, r := 963449, t := 752928, hrt := by decide, hc1 := Block79104.hc11009963, hpExp := Block79104.hpExp1009963, ht := by decide },
  { original := ⟨79179, by norm_num⟩, p := 1009991, hp := Block79104.hp1009991, r := 998143, t := 28146, hrt := by decide, hc1 := Block79104.hc11009991, hpExp := Block79104.hpExp1009991, ht := by decide },
  { original := ⟨79180, by norm_num⟩, p := 1009993, hp := Block79104.hp1009993, r := 471634, t := 803764, hrt := by decide, hc1 := Block79104.hc11009993, hpExp := Block79104.hpExp1009993, ht := by decide },
  { original := ⟨79181, by norm_num⟩, p := 1009997, hp := Block79104.hp1009997, r := 300260, t := 983987, hrt := by decide, hc1 := Block79104.hc11009997, hpExp := Block79104.hpExp1009997, ht := by decide },
  { original := ⟨79182, by norm_num⟩, p := 1009997, hp := Block79104.hp1009997, r := 388888, t := 797080, hrt := by decide, hc1 := Block79104.hc11009997, hpExp := Block79104.hpExp1009997, ht := by decide },
  { original := ⟨79183, by norm_num⟩, p := 1009997, hp := Block79104.hp1009997, r := 988824, t := 238927, hrt := by decide, hc1 := Block79104.hc11009997, hpExp := Block79104.hpExp1009997, ht := by decide },
  { original := ⟨79184, by norm_num⟩, p := 1010033, hp := Block79104.hp1010033, r := 93792, t := 643461, hrt := by decide, hc1 := Block79104.hc11010033, hpExp := Block79104.hpExp1010033, ht := by decide },
  { original := ⟨79185, by norm_num⟩, p := 1010069, hp := Block79104.hp1010069, r := 446651, t := 722013, hrt := by decide, hc1 := Block79104.hc11010069, hpExp := Block79104.hpExp1010069, ht := by decide },
  { original := ⟨79186, by norm_num⟩, p := 1010081, hp := Block79104.hp1010081, r := 140319, t := 932873, hrt := by decide, hc1 := Block79104.hc11010081, hpExp := Block79104.hpExp1010081, ht := by decide },
  { original := ⟨79187, by norm_num⟩, p := 1010083, hp := Block79104.hp1010083, r := 32057, t := 537497, hrt := by decide, hc1 := Block79104.hc11010083, hpExp := Block79104.hpExp1010083, ht := by decide },
  { original := ⟨79188, by norm_num⟩, p := 1010083, hp := Block79104.hp1010083, r := 421836, t := 310476, hrt := by decide, hc1 := Block79104.hc11010083, hpExp := Block79104.hpExp1010083, ht := by decide },
  { original := ⟨79189, by norm_num⟩, p := 1010083, hp := Block79104.hp1010083, r := 622293, t := 162110, hrt := by decide, hc1 := Block79104.hc11010083, hpExp := Block79104.hpExp1010083, ht := by decide },
  { original := ⟨79190, by norm_num⟩, p := 1010129, hp := Block79104.hp1010129, r := 458323, t := 686937, hrt := by decide, hc1 := Block79104.hc11010129, hpExp := Block79104.hpExp1010129, ht := by decide },
  { original := ⟨79191, by norm_num⟩, p := 1010167, hp := Block79104.hp1010167, r := 125369, t := 907167, hrt := by decide, hc1 := Block79104.hc11010167, hpExp := Block79104.hpExp1010167, ht := by decide },
  { original := ⟨79192, by norm_num⟩, p := 1010167, hp := Block79104.hp1010167, r := 864144, t := 823578, hrt := by decide, hc1 := Block79104.hc11010167, hpExp := Block79104.hpExp1010167, ht := by decide },
  { original := ⟨79193, by norm_num⟩, p := 1010167, hp := Block79104.hp1010167, r := 881960, t := 289589, hrt := by decide, hc1 := Block79104.hc11010167, hpExp := Block79104.hpExp1010167, ht := by decide },
  { original := ⟨79194, by norm_num⟩, p := 1010179, hp := Block79104.hp1010179, r := 687427, t := 409539, hrt := by decide, hc1 := Block79104.hc11010179, hpExp := Block79104.hpExp1010179, ht := by decide },
  { original := ⟨79195, by norm_num⟩, p := 1010179, hp := Block79104.hp1010179, r := 905351, t := 785624, hrt := by decide, hc1 := Block79104.hc11010179, hpExp := Block79104.hpExp1010179, ht := by decide },
  { original := ⟨79196, by norm_num⟩, p := 1010179, hp := Block79104.hp1010179, r := 977607, t := 825195, hrt := by decide, hc1 := Block79104.hc11010179, hpExp := Block79104.hpExp1010179, ht := by decide },
  { original := ⟨79197, by norm_num⟩, p := 1010201, hp := Block79104.hp1010201, r := 3031, t := 383508, hrt := by decide, hc1 := Block79104.hc11010201, hpExp := Block79104.hpExp1010201, ht := by decide },
  { original := ⟨79198, by norm_num⟩, p := 1010203, hp := Block79104.hp1010203, r := 215753, t := 769485, hrt := by decide, hc1 := Block79104.hc11010203, hpExp := Block79104.hpExp1010203, ht := by decide },
  { original := ⟨79199, by norm_num⟩, p := 1010263, hp := Block79104.hp1010263, r := 620792, t := 11651, hrt := by decide, hc1 := Block79104.hc11010263, hpExp := Block79104.hpExp1010263, ht := by decide },
  { original := ⟨79200, by norm_num⟩, p := 1010291, hp := Block79104.hp1010291, r := 343515, t := 957637, hrt := by decide, hc1 := Block79104.hc11010291, hpExp := Block79104.hpExp1010291, ht := by decide },
  { original := ⟨79201, by norm_num⟩, p := 1010297, hp := Block79104.hp1010297, r := 936035, t := 752491, hrt := by decide, hc1 := Block79104.hc11010297, hpExp := Block79104.hpExp1010297, ht := by decide },
  { original := ⟨79202, by norm_num⟩, p := 1010329, hp := Block79104.hp1010329, r := 950295, t := 13622, hrt := by decide, hc1 := Block79104.hc11010329, hpExp := Block79104.hpExp1010329, ht := by decide },
  { original := ⟨79203, by norm_num⟩, p := 1010353, hp := Block79104.hp1010353, r := 795469, t := 664750, hrt := by decide, hc1 := Block79104.hc11010353, hpExp := Block79104.hpExp1010353, ht := by decide },
  { original := ⟨79204, by norm_num⟩, p := 1010381, hp := Block79104.hp1010381, r := 902273, t := 900844, hrt := by decide, hc1 := Block79104.hc11010381, hpExp := Block79104.hpExp1010381, ht := by decide },
  { original := ⟨79205, by norm_num⟩, p := 1010407, hp := Block79104.hp1010407, r := 634052, t := 324367, hrt := by decide, hc1 := Block79104.hc11010407, hpExp := Block79104.hpExp1010407, ht := by decide },
  { original := ⟨79206, by norm_num⟩, p := 1010419, hp := Block79104.hp1010419, r := 844483, t := 556992, hrt := by decide, hc1 := Block79104.hc11010419, hpExp := Block79104.hpExp1010419, ht := by decide },
  { original := ⟨79207, by norm_num⟩, p := 1010431, hp := Block79104.hp1010431, r := 67623, t := 36428, hrt := by decide, hc1 := Block79104.hc11010431, hpExp := Block79104.hpExp1010431, ht := by decide },
  { original := ⟨79208, by norm_num⟩, p := 1010461, hp := Block79104.hp1010461, r := 775785, t := 621445, hrt := by decide, hc1 := Block79104.hc11010461, hpExp := Block79104.hpExp1010461, ht := by decide },
  { original := ⟨79209, by norm_num⟩, p := 1010461, hp := Block79104.hp1010461, r := 888374, t := 411082, hrt := by decide, hc1 := Block79104.hc11010461, hpExp := Block79104.hpExp1010461, ht := by decide },
  { original := ⟨79210, by norm_num⟩, p := 1010461, hp := Block79104.hp1010461, r := 938223, t := 988395, hrt := by decide, hc1 := Block79104.hc11010461, hpExp := Block79104.hpExp1010461, ht := by decide },
  { original := ⟨79211, by norm_num⟩, p := 1010467, hp := Block79104.hp1010467, r := 175970, t := 274355, hrt := by decide, hc1 := Block79104.hc11010467, hpExp := Block79104.hpExp1010467, ht := by decide },
  { original := ⟨79212, by norm_num⟩, p := 1010467, hp := Block79104.hp1010467, r := 863264, t := 863696, hrt := by decide, hc1 := Block79104.hc11010467, hpExp := Block79104.hpExp1010467, ht := by decide },
  { original := ⟨79213, by norm_num⟩, p := 1010467, hp := Block79104.hp1010467, r := 982491, t := 882883, hrt := by decide, hc1 := Block79104.hc11010467, hpExp := Block79104.hpExp1010467, ht := by decide },
  { original := ⟨79214, by norm_num⟩, p := 1010473, hp := Block79104.hp1010473, r := 552261, t := 552788, hrt := by decide, hc1 := Block79104.hc11010473, hpExp := Block79104.hpExp1010473, ht := by decide },
  { original := ⟨79215, by norm_num⟩, p := 1010519, hp := Block79104.hp1010519, r := 248934, t := 376322, hrt := by decide, hc1 := Block79104.hc11010519, hpExp := Block79104.hpExp1010519, ht := by decide },
  { original := ⟨79216, by norm_num⟩, p := 1010519, hp := Block79104.hp1010519, r := 513859, t := 951151, hrt := by decide, hc1 := Block79104.hc11010519, hpExp := Block79104.hpExp1010519, ht := by decide },
  { original := ⟨79217, by norm_num⟩, p := 1010519, hp := Block79104.hp1010519, r := 804429, t := 693565, hrt := by decide, hc1 := Block79104.hc11010519, hpExp := Block79104.hpExp1010519, ht := by decide },
  { original := ⟨79218, by norm_num⟩, p := 1010579, hp := Block79104.hp1010579, r := 684689, t := 82437, hrt := by decide, hc1 := Block79104.hc11010579, hpExp := Block79104.hpExp1010579, ht := by decide },
  { original := ⟨79219, by norm_num⟩, p := 1010579, hp := Block79104.hp1010579, r := 706196, t := 992893, hrt := by decide, hc1 := Block79104.hc11010579, hpExp := Block79104.hpExp1010579, ht := by decide },
  { original := ⟨79220, by norm_num⟩, p := 1010579, hp := Block79104.hp1010579, r := 991209, t := 945828, hrt := by decide, hc1 := Block79104.hc11010579, hpExp := Block79104.hpExp1010579, ht := by decide },
  { original := ⟨79221, by norm_num⟩, p := 1010617, hp := Block79104.hp1010617, r := 786127, t := 262334, hrt := by decide, hc1 := Block79104.hc11010617, hpExp := Block79104.hpExp1010617, ht := by decide },
  { original := ⟨79222, by norm_num⟩, p := 1010623, hp := Block79104.hp1010623, r := 921649, t := 379074, hrt := by decide, hc1 := Block79104.hc11010623, hpExp := Block79104.hpExp1010623, ht := by decide },
  { original := ⟨79223, by norm_num⟩, p := 1010627, hp := Block79104.hp1010627, r := 457953, t := 111622, hrt := by decide, hc1 := Block79104.hc11010627, hpExp := Block79104.hpExp1010627, ht := by decide },
  { original := ⟨79224, by norm_num⟩, p := 1010671, hp := Block79104.hp1010671, r := 382902, t := 640998, hrt := by decide, hc1 := Block79104.hc11010671, hpExp := Block79104.hpExp1010671, ht := by decide },
  { original := ⟨79225, by norm_num⟩, p := 1010683, hp := Block79104.hp1010683, r := 643088, t := 652394, hrt := by decide, hc1 := Block79104.hc11010683, hpExp := Block79104.hpExp1010683, ht := by decide },
  { original := ⟨79226, by norm_num⟩, p := 1010687, hp := Block79104.hp1010687, r := 365668, t := 672245, hrt := by decide, hc1 := Block79104.hc11010687, hpExp := Block79104.hpExp1010687, ht := by decide },
  { original := ⟨79227, by norm_num⟩, p := 1010687, hp := Block79104.hp1010687, r := 478439, t := 188559, hrt := by decide, hc1 := Block79104.hc11010687, hpExp := Block79104.hpExp1010687, ht := by decide },
  { original := ⟨79228, by norm_num⟩, p := 1010687, hp := Block79104.hp1010687, r := 913378, t := 149883, hrt := by decide, hc1 := Block79104.hc11010687, hpExp := Block79104.hpExp1010687, ht := by decide },
  { original := ⟨79229, by norm_num⟩, p := 1010717, hp := Block79104.hp1010717, r := 957829, t := 524245, hrt := by decide, hc1 := Block79104.hc11010717, hpExp := Block79104.hpExp1010717, ht := by decide },
  { original := ⟨79230, by norm_num⟩, p := 1010719, hp := Block79104.hp1010719, r := 600786, t := 355478, hrt := by decide, hc1 := Block79104.hc11010719, hpExp := Block79104.hpExp1010719, ht := by decide },
  { original := ⟨79231, by norm_num⟩, p := 1010747, hp := Block79104.hp1010747, r := 561667, t := 691517, hrt := by decide, hc1 := Block79104.hc11010747, hpExp := Block79104.hpExp1010747, ht := by decide },
  { original := ⟨79232, by norm_num⟩, p := 1010753, hp := Block79104.hp1010753, r := 492776, t := 636439, hrt := by decide, hc1 := Block79104.hc11010753, hpExp := Block79104.hpExp1010753, ht := by decide },
  { original := ⟨79233, by norm_num⟩, p := 1010759, hp := Block79104.hp1010759, r := 992576, t := 190705, hrt := by decide, hc1 := Block79104.hc11010759, hpExp := Block79104.hpExp1010759, ht := by decide },
  { original := ⟨79234, by norm_num⟩, p := 1010771, hp := Block79104.hp1010771, r := 187664, t := 634889, hrt := by decide, hc1 := Block79104.hc11010771, hpExp := Block79104.hpExp1010771, ht := by decide },
  { original := ⟨79235, by norm_num⟩, p := 1010783, hp := Block79104.hp1010783, r := 120215, t := 550956, hrt := by decide, hc1 := Block79104.hc11010783, hpExp := Block79104.hpExp1010783, ht := by decide },
  { original := ⟨79236, by norm_num⟩, p := 1010797, hp := Block79104.hp1010797, r := 265767, t := 319426, hrt := by decide, hc1 := Block79104.hc11010797, hpExp := Block79104.hpExp1010797, ht := by decide },
  { original := ⟨79237, by norm_num⟩, p := 1010809, hp := Block79104.hp1010809, r := 101916, t := 509322, hrt := by decide, hc1 := Block79104.hc11010809, hpExp := Block79104.hpExp1010809, ht := by decide },
  { original := ⟨79238, by norm_num⟩, p := 1010833, hp := Block79104.hp1010833, r := 369833, t := 371667, hrt := by decide, hc1 := Block79104.hc11010833, hpExp := Block79104.hpExp1010833, ht := by decide },
  { original := ⟨79239, by norm_num⟩, p := 1010881, hp := Block79104.hp1010881, r := 770504, t := 497050, hrt := by decide, hc1 := Block79104.hc11010881, hpExp := Block79104.hpExp1010881, ht := by decide },
  { original := ⟨79240, by norm_num⟩, p := 1010897, hp := Block79104.hp1010897, r := 195959, t := 852925, hrt := by decide, hc1 := Block79104.hc11010897, hpExp := Block79104.hpExp1010897, ht := by decide },
  { original := ⟨79241, by norm_num⟩, p := 1010897, hp := Block79104.hp1010897, r := 358761, t := 781434, hrt := by decide, hc1 := Block79104.hc11010897, hpExp := Block79104.hpExp1010897, ht := by decide },
  { original := ⟨79242, by norm_num⟩, p := 1010897, hp := Block79104.hp1010897, r := 655244, t := 387435, hrt := by decide, hc1 := Block79104.hc11010897, hpExp := Block79104.hpExp1010897, ht := by decide },
  { original := ⟨79243, by norm_num⟩, p := 1010899, hp := Block79104.hp1010899, r := 87821, t := 665826, hrt := by decide, hc1 := Block79104.hc11010899, hpExp := Block79104.hpExp1010899, ht := by decide },
  { original := ⟨79244, by norm_num⟩, p := 1010899, hp := Block79104.hp1010899, r := 210634, t := 14259, hrt := by decide, hc1 := Block79104.hc11010899, hpExp := Block79104.hpExp1010899, ht := by decide },
  { original := ⟨79245, by norm_num⟩, p := 1010899, hp := Block79104.hp1010899, r := 752653, t := 330814, hrt := by decide, hc1 := Block79104.hc11010899, hpExp := Block79104.hpExp1010899, ht := by decide },
  { original := ⟨79246, by norm_num⟩, p := 1010929, hp := Block79104.hp1010929, r := 232167, t := 636540, hrt := by decide, hc1 := Block79104.hc11010929, hpExp := Block79104.hpExp1010929, ht := by decide },
  { original := ⟨79247, by norm_num⟩, p := 1010981, hp := Block79104.hp1010981, r := 92257, t := 840977, hrt := by decide, hc1 := Block79104.hc11010981, hpExp := Block79104.hpExp1010981, ht := by decide },
  { original := ⟨79248, by norm_num⟩, p := 1011037, hp := Block79104.hp1011037, r := 232630, t := 748731, hrt := by decide, hc1 := Block79104.hc11011037, hpExp := Block79104.hpExp1011037, ht := by decide },
  { original := ⟨79249, by norm_num⟩, p := 1011067, hp := Block79104.hp1011067, r := 948317, t := 858316, hrt := by decide, hc1 := Block79104.hc11011067, hpExp := Block79104.hpExp1011067, ht := by decide },
  { original := ⟨79250, by norm_num⟩, p := 1011071, hp := Block79104.hp1011071, r := 480898, t := 894158, hrt := by decide, hc1 := Block79104.hc11011071, hpExp := Block79104.hpExp1011071, ht := by decide },
  { original := ⟨79251, by norm_num⟩, p := 1011077, hp := Block79104.hp1011077, r := 73428, t := 440605, hrt := by decide, hc1 := Block79104.hc11011077, hpExp := Block79104.hpExp1011077, ht := by decide },
  { original := ⟨79252, by norm_num⟩, p := 1011079, hp := Block79104.hp1011079, r := 9500, t := 401745, hrt := by decide, hc1 := Block79104.hc11011079, hpExp := Block79104.hpExp1011079, ht := by decide },
  { original := ⟨79253, by norm_num⟩, p := 1011079, hp := Block79104.hp1011079, r := 605911, t := 441326, hrt := by decide, hc1 := Block79104.hc11011079, hpExp := Block79104.hpExp1011079, ht := by decide },
  { original := ⟨79254, by norm_num⟩, p := 1011079, hp := Block79104.hp1011079, r := 637416, t := 168008, hrt := by decide, hc1 := Block79104.hc11011079, hpExp := Block79104.hpExp1011079, ht := by decide },
  { original := ⟨79255, by norm_num⟩, p := 1011091, hp := Block79104.hp1011091, r := 471555, t := 636130, hrt := by decide, hc1 := Block79104.hc11011091, hpExp := Block79104.hpExp1011091, ht := by decide },
  { original := ⟨79256, by norm_num⟩, p := 1011107, hp := Block79104.hp1011107, r := 654661, t := 451188, hrt := by decide, hc1 := Block79104.hc11011107, hpExp := Block79104.hpExp1011107, ht := by decide },
  { original := ⟨79257, by norm_num⟩, p := 1011137, hp := Block79104.hp1011137, r := 318746, t := 22683, hrt := by decide, hc1 := Block79104.hc11011137, hpExp := Block79104.hpExp1011137, ht := by decide },
  { original := ⟨79258, by norm_num⟩, p := 1011139, hp := Block79104.hp1011139, r := 742240, t := 718742, hrt := by decide, hc1 := Block79104.hc11011139, hpExp := Block79104.hpExp1011139, ht := by decide },
  { original := ⟨79259, by norm_num⟩, p := 1011163, hp := Block79104.hp1011163, r := 903042, t := 640477, hrt := by decide, hc1 := Block79104.hc11011163, hpExp := Block79104.hpExp1011163, ht := by decide },
  { original := ⟨79260, by norm_num⟩, p := 1011167, hp := Block79104.hp1011167, r := 750557, t := 520520, hrt := by decide, hc1 := Block79104.hc11011167, hpExp := Block79104.hpExp1011167, ht := by decide },
  { original := ⟨79261, by norm_num⟩, p := 1011217, hp := Block79104.hp1011217, r := 268099, t := 374408, hrt := by decide, hc1 := Block79104.hc11011217, hpExp := Block79104.hpExp1011217, ht := by decide },
  { original := ⟨79262, by norm_num⟩, p := 1011217, hp := Block79104.hp1011217, r := 277665, t := 648739, hrt := by decide, hc1 := Block79104.hc11011217, hpExp := Block79104.hpExp1011217, ht := by decide },
  { original := ⟨79263, by norm_num⟩, p := 1011217, hp := Block79104.hp1011217, r := 741044, t := 999287, hrt := by decide, hc1 := Block79104.hc11011217, hpExp := Block79104.hpExp1011217, ht := by decide },
  { original := ⟨79264, by norm_num⟩, p := 1011221, hp := Block79104.hp1011221, r := 813782, t := 991086, hrt := by decide, hc1 := Block79104.hc11011221, hpExp := Block79104.hpExp1011221, ht := by decide },
  { original := ⟨79265, by norm_num⟩, p := 1011229, hp := Block79104.hp1011229, r := 230715, t := 780516, hrt := by decide, hc1 := Block79104.hc11011229, hpExp := Block79104.hpExp1011229, ht := by decide },
  { original := ⟨79266, by norm_num⟩, p := 1011271, hp := Block79104.hp1011271, r := 233440, t := 858221, hrt := by decide, hc1 := Block79104.hc11011271, hpExp := Block79104.hpExp1011271, ht := by decide },
  { original := ⟨79267, by norm_num⟩, p := 1011271, hp := Block79104.hp1011271, r := 571699, t := 492921, hrt := by decide, hc1 := Block79104.hc11011271, hpExp := Block79104.hpExp1011271, ht := by decide },
  { original := ⟨79268, by norm_num⟩, p := 1011271, hp := Block79104.hp1011271, r := 692929, t := 671400, hrt := by decide, hc1 := Block79104.hc11011271, hpExp := Block79104.hpExp1011271, ht := by decide },
  { original := ⟨79269, by norm_num⟩, p := 1011277, hp := Block79104.hp1011277, r := 839663, t := 401311, hrt := by decide, hc1 := Block79104.hc11011277, hpExp := Block79104.hpExp1011277, ht := by decide },
  { original := ⟨79270, by norm_num⟩, p := 1011281, hp := Block79104.hp1011281, r := 609452, t := 897688, hrt := by decide, hc1 := Block79104.hc11011281, hpExp := Block79104.hpExp1011281, ht := by decide },
  { original := ⟨79271, by norm_num⟩, p := 1011289, hp := Block79104.hp1011289, r := 3546, t := 560296, hrt := by decide, hc1 := Block79104.hc11011289, hpExp := Block79104.hpExp1011289, ht := by decide },
  { original := ⟨79272, by norm_num⟩, p := 1011289, hp := Block79104.hp1011289, r := 91059, t := 269117, hrt := by decide, hc1 := Block79104.hc11011289, hpExp := Block79104.hpExp1011289, ht := by decide },
  { original := ⟨79273, by norm_num⟩, p := 1011289, hp := Block79104.hp1011289, r := 172831, t := 181876, hrt := by decide, hc1 := Block79104.hc11011289, hpExp := Block79104.hpExp1011289, ht := by decide },
  { original := ⟨79274, by norm_num⟩, p := 1011331, hp := Block79104.hp1011331, r := 673943, t := 796176, hrt := by decide, hc1 := Block79104.hc11011331, hpExp := Block79104.hpExp1011331, ht := by decide },
  { original := ⟨79275, by norm_num⟩, p := 1011343, hp := Block79104.hp1011343, r := 437676, t := 138324, hrt := by decide, hc1 := Block79104.hc11011343, hpExp := Block79104.hpExp1011343, ht := by decide },
  { original := ⟨79276, by norm_num⟩, p := 1011349, hp := Block79104.hp1011349, r := 731686, t := 202685, hrt := by decide, hc1 := Block79104.hc11011349, hpExp := Block79104.hpExp1011349, ht := by decide },
  { original := ⟨79277, by norm_num⟩, p := 1011371, hp := Block79104.hp1011371, r := 762814, t := 411505, hrt := by decide, hc1 := Block79104.hc11011371, hpExp := Block79104.hpExp1011371, ht := by decide },
  { original := ⟨79278, by norm_num⟩, p := 1011377, hp := Block79104.hp1011377, r := 593597, t := 821142, hrt := by decide, hc1 := Block79104.hc11011377, hpExp := Block79104.hpExp1011377, ht := by decide },
  { original := ⟨79279, by norm_num⟩, p := 1011391, hp := Block79104.hp1011391, r := 1008617, t := 429431, hrt := by decide, hc1 := Block79104.hc11011391, hpExp := Block79104.hpExp1011391, ht := by decide },
  { original := ⟨79280, by norm_num⟩, p := 1011443, hp := Block79104.hp1011443, r := 346280, t := 674655, hrt := by decide, hc1 := Block79104.hc11011443, hpExp := Block79104.hpExp1011443, ht := by decide },
  { original := ⟨79281, by norm_num⟩, p := 1011509, hp := Block79104.hp1011509, r := 862147, t := 723738, hrt := by decide, hc1 := Block79104.hc11011509, hpExp := Block79104.hpExp1011509, ht := by decide },
  { original := ⟨79282, by norm_num⟩, p := 1011539, hp := Block79104.hp1011539, r := 314572, t := 636811, hrt := by decide, hc1 := Block79104.hc11011539, hpExp := Block79104.hpExp1011539, ht := by decide },
  { original := ⟨79283, by norm_num⟩, p := 1011553, hp := Block79104.hp1011553, r := 315756, t := 216891, hrt := by decide, hc1 := Block79104.hc11011553, hpExp := Block79104.hpExp1011553, ht := by decide },
  { original := ⟨79284, by norm_num⟩, p := 1011559, hp := Block79104.hp1011559, r := 972243, t := 185237, hrt := by decide, hc1 := Block79104.hc11011559, hpExp := Block79104.hpExp1011559, ht := by decide },
  { original := ⟨79285, by norm_num⟩, p := 1011583, hp := Block79104.hp1011583, r := 55225, t := 738691, hrt := by decide, hc1 := Block79104.hc11011583, hpExp := Block79104.hpExp1011583, ht := by decide },
  { original := ⟨79286, by norm_num⟩, p := 1011583, hp := Block79104.hp1011583, r := 83526, t := 212577, hrt := by decide, hc1 := Block79104.hc11011583, hpExp := Block79104.hpExp1011583, ht := by decide },
  { original := ⟨79287, by norm_num⟩, p := 1011583, hp := Block79104.hp1011583, r := 490490, t := 60315, hrt := by decide, hc1 := Block79104.hc11011583, hpExp := Block79104.hpExp1011583, ht := by decide },
  { original := ⟨79288, by norm_num⟩, p := 1011587, hp := Block79104.hp1011587, r := 515887, t := 128169, hrt := by decide, hc1 := Block79104.hc11011587, hpExp := Block79104.hpExp1011587, ht := by decide },
  { original := ⟨79289, by norm_num⟩, p := 1011589, hp := Block79104.hp1011589, r := 719224, t := 611251, hrt := by decide, hc1 := Block79104.hc11011589, hpExp := Block79104.hpExp1011589, ht := by decide },
  { original := ⟨79290, by norm_num⟩, p := 1011599, hp := Block79104.hp1011599, r := 137859, t := 179564, hrt := by decide, hc1 := Block79104.hc11011599, hpExp := Block79104.hpExp1011599, ht := by decide },
  { original := ⟨79291, by norm_num⟩, p := 1011599, hp := Block79104.hp1011599, r := 668522, t := 444283, hrt := by decide, hc1 := Block79104.hc11011599, hpExp := Block79104.hpExp1011599, ht := by decide },
  { original := ⟨79292, by norm_num⟩, p := 1011599, hp := Block79104.hp1011599, r := 801511, t := 387752, hrt := by decide, hc1 := Block79104.hc11011599, hpExp := Block79104.hpExp1011599, ht := by decide },
  { original := ⟨79293, by norm_num⟩, p := 1011601, hp := Block79104.hp1011601, r := 773995, t := 592881, hrt := by decide, hc1 := Block79104.hc11011601, hpExp := Block79104.hpExp1011601, ht := by decide },
  { original := ⟨79294, by norm_num⟩, p := 1011631, hp := Block79104.hp1011631, r := 833457, t := 287857, hrt := by decide, hc1 := Block79104.hc11011631, hpExp := Block79104.hpExp1011631, ht := by decide },
  { original := ⟨79295, by norm_num⟩, p := 1011641, hp := Block79104.hp1011641, r := 34518, t := 945151, hrt := by decide, hc1 := Block79104.hc11011641, hpExp := Block79104.hpExp1011641, ht := by decide },
  { original := ⟨79296, by norm_num⟩, p := 1011649, hp := Block79104.hp1011649, r := 657586, t := 500212, hrt := by decide, hc1 := Block79104.hc11011649, hpExp := Block79104.hpExp1011649, ht := by decide },
  { original := ⟨79297, by norm_num⟩, p := 1011697, hp := Block79104.hp1011697, r := 306155, t := 201114, hrt := by decide, hc1 := Block79104.hc11011697, hpExp := Block79104.hpExp1011697, ht := by decide },
  { original := ⟨79298, by norm_num⟩, p := 1011733, hp := Block79104.hp1011733, r := 67487, t := 586844, hrt := by decide, hc1 := Block79104.hc11011733, hpExp := Block79104.hpExp1011733, ht := by decide },
  { original := ⟨79299, by norm_num⟩, p := 1011733, hp := Block79104.hp1011733, r := 139308, t := 643645, hrt := by decide, hc1 := Block79104.hc11011733, hpExp := Block79104.hpExp1011733, ht := by decide },
  { original := ⟨79300, by norm_num⟩, p := 1011733, hp := Block79104.hp1011733, r := 519695, t := 792977, hrt := by decide, hc1 := Block79104.hc11011733, hpExp := Block79104.hpExp1011733, ht := by decide },
  { original := ⟨79301, by norm_num⟩, p := 1011737, hp := Block79104.hp1011737, r := 204375, t := 31507, hrt := by decide, hc1 := Block79104.hc11011737, hpExp := Block79104.hpExp1011737, ht := by decide },
  { original := ⟨79302, by norm_num⟩, p := 1011763, hp := Block79104.hp1011763, r := 715732, t := 423310, hrt := by decide, hc1 := Block79104.hc11011763, hpExp := Block79104.hpExp1011763, ht := by decide },
  { original := ⟨79303, by norm_num⟩, p := 1011779, hp := Block79104.hp1011779, r := 266667, t := 68535, hrt := by decide, hc1 := Block79104.hc11011779, hpExp := Block79104.hpExp1011779, ht := by decide },
  { original := ⟨79304, by norm_num⟩, p := 1011779, hp := Block79104.hp1011779, r := 599985, t := 802545, hrt := by decide, hc1 := Block79104.hc11011779, hpExp := Block79104.hpExp1011779, ht := by decide },
  { original := ⟨79305, by norm_num⟩, p := 1011779, hp := Block79104.hp1011779, r := 934674, t := 140699, hrt := by decide, hc1 := Block79104.hc11011779, hpExp := Block79104.hpExp1011779, ht := by decide },
  { original := ⟨79306, by norm_num⟩, p := 1011797, hp := Block79104.hp1011797, r := 509796, t := 634626, hrt := by decide, hc1 := Block79104.hc11011797, hpExp := Block79104.hpExp1011797, ht := by decide },
  { original := ⟨79307, by norm_num⟩, p := 1011799, hp := Block79104.hp1011799, r := 342439, t := 177137, hrt := by decide, hc1 := Block79104.hc11011799, hpExp := Block79104.hpExp1011799, ht := by decide },
  { original := ⟨79308, by norm_num⟩, p := 1011827, hp := Block79104.hp1011827, r := 511484, t := 378275, hrt := by decide, hc1 := Block79104.hc11011827, hpExp := Block79104.hpExp1011827, ht := by decide },
  { original := ⟨79309, by norm_num⟩, p := 1011889, hp := Block79104.hp1011889, r := 291887, t := 580836, hrt := by decide, hc1 := Block79104.hc11011889, hpExp := Block79104.hpExp1011889, ht := by decide },
  { original := ⟨79310, by norm_num⟩, p := 1011889, hp := Block79104.hp1011889, r := 365855, t := 486515, hrt := by decide, hc1 := Block79104.hc11011889, hpExp := Block79104.hpExp1011889, ht := by decide },
  { original := ⟨79311, by norm_num⟩, p := 1011889, hp := Block79104.hp1011889, r := 955945, t := 956427, hrt := by decide, hc1 := Block79104.hc11011889, hpExp := Block79104.hpExp1011889, ht := by decide },
  { original := ⟨79312, by norm_num⟩, p := 1011917, hp := Block79104.hp1011917, r := 829390, t := 407382, hrt := by decide, hc1 := Block79104.hc11011917, hpExp := Block79104.hpExp1011917, ht := by decide },
  { original := ⟨79313, by norm_num⟩, p := 1011937, hp := Block79104.hp1011937, r := 670926, t := 936760, hrt := by decide, hc1 := Block79104.hc11011937, hpExp := Block79104.hpExp1011937, ht := by decide },
  { original := ⟨79314, by norm_num⟩, p := 1011947, hp := Block79104.hp1011947, r := 126233, t := 92113, hrt := by decide, hc1 := Block79104.hc11011947, hpExp := Block79104.hpExp1011947, ht := by decide },
  { original := ⟨79315, by norm_num⟩, p := 1011947, hp := Block79104.hp1011947, r := 312136, t := 569032, hrt := by decide, hc1 := Block79104.hc11011947, hpExp := Block79104.hpExp1011947, ht := by decide },
  { original := ⟨79316, by norm_num⟩, p := 1011947, hp := Block79104.hp1011947, r := 962125, t := 350802, hrt := by decide, hc1 := Block79104.hc11011947, hpExp := Block79104.hpExp1011947, ht := by decide },
  { original := ⟨79317, by norm_num⟩, p := 1011961, hp := Block79104.hp1011961, r := 714747, t := 168815, hrt := by decide, hc1 := Block79104.hc11011961, hpExp := Block79104.hpExp1011961, ht := by decide },
  { original := ⟨79318, by norm_num⟩, p := 1011973, hp := Block79104.hp1011973, r := 362879, t := 915388, hrt := by decide, hc1 := Block79104.hc11011973, hpExp := Block79104.hpExp1011973, ht := by decide },
  { original := ⟨79319, by norm_num⟩, p := 1011979, hp := Block79104.hp1011979, r := 898525, t := 527435, hrt := by decide, hc1 := Block79104.hc11011979, hpExp := Block79104.hpExp1011979, ht := by decide },
  { original := ⟨79320, by norm_num⟩, p := 1012007, hp := Block79104.hp1012007, r := 843011, t := 937704, hrt := by decide, hc1 := Block79104.hc11012007, hpExp := Block79104.hpExp1012007, ht := by decide },
  { original := ⟨79321, by norm_num⟩, p := 1012009, hp := Block79104.hp1012009, r := 239265, t := 109764, hrt := by decide, hc1 := Block79104.hc11012009, hpExp := Block79104.hpExp1012009, ht := by decide },
  { original := ⟨79322, by norm_num⟩, p := 1012009, hp := Block79104.hp1012009, r := 654212, t := 271749, hrt := by decide, hc1 := Block79104.hc11012009, hpExp := Block79104.hpExp1012009, ht := by decide },
  { original := ⟨79323, by norm_num⟩, p := 1012009, hp := Block79104.hp1012009, r := 893890, t := 630496, hrt := by decide, hc1 := Block79104.hc11012009, hpExp := Block79104.hpExp1012009, ht := by decide },
  { original := ⟨79324, by norm_num⟩, p := 1012031, hp := Block79104.hp1012031, r := 360188, t := 45902, hrt := by decide, hc1 := Block79104.hc11012031, hpExp := Block79104.hpExp1012031, ht := by decide },
  { original := ⟨79325, by norm_num⟩, p := 1012043, hp := Block79104.hp1012043, r := 91209, t := 517229, hrt := by decide, hc1 := Block79104.hc11012043, hpExp := Block79104.hpExp1012043, ht := by decide },
  { original := ⟨79326, by norm_num⟩, p := 1012079, hp := Block79104.hp1012079, r := 814006, t := 85894, hrt := by decide, hc1 := Block79104.hc11012079, hpExp := Block79104.hpExp1012079, ht := by decide },
  { original := ⟨79327, by norm_num⟩, p := 1012097, hp := Block79104.hp1012097, r := 60693, t := 144296, hrt := by decide, hc1 := Block79104.hc11012097, hpExp := Block79104.hpExp1012097, ht := by decide },
  { original := ⟨79328, by norm_num⟩, p := 1012183, hp := Block79104.hp1012183, r := 508187, t := 964912, hrt := by decide, hc1 := Block79104.hc11012183, hpExp := Block79104.hpExp1012183, ht := by decide },
  { original := ⟨79329, by norm_num⟩, p := 1012189, hp := Block79104.hp1012189, r := 360847, t := 668624, hrt := by decide, hc1 := Block79104.hc11012189, hpExp := Block79104.hpExp1012189, ht := by decide },
  { original := ⟨79330, by norm_num⟩, p := 1012189, hp := Block79104.hp1012189, r := 401487, t := 911143, hrt := by decide, hc1 := Block79104.hc11012189, hpExp := Block79104.hpExp1012189, ht := by decide },
  { original := ⟨79331, by norm_num⟩, p := 1012189, hp := Block79104.hp1012189, r := 938074, t := 444611, hrt := by decide, hc1 := Block79104.hc11012189, hpExp := Block79104.hpExp1012189, ht := by decide },
  { original := ⟨79332, by norm_num⟩, p := 1012201, hp := Block79104.hp1012201, r := 812285, t := 543576, hrt := by decide, hc1 := Block79104.hc11012201, hpExp := Block79104.hpExp1012201, ht := by decide },
  { original := ⟨79333, by norm_num⟩, p := 1012213, hp := Block79104.hp1012213, r := 883725, t := 421640, hrt := by decide, hc1 := Block79104.hc11012213, hpExp := Block79104.hpExp1012213, ht := by decide },
  { original := ⟨79334, by norm_num⟩, p := 1012229, hp := Block79104.hp1012229, r := 403284, t := 860797, hrt := by decide, hc1 := Block79104.hc11012229, hpExp := Block79104.hpExp1012229, ht := by decide },
  { original := ⟨79335, by norm_num⟩, p := 1012229, hp := Block79104.hp1012229, r := 829605, t := 437594, hrt := by decide, hc1 := Block79104.hc11012229, hpExp := Block79104.hpExp1012229, ht := by decide },
  { original := ⟨79336, by norm_num⟩, p := 1012229, hp := Block79104.hp1012229, r := 995578, t := 726067, hrt := by decide, hc1 := Block79104.hc11012229, hpExp := Block79104.hpExp1012229, ht := by decide },
  { original := ⟨79337, by norm_num⟩, p := 1012241, hp := Block79104.hp1012241, r := 446969, t := 677771, hrt := by decide, hc1 := Block79104.hc11012241, hpExp := Block79104.hpExp1012241, ht := by decide },
  { original := ⟨79338, by norm_num⟩, p := 1012259, hp := Block79104.hp1012259, r := 183830, t := 271676, hrt := by decide, hc1 := Block79104.hc11012259, hpExp := Block79104.hpExp1012259, ht := by decide },
  { original := ⟨79339, by norm_num⟩, p := 1012259, hp := Block79104.hp1012259, r := 805551, t := 255738, hrt := by decide, hc1 := Block79104.hc11012259, hpExp := Block79104.hpExp1012259, ht := by decide },
  { original := ⟨79340, by norm_num⟩, p := 1012259, hp := Block79104.hp1012259, r := 956037, t := 484845, hrt := by decide, hc1 := Block79104.hc11012259, hpExp := Block79104.hpExp1012259, ht := by decide },
  { original := ⟨79341, by norm_num⟩, p := 1012267, hp := Block79104.hp1012267, r := 620490, t := 273884, hrt := by decide, hc1 := Block79104.hc11012267, hpExp := Block79104.hpExp1012267, ht := by decide },
  { original := ⟨79342, by norm_num⟩, p := 1012267, hp := Block79104.hp1012267, r := 710149, t := 39218, hrt := by decide, hc1 := Block79104.hc11012267, hpExp := Block79104.hpExp1012267, ht := by decide },
  { original := ⟨79343, by norm_num⟩, p := 1012267, hp := Block79104.hp1012267, r := 779046, t := 699165, hrt := by decide, hc1 := Block79104.hc11012267, hpExp := Block79104.hpExp1012267, ht := by decide },
  { original := ⟨79344, by norm_num⟩, p := 1012289, hp := Block79104.hp1012289, r := 539045, t := 646609, hrt := by decide, hc1 := Block79104.hc11012289, hpExp := Block79104.hpExp1012289, ht := by decide },
  { original := ⟨79345, by norm_num⟩, p := 1012307, hp := Block79104.hp1012307, r := 144671, t := 26943, hrt := by decide, hc1 := Block79104.hc11012307, hpExp := Block79104.hpExp1012307, ht := by decide },
  { original := ⟨79346, by norm_num⟩, p := 1012307, hp := Block79104.hp1012307, r := 164601, t := 440380, hrt := by decide, hc1 := Block79104.hc11012307, hpExp := Block79104.hpExp1012307, ht := by decide },
  { original := ⟨79347, by norm_num⟩, p := 1012307, hp := Block79104.hp1012307, r := 548162, t := 544984, hrt := by decide, hc1 := Block79104.hc11012307, hpExp := Block79104.hpExp1012307, ht := by decide },
  { original := ⟨79348, by norm_num⟩, p := 1012369, hp := Block79104.hp1012369, r := 71109, t := 598794, hrt := by decide, hc1 := Block79104.hc11012369, hpExp := Block79104.hpExp1012369, ht := by decide },
  { original := ⟨79349, by norm_num⟩, p := 1012369, hp := Block79104.hp1012369, r := 689387, t := 61861, hrt := by decide, hc1 := Block79104.hc11012369, hpExp := Block79104.hpExp1012369, ht := by decide },
  { original := ⟨79350, by norm_num⟩, p := 1012369, hp := Block79104.hp1012369, r := 790936, t := 351714, hrt := by decide, hc1 := Block79104.hc11012369, hpExp := Block79104.hpExp1012369, ht := by decide },
  { original := ⟨79351, by norm_num⟩, p := 1012373, hp := Block79104.hp1012373, r := 488984, t := 966283, hrt := by decide, hc1 := Block79104.hc11012373, hpExp := Block79104.hpExp1012373, ht := by decide },
  { original := ⟨79352, by norm_num⟩, p := 1012399, hp := Block79104.hp1012399, r := 199021, t := 221711, hrt := by decide, hc1 := Block79104.hc11012399, hpExp := Block79104.hpExp1012399, ht := by decide },
  { original := ⟨79353, by norm_num⟩, p := 1012423, hp := Block79104.hp1012423, r := 807860, t := 859761, hrt := by decide, hc1 := Block79104.hc11012423, hpExp := Block79104.hpExp1012423, ht := by decide },
  { original := ⟨79354, by norm_num⟩, p := 1012433, hp := Block79104.hp1012433, r := 444070, t := 957, hrt := by decide, hc1 := Block79104.hc11012433, hpExp := Block79104.hpExp1012433, ht := by decide },
  { original := ⟨79355, by norm_num⟩, p := 1012447, hp := Block79104.hp1012447, r := 480612, t := 401429, hrt := by decide, hc1 := Block79104.hc11012447, hpExp := Block79104.hpExp1012447, ht := by decide },
  { original := ⟨79356, by norm_num⟩, p := 1012481, hp := Block79104.hp1012481, r := 1002704, t := 724229, hrt := by decide, hc1 := Block79104.hc11012481, hpExp := Block79104.hpExp1012481, ht := by decide },
  { original := ⟨79357, by norm_num⟩, p := 1012507, hp := Block79104.hp1012507, r := 755500, t := 920605, hrt := by decide, hc1 := Block79104.hc11012507, hpExp := Block79104.hpExp1012507, ht := by decide },
  { original := ⟨79358, by norm_num⟩, p := 1012513, hp := Block79104.hp1012513, r := 23607, t := 293704, hrt := by decide, hc1 := Block79104.hc11012513, hpExp := Block79104.hpExp1012513, ht := by decide },
  { original := ⟨79359, by norm_num⟩, p := 1012519, hp := Block79104.hp1012519, r := 131080, t := 894287, hrt := by decide, hc1 := Block79104.hc11012519, hpExp := Block79104.hpExp1012519, ht := by decide },
  { original := ⟨79360, by norm_num⟩, p := 1012523, hp := Block79104.hp1012523, r := 506010, t := 166068, hrt := by decide, hc1 := Block79104.hc11012523, hpExp := Block79104.hpExp1012523, ht := by decide },
  { original := ⟨79361, by norm_num⟩, p := 1012547, hp := Block79104.hp1012547, r := 608841, t := 113770, hrt := by decide, hc1 := Block79104.hc11012547, hpExp := Block79104.hpExp1012547, ht := by decide },
  { original := ⟨79362, by norm_num⟩, p := 1012573, hp := Block79104.hp1012573, r := 31515, t := 910425, hrt := by decide, hc1 := Block79104.hc11012573, hpExp := Block79104.hpExp1012573, ht := by decide },
  { original := ⟨79363, by norm_num⟩, p := 1012591, hp := Block79104.hp1012591, r := 738633, t := 652735, hrt := by decide, hc1 := Block79104.hc11012591, hpExp := Block79104.hpExp1012591, ht := by decide },
  { original := ⟨79364, by norm_num⟩, p := 1012597, hp := Block79104.hp1012597, r := 378198, t := 848625, hrt := by decide, hc1 := Block79104.hc11012597, hpExp := Block79104.hpExp1012597, ht := by decide },
  { original := ⟨79365, by norm_num⟩, p := 1012601, hp := Block79104.hp1012601, r := 502724, t := 994820, hrt := by decide, hc1 := Block79104.hc11012601, hpExp := Block79104.hpExp1012601, ht := by decide },
  { original := ⟨79366, by norm_num⟩, p := 1012619, hp := Block79104.hp1012619, r := 541584, t := 992828, hrt := by decide, hc1 := Block79104.hc11012619, hpExp := Block79104.hpExp1012619, ht := by decide },
  { original := ⟨79367, by norm_num⟩, p := 1012633, hp := Block79104.hp1012633, r := 467568, t := 110294, hrt := by decide, hc1 := Block79104.hc11012633, hpExp := Block79104.hpExp1012633, ht := by decide },
  { original := ⟨79368, by norm_num⟩, p := 1012657, hp := Block79104.hp1012657, r := 890608, t := 249175, hrt := by decide, hc1 := Block79104.hc11012657, hpExp := Block79104.hpExp1012657, ht := by decide },
  { original := ⟨79369, by norm_num⟩, p := 1012699, hp := Block79104.hp1012699, r := 718152, t := 959311, hrt := by decide, hc1 := Block79104.hc11012699, hpExp := Block79104.hpExp1012699, ht := by decide },
  { original := ⟨79370, by norm_num⟩, p := 1012703, hp := Block79104.hp1012703, r := 157882, t := 719477, hrt := by decide, hc1 := Block79104.hc11012703, hpExp := Block79104.hpExp1012703, ht := by decide },
  { original := ⟨79371, by norm_num⟩, p := 1012717, hp := Block79104.hp1012717, r := 195600, t := 425686, hrt := by decide, hc1 := Block79104.hc11012717, hpExp := Block79104.hpExp1012717, ht := by decide },
  { original := ⟨79372, by norm_num⟩, p := 1012717, hp := Block79104.hp1012717, r := 231660, t := 9233, hrt := by decide, hc1 := Block79104.hc11012717, hpExp := Block79104.hpExp1012717, ht := by decide },
  { original := ⟨79373, by norm_num⟩, p := 1012717, hp := Block79104.hp1012717, r := 658676, t := 577798, hrt := by decide, hc1 := Block79104.hc11012717, hpExp := Block79104.hpExp1012717, ht := by decide },
  { original := ⟨79374, by norm_num⟩, p := 1012721, hp := Block79104.hp1012721, r := 356545, t := 674113, hrt := by decide, hc1 := Block79104.hc11012721, hpExp := Block79104.hpExp1012721, ht := by decide },
  { original := ⟨79375, by norm_num⟩, p := 1012733, hp := Block79104.hp1012733, r := 254926, t := 316060, hrt := by decide, hc1 := Block79104.hc11012733, hpExp := Block79104.hpExp1012733, ht := by decide },
  { original := ⟨79376, by norm_num⟩, p := 1012733, hp := Block79104.hp1012733, r := 535941, t := 397976, hrt := by decide, hc1 := Block79104.hc11012733, hpExp := Block79104.hpExp1012733, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime79104 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert79104 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert79104_original : CertSeq 79104 cert79104 := by intro i; fin_cases i <;> rfl

theorem cert79104_rawRoot (i : Fin 256) : rawEval (cert79104 i).p (cert79104 i).r = 0 := by
  exact cert_rawRoot (cert79104 i)

@[simp] theorem prime79104_absNorm (i : Fin 256) :
    (prime79104 i).asIdeal.absNorm = (cert79104 i).p := by
  simp [prime79104]

@[simp] theorem prime79104_inertiaDeg (i : Fin 256) :
    (prime79104 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime79104]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert79104_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert79104_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime79104_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime79104_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
