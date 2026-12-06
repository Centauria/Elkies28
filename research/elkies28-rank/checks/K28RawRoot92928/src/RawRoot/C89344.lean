import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block89344
theorem hp1152383 : Nat.Prime 1152383 := by norm_num
theorem hc11152383 : (K28Cubic.c1 : ZMod 1152383) ≠ 0 := by decide
theorem hpExp1152383 : ¬ 1152383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152397 : Nat.Prime 1152397 := by norm_num
theorem hc11152397 : (K28Cubic.c1 : ZMod 1152397) ≠ 0 := by decide
theorem hpExp1152397 : ¬ 1152397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152419 : Nat.Prime 1152419 := by norm_num
theorem hc11152419 : (K28Cubic.c1 : ZMod 1152419) ≠ 0 := by decide
theorem hpExp1152419 : ¬ 1152419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152493 : Nat.Prime 1152493 := by norm_num
theorem hc11152493 : (K28Cubic.c1 : ZMod 1152493) ≠ 0 := by decide
theorem hpExp1152493 : ¬ 1152493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152509 : Nat.Prime 1152509 := by norm_num
theorem hc11152509 : (K28Cubic.c1 : ZMod 1152509) ≠ 0 := by decide
theorem hpExp1152509 : ¬ 1152509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152523 : Nat.Prime 1152523 := by norm_num
theorem hc11152523 : (K28Cubic.c1 : ZMod 1152523) ≠ 0 := by decide
theorem hpExp1152523 : ¬ 1152523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152527 : Nat.Prime 1152527 := by norm_num
theorem hc11152527 : (K28Cubic.c1 : ZMod 1152527) ≠ 0 := by decide
theorem hpExp1152527 : ¬ 1152527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152589 : Nat.Prime 1152589 := by norm_num
theorem hc11152589 : (K28Cubic.c1 : ZMod 1152589) ≠ 0 := by decide
theorem hpExp1152589 : ¬ 1152589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152629 : Nat.Prime 1152629 := by norm_num
theorem hc11152629 : (K28Cubic.c1 : ZMod 1152629) ≠ 0 := by decide
theorem hpExp1152629 : ¬ 1152629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152631 : Nat.Prime 1152631 := by norm_num
theorem hc11152631 : (K28Cubic.c1 : ZMod 1152631) ≠ 0 := by decide
theorem hpExp1152631 : ¬ 1152631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152643 : Nat.Prime 1152643 := by norm_num
theorem hc11152643 : (K28Cubic.c1 : ZMod 1152643) ≠ 0 := by decide
theorem hpExp1152643 : ¬ 1152643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152649 : Nat.Prime 1152649 := by norm_num
theorem hc11152649 : (K28Cubic.c1 : ZMod 1152649) ≠ 0 := by decide
theorem hpExp1152649 : ¬ 1152649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152707 : Nat.Prime 1152707 := by norm_num
theorem hc11152707 : (K28Cubic.c1 : ZMod 1152707) ≠ 0 := by decide
theorem hpExp1152707 : ¬ 1152707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152751 : Nat.Prime 1152751 := by norm_num
theorem hc11152751 : (K28Cubic.c1 : ZMod 1152751) ≠ 0 := by decide
theorem hpExp1152751 : ¬ 1152751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152757 : Nat.Prime 1152757 := by norm_num
theorem hc11152757 : (K28Cubic.c1 : ZMod 1152757) ≠ 0 := by decide
theorem hpExp1152757 : ¬ 1152757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152763 : Nat.Prime 1152763 := by norm_num
theorem hc11152763 : (K28Cubic.c1 : ZMod 1152763) ≠ 0 := by decide
theorem hpExp1152763 : ¬ 1152763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152773 : Nat.Prime 1152773 := by norm_num
theorem hc11152773 : (K28Cubic.c1 : ZMod 1152773) ≠ 0 := by decide
theorem hpExp1152773 : ¬ 1152773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152793 : Nat.Prime 1152793 := by norm_num
theorem hc11152793 : (K28Cubic.c1 : ZMod 1152793) ≠ 0 := by decide
theorem hpExp1152793 : ¬ 1152793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152799 : Nat.Prime 1152799 := by norm_num
theorem hc11152799 : (K28Cubic.c1 : ZMod 1152799) ≠ 0 := by decide
theorem hpExp1152799 : ¬ 1152799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152841 : Nat.Prime 1152841 := by norm_num
theorem hc11152841 : (K28Cubic.c1 : ZMod 1152841) ≠ 0 := by decide
theorem hpExp1152841 : ¬ 1152841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152881 : Nat.Prime 1152881 := by norm_num
theorem hc11152881 : (K28Cubic.c1 : ZMod 1152881) ≠ 0 := by decide
theorem hpExp1152881 : ¬ 1152881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152887 : Nat.Prime 1152887 := by norm_num
theorem hc11152887 : (K28Cubic.c1 : ZMod 1152887) ≠ 0 := by decide
theorem hpExp1152887 : ¬ 1152887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152917 : Nat.Prime 1152917 := by norm_num
theorem hc11152917 : (K28Cubic.c1 : ZMod 1152917) ≠ 0 := by decide
theorem hpExp1152917 : ¬ 1152917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152937 : Nat.Prime 1152937 := by norm_num
theorem hc11152937 : (K28Cubic.c1 : ZMod 1152937) ≠ 0 := by decide
theorem hpExp1152937 : ¬ 1152937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152989 : Nat.Prime 1152989 := by norm_num
theorem hc11152989 : (K28Cubic.c1 : ZMod 1152989) ≠ 0 := by decide
theorem hpExp1152989 : ¬ 1152989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1152997 : Nat.Prime 1152997 := by norm_num
theorem hc11152997 : (K28Cubic.c1 : ZMod 1152997) ≠ 0 := by decide
theorem hpExp1152997 : ¬ 1152997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1152997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153063 : Nat.Prime 1153063 := by norm_num
theorem hc11153063 : (K28Cubic.c1 : ZMod 1153063) ≠ 0 := by decide
theorem hpExp1153063 : ¬ 1153063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153099 : Nat.Prime 1153099 := by norm_num
theorem hc11153099 : (K28Cubic.c1 : ZMod 1153099) ≠ 0 := by decide
theorem hpExp1153099 : ¬ 1153099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153109 : Nat.Prime 1153109 := by norm_num
theorem hc11153109 : (K28Cubic.c1 : ZMod 1153109) ≠ 0 := by decide
theorem hpExp1153109 : ¬ 1153109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153123 : Nat.Prime 1153123 := by norm_num
theorem hc11153123 : (K28Cubic.c1 : ZMod 1153123) ≠ 0 := by decide
theorem hpExp1153123 : ¬ 1153123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153147 : Nat.Prime 1153147 := by norm_num
theorem hc11153147 : (K28Cubic.c1 : ZMod 1153147) ≠ 0 := by decide
theorem hpExp1153147 : ¬ 1153147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153153 : Nat.Prime 1153153 := by norm_num
theorem hc11153153 : (K28Cubic.c1 : ZMod 1153153) ≠ 0 := by decide
theorem hpExp1153153 : ¬ 1153153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153211 : Nat.Prime 1153211 := by norm_num
theorem hc11153211 : (K28Cubic.c1 : ZMod 1153211) ≠ 0 := by decide
theorem hpExp1153211 : ¬ 1153211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153223 : Nat.Prime 1153223 := by norm_num
theorem hc11153223 : (K28Cubic.c1 : ZMod 1153223) ≠ 0 := by decide
theorem hpExp1153223 : ¬ 1153223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153237 : Nat.Prime 1153237 := by norm_num
theorem hc11153237 : (K28Cubic.c1 : ZMod 1153237) ≠ 0 := by decide
theorem hpExp1153237 : ¬ 1153237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153241 : Nat.Prime 1153241 := by norm_num
theorem hc11153241 : (K28Cubic.c1 : ZMod 1153241) ≠ 0 := by decide
theorem hpExp1153241 : ¬ 1153241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153249 : Nat.Prime 1153249 := by norm_num
theorem hc11153249 : (K28Cubic.c1 : ZMod 1153249) ≠ 0 := by decide
theorem hpExp1153249 : ¬ 1153249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153261 : Nat.Prime 1153261 := by norm_num
theorem hc11153261 : (K28Cubic.c1 : ZMod 1153261) ≠ 0 := by decide
theorem hpExp1153261 : ¬ 1153261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153267 : Nat.Prime 1153267 := by norm_num
theorem hc11153267 : (K28Cubic.c1 : ZMod 1153267) ≠ 0 := by decide
theorem hpExp1153267 : ¬ 1153267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153277 : Nat.Prime 1153277 := by norm_num
theorem hc11153277 : (K28Cubic.c1 : ZMod 1153277) ≠ 0 := by decide
theorem hpExp1153277 : ¬ 1153277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153309 : Nat.Prime 1153309 := by norm_num
theorem hc11153309 : (K28Cubic.c1 : ZMod 1153309) ≠ 0 := by decide
theorem hpExp1153309 : ¬ 1153309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153337 : Nat.Prime 1153337 := by norm_num
theorem hc11153337 : (K28Cubic.c1 : ZMod 1153337) ≠ 0 := by decide
theorem hpExp1153337 : ¬ 1153337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153343 : Nat.Prime 1153343 := by norm_num
theorem hc11153343 : (K28Cubic.c1 : ZMod 1153343) ≠ 0 := by decide
theorem hpExp1153343 : ¬ 1153343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153367 : Nat.Prime 1153367 := by norm_num
theorem hc11153367 : (K28Cubic.c1 : ZMod 1153367) ≠ 0 := by decide
theorem hpExp1153367 : ¬ 1153367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153393 : Nat.Prime 1153393 := by norm_num
theorem hc11153393 : (K28Cubic.c1 : ZMod 1153393) ≠ 0 := by decide
theorem hpExp1153393 : ¬ 1153393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153421 : Nat.Prime 1153421 := by norm_num
theorem hc11153421 : (K28Cubic.c1 : ZMod 1153421) ≠ 0 := by decide
theorem hpExp1153421 : ¬ 1153421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153429 : Nat.Prime 1153429 := by norm_num
theorem hc11153429 : (K28Cubic.c1 : ZMod 1153429) ≠ 0 := by decide
theorem hpExp1153429 : ¬ 1153429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153441 : Nat.Prime 1153441 := by norm_num
theorem hc11153441 : (K28Cubic.c1 : ZMod 1153441) ≠ 0 := by decide
theorem hpExp1153441 : ¬ 1153441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153459 : Nat.Prime 1153459 := by norm_num
theorem hc11153459 : (K28Cubic.c1 : ZMod 1153459) ≠ 0 := by decide
theorem hpExp1153459 : ¬ 1153459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153463 : Nat.Prime 1153463 := by norm_num
theorem hc11153463 : (K28Cubic.c1 : ZMod 1153463) ≠ 0 := by decide
theorem hpExp1153463 : ¬ 1153463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153483 : Nat.Prime 1153483 := by norm_num
theorem hc11153483 : (K28Cubic.c1 : ZMod 1153483) ≠ 0 := by decide
theorem hpExp1153483 : ¬ 1153483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153487 : Nat.Prime 1153487 := by norm_num
theorem hc11153487 : (K28Cubic.c1 : ZMod 1153487) ≠ 0 := by decide
theorem hpExp1153487 : ¬ 1153487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153531 : Nat.Prime 1153531 := by norm_num
theorem hc11153531 : (K28Cubic.c1 : ZMod 1153531) ≠ 0 := by decide
theorem hpExp1153531 : ¬ 1153531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153553 : Nat.Prime 1153553 := by norm_num
theorem hc11153553 : (K28Cubic.c1 : ZMod 1153553) ≠ 0 := by decide
theorem hpExp1153553 : ¬ 1153553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153573 : Nat.Prime 1153573 := by norm_num
theorem hc11153573 : (K28Cubic.c1 : ZMod 1153573) ≠ 0 := by decide
theorem hpExp1153573 : ¬ 1153573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153577 : Nat.Prime 1153577 := by norm_num
theorem hc11153577 : (K28Cubic.c1 : ZMod 1153577) ≠ 0 := by decide
theorem hpExp1153577 : ¬ 1153577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153613 : Nat.Prime 1153613 := by norm_num
theorem hc11153613 : (K28Cubic.c1 : ZMod 1153613) ≠ 0 := by decide
theorem hpExp1153613 : ¬ 1153613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153639 : Nat.Prime 1153639 := by norm_num
theorem hc11153639 : (K28Cubic.c1 : ZMod 1153639) ≠ 0 := by decide
theorem hpExp1153639 : ¬ 1153639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153643 : Nat.Prime 1153643 := by norm_num
theorem hc11153643 : (K28Cubic.c1 : ZMod 1153643) ≠ 0 := by decide
theorem hpExp1153643 : ¬ 1153643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153687 : Nat.Prime 1153687 := by norm_num
theorem hc11153687 : (K28Cubic.c1 : ZMod 1153687) ≠ 0 := by decide
theorem hpExp1153687 : ¬ 1153687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153721 : Nat.Prime 1153721 := by norm_num
theorem hc11153721 : (K28Cubic.c1 : ZMod 1153721) ≠ 0 := by decide
theorem hpExp1153721 : ¬ 1153721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153729 : Nat.Prime 1153729 := by norm_num
theorem hc11153729 : (K28Cubic.c1 : ZMod 1153729) ≠ 0 := by decide
theorem hpExp1153729 : ¬ 1153729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153759 : Nat.Prime 1153759 := by norm_num
theorem hc11153759 : (K28Cubic.c1 : ZMod 1153759) ≠ 0 := by decide
theorem hpExp1153759 : ¬ 1153759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153769 : Nat.Prime 1153769 := by norm_num
theorem hc11153769 : (K28Cubic.c1 : ZMod 1153769) ≠ 0 := by decide
theorem hpExp1153769 : ¬ 1153769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153849 : Nat.Prime 1153849 := by norm_num
theorem hc11153849 : (K28Cubic.c1 : ZMod 1153849) ≠ 0 := by decide
theorem hpExp1153849 : ¬ 1153849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153853 : Nat.Prime 1153853 := by norm_num
theorem hc11153853 : (K28Cubic.c1 : ZMod 1153853) ≠ 0 := by decide
theorem hpExp1153853 : ¬ 1153853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153871 : Nat.Prime 1153871 := by norm_num
theorem hc11153871 : (K28Cubic.c1 : ZMod 1153871) ≠ 0 := by decide
theorem hpExp1153871 : ¬ 1153871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153891 : Nat.Prime 1153891 := by norm_num
theorem hc11153891 : (K28Cubic.c1 : ZMod 1153891) ≠ 0 := by decide
theorem hpExp1153891 : ¬ 1153891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153921 : Nat.Prime 1153921 := by norm_num
theorem hc11153921 : (K28Cubic.c1 : ZMod 1153921) ≠ 0 := by decide
theorem hpExp1153921 : ¬ 1153921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153967 : Nat.Prime 1153967 := by norm_num
theorem hc11153967 : (K28Cubic.c1 : ZMod 1153967) ≠ 0 := by decide
theorem hpExp1153967 : ¬ 1153967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1153973 : Nat.Prime 1153973 := by norm_num
theorem hc11153973 : (K28Cubic.c1 : ZMod 1153973) ≠ 0 := by decide
theorem hpExp1153973 : ¬ 1153973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154029 : Nat.Prime 1154029 := by norm_num
theorem hc11154029 : (K28Cubic.c1 : ZMod 1154029) ≠ 0 := by decide
theorem hpExp1154029 : ¬ 1154029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154033 : Nat.Prime 1154033 := by norm_num
theorem hc11154033 : (K28Cubic.c1 : ZMod 1154033) ≠ 0 := by decide
theorem hpExp1154033 : ¬ 1154033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154039 : Nat.Prime 1154039 := by norm_num
theorem hc11154039 : (K28Cubic.c1 : ZMod 1154039) ≠ 0 := by decide
theorem hpExp1154039 : ¬ 1154039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154047 : Nat.Prime 1154047 := by norm_num
theorem hc11154047 : (K28Cubic.c1 : ZMod 1154047) ≠ 0 := by decide
theorem hpExp1154047 : ¬ 1154047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154051 : Nat.Prime 1154051 := by norm_num
theorem hc11154051 : (K28Cubic.c1 : ZMod 1154051) ≠ 0 := by decide
theorem hpExp1154051 : ¬ 1154051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154119 : Nat.Prime 1154119 := by norm_num
theorem hc11154119 : (K28Cubic.c1 : ZMod 1154119) ≠ 0 := by decide
theorem hpExp1154119 : ¬ 1154119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154123 : Nat.Prime 1154123 := by norm_num
theorem hc11154123 : (K28Cubic.c1 : ZMod 1154123) ≠ 0 := by decide
theorem hpExp1154123 : ¬ 1154123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154159 : Nat.Prime 1154159 := by norm_num
theorem hc11154159 : (K28Cubic.c1 : ZMod 1154159) ≠ 0 := by decide
theorem hpExp1154159 : ¬ 1154159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154173 : Nat.Prime 1154173 := by norm_num
theorem hc11154173 : (K28Cubic.c1 : ZMod 1154173) ≠ 0 := by decide
theorem hpExp1154173 : ¬ 1154173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154177 : Nat.Prime 1154177 := by norm_num
theorem hc11154177 : (K28Cubic.c1 : ZMod 1154177) ≠ 0 := by decide
theorem hpExp1154177 : ¬ 1154177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154207 : Nat.Prime 1154207 := by norm_num
theorem hc11154207 : (K28Cubic.c1 : ZMod 1154207) ≠ 0 := by decide
theorem hpExp1154207 : ¬ 1154207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154221 : Nat.Prime 1154221 := by norm_num
theorem hc11154221 : (K28Cubic.c1 : ZMod 1154221) ≠ 0 := by decide
theorem hpExp1154221 : ¬ 1154221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154227 : Nat.Prime 1154227 := by norm_num
theorem hc11154227 : (K28Cubic.c1 : ZMod 1154227) ≠ 0 := by decide
theorem hpExp1154227 : ¬ 1154227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154233 : Nat.Prime 1154233 := by norm_num
theorem hc11154233 : (K28Cubic.c1 : ZMod 1154233) ≠ 0 := by decide
theorem hpExp1154233 : ¬ 1154233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154243 : Nat.Prime 1154243 := by norm_num
theorem hc11154243 : (K28Cubic.c1 : ZMod 1154243) ≠ 0 := by decide
theorem hpExp1154243 : ¬ 1154243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154267 : Nat.Prime 1154267 := by norm_num
theorem hc11154267 : (K28Cubic.c1 : ZMod 1154267) ≠ 0 := by decide
theorem hpExp1154267 : ¬ 1154267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154297 : Nat.Prime 1154297 := by norm_num
theorem hc11154297 : (K28Cubic.c1 : ZMod 1154297) ≠ 0 := by decide
theorem hpExp1154297 : ¬ 1154297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154299 : Nat.Prime 1154299 := by norm_num
theorem hc11154299 : (K28Cubic.c1 : ZMod 1154299) ≠ 0 := by decide
theorem hpExp1154299 : ¬ 1154299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154311 : Nat.Prime 1154311 := by norm_num
theorem hc11154311 : (K28Cubic.c1 : ZMod 1154311) ≠ 0 := by decide
theorem hpExp1154311 : ¬ 1154311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154323 : Nat.Prime 1154323 := by norm_num
theorem hc11154323 : (K28Cubic.c1 : ZMod 1154323) ≠ 0 := by decide
theorem hpExp1154323 : ¬ 1154323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154339 : Nat.Prime 1154339 := by norm_num
theorem hc11154339 : (K28Cubic.c1 : ZMod 1154339) ≠ 0 := by decide
theorem hpExp1154339 : ¬ 1154339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154359 : Nat.Prime 1154359 := by norm_num
theorem hc11154359 : (K28Cubic.c1 : ZMod 1154359) ≠ 0 := by decide
theorem hpExp1154359 : ¬ 1154359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154369 : Nat.Prime 1154369 := by norm_num
theorem hc11154369 : (K28Cubic.c1 : ZMod 1154369) ≠ 0 := by decide
theorem hpExp1154369 : ¬ 1154369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154411 : Nat.Prime 1154411 := by norm_num
theorem hc11154411 : (K28Cubic.c1 : ZMod 1154411) ≠ 0 := by decide
theorem hpExp1154411 : ¬ 1154411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154431 : Nat.Prime 1154431 := by norm_num
theorem hc11154431 : (K28Cubic.c1 : ZMod 1154431) ≠ 0 := by decide
theorem hpExp1154431 : ¬ 1154431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154449 : Nat.Prime 1154449 := by norm_num
theorem hc11154449 : (K28Cubic.c1 : ZMod 1154449) ≠ 0 := by decide
theorem hpExp1154449 : ¬ 1154449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154467 : Nat.Prime 1154467 := by norm_num
theorem hc11154467 : (K28Cubic.c1 : ZMod 1154467) ≠ 0 := by decide
theorem hpExp1154467 : ¬ 1154467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154473 : Nat.Prime 1154473 := by norm_num
theorem hc11154473 : (K28Cubic.c1 : ZMod 1154473) ≠ 0 := by decide
theorem hpExp1154473 : ¬ 1154473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154509 : Nat.Prime 1154509 := by norm_num
theorem hc11154509 : (K28Cubic.c1 : ZMod 1154509) ≠ 0 := by decide
theorem hpExp1154509 : ¬ 1154509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154513 : Nat.Prime 1154513 := by norm_num
theorem hc11154513 : (K28Cubic.c1 : ZMod 1154513) ≠ 0 := by decide
theorem hpExp1154513 : ¬ 1154513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154539 : Nat.Prime 1154539 := by norm_num
theorem hc11154539 : (K28Cubic.c1 : ZMod 1154539) ≠ 0 := by decide
theorem hpExp1154539 : ¬ 1154539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154551 : Nat.Prime 1154551 := by norm_num
theorem hc11154551 : (K28Cubic.c1 : ZMod 1154551) ≠ 0 := by decide
theorem hpExp1154551 : ¬ 1154551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154561 : Nat.Prime 1154561 := by norm_num
theorem hc11154561 : (K28Cubic.c1 : ZMod 1154561) ≠ 0 := by decide
theorem hpExp1154561 : ¬ 1154561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154563 : Nat.Prime 1154563 := by norm_num
theorem hc11154563 : (K28Cubic.c1 : ZMod 1154563) ≠ 0 := by decide
theorem hpExp1154563 : ¬ 1154563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154567 : Nat.Prime 1154567 := by norm_num
theorem hc11154567 : (K28Cubic.c1 : ZMod 1154567) ≠ 0 := by decide
theorem hpExp1154567 : ¬ 1154567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154579 : Nat.Prime 1154579 := by norm_num
theorem hc11154579 : (K28Cubic.c1 : ZMod 1154579) ≠ 0 := by decide
theorem hpExp1154579 : ¬ 1154579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154581 : Nat.Prime 1154581 := by norm_num
theorem hc11154581 : (K28Cubic.c1 : ZMod 1154581) ≠ 0 := by decide
theorem hpExp1154581 : ¬ 1154581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154603 : Nat.Prime 1154603 := by norm_num
theorem hc11154603 : (K28Cubic.c1 : ZMod 1154603) ≠ 0 := by decide
theorem hpExp1154603 : ¬ 1154603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154633 : Nat.Prime 1154633 := by norm_num
theorem hc11154633 : (K28Cubic.c1 : ZMod 1154633) ≠ 0 := by decide
theorem hpExp1154633 : ¬ 1154633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154707 : Nat.Prime 1154707 := by norm_num
theorem hc11154707 : (K28Cubic.c1 : ZMod 1154707) ≠ 0 := by decide
theorem hpExp1154707 : ¬ 1154707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154723 : Nat.Prime 1154723 := by norm_num
theorem hc11154723 : (K28Cubic.c1 : ZMod 1154723) ≠ 0 := by decide
theorem hpExp1154723 : ¬ 1154723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154753 : Nat.Prime 1154753 := by norm_num
theorem hc11154753 : (K28Cubic.c1 : ZMod 1154753) ≠ 0 := by decide
theorem hpExp1154753 : ¬ 1154753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154771 : Nat.Prime 1154771 := by norm_num
theorem hc11154771 : (K28Cubic.c1 : ZMod 1154771) ≠ 0 := by decide
theorem hpExp1154771 : ¬ 1154771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154789 : Nat.Prime 1154789 := by norm_num
theorem hc11154789 : (K28Cubic.c1 : ZMod 1154789) ≠ 0 := by decide
theorem hpExp1154789 : ¬ 1154789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154821 : Nat.Prime 1154821 := by norm_num
theorem hc11154821 : (K28Cubic.c1 : ZMod 1154821) ≠ 0 := by decide
theorem hpExp1154821 : ¬ 1154821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154849 : Nat.Prime 1154849 := by norm_num
theorem hc11154849 : (K28Cubic.c1 : ZMod 1154849) ≠ 0 := by decide
theorem hpExp1154849 : ¬ 1154849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154863 : Nat.Prime 1154863 := by norm_num
theorem hc11154863 : (K28Cubic.c1 : ZMod 1154863) ≠ 0 := by decide
theorem hpExp1154863 : ¬ 1154863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154887 : Nat.Prime 1154887 := by norm_num
theorem hc11154887 : (K28Cubic.c1 : ZMod 1154887) ≠ 0 := by decide
theorem hpExp1154887 : ¬ 1154887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154893 : Nat.Prime 1154893 := by norm_num
theorem hc11154893 : (K28Cubic.c1 : ZMod 1154893) ≠ 0 := by decide
theorem hpExp1154893 : ¬ 1154893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154911 : Nat.Prime 1154911 := by norm_num
theorem hc11154911 : (K28Cubic.c1 : ZMod 1154911) ≠ 0 := by decide
theorem hpExp1154911 : ¬ 1154911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154927 : Nat.Prime 1154927 := by norm_num
theorem hc11154927 : (K28Cubic.c1 : ZMod 1154927) ≠ 0 := by decide
theorem hpExp1154927 : ¬ 1154927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154947 : Nat.Prime 1154947 := by norm_num
theorem hc11154947 : (K28Cubic.c1 : ZMod 1154947) ≠ 0 := by decide
theorem hpExp1154947 : ¬ 1154947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154969 : Nat.Prime 1154969 := by norm_num
theorem hc11154969 : (K28Cubic.c1 : ZMod 1154969) ≠ 0 := by decide
theorem hpExp1154969 : ¬ 1154969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1154971 : Nat.Prime 1154971 := by norm_num
theorem hc11154971 : (K28Cubic.c1 : ZMod 1154971) ≠ 0 := by decide
theorem hpExp1154971 : ¬ 1154971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1154971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155001 : Nat.Prime 1155001 := by norm_num
theorem hc11155001 : (K28Cubic.c1 : ZMod 1155001) ≠ 0 := by decide
theorem hpExp1155001 : ¬ 1155001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155017 : Nat.Prime 1155017 := by norm_num
theorem hc11155017 : (K28Cubic.c1 : ZMod 1155017) ≠ 0 := by decide
theorem hpExp1155017 : ¬ 1155017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155019 : Nat.Prime 1155019 := by norm_num
theorem hc11155019 : (K28Cubic.c1 : ZMod 1155019) ≠ 0 := by decide
theorem hpExp1155019 : ¬ 1155019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155053 : Nat.Prime 1155053 := by norm_num
theorem hc11155053 : (K28Cubic.c1 : ZMod 1155053) ≠ 0 := by decide
theorem hpExp1155053 : ¬ 1155053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155061 : Nat.Prime 1155061 := by norm_num
theorem hc11155061 : (K28Cubic.c1 : ZMod 1155061) ≠ 0 := by decide
theorem hpExp1155061 : ¬ 1155061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155097 : Nat.Prime 1155097 := by norm_num
theorem hc11155097 : (K28Cubic.c1 : ZMod 1155097) ≠ 0 := by decide
theorem hpExp1155097 : ¬ 1155097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155101 : Nat.Prime 1155101 := by norm_num
theorem hc11155101 : (K28Cubic.c1 : ZMod 1155101) ≠ 0 := by decide
theorem hpExp1155101 : ¬ 1155101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155107 : Nat.Prime 1155107 := by norm_num
theorem hc11155107 : (K28Cubic.c1 : ZMod 1155107) ≠ 0 := by decide
theorem hpExp1155107 : ¬ 1155107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155127 : Nat.Prime 1155127 := by norm_num
theorem hc11155127 : (K28Cubic.c1 : ZMod 1155127) ≠ 0 := by decide
theorem hpExp1155127 : ¬ 1155127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155151 : Nat.Prime 1155151 := by norm_num
theorem hc11155151 : (K28Cubic.c1 : ZMod 1155151) ≠ 0 := by decide
theorem hpExp1155151 : ¬ 1155151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155169 : Nat.Prime 1155169 := by norm_num
theorem hc11155169 : (K28Cubic.c1 : ZMod 1155169) ≠ 0 := by decide
theorem hpExp1155169 : ¬ 1155169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155179 : Nat.Prime 1155179 := by norm_num
theorem hc11155179 : (K28Cubic.c1 : ZMod 1155179) ≠ 0 := by decide
theorem hpExp1155179 : ¬ 1155179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155223 : Nat.Prime 1155223 := by norm_num
theorem hc11155223 : (K28Cubic.c1 : ZMod 1155223) ≠ 0 := by decide
theorem hpExp1155223 : ¬ 1155223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155239 : Nat.Prime 1155239 := by norm_num
theorem hc11155239 : (K28Cubic.c1 : ZMod 1155239) ≠ 0 := by decide
theorem hpExp1155239 : ¬ 1155239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155293 : Nat.Prime 1155293 := by norm_num
theorem hc11155293 : (K28Cubic.c1 : ZMod 1155293) ≠ 0 := by decide
theorem hpExp1155293 : ¬ 1155293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155311 : Nat.Prime 1155311 := by norm_num
theorem hc11155311 : (K28Cubic.c1 : ZMod 1155311) ≠ 0 := by decide
theorem hpExp1155311 : ¬ 1155311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155317 : Nat.Prime 1155317 := by norm_num
theorem hc11155317 : (K28Cubic.c1 : ZMod 1155317) ≠ 0 := by decide
theorem hpExp1155317 : ¬ 1155317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155379 : Nat.Prime 1155379 := by norm_num
theorem hc11155379 : (K28Cubic.c1 : ZMod 1155379) ≠ 0 := by decide
theorem hpExp1155379 : ¬ 1155379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155419 : Nat.Prime 1155419 := by norm_num
theorem hc11155419 : (K28Cubic.c1 : ZMod 1155419) ≠ 0 := by decide
theorem hpExp1155419 : ¬ 1155419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155431 : Nat.Prime 1155431 := by norm_num
theorem hc11155431 : (K28Cubic.c1 : ZMod 1155431) ≠ 0 := by decide
theorem hpExp1155431 : ¬ 1155431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155437 : Nat.Prime 1155437 := by norm_num
theorem hc11155437 : (K28Cubic.c1 : ZMod 1155437) ≠ 0 := by decide
theorem hpExp1155437 : ¬ 1155437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155461 : Nat.Prime 1155461 := by norm_num
theorem hc11155461 : (K28Cubic.c1 : ZMod 1155461) ≠ 0 := by decide
theorem hpExp1155461 : ¬ 1155461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155499 : Nat.Prime 1155499 := by norm_num
theorem hc11155499 : (K28Cubic.c1 : ZMod 1155499) ≠ 0 := by decide
theorem hpExp1155499 : ¬ 1155499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155527 : Nat.Prime 1155527 := by norm_num
theorem hc11155527 : (K28Cubic.c1 : ZMod 1155527) ≠ 0 := by decide
theorem hpExp1155527 : ¬ 1155527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155529 : Nat.Prime 1155529 := by norm_num
theorem hc11155529 : (K28Cubic.c1 : ZMod 1155529) ≠ 0 := by decide
theorem hpExp1155529 : ¬ 1155529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155569 : Nat.Prime 1155569 := by norm_num
theorem hc11155569 : (K28Cubic.c1 : ZMod 1155569) ≠ 0 := by decide
theorem hpExp1155569 : ¬ 1155569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155577 : Nat.Prime 1155577 := by norm_num
theorem hc11155577 : (K28Cubic.c1 : ZMod 1155577) ≠ 0 := by decide
theorem hpExp1155577 : ¬ 1155577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155601 : Nat.Prime 1155601 := by norm_num
theorem hc11155601 : (K28Cubic.c1 : ZMod 1155601) ≠ 0 := by decide
theorem hpExp1155601 : ¬ 1155601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155607 : Nat.Prime 1155607 := by norm_num
theorem hc11155607 : (K28Cubic.c1 : ZMod 1155607) ≠ 0 := by decide
theorem hpExp1155607 : ¬ 1155607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155613 : Nat.Prime 1155613 := by norm_num
theorem hc11155613 : (K28Cubic.c1 : ZMod 1155613) ≠ 0 := by decide
theorem hpExp1155613 : ¬ 1155613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155617 : Nat.Prime 1155617 := by norm_num
theorem hc11155617 : (K28Cubic.c1 : ZMod 1155617) ≠ 0 := by decide
theorem hpExp1155617 : ¬ 1155617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155629 : Nat.Prime 1155629 := by norm_num
theorem hc11155629 : (K28Cubic.c1 : ZMod 1155629) ≠ 0 := by decide
theorem hpExp1155629 : ¬ 1155629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155631 : Nat.Prime 1155631 := by norm_num
theorem hc11155631 : (K28Cubic.c1 : ZMod 1155631) ≠ 0 := by decide
theorem hpExp1155631 : ¬ 1155631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155653 : Nat.Prime 1155653 := by norm_num
theorem hc11155653 : (K28Cubic.c1 : ZMod 1155653) ≠ 0 := by decide
theorem hpExp1155653 : ¬ 1155653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155659 : Nat.Prime 1155659 := by norm_num
theorem hc11155659 : (K28Cubic.c1 : ZMod 1155659) ≠ 0 := by decide
theorem hpExp1155659 : ¬ 1155659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155697 : Nat.Prime 1155697 := by norm_num
theorem hc11155697 : (K28Cubic.c1 : ZMod 1155697) ≠ 0 := by decide
theorem hpExp1155697 : ¬ 1155697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155709 : Nat.Prime 1155709 := by norm_num
theorem hc11155709 : (K28Cubic.c1 : ZMod 1155709) ≠ 0 := by decide
theorem hpExp1155709 : ¬ 1155709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1155733 : Nat.Prime 1155733 := by norm_num
theorem hc11155733 : (K28Cubic.c1 : ZMod 1155733) ≠ 0 := by decide
theorem hpExp1155733 : ¬ 1155733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1155733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block89344

/-- Raw-root certificates 89344 through 89599; original columns are stored explicitly. -/
def cert89344 : Fin 256 → RootCert := ![
  { original := ⟨89361, by norm_num⟩, p := 1152383, hp := Block89344.hp1152383, r := 643856, t := 443311, hrt := by decide, hc1 := Block89344.hc11152383, hpExp := Block89344.hpExp1152383, ht := by decide },
  { original := ⟨89362, by norm_num⟩, p := 1152397, hp := Block89344.hp1152397, r := 725689, t := 847569, hrt := by decide, hc1 := Block89344.hc11152397, hpExp := Block89344.hpExp1152397, ht := by decide },
  { original := ⟨89363, by norm_num⟩, p := 1152419, hp := Block89344.hp1152419, r := 1103550, t := 994629, hrt := by decide, hc1 := Block89344.hc11152419, hpExp := Block89344.hpExp1152419, ht := by decide },
  { original := ⟨89364, by norm_num⟩, p := 1152493, hp := Block89344.hp1152493, r := 502635, t := 767356, hrt := by decide, hc1 := Block89344.hc11152493, hpExp := Block89344.hpExp1152493, ht := by decide },
  { original := ⟨89365, by norm_num⟩, p := 1152509, hp := Block89344.hp1152509, r := 491396, t := 420511, hrt := by decide, hc1 := Block89344.hc11152509, hpExp := Block89344.hpExp1152509, ht := by decide },
  { original := ⟨89366, by norm_num⟩, p := 1152509, hp := Block89344.hp1152509, r := 944016, t := 252666, hrt := by decide, hc1 := Block89344.hc11152509, hpExp := Block89344.hpExp1152509, ht := by decide },
  { original := ⟨89367, by norm_num⟩, p := 1152509, hp := Block89344.hp1152509, r := 1027598, t := 479332, hrt := by decide, hc1 := Block89344.hc11152509, hpExp := Block89344.hpExp1152509, ht := by decide },
  { original := ⟨89368, by norm_num⟩, p := 1152523, hp := Block89344.hp1152523, r := 318472, t := 1077356, hrt := by decide, hc1 := Block89344.hc11152523, hpExp := Block89344.hpExp1152523, ht := by decide },
  { original := ⟨89369, by norm_num⟩, p := 1152523, hp := Block89344.hp1152523, r := 794955, t := 551903, hrt := by decide, hc1 := Block89344.hc11152523, hpExp := Block89344.hpExp1152523, ht := by decide },
  { original := ⟨89370, by norm_num⟩, p := 1152523, hp := Block89344.hp1152523, r := 980391, t := 675787, hrt := by decide, hc1 := Block89344.hc11152523, hpExp := Block89344.hpExp1152523, ht := by decide },
  { original := ⟨89371, by norm_num⟩, p := 1152527, hp := Block89344.hp1152527, r := 344945, t := 413834, hrt := by decide, hc1 := Block89344.hc11152527, hpExp := Block89344.hpExp1152527, ht := by decide },
  { original := ⟨89372, by norm_num⟩, p := 1152589, hp := Block89344.hp1152589, r := 330947, t := 16751, hrt := by decide, hc1 := Block89344.hc11152589, hpExp := Block89344.hpExp1152589, ht := by decide },
  { original := ⟨89373, by norm_num⟩, p := 1152629, hp := Block89344.hp1152629, r := 921553, t := 757044, hrt := by decide, hc1 := Block89344.hc11152629, hpExp := Block89344.hpExp1152629, ht := by decide },
  { original := ⟨89374, by norm_num⟩, p := 1152631, hp := Block89344.hp1152631, r := 459421, t := 745571, hrt := by decide, hc1 := Block89344.hc11152631, hpExp := Block89344.hpExp1152631, ht := by decide },
  { original := ⟨89375, by norm_num⟩, p := 1152643, hp := Block89344.hp1152643, r := 613837, t := 936840, hrt := by decide, hc1 := Block89344.hc11152643, hpExp := Block89344.hpExp1152643, ht := by decide },
  { original := ⟨89376, by norm_num⟩, p := 1152649, hp := Block89344.hp1152649, r := 106371, t := 332648, hrt := by decide, hc1 := Block89344.hc11152649, hpExp := Block89344.hpExp1152649, ht := by decide },
  { original := ⟨89377, by norm_num⟩, p := 1152707, hp := Block89344.hp1152707, r := 270459, t := 154931, hrt := by decide, hc1 := Block89344.hc11152707, hpExp := Block89344.hpExp1152707, ht := by decide },
  { original := ⟨89378, by norm_num⟩, p := 1152751, hp := Block89344.hp1152751, r := 683523, t := 890265, hrt := by decide, hc1 := Block89344.hc11152751, hpExp := Block89344.hpExp1152751, ht := by decide },
  { original := ⟨89379, by norm_num⟩, p := 1152757, hp := Block89344.hp1152757, r := 164424, t := 979170, hrt := by decide, hc1 := Block89344.hc11152757, hpExp := Block89344.hpExp1152757, ht := by decide },
  { original := ⟨89380, by norm_num⟩, p := 1152757, hp := Block89344.hp1152757, r := 186118, t := 70866, hrt := by decide, hc1 := Block89344.hc11152757, hpExp := Block89344.hpExp1152757, ht := by decide },
  { original := ⟨89381, by norm_num⟩, p := 1152757, hp := Block89344.hp1152757, r := 675153, t := 102721, hrt := by decide, hc1 := Block89344.hc11152757, hpExp := Block89344.hpExp1152757, ht := by decide },
  { original := ⟨89382, by norm_num⟩, p := 1152763, hp := Block89344.hp1152763, r := 17438, t := 637295, hrt := by decide, hc1 := Block89344.hc11152763, hpExp := Block89344.hpExp1152763, ht := by decide },
  { original := ⟨89383, by norm_num⟩, p := 1152763, hp := Block89344.hp1152763, r := 497432, t := 429846, hrt := by decide, hc1 := Block89344.hc11152763, hpExp := Block89344.hpExp1152763, ht := by decide },
  { original := ⟨89384, by norm_num⟩, p := 1152763, hp := Block89344.hp1152763, r := 546971, t := 85622, hrt := by decide, hc1 := Block89344.hc11152763, hpExp := Block89344.hpExp1152763, ht := by decide },
  { original := ⟨89385, by norm_num⟩, p := 1152773, hp := Block89344.hp1152773, r := 79759, t := 1054703, hrt := by decide, hc1 := Block89344.hc11152773, hpExp := Block89344.hpExp1152773, ht := by decide },
  { original := ⟨89386, by norm_num⟩, p := 1152793, hp := Block89344.hp1152793, r := 884062, t := 1075479, hrt := by decide, hc1 := Block89344.hc11152793, hpExp := Block89344.hpExp1152793, ht := by decide },
  { original := ⟨89387, by norm_num⟩, p := 1152799, hp := Block89344.hp1152799, r := 30894, t := 80954, hrt := by decide, hc1 := Block89344.hc11152799, hpExp := Block89344.hpExp1152799, ht := by decide },
  { original := ⟨89388, by norm_num⟩, p := 1152841, hp := Block89344.hp1152841, r := 428094, t := 1077955, hrt := by decide, hc1 := Block89344.hc11152841, hpExp := Block89344.hpExp1152841, ht := by decide },
  { original := ⟨89389, by norm_num⟩, p := 1152881, hp := Block89344.hp1152881, r := 142525, t := 658794, hrt := by decide, hc1 := Block89344.hc11152881, hpExp := Block89344.hpExp1152881, ht := by decide },
  { original := ⟨89390, by norm_num⟩, p := 1152887, hp := Block89344.hp1152887, r := 27617, t := 171895, hrt := by decide, hc1 := Block89344.hc11152887, hpExp := Block89344.hpExp1152887, ht := by decide },
  { original := ⟨89391, by norm_num⟩, p := 1152887, hp := Block89344.hp1152887, r := 811815, t := 908821, hrt := by decide, hc1 := Block89344.hc11152887, hpExp := Block89344.hpExp1152887, ht := by decide },
  { original := ⟨89392, by norm_num⟩, p := 1152887, hp := Block89344.hp1152887, r := 1057612, t := 72171, hrt := by decide, hc1 := Block89344.hc11152887, hpExp := Block89344.hpExp1152887, ht := by decide },
  { original := ⟨89393, by norm_num⟩, p := 1152917, hp := Block89344.hp1152917, r := 1035133, t := 1029852, hrt := by decide, hc1 := Block89344.hc11152917, hpExp := Block89344.hpExp1152917, ht := by decide },
  { original := ⟨89394, by norm_num⟩, p := 1152937, hp := Block89344.hp1152937, r := 494161, t := 674593, hrt := by decide, hc1 := Block89344.hc11152937, hpExp := Block89344.hpExp1152937, ht := by decide },
  { original := ⟨89395, by norm_num⟩, p := 1152989, hp := Block89344.hp1152989, r := 615218, t := 879371, hrt := by decide, hc1 := Block89344.hc11152989, hpExp := Block89344.hpExp1152989, ht := by decide },
  { original := ⟨89396, by norm_num⟩, p := 1152989, hp := Block89344.hp1152989, r := 709062, t := 1095173, hrt := by decide, hc1 := Block89344.hc11152989, hpExp := Block89344.hpExp1152989, ht := by decide },
  { original := ⟨89397, by norm_num⟩, p := 1152989, hp := Block89344.hp1152989, r := 889680, t := 331434, hrt := by decide, hc1 := Block89344.hc11152989, hpExp := Block89344.hpExp1152989, ht := by decide },
  { original := ⟨89398, by norm_num⟩, p := 1152997, hp := Block89344.hp1152997, r := 415372, t := 645260, hrt := by decide, hc1 := Block89344.hc11152997, hpExp := Block89344.hpExp1152997, ht := by decide },
  { original := ⟨89399, by norm_num⟩, p := 1153063, hp := Block89344.hp1153063, r := 337031, t := 267407, hrt := by decide, hc1 := Block89344.hc11153063, hpExp := Block89344.hpExp1153063, ht := by decide },
  { original := ⟨89400, by norm_num⟩, p := 1153099, hp := Block89344.hp1153099, r := 336988, t := 828192, hrt := by decide, hc1 := Block89344.hc11153099, hpExp := Block89344.hpExp1153099, ht := by decide },
  { original := ⟨89401, by norm_num⟩, p := 1153109, hp := Block89344.hp1153109, r := 94724, t := 207350, hrt := by decide, hc1 := Block89344.hc11153109, hpExp := Block89344.hpExp1153109, ht := by decide },
  { original := ⟨89402, by norm_num⟩, p := 1153123, hp := Block89344.hp1153123, r := 561608, t := 289069, hrt := by decide, hc1 := Block89344.hc11153123, hpExp := Block89344.hpExp1153123, ht := by decide },
  { original := ⟨89403, by norm_num⟩, p := 1153147, hp := Block89344.hp1153147, r := 1071666, t := 484697, hrt := by decide, hc1 := Block89344.hc11153147, hpExp := Block89344.hpExp1153147, ht := by decide },
  { original := ⟨89404, by norm_num⟩, p := 1153153, hp := Block89344.hp1153153, r := 895553, t := 461427, hrt := by decide, hc1 := Block89344.hc11153153, hpExp := Block89344.hpExp1153153, ht := by decide },
  { original := ⟨89405, by norm_num⟩, p := 1153211, hp := Block89344.hp1153211, r := 494885, t := 355102, hrt := by decide, hc1 := Block89344.hc11153211, hpExp := Block89344.hpExp1153211, ht := by decide },
  { original := ⟨89406, by norm_num⟩, p := 1153211, hp := Block89344.hp1153211, r := 668781, t := 775803, hrt := by decide, hc1 := Block89344.hc11153211, hpExp := Block89344.hpExp1153211, ht := by decide },
  { original := ⟨89407, by norm_num⟩, p := 1153211, hp := Block89344.hp1153211, r := 852017, t := 22306, hrt := by decide, hc1 := Block89344.hc11153211, hpExp := Block89344.hpExp1153211, ht := by decide },
  { original := ⟨89408, by norm_num⟩, p := 1153223, hp := Block89344.hp1153223, r := 476356, t := 301537, hrt := by decide, hc1 := Block89344.hc11153223, hpExp := Block89344.hpExp1153223, ht := by decide },
  { original := ⟨89409, by norm_num⟩, p := 1153237, hp := Block89344.hp1153237, r := 692233, t := 307021, hrt := by decide, hc1 := Block89344.hc11153237, hpExp := Block89344.hpExp1153237, ht := by decide },
  { original := ⟨89410, by norm_num⟩, p := 1153241, hp := Block89344.hp1153241, r := 676430, t := 1080925, hrt := by decide, hc1 := Block89344.hc11153241, hpExp := Block89344.hpExp1153241, ht := by decide },
  { original := ⟨89411, by norm_num⟩, p := 1153249, hp := Block89344.hp1153249, r := 526605, t := 143059, hrt := by decide, hc1 := Block89344.hc11153249, hpExp := Block89344.hpExp1153249, ht := by decide },
  { original := ⟨89412, by norm_num⟩, p := 1153249, hp := Block89344.hp1153249, r := 553804, t := 1134790, hrt := by decide, hc1 := Block89344.hc11153249, hpExp := Block89344.hpExp1153249, ht := by decide },
  { original := ⟨89413, by norm_num⟩, p := 1153249, hp := Block89344.hp1153249, r := 836924, t := 1028649, hrt := by decide, hc1 := Block89344.hc11153249, hpExp := Block89344.hpExp1153249, ht := by decide },
  { original := ⟨89414, by norm_num⟩, p := 1153261, hp := Block89344.hp1153261, r := 877318, t := 1100598, hrt := by decide, hc1 := Block89344.hc11153261, hpExp := Block89344.hpExp1153261, ht := by decide },
  { original := ⟨89415, by norm_num⟩, p := 1153267, hp := Block89344.hp1153267, r := 697180, t := 408791, hrt := by decide, hc1 := Block89344.hc11153267, hpExp := Block89344.hpExp1153267, ht := by decide },
  { original := ⟨89416, by norm_num⟩, p := 1153277, hp := Block89344.hp1153277, r := 917622, t := 313368, hrt := by decide, hc1 := Block89344.hc11153277, hpExp := Block89344.hpExp1153277, ht := by decide },
  { original := ⟨89417, by norm_num⟩, p := 1153309, hp := Block89344.hp1153309, r := 510475, t := 258739, hrt := by decide, hc1 := Block89344.hc11153309, hpExp := Block89344.hpExp1153309, ht := by decide },
  { original := ⟨89418, by norm_num⟩, p := 1153337, hp := Block89344.hp1153337, r := 1127004, t := 522662, hrt := by decide, hc1 := Block89344.hc11153337, hpExp := Block89344.hpExp1153337, ht := by decide },
  { original := ⟨89419, by norm_num⟩, p := 1153343, hp := Block89344.hp1153343, r := 860688, t := 442982, hrt := by decide, hc1 := Block89344.hc11153343, hpExp := Block89344.hpExp1153343, ht := by decide },
  { original := ⟨89420, by norm_num⟩, p := 1153367, hp := Block89344.hp1153367, r := 303664, t := 892241, hrt := by decide, hc1 := Block89344.hc11153367, hpExp := Block89344.hpExp1153367, ht := by decide },
  { original := ⟨89421, by norm_num⟩, p := 1153393, hp := Block89344.hp1153393, r := 171544, t := 718192, hrt := by decide, hc1 := Block89344.hc11153393, hpExp := Block89344.hpExp1153393, ht := by decide },
  { original := ⟨89422, by norm_num⟩, p := 1153421, hp := Block89344.hp1153421, r := 55254, t := 461301, hrt := by decide, hc1 := Block89344.hc11153421, hpExp := Block89344.hpExp1153421, ht := by decide },
  { original := ⟨89423, by norm_num⟩, p := 1153421, hp := Block89344.hp1153421, r := 253608, t := 5332, hrt := by decide, hc1 := Block89344.hc11153421, hpExp := Block89344.hpExp1153421, ht := by decide },
  { original := ⟨89424, by norm_num⟩, p := 1153421, hp := Block89344.hp1153421, r := 836001, t := 686788, hrt := by decide, hc1 := Block89344.hc11153421, hpExp := Block89344.hpExp1153421, ht := by decide },
  { original := ⟨89425, by norm_num⟩, p := 1153429, hp := Block89344.hp1153429, r := 174011, t := 148142, hrt := by decide, hc1 := Block89344.hc11153429, hpExp := Block89344.hpExp1153429, ht := by decide },
  { original := ⟨89426, by norm_num⟩, p := 1153429, hp := Block89344.hp1153429, r := 254108, t := 977766, hrt := by decide, hc1 := Block89344.hc11153429, hpExp := Block89344.hpExp1153429, ht := by decide },
  { original := ⟨89427, by norm_num⟩, p := 1153429, hp := Block89344.hp1153429, r := 850200, t := 27521, hrt := by decide, hc1 := Block89344.hc11153429, hpExp := Block89344.hpExp1153429, ht := by decide },
  { original := ⟨89428, by norm_num⟩, p := 1153441, hp := Block89344.hp1153441, r := 37206, t := 753367, hrt := by decide, hc1 := Block89344.hc11153441, hpExp := Block89344.hpExp1153441, ht := by decide },
  { original := ⟨89429, by norm_num⟩, p := 1153441, hp := Block89344.hp1153441, r := 82659, t := 904881, hrt := by decide, hc1 := Block89344.hc11153441, hpExp := Block89344.hpExp1153441, ht := by decide },
  { original := ⟨89430, by norm_num⟩, p := 1153441, hp := Block89344.hp1153441, r := 1024048, t := 648634, hrt := by decide, hc1 := Block89344.hc11153441, hpExp := Block89344.hpExp1153441, ht := by decide },
  { original := ⟨89431, by norm_num⟩, p := 1153459, hp := Block89344.hp1153459, r := 50719, t := 183008, hrt := by decide, hc1 := Block89344.hc11153459, hpExp := Block89344.hpExp1153459, ht := by decide },
  { original := ⟨89432, by norm_num⟩, p := 1153459, hp := Block89344.hp1153459, r := 351495, t := 309174, hrt := by decide, hc1 := Block89344.hc11153459, hpExp := Block89344.hpExp1153459, ht := by decide },
  { original := ⟨89433, by norm_num⟩, p := 1153459, hp := Block89344.hp1153459, r := 870183, t := 661277, hrt := by decide, hc1 := Block89344.hc11153459, hpExp := Block89344.hpExp1153459, ht := by decide },
  { original := ⟨89434, by norm_num⟩, p := 1153463, hp := Block89344.hp1153463, r := 788772, t := 1057750, hrt := by decide, hc1 := Block89344.hc11153463, hpExp := Block89344.hpExp1153463, ht := by decide },
  { original := ⟨89435, by norm_num⟩, p := 1153483, hp := Block89344.hp1153483, r := 29996, t := 381194, hrt := by decide, hc1 := Block89344.hc11153483, hpExp := Block89344.hpExp1153483, ht := by decide },
  { original := ⟨89436, by norm_num⟩, p := 1153483, hp := Block89344.hp1153483, r := 122776, t := 895648, hrt := by decide, hc1 := Block89344.hc11153483, hpExp := Block89344.hpExp1153483, ht := by decide },
  { original := ⟨89437, by norm_num⟩, p := 1153483, hp := Block89344.hp1153483, r := 760624, t := 1030124, hrt := by decide, hc1 := Block89344.hc11153483, hpExp := Block89344.hpExp1153483, ht := by decide },
  { original := ⟨89438, by norm_num⟩, p := 1153487, hp := Block89344.hp1153487, r := 161876, t := 362572, hrt := by decide, hc1 := Block89344.hc11153487, hpExp := Block89344.hpExp1153487, ht := by decide },
  { original := ⟨89439, by norm_num⟩, p := 1153531, hp := Block89344.hp1153531, r := 392398, t := 1153414, hrt := by decide, hc1 := Block89344.hc11153531, hpExp := Block89344.hpExp1153531, ht := by decide },
  { original := ⟨89440, by norm_num⟩, p := 1153553, hp := Block89344.hp1153553, r := 10409, t := 817732, hrt := by decide, hc1 := Block89344.hc11153553, hpExp := Block89344.hpExp1153553, ht := by decide },
  { original := ⟨89441, by norm_num⟩, p := 1153553, hp := Block89344.hp1153553, r := 47862, t := 393427, hrt := by decide, hc1 := Block89344.hc11153553, hpExp := Block89344.hpExp1153553, ht := by decide },
  { original := ⟨89442, by norm_num⟩, p := 1153553, hp := Block89344.hp1153553, r := 291391, t := 1095947, hrt := by decide, hc1 := Block89344.hc11153553, hpExp := Block89344.hpExp1153553, ht := by decide },
  { original := ⟨89443, by norm_num⟩, p := 1153573, hp := Block89344.hp1153573, r := 8285, t := 655861, hrt := by decide, hc1 := Block89344.hc11153573, hpExp := Block89344.hpExp1153573, ht := by decide },
  { original := ⟨89444, by norm_num⟩, p := 1153573, hp := Block89344.hp1153573, r := 730813, t := 576770, hrt := by decide, hc1 := Block89344.hc11153573, hpExp := Block89344.hpExp1153573, ht := by decide },
  { original := ⟨89445, by norm_num⟩, p := 1153573, hp := Block89344.hp1153573, r := 1134446, t := 1074515, hrt := by decide, hc1 := Block89344.hc11153573, hpExp := Block89344.hpExp1153573, ht := by decide },
  { original := ⟨89446, by norm_num⟩, p := 1153577, hp := Block89344.hp1153577, r := 227571, t := 362718, hrt := by decide, hc1 := Block89344.hc11153577, hpExp := Block89344.hpExp1153577, ht := by decide },
  { original := ⟨89447, by norm_num⟩, p := 1153577, hp := Block89344.hp1153577, r := 455817, t := 923757, hrt := by decide, hc1 := Block89344.hc11153577, hpExp := Block89344.hpExp1153577, ht := by decide },
  { original := ⟨89448, by norm_num⟩, p := 1153577, hp := Block89344.hp1153577, r := 464319, t := 1020679, hrt := by decide, hc1 := Block89344.hc11153577, hpExp := Block89344.hpExp1153577, ht := by decide },
  { original := ⟨89449, by norm_num⟩, p := 1153613, hp := Block89344.hp1153613, r := 554695, t := 437297, hrt := by decide, hc1 := Block89344.hc11153613, hpExp := Block89344.hpExp1153613, ht := by decide },
  { original := ⟨89450, by norm_num⟩, p := 1153613, hp := Block89344.hp1153613, r := 620415, t := 666233, hrt := by decide, hc1 := Block89344.hc11153613, hpExp := Block89344.hpExp1153613, ht := by decide },
  { original := ⟨89451, by norm_num⟩, p := 1153613, hp := Block89344.hp1153613, r := 938975, t := 50083, hrt := by decide, hc1 := Block89344.hc11153613, hpExp := Block89344.hpExp1153613, ht := by decide },
  { original := ⟨89452, by norm_num⟩, p := 1153639, hp := Block89344.hp1153639, r := 242860, t := 567751, hrt := by decide, hc1 := Block89344.hc11153639, hpExp := Block89344.hpExp1153639, ht := by decide },
  { original := ⟨89453, by norm_num⟩, p := 1153643, hp := Block89344.hp1153643, r := 424152, t := 1000607, hrt := by decide, hc1 := Block89344.hc11153643, hpExp := Block89344.hpExp1153643, ht := by decide },
  { original := ⟨89454, by norm_num⟩, p := 1153643, hp := Block89344.hp1153643, r := 569716, t := 598735, hrt := by decide, hc1 := Block89344.hc11153643, hpExp := Block89344.hpExp1153643, ht := by decide },
  { original := ⟨89455, by norm_num⟩, p := 1153643, hp := Block89344.hp1153643, r := 609355, t := 707944, hrt := by decide, hc1 := Block89344.hc11153643, hpExp := Block89344.hpExp1153643, ht := by decide },
  { original := ⟨89456, by norm_num⟩, p := 1153687, hp := Block89344.hp1153687, r := 1013007, t := 1120713, hrt := by decide, hc1 := Block89344.hc11153687, hpExp := Block89344.hpExp1153687, ht := by decide },
  { original := ⟨89457, by norm_num⟩, p := 1153721, hp := Block89344.hp1153721, r := 954288, t := 95216, hrt := by decide, hc1 := Block89344.hc11153721, hpExp := Block89344.hpExp1153721, ht := by decide },
  { original := ⟨89458, by norm_num⟩, p := 1153729, hp := Block89344.hp1153729, r := 460466, t := 782776, hrt := by decide, hc1 := Block89344.hc11153729, hpExp := Block89344.hpExp1153729, ht := by decide },
  { original := ⟨89459, by norm_num⟩, p := 1153759, hp := Block89344.hp1153759, r := 987789, t := 16687, hrt := by decide, hc1 := Block89344.hc11153759, hpExp := Block89344.hpExp1153759, ht := by decide },
  { original := ⟨89460, by norm_num⟩, p := 1153769, hp := Block89344.hp1153769, r := 500054, t := 1131452, hrt := by decide, hc1 := Block89344.hc11153769, hpExp := Block89344.hpExp1153769, ht := by decide },
  { original := ⟨89461, by norm_num⟩, p := 1153849, hp := Block89344.hp1153849, r := 471911, t := 1120431, hrt := by decide, hc1 := Block89344.hc11153849, hpExp := Block89344.hpExp1153849, ht := by decide },
  { original := ⟨89462, by norm_num⟩, p := 1153853, hp := Block89344.hp1153853, r := 1063934, t := 295060, hrt := by decide, hc1 := Block89344.hc11153853, hpExp := Block89344.hpExp1153853, ht := by decide },
  { original := ⟨89463, by norm_num⟩, p := 1153871, hp := Block89344.hp1153871, r := 138761, t := 1113580, hrt := by decide, hc1 := Block89344.hc11153871, hpExp := Block89344.hpExp1153871, ht := by decide },
  { original := ⟨89464, by norm_num⟩, p := 1153891, hp := Block89344.hp1153891, r := 1057850, t := 892241, hrt := by decide, hc1 := Block89344.hc11153891, hpExp := Block89344.hpExp1153891, ht := by decide },
  { original := ⟨89465, by norm_num⟩, p := 1153921, hp := Block89344.hp1153921, r := 685929, t := 374180, hrt := by decide, hc1 := Block89344.hc11153921, hpExp := Block89344.hpExp1153921, ht := by decide },
  { original := ⟨89466, by norm_num⟩, p := 1153967, hp := Block89344.hp1153967, r := 490267, t := 570997, hrt := by decide, hc1 := Block89344.hc11153967, hpExp := Block89344.hpExp1153967, ht := by decide },
  { original := ⟨89467, by norm_num⟩, p := 1153973, hp := Block89344.hp1153973, r := 314321, t := 722565, hrt := by decide, hc1 := Block89344.hc11153973, hpExp := Block89344.hpExp1153973, ht := by decide },
  { original := ⟨89468, by norm_num⟩, p := 1153973, hp := Block89344.hp1153973, r := 329684, t := 407010, hrt := by decide, hc1 := Block89344.hc11153973, hpExp := Block89344.hpExp1153973, ht := by decide },
  { original := ⟨89469, by norm_num⟩, p := 1153973, hp := Block89344.hp1153973, r := 618042, t := 24398, hrt := by decide, hc1 := Block89344.hc11153973, hpExp := Block89344.hpExp1153973, ht := by decide },
  { original := ⟨89470, by norm_num⟩, p := 1154029, hp := Block89344.hp1154029, r := 1031721, t := 549276, hrt := by decide, hc1 := Block89344.hc11154029, hpExp := Block89344.hpExp1154029, ht := by decide },
  { original := ⟨89471, by norm_num⟩, p := 1154033, hp := Block89344.hp1154033, r := 759034, t := 377736, hrt := by decide, hc1 := Block89344.hc11154033, hpExp := Block89344.hpExp1154033, ht := by decide },
  { original := ⟨89472, by norm_num⟩, p := 1154039, hp := Block89344.hp1154039, r := 156424, t := 170606, hrt := by decide, hc1 := Block89344.hc11154039, hpExp := Block89344.hpExp1154039, ht := by decide },
  { original := ⟨89473, by norm_num⟩, p := 1154039, hp := Block89344.hp1154039, r := 566701, t := 1105259, hrt := by decide, hc1 := Block89344.hc11154039, hpExp := Block89344.hpExp1154039, ht := by decide },
  { original := ⟨89474, by norm_num⟩, p := 1154039, hp := Block89344.hp1154039, r := 693153, t := 1032213, hrt := by decide, hc1 := Block89344.hc11154039, hpExp := Block89344.hpExp1154039, ht := by decide },
  { original := ⟨89475, by norm_num⟩, p := 1154047, hp := Block89344.hp1154047, r := 632225, t := 925729, hrt := by decide, hc1 := Block89344.hc11154047, hpExp := Block89344.hpExp1154047, ht := by decide },
  { original := ⟨89476, by norm_num⟩, p := 1154051, hp := Block89344.hp1154051, r := 4593, t := 372192, hrt := by decide, hc1 := Block89344.hc11154051, hpExp := Block89344.hpExp1154051, ht := by decide },
  { original := ⟨89477, by norm_num⟩, p := 1154119, hp := Block89344.hp1154119, r := 831778, t := 354851, hrt := by decide, hc1 := Block89344.hc11154119, hpExp := Block89344.hpExp1154119, ht := by decide },
  { original := ⟨89478, by norm_num⟩, p := 1154123, hp := Block89344.hp1154123, r := 513028, t := 390011, hrt := by decide, hc1 := Block89344.hc11154123, hpExp := Block89344.hpExp1154123, ht := by decide },
  { original := ⟨89479, by norm_num⟩, p := 1154159, hp := Block89344.hp1154159, r := 348214, t := 307064, hrt := by decide, hc1 := Block89344.hc11154159, hpExp := Block89344.hpExp1154159, ht := by decide },
  { original := ⟨89480, by norm_num⟩, p := 1154159, hp := Block89344.hp1154159, r := 691002, t := 801180, hrt := by decide, hc1 := Block89344.hc11154159, hpExp := Block89344.hpExp1154159, ht := by decide },
  { original := ⟨89481, by norm_num⟩, p := 1154159, hp := Block89344.hp1154159, r := 904720, t := 45915, hrt := by decide, hc1 := Block89344.hc11154159, hpExp := Block89344.hpExp1154159, ht := by decide },
  { original := ⟨89482, by norm_num⟩, p := 1154173, hp := Block89344.hp1154173, r := 617821, t := 75145, hrt := by decide, hc1 := Block89344.hc11154173, hpExp := Block89344.hpExp1154173, ht := by decide },
  { original := ⟨89483, by norm_num⟩, p := 1154177, hp := Block89344.hp1154177, r := 583094, t := 3266, hrt := by decide, hc1 := Block89344.hc11154177, hpExp := Block89344.hpExp1154177, ht := by decide },
  { original := ⟨89484, by norm_num⟩, p := 1154207, hp := Block89344.hp1154207, r := 162426, t := 859539, hrt := by decide, hc1 := Block89344.hc11154207, hpExp := Block89344.hpExp1154207, ht := by decide },
  { original := ⟨89485, by norm_num⟩, p := 1154221, hp := Block89344.hp1154221, r := 887087, t := 179761, hrt := by decide, hc1 := Block89344.hc11154221, hpExp := Block89344.hpExp1154221, ht := by decide },
  { original := ⟨89486, by norm_num⟩, p := 1154227, hp := Block89344.hp1154227, r := 532048, t := 549222, hrt := by decide, hc1 := Block89344.hc11154227, hpExp := Block89344.hpExp1154227, ht := by decide },
  { original := ⟨89487, by norm_num⟩, p := 1154233, hp := Block89344.hp1154233, r := 271945, t := 1025448, hrt := by decide, hc1 := Block89344.hc11154233, hpExp := Block89344.hpExp1154233, ht := by decide },
  { original := ⟨89488, by norm_num⟩, p := 1154233, hp := Block89344.hp1154233, r := 634075, t := 580798, hrt := by decide, hc1 := Block89344.hc11154233, hpExp := Block89344.hpExp1154233, ht := by decide },
  { original := ⟨89489, by norm_num⟩, p := 1154233, hp := Block89344.hp1154233, r := 793134, t := 702220, hrt := by decide, hc1 := Block89344.hc11154233, hpExp := Block89344.hpExp1154233, ht := by decide },
  { original := ⟨89490, by norm_num⟩, p := 1154243, hp := Block89344.hp1154243, r := 474352, t := 982883, hrt := by decide, hc1 := Block89344.hc11154243, hpExp := Block89344.hpExp1154243, ht := by decide },
  { original := ⟨89491, by norm_num⟩, p := 1154267, hp := Block89344.hp1154267, r := 88851, t := 816796, hrt := by decide, hc1 := Block89344.hc11154267, hpExp := Block89344.hpExp1154267, ht := by decide },
  { original := ⟨89492, by norm_num⟩, p := 1154297, hp := Block89344.hp1154297, r := 1060484, t := 1020568, hrt := by decide, hc1 := Block89344.hc11154297, hpExp := Block89344.hpExp1154297, ht := by decide },
  { original := ⟨89493, by norm_num⟩, p := 1154299, hp := Block89344.hp1154299, r := 204200, t := 608015, hrt := by decide, hc1 := Block89344.hc11154299, hpExp := Block89344.hpExp1154299, ht := by decide },
  { original := ⟨89494, by norm_num⟩, p := 1154311, hp := Block89344.hp1154311, r := 678620, t := 305999, hrt := by decide, hc1 := Block89344.hc11154311, hpExp := Block89344.hpExp1154311, ht := by decide },
  { original := ⟨89495, by norm_num⟩, p := 1154323, hp := Block89344.hp1154323, r := 167531, t := 601713, hrt := by decide, hc1 := Block89344.hc11154323, hpExp := Block89344.hpExp1154323, ht := by decide },
  { original := ⟨89496, by norm_num⟩, p := 1154323, hp := Block89344.hp1154323, r := 580469, t := 806210, hrt := by decide, hc1 := Block89344.hc11154323, hpExp := Block89344.hpExp1154323, ht := by decide },
  { original := ⟨89497, by norm_num⟩, p := 1154323, hp := Block89344.hp1154323, r := 697711, t := 900723, hrt := by decide, hc1 := Block89344.hc11154323, hpExp := Block89344.hpExp1154323, ht := by decide },
  { original := ⟨89498, by norm_num⟩, p := 1154339, hp := Block89344.hp1154339, r := 991068, t := 938002, hrt := by decide, hc1 := Block89344.hc11154339, hpExp := Block89344.hpExp1154339, ht := by decide },
  { original := ⟨89499, by norm_num⟩, p := 1154359, hp := Block89344.hp1154359, r := 717141, t := 868678, hrt := by decide, hc1 := Block89344.hc11154359, hpExp := Block89344.hpExp1154359, ht := by decide },
  { original := ⟨89500, by norm_num⟩, p := 1154369, hp := Block89344.hp1154369, r := 427300, t := 513962, hrt := by decide, hc1 := Block89344.hc11154369, hpExp := Block89344.hpExp1154369, ht := by decide },
  { original := ⟨89501, by norm_num⟩, p := 1154369, hp := Block89344.hp1154369, r := 752966, t := 268419, hrt := by decide, hc1 := Block89344.hc11154369, hpExp := Block89344.hpExp1154369, ht := by decide },
  { original := ⟨89502, by norm_num⟩, p := 1154369, hp := Block89344.hp1154369, r := 1001883, t := 371988, hrt := by decide, hc1 := Block89344.hc11154369, hpExp := Block89344.hpExp1154369, ht := by decide },
  { original := ⟨89503, by norm_num⟩, p := 1154411, hp := Block89344.hp1154411, r := 40057, t := 588922, hrt := by decide, hc1 := Block89344.hc11154411, hpExp := Block89344.hpExp1154411, ht := by decide },
  { original := ⟨89504, by norm_num⟩, p := 1154431, hp := Block89344.hp1154431, r := 481438, t := 402967, hrt := by decide, hc1 := Block89344.hc11154431, hpExp := Block89344.hpExp1154431, ht := by decide },
  { original := ⟨89505, by norm_num⟩, p := 1154449, hp := Block89344.hp1154449, r := 402779, t := 878013, hrt := by decide, hc1 := Block89344.hc11154449, hpExp := Block89344.hpExp1154449, ht := by decide },
  { original := ⟨89506, by norm_num⟩, p := 1154467, hp := Block89344.hp1154467, r := 155872, t := 1071533, hrt := by decide, hc1 := Block89344.hc11154467, hpExp := Block89344.hpExp1154467, ht := by decide },
  { original := ⟨89507, by norm_num⟩, p := 1154467, hp := Block89344.hp1154467, r := 1052845, t := 755253, hrt := by decide, hc1 := Block89344.hc11154467, hpExp := Block89344.hpExp1154467, ht := by decide },
  { original := ⟨89508, by norm_num⟩, p := 1154467, hp := Block89344.hp1154467, r := 1146202, t := 482148, hrt := by decide, hc1 := Block89344.hc11154467, hpExp := Block89344.hpExp1154467, ht := by decide },
  { original := ⟨89509, by norm_num⟩, p := 1154473, hp := Block89344.hp1154473, r := 278908, t := 852114, hrt := by decide, hc1 := Block89344.hc11154473, hpExp := Block89344.hpExp1154473, ht := by decide },
  { original := ⟨89510, by norm_num⟩, p := 1154473, hp := Block89344.hp1154473, r := 363200, t := 1024710, hrt := by decide, hc1 := Block89344.hc11154473, hpExp := Block89344.hpExp1154473, ht := by decide },
  { original := ⟨89511, by norm_num⟩, p := 1154473, hp := Block89344.hp1154473, r := 535513, t := 432122, hrt := by decide, hc1 := Block89344.hc11154473, hpExp := Block89344.hpExp1154473, ht := by decide },
  { original := ⟨89512, by norm_num⟩, p := 1154509, hp := Block89344.hp1154509, r := 380135, t := 190452, hrt := by decide, hc1 := Block89344.hc11154509, hpExp := Block89344.hpExp1154509, ht := by decide },
  { original := ⟨89513, by norm_num⟩, p := 1154513, hp := Block89344.hp1154513, r := 831490, t := 290635, hrt := by decide, hc1 := Block89344.hc11154513, hpExp := Block89344.hpExp1154513, ht := by decide },
  { original := ⟨89514, by norm_num⟩, p := 1154539, hp := Block89344.hp1154539, r := 255848, t := 961613, hrt := by decide, hc1 := Block89344.hc11154539, hpExp := Block89344.hpExp1154539, ht := by decide },
  { original := ⟨89515, by norm_num⟩, p := 1154539, hp := Block89344.hp1154539, r := 568201, t := 389826, hrt := by decide, hc1 := Block89344.hc11154539, hpExp := Block89344.hpExp1154539, ht := by decide },
  { original := ⟨89516, by norm_num⟩, p := 1154539, hp := Block89344.hp1154539, r := 987711, t := 957639, hrt := by decide, hc1 := Block89344.hc11154539, hpExp := Block89344.hpExp1154539, ht := by decide },
  { original := ⟨89517, by norm_num⟩, p := 1154551, hp := Block89344.hp1154551, r := 866860, t := 925225, hrt := by decide, hc1 := Block89344.hc11154551, hpExp := Block89344.hpExp1154551, ht := by decide },
  { original := ⟨89518, by norm_num⟩, p := 1154561, hp := Block89344.hp1154561, r := 962355, t := 745996, hrt := by decide, hc1 := Block89344.hc11154561, hpExp := Block89344.hpExp1154561, ht := by decide },
  { original := ⟨89519, by norm_num⟩, p := 1154563, hp := Block89344.hp1154563, r := 197983, t := 17303, hrt := by decide, hc1 := Block89344.hc11154563, hpExp := Block89344.hpExp1154563, ht := by decide },
  { original := ⟨89520, by norm_num⟩, p := 1154567, hp := Block89344.hp1154567, r := 299229, t := 96200, hrt := by decide, hc1 := Block89344.hc11154567, hpExp := Block89344.hpExp1154567, ht := by decide },
  { original := ⟨89521, by norm_num⟩, p := 1154567, hp := Block89344.hp1154567, r := 887196, t := 882327, hrt := by decide, hc1 := Block89344.hc11154567, hpExp := Block89344.hpExp1154567, ht := by decide },
  { original := ⟨89522, by norm_num⟩, p := 1154567, hp := Block89344.hp1154567, r := 920889, t := 176040, hrt := by decide, hc1 := Block89344.hc11154567, hpExp := Block89344.hpExp1154567, ht := by decide },
  { original := ⟨89523, by norm_num⟩, p := 1154579, hp := Block89344.hp1154579, r := 297733, t := 387612, hrt := by decide, hc1 := Block89344.hc11154579, hpExp := Block89344.hpExp1154579, ht := by decide },
  { original := ⟨89524, by norm_num⟩, p := 1154579, hp := Block89344.hp1154579, r := 328460, t := 659070, hrt := by decide, hc1 := Block89344.hc11154579, hpExp := Block89344.hpExp1154579, ht := by decide },
  { original := ⟨89525, by norm_num⟩, p := 1154579, hp := Block89344.hp1154579, r := 331984, t := 107897, hrt := by decide, hc1 := Block89344.hc11154579, hpExp := Block89344.hpExp1154579, ht := by decide },
  { original := ⟨89526, by norm_num⟩, p := 1154581, hp := Block89344.hp1154581, r := 250750, t := 620074, hrt := by decide, hc1 := Block89344.hc11154581, hpExp := Block89344.hpExp1154581, ht := by decide },
  { original := ⟨89527, by norm_num⟩, p := 1154581, hp := Block89344.hp1154581, r := 254111, t := 1061075, hrt := by decide, hc1 := Block89344.hc11154581, hpExp := Block89344.hpExp1154581, ht := by decide },
  { original := ⟨89528, by norm_num⟩, p := 1154581, hp := Block89344.hp1154581, r := 279188, t := 628013, hrt := by decide, hc1 := Block89344.hc11154581, hpExp := Block89344.hpExp1154581, ht := by decide },
  { original := ⟨89529, by norm_num⟩, p := 1154603, hp := Block89344.hp1154603, r := 171762, t := 1129107, hrt := by decide, hc1 := Block89344.hc11154603, hpExp := Block89344.hpExp1154603, ht := by decide },
  { original := ⟨89530, by norm_num⟩, p := 1154603, hp := Block89344.hp1154603, r := 703690, t := 831499, hrt := by decide, hc1 := Block89344.hc11154603, hpExp := Block89344.hpExp1154603, ht := by decide },
  { original := ⟨89531, by norm_num⟩, p := 1154603, hp := Block89344.hp1154603, r := 1144478, t := 348600, hrt := by decide, hc1 := Block89344.hc11154603, hpExp := Block89344.hpExp1154603, ht := by decide },
  { original := ⟨89532, by norm_num⟩, p := 1154633, hp := Block89344.hp1154633, r := 559138, t := 1048526, hrt := by decide, hc1 := Block89344.hc11154633, hpExp := Block89344.hpExp1154633, ht := by decide },
  { original := ⟨89533, by norm_num⟩, p := 1154707, hp := Block89344.hp1154707, r := 1077540, t := 490824, hrt := by decide, hc1 := Block89344.hc11154707, hpExp := Block89344.hpExp1154707, ht := by decide },
  { original := ⟨89534, by norm_num⟩, p := 1154723, hp := Block89344.hp1154723, r := 860745, t := 675195, hrt := by decide, hc1 := Block89344.hc11154723, hpExp := Block89344.hpExp1154723, ht := by decide },
  { original := ⟨89535, by norm_num⟩, p := 1154753, hp := Block89344.hp1154753, r := 313538, t := 1111060, hrt := by decide, hc1 := Block89344.hc11154753, hpExp := Block89344.hpExp1154753, ht := by decide },
  { original := ⟨89536, by norm_num⟩, p := 1154771, hp := Block89344.hp1154771, r := 939032, t := 13991, hrt := by decide, hc1 := Block89344.hc11154771, hpExp := Block89344.hpExp1154771, ht := by decide },
  { original := ⟨89537, by norm_num⟩, p := 1154789, hp := Block89344.hp1154789, r := 615622, t := 187352, hrt := by decide, hc1 := Block89344.hc11154789, hpExp := Block89344.hpExp1154789, ht := by decide },
  { original := ⟨89538, by norm_num⟩, p := 1154821, hp := Block89344.hp1154821, r := 992506, t := 519820, hrt := by decide, hc1 := Block89344.hc11154821, hpExp := Block89344.hpExp1154821, ht := by decide },
  { original := ⟨89539, by norm_num⟩, p := 1154849, hp := Block89344.hp1154849, r := 56604, t := 1086832, hrt := by decide, hc1 := Block89344.hc11154849, hpExp := Block89344.hpExp1154849, ht := by decide },
  { original := ⟨89540, by norm_num⟩, p := 1154849, hp := Block89344.hp1154849, r := 344562, t := 153877, hrt := by decide, hc1 := Block89344.hc11154849, hpExp := Block89344.hpExp1154849, ht := by decide },
  { original := ⟨89541, by norm_num⟩, p := 1154849, hp := Block89344.hp1154849, r := 1058237, t := 1068989, hrt := by decide, hc1 := Block89344.hc11154849, hpExp := Block89344.hpExp1154849, ht := by decide },
  { original := ⟨89542, by norm_num⟩, p := 1154863, hp := Block89344.hp1154863, r := 1053653, t := 800395, hrt := by decide, hc1 := Block89344.hc11154863, hpExp := Block89344.hpExp1154863, ht := by decide },
  { original := ⟨89543, by norm_num⟩, p := 1154887, hp := Block89344.hp1154887, r := 1126331, t := 730797, hrt := by decide, hc1 := Block89344.hc11154887, hpExp := Block89344.hpExp1154887, ht := by decide },
  { original := ⟨89544, by norm_num⟩, p := 1154893, hp := Block89344.hp1154893, r := 379430, t := 549191, hrt := by decide, hc1 := Block89344.hc11154893, hpExp := Block89344.hpExp1154893, ht := by decide },
  { original := ⟨89545, by norm_num⟩, p := 1154911, hp := Block89344.hp1154911, r := 907682, t := 890653, hrt := by decide, hc1 := Block89344.hc11154911, hpExp := Block89344.hpExp1154911, ht := by decide },
  { original := ⟨89546, by norm_num⟩, p := 1154927, hp := Block89344.hp1154927, r := 387867, t := 900519, hrt := by decide, hc1 := Block89344.hc11154927, hpExp := Block89344.hpExp1154927, ht := by decide },
  { original := ⟨89547, by norm_num⟩, p := 1154927, hp := Block89344.hp1154927, r := 1003344, t := 866946, hrt := by decide, hc1 := Block89344.hc11154927, hpExp := Block89344.hpExp1154927, ht := by decide },
  { original := ⟨89548, by norm_num⟩, p := 1154927, hp := Block89344.hp1154927, r := 1121270, t := 542389, hrt := by decide, hc1 := Block89344.hc11154927, hpExp := Block89344.hpExp1154927, ht := by decide },
  { original := ⟨89549, by norm_num⟩, p := 1154947, hp := Block89344.hp1154947, r := 695206, t := 55852, hrt := by decide, hc1 := Block89344.hc11154947, hpExp := Block89344.hpExp1154947, ht := by decide },
  { original := ⟨89550, by norm_num⟩, p := 1154969, hp := Block89344.hp1154969, r := 835117, t := 394990, hrt := by decide, hc1 := Block89344.hc11154969, hpExp := Block89344.hpExp1154969, ht := by decide },
  { original := ⟨89551, by norm_num⟩, p := 1154971, hp := Block89344.hp1154971, r := 972042, t := 744283, hrt := by decide, hc1 := Block89344.hc11154971, hpExp := Block89344.hpExp1154971, ht := by decide },
  { original := ⟨89552, by norm_num⟩, p := 1155001, hp := Block89344.hp1155001, r := 944248, t := 889854, hrt := by decide, hc1 := Block89344.hc11155001, hpExp := Block89344.hpExp1155001, ht := by decide },
  { original := ⟨89553, by norm_num⟩, p := 1155017, hp := Block89344.hp1155017, r := 341226, t := 300535, hrt := by decide, hc1 := Block89344.hc11155017, hpExp := Block89344.hpExp1155017, ht := by decide },
  { original := ⟨89554, by norm_num⟩, p := 1155019, hp := Block89344.hp1155019, r := 544893, t := 709982, hrt := by decide, hc1 := Block89344.hc11155019, hpExp := Block89344.hpExp1155019, ht := by decide },
  { original := ⟨89555, by norm_num⟩, p := 1155053, hp := Block89344.hp1155053, r := 316328, t := 887067, hrt := by decide, hc1 := Block89344.hc11155053, hpExp := Block89344.hpExp1155053, ht := by decide },
  { original := ⟨89556, by norm_num⟩, p := 1155053, hp := Block89344.hp1155053, r := 370389, t := 724342, hrt := by decide, hc1 := Block89344.hc11155053, hpExp := Block89344.hpExp1155053, ht := by decide },
  { original := ⟨89557, by norm_num⟩, p := 1155053, hp := Block89344.hp1155053, r := 435233, t := 698697, hrt := by decide, hc1 := Block89344.hc11155053, hpExp := Block89344.hpExp1155053, ht := by decide },
  { original := ⟨89558, by norm_num⟩, p := 1155061, hp := Block89344.hp1155061, r := 841040, t := 742630, hrt := by decide, hc1 := Block89344.hc11155061, hpExp := Block89344.hpExp1155061, ht := by decide },
  { original := ⟨89559, by norm_num⟩, p := 1155097, hp := Block89344.hp1155097, r := 345245, t := 967235, hrt := by decide, hc1 := Block89344.hc11155097, hpExp := Block89344.hpExp1155097, ht := by decide },
  { original := ⟨89560, by norm_num⟩, p := 1155101, hp := Block89344.hp1155101, r := 541218, t := 851632, hrt := by decide, hc1 := Block89344.hc11155101, hpExp := Block89344.hpExp1155101, ht := by decide },
  { original := ⟨89561, by norm_num⟩, p := 1155101, hp := Block89344.hp1155101, r := 960823, t := 943656, hrt := by decide, hc1 := Block89344.hc11155101, hpExp := Block89344.hpExp1155101, ht := by decide },
  { original := ⟨89562, by norm_num⟩, p := 1155101, hp := Block89344.hp1155101, r := 1031367, t := 514914, hrt := by decide, hc1 := Block89344.hc11155101, hpExp := Block89344.hpExp1155101, ht := by decide },
  { original := ⟨89563, by norm_num⟩, p := 1155107, hp := Block89344.hp1155107, r := 174310, t := 500088, hrt := by decide, hc1 := Block89344.hc11155107, hpExp := Block89344.hpExp1155107, ht := by decide },
  { original := ⟨89564, by norm_num⟩, p := 1155107, hp := Block89344.hp1155107, r := 643224, t := 1127896, hrt := by decide, hc1 := Block89344.hc11155107, hpExp := Block89344.hpExp1155107, ht := by decide },
  { original := ⟨89565, by norm_num⟩, p := 1155107, hp := Block89344.hp1155107, r := 1099503, t := 682230, hrt := by decide, hc1 := Block89344.hc11155107, hpExp := Block89344.hpExp1155107, ht := by decide },
  { original := ⟨89566, by norm_num⟩, p := 1155127, hp := Block89344.hp1155127, r := 828123, t := 205011, hrt := by decide, hc1 := Block89344.hc11155127, hpExp := Block89344.hpExp1155127, ht := by decide },
  { original := ⟨89567, by norm_num⟩, p := 1155151, hp := Block89344.hp1155151, r := 866177, t := 395808, hrt := by decide, hc1 := Block89344.hc11155151, hpExp := Block89344.hpExp1155151, ht := by decide },
  { original := ⟨89568, by norm_num⟩, p := 1155169, hp := Block89344.hp1155169, r := 193382, t := 605245, hrt := by decide, hc1 := Block89344.hc11155169, hpExp := Block89344.hpExp1155169, ht := by decide },
  { original := ⟨89569, by norm_num⟩, p := 1155179, hp := Block89344.hp1155179, r := 1061172, t := 1090630, hrt := by decide, hc1 := Block89344.hc11155179, hpExp := Block89344.hpExp1155179, ht := by decide },
  { original := ⟨89570, by norm_num⟩, p := 1155223, hp := Block89344.hp1155223, r := 454923, t := 773252, hrt := by decide, hc1 := Block89344.hc11155223, hpExp := Block89344.hpExp1155223, ht := by decide },
  { original := ⟨89571, by norm_num⟩, p := 1155239, hp := Block89344.hp1155239, r := 169643, t := 36873, hrt := by decide, hc1 := Block89344.hc11155239, hpExp := Block89344.hpExp1155239, ht := by decide },
  { original := ⟨89572, by norm_num⟩, p := 1155239, hp := Block89344.hp1155239, r := 812368, t := 268749, hrt := by decide, hc1 := Block89344.hc11155239, hpExp := Block89344.hpExp1155239, ht := by decide },
  { original := ⟨89573, by norm_num⟩, p := 1155239, hp := Block89344.hp1155239, r := 877962, t := 849617, hrt := by decide, hc1 := Block89344.hc11155239, hpExp := Block89344.hpExp1155239, ht := by decide },
  { original := ⟨89574, by norm_num⟩, p := 1155293, hp := Block89344.hp1155293, r := 40310, t := 896999, hrt := by decide, hc1 := Block89344.hc11155293, hpExp := Block89344.hpExp1155293, ht := by decide },
  { original := ⟨89575, by norm_num⟩, p := 1155293, hp := Block89344.hp1155293, r := 69910, t := 357681, hrt := by decide, hc1 := Block89344.hc11155293, hpExp := Block89344.hpExp1155293, ht := by decide },
  { original := ⟨89576, by norm_num⟩, p := 1155293, hp := Block89344.hp1155293, r := 758030, t := 1055906, hrt := by decide, hc1 := Block89344.hc11155293, hpExp := Block89344.hpExp1155293, ht := by decide },
  { original := ⟨89577, by norm_num⟩, p := 1155311, hp := Block89344.hp1155311, r := 95307, t := 721819, hrt := by decide, hc1 := Block89344.hc11155311, hpExp := Block89344.hpExp1155311, ht := by decide },
  { original := ⟨89578, by norm_num⟩, p := 1155311, hp := Block89344.hp1155311, r := 271285, t := 819614, hrt := by decide, hc1 := Block89344.hc11155311, hpExp := Block89344.hpExp1155311, ht := by decide },
  { original := ⟨89579, by norm_num⟩, p := 1155311, hp := Block89344.hp1155311, r := 934255, t := 769189, hrt := by decide, hc1 := Block89344.hc11155311, hpExp := Block89344.hpExp1155311, ht := by decide },
  { original := ⟨89580, by norm_num⟩, p := 1155317, hp := Block89344.hp1155317, r := 56664, t := 168587, hrt := by decide, hc1 := Block89344.hc11155317, hpExp := Block89344.hpExp1155317, ht := by decide },
  { original := ⟨89581, by norm_num⟩, p := 1155379, hp := Block89344.hp1155379, r := 153640, t := 692950, hrt := by decide, hc1 := Block89344.hc11155379, hpExp := Block89344.hpExp1155379, ht := by decide },
  { original := ⟨89582, by norm_num⟩, p := 1155379, hp := Block89344.hp1155379, r := 494297, t := 26954, hrt := by decide, hc1 := Block89344.hc11155379, hpExp := Block89344.hpExp1155379, ht := by decide },
  { original := ⟨89583, by norm_num⟩, p := 1155379, hp := Block89344.hp1155379, r := 697584, t := 435475, hrt := by decide, hc1 := Block89344.hc11155379, hpExp := Block89344.hpExp1155379, ht := by decide },
  { original := ⟨89584, by norm_num⟩, p := 1155419, hp := Block89344.hp1155419, r := 531878, t := 984779, hrt := by decide, hc1 := Block89344.hc11155419, hpExp := Block89344.hpExp1155419, ht := by decide },
  { original := ⟨89585, by norm_num⟩, p := 1155431, hp := Block89344.hp1155431, r := 309836, t := 1041724, hrt := by decide, hc1 := Block89344.hc11155431, hpExp := Block89344.hpExp1155431, ht := by decide },
  { original := ⟨89586, by norm_num⟩, p := 1155431, hp := Block89344.hp1155431, r := 625917, t := 660094, hrt := by decide, hc1 := Block89344.hc11155431, hpExp := Block89344.hpExp1155431, ht := by decide },
  { original := ⟨89587, by norm_num⟩, p := 1155431, hp := Block89344.hp1155431, r := 887247, t := 609044, hrt := by decide, hc1 := Block89344.hc11155431, hpExp := Block89344.hpExp1155431, ht := by decide },
  { original := ⟨89588, by norm_num⟩, p := 1155437, hp := Block89344.hp1155437, r := 1061632, t := 217327, hrt := by decide, hc1 := Block89344.hc11155437, hpExp := Block89344.hpExp1155437, ht := by decide },
  { original := ⟨89589, by norm_num⟩, p := 1155461, hp := Block89344.hp1155461, r := 213069, t := 769544, hrt := by decide, hc1 := Block89344.hc11155461, hpExp := Block89344.hpExp1155461, ht := by decide },
  { original := ⟨89590, by norm_num⟩, p := 1155499, hp := Block89344.hp1155499, r := 587701, t := 189051, hrt := by decide, hc1 := Block89344.hc11155499, hpExp := Block89344.hpExp1155499, ht := by decide },
  { original := ⟨89591, by norm_num⟩, p := 1155527, hp := Block89344.hp1155527, r := 6245, t := 481589, hrt := by decide, hc1 := Block89344.hc11155527, hpExp := Block89344.hpExp1155527, ht := by decide },
  { original := ⟨89592, by norm_num⟩, p := 1155527, hp := Block89344.hp1155527, r := 765320, t := 550778, hrt := by decide, hc1 := Block89344.hc11155527, hpExp := Block89344.hpExp1155527, ht := by decide },
  { original := ⟨89593, by norm_num⟩, p := 1155527, hp := Block89344.hp1155527, r := 867819, t := 123160, hrt := by decide, hc1 := Block89344.hc11155527, hpExp := Block89344.hpExp1155527, ht := by decide },
  { original := ⟨89594, by norm_num⟩, p := 1155529, hp := Block89344.hp1155529, r := 72443, t := 630832, hrt := by decide, hc1 := Block89344.hc11155529, hpExp := Block89344.hpExp1155529, ht := by decide },
  { original := ⟨89595, by norm_num⟩, p := 1155529, hp := Block89344.hp1155529, r := 406468, t := 892511, hrt := by decide, hc1 := Block89344.hc11155529, hpExp := Block89344.hpExp1155529, ht := by decide },
  { original := ⟨89596, by norm_num⟩, p := 1155529, hp := Block89344.hp1155529, r := 962990, t := 787715, hrt := by decide, hc1 := Block89344.hc11155529, hpExp := Block89344.hpExp1155529, ht := by decide },
  { original := ⟨89597, by norm_num⟩, p := 1155569, hp := Block89344.hp1155569, r := 668138, t := 750995, hrt := by decide, hc1 := Block89344.hc11155569, hpExp := Block89344.hpExp1155569, ht := by decide },
  { original := ⟨89598, by norm_num⟩, p := 1155569, hp := Block89344.hp1155569, r := 737581, t := 954783, hrt := by decide, hc1 := Block89344.hc11155569, hpExp := Block89344.hpExp1155569, ht := by decide },
  { original := ⟨89599, by norm_num⟩, p := 1155569, hp := Block89344.hp1155569, r := 974122, t := 605360, hrt := by decide, hc1 := Block89344.hc11155569, hpExp := Block89344.hpExp1155569, ht := by decide },
  { original := ⟨89600, by norm_num⟩, p := 1155577, hp := Block89344.hp1155577, r := 386139, t := 336230, hrt := by decide, hc1 := Block89344.hc11155577, hpExp := Block89344.hpExp1155577, ht := by decide },
  { original := ⟨89601, by norm_num⟩, p := 1155601, hp := Block89344.hp1155601, r := 263915, t := 141532, hrt := by decide, hc1 := Block89344.hc11155601, hpExp := Block89344.hpExp1155601, ht := by decide },
  { original := ⟨89602, by norm_num⟩, p := 1155607, hp := Block89344.hp1155607, r := 439358, t := 655907, hrt := by decide, hc1 := Block89344.hc11155607, hpExp := Block89344.hpExp1155607, ht := by decide },
  { original := ⟨89603, by norm_num⟩, p := 1155607, hp := Block89344.hp1155607, r := 479427, t := 1118483, hrt := by decide, hc1 := Block89344.hc11155607, hpExp := Block89344.hpExp1155607, ht := by decide },
  { original := ⟨89604, by norm_num⟩, p := 1155607, hp := Block89344.hp1155607, r := 587691, t := 536824, hrt := by decide, hc1 := Block89344.hc11155607, hpExp := Block89344.hpExp1155607, ht := by decide },
  { original := ⟨89605, by norm_num⟩, p := 1155613, hp := Block89344.hp1155613, r := 24361, t := 1009950, hrt := by decide, hc1 := Block89344.hc11155613, hpExp := Block89344.hpExp1155613, ht := by decide },
  { original := ⟨89606, by norm_num⟩, p := 1155617, hp := Block89344.hp1155617, r := 173635, t := 1138463, hrt := by decide, hc1 := Block89344.hc11155617, hpExp := Block89344.hpExp1155617, ht := by decide },
  { original := ⟨89607, by norm_num⟩, p := 1155629, hp := Block89344.hp1155629, r := 599194, t := 1046545, hrt := by decide, hc1 := Block89344.hc11155629, hpExp := Block89344.hpExp1155629, ht := by decide },
  { original := ⟨89608, by norm_num⟩, p := 1155631, hp := Block89344.hp1155631, r := 286644, t := 1092476, hrt := by decide, hc1 := Block89344.hc11155631, hpExp := Block89344.hpExp1155631, ht := by decide },
  { original := ⟨89609, by norm_num⟩, p := 1155653, hp := Block89344.hp1155653, r := 916867, t := 559981, hrt := by decide, hc1 := Block89344.hc11155653, hpExp := Block89344.hpExp1155653, ht := by decide },
  { original := ⟨89610, by norm_num⟩, p := 1155659, hp := Block89344.hp1155659, r := 310078, t := 922504, hrt := by decide, hc1 := Block89344.hc11155659, hpExp := Block89344.hpExp1155659, ht := by decide },
  { original := ⟨89611, by norm_num⟩, p := 1155659, hp := Block89344.hp1155659, r := 461916, t := 195983, hrt := by decide, hc1 := Block89344.hc11155659, hpExp := Block89344.hpExp1155659, ht := by decide },
  { original := ⟨89612, by norm_num⟩, p := 1155659, hp := Block89344.hp1155659, r := 884903, t := 37172, hrt := by decide, hc1 := Block89344.hc11155659, hpExp := Block89344.hpExp1155659, ht := by decide },
  { original := ⟨89613, by norm_num⟩, p := 1155697, hp := Block89344.hp1155697, r := 761394, t := 954693, hrt := by decide, hc1 := Block89344.hc11155697, hpExp := Block89344.hpExp1155697, ht := by decide },
  { original := ⟨89614, by norm_num⟩, p := 1155709, hp := Block89344.hp1155709, r := 715949, t := 383789, hrt := by decide, hc1 := Block89344.hc11155709, hpExp := Block89344.hpExp1155709, ht := by decide },
  { original := ⟨89615, by norm_num⟩, p := 1155733, hp := Block89344.hp1155733, r := 618586, t := 27551, hrt := by decide, hc1 := Block89344.hc11155733, hpExp := Block89344.hpExp1155733, ht := by decide },
  { original := ⟨89616, by norm_num⟩, p := 1155733, hp := Block89344.hp1155733, r := 967028, t := 1067338, hrt := by decide, hc1 := Block89344.hc11155733, hpExp := Block89344.hpExp1155733, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime89344 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert89344 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert89344_original : CertSeq 89344 cert89344 := by intro i; fin_cases i <;> rfl

theorem cert89344_rawRoot (i : Fin 256) : rawEval (cert89344 i).p (cert89344 i).r = 0 := by
  exact cert_rawRoot (cert89344 i)

@[simp] theorem prime89344_absNorm (i : Fin 256) :
    (prime89344 i).asIdeal.absNorm = (cert89344 i).p := by
  simp [prime89344]

@[simp] theorem prime89344_inertiaDeg (i : Fin 256) :
    (prime89344 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime89344]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert89344_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert89344_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime89344_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime89344_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
