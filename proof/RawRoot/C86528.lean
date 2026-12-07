import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block86528
theorem hp1111841 : Nat.Prime 1111841 := by norm_num
theorem hc11111841 : (K28Cubic.c1 : ZMod 1111841) ≠ 0 := by decide
theorem hpExp1111841 : ¬ 1111841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111867 : Nat.Prime 1111867 := by norm_num
theorem hc11111867 : (K28Cubic.c1 : ZMod 1111867) ≠ 0 := by decide
theorem hpExp1111867 : ¬ 1111867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111897 : Nat.Prime 1111897 := by norm_num
theorem hc11111897 : (K28Cubic.c1 : ZMod 1111897) ≠ 0 := by decide
theorem hpExp1111897 : ¬ 1111897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111921 : Nat.Prime 1111921 := by norm_num
theorem hc11111921 : (K28Cubic.c1 : ZMod 1111921) ≠ 0 := by decide
theorem hpExp1111921 : ¬ 1111921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111933 : Nat.Prime 1111933 := by norm_num
theorem hc11111933 : (K28Cubic.c1 : ZMod 1111933) ≠ 0 := by decide
theorem hpExp1111933 : ¬ 1111933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111963 : Nat.Prime 1111963 := by norm_num
theorem hc11111963 : (K28Cubic.c1 : ZMod 1111963) ≠ 0 := by decide
theorem hpExp1111963 : ¬ 1111963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111991 : Nat.Prime 1111991 := by norm_num
theorem hc11111991 : (K28Cubic.c1 : ZMod 1111991) ≠ 0 := by decide
theorem hpExp1111991 : ¬ 1111991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112003 : Nat.Prime 1112003 := by norm_num
theorem hc11112003 : (K28Cubic.c1 : ZMod 1112003) ≠ 0 := by decide
theorem hpExp1112003 : ¬ 1112003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112011 : Nat.Prime 1112011 := by norm_num
theorem hc11112011 : (K28Cubic.c1 : ZMod 1112011) ≠ 0 := by decide
theorem hpExp1112011 : ¬ 1112011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112017 : Nat.Prime 1112017 := by norm_num
theorem hc11112017 : (K28Cubic.c1 : ZMod 1112017) ≠ 0 := by decide
theorem hpExp1112017 : ¬ 1112017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112087 : Nat.Prime 1112087 := by norm_num
theorem hc11112087 : (K28Cubic.c1 : ZMod 1112087) ≠ 0 := by decide
theorem hpExp1112087 : ¬ 1112087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112107 : Nat.Prime 1112107 := by norm_num
theorem hc11112107 : (K28Cubic.c1 : ZMod 1112107) ≠ 0 := by decide
theorem hpExp1112107 : ¬ 1112107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112129 : Nat.Prime 1112129 := by norm_num
theorem hc11112129 : (K28Cubic.c1 : ZMod 1112129) ≠ 0 := by decide
theorem hpExp1112129 : ¬ 1112129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112131 : Nat.Prime 1112131 := by norm_num
theorem hc11112131 : (K28Cubic.c1 : ZMod 1112131) ≠ 0 := by decide
theorem hpExp1112131 : ¬ 1112131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112141 : Nat.Prime 1112141 := by norm_num
theorem hc11112141 : (K28Cubic.c1 : ZMod 1112141) ≠ 0 := by decide
theorem hpExp1112141 : ¬ 1112141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112143 : Nat.Prime 1112143 := by norm_num
theorem hc11112143 : (K28Cubic.c1 : ZMod 1112143) ≠ 0 := by decide
theorem hpExp1112143 : ¬ 1112143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112197 : Nat.Prime 1112197 := by norm_num
theorem hc11112197 : (K28Cubic.c1 : ZMod 1112197) ≠ 0 := by decide
theorem hpExp1112197 : ¬ 1112197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112201 : Nat.Prime 1112201 := by norm_num
theorem hc11112201 : (K28Cubic.c1 : ZMod 1112201) ≠ 0 := by decide
theorem hpExp1112201 : ¬ 1112201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112239 : Nat.Prime 1112239 := by norm_num
theorem hc11112239 : (K28Cubic.c1 : ZMod 1112239) ≠ 0 := by decide
theorem hpExp1112239 : ¬ 1112239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112269 : Nat.Prime 1112269 := by norm_num
theorem hc11112269 : (K28Cubic.c1 : ZMod 1112269) ≠ 0 := by decide
theorem hpExp1112269 : ¬ 1112269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112273 : Nat.Prime 1112273 := by norm_num
theorem hc11112273 : (K28Cubic.c1 : ZMod 1112273) ≠ 0 := by decide
theorem hpExp1112273 : ¬ 1112273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112323 : Nat.Prime 1112323 := by norm_num
theorem hc11112323 : (K28Cubic.c1 : ZMod 1112323) ≠ 0 := by decide
theorem hpExp1112323 : ¬ 1112323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112341 : Nat.Prime 1112341 := by norm_num
theorem hc11112341 : (K28Cubic.c1 : ZMod 1112341) ≠ 0 := by decide
theorem hpExp1112341 : ¬ 1112341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112351 : Nat.Prime 1112351 := by norm_num
theorem hc11112351 : (K28Cubic.c1 : ZMod 1112351) ≠ 0 := by decide
theorem hpExp1112351 : ¬ 1112351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112359 : Nat.Prime 1112359 := by norm_num
theorem hc11112359 : (K28Cubic.c1 : ZMod 1112359) ≠ 0 := by decide
theorem hpExp1112359 : ¬ 1112359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112369 : Nat.Prime 1112369 := by norm_num
theorem hc11112369 : (K28Cubic.c1 : ZMod 1112369) ≠ 0 := by decide
theorem hpExp1112369 : ¬ 1112369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112381 : Nat.Prime 1112381 := by norm_num
theorem hc11112381 : (K28Cubic.c1 : ZMod 1112381) ≠ 0 := by decide
theorem hpExp1112381 : ¬ 1112381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112383 : Nat.Prime 1112383 := by norm_num
theorem hc11112383 : (K28Cubic.c1 : ZMod 1112383) ≠ 0 := by decide
theorem hpExp1112383 : ¬ 1112383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112389 : Nat.Prime 1112389 := by norm_num
theorem hc11112389 : (K28Cubic.c1 : ZMod 1112389) ≠ 0 := by decide
theorem hpExp1112389 : ¬ 1112389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112413 : Nat.Prime 1112413 := by norm_num
theorem hc11112413 : (K28Cubic.c1 : ZMod 1112413) ≠ 0 := by decide
theorem hpExp1112413 : ¬ 1112413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112467 : Nat.Prime 1112467 := by norm_num
theorem hc11112467 : (K28Cubic.c1 : ZMod 1112467) ≠ 0 := by decide
theorem hpExp1112467 : ¬ 1112467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112477 : Nat.Prime 1112477 := by norm_num
theorem hc11112477 : (K28Cubic.c1 : ZMod 1112477) ≠ 0 := by decide
theorem hpExp1112477 : ¬ 1112477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112483 : Nat.Prime 1112483 := by norm_num
theorem hc11112483 : (K28Cubic.c1 : ZMod 1112483) ≠ 0 := by decide
theorem hpExp1112483 : ¬ 1112483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112509 : Nat.Prime 1112509 := by norm_num
theorem hc11112509 : (K28Cubic.c1 : ZMod 1112509) ≠ 0 := by decide
theorem hpExp1112509 : ¬ 1112509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112543 : Nat.Prime 1112543 := by norm_num
theorem hc11112543 : (K28Cubic.c1 : ZMod 1112543) ≠ 0 := by decide
theorem hpExp1112543 : ¬ 1112543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112549 : Nat.Prime 1112549 := by norm_num
theorem hc11112549 : (K28Cubic.c1 : ZMod 1112549) ≠ 0 := by decide
theorem hpExp1112549 : ¬ 1112549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112561 : Nat.Prime 1112561 := by norm_num
theorem hc11112561 : (K28Cubic.c1 : ZMod 1112561) ≠ 0 := by decide
theorem hpExp1112561 : ¬ 1112561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112569 : Nat.Prime 1112569 := by norm_num
theorem hc11112569 : (K28Cubic.c1 : ZMod 1112569) ≠ 0 := by decide
theorem hpExp1112569 : ¬ 1112569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112581 : Nat.Prime 1112581 := by norm_num
theorem hc11112581 : (K28Cubic.c1 : ZMod 1112581) ≠ 0 := by decide
theorem hpExp1112581 : ¬ 1112581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112611 : Nat.Prime 1112611 := by norm_num
theorem hc11112611 : (K28Cubic.c1 : ZMod 1112611) ≠ 0 := by decide
theorem hpExp1112611 : ¬ 1112611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112623 : Nat.Prime 1112623 := by norm_num
theorem hc11112623 : (K28Cubic.c1 : ZMod 1112623) ≠ 0 := by decide
theorem hpExp1112623 : ¬ 1112623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112653 : Nat.Prime 1112653 := by norm_num
theorem hc11112653 : (K28Cubic.c1 : ZMod 1112653) ≠ 0 := by decide
theorem hpExp1112653 : ¬ 1112653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112663 : Nat.Prime 1112663 := by norm_num
theorem hc11112663 : (K28Cubic.c1 : ZMod 1112663) ≠ 0 := by decide
theorem hpExp1112663 : ¬ 1112663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112677 : Nat.Prime 1112677 := by norm_num
theorem hc11112677 : (K28Cubic.c1 : ZMod 1112677) ≠ 0 := by decide
theorem hpExp1112677 : ¬ 1112677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112689 : Nat.Prime 1112689 := by norm_num
theorem hc11112689 : (K28Cubic.c1 : ZMod 1112689) ≠ 0 := by decide
theorem hpExp1112689 : ¬ 1112689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112731 : Nat.Prime 1112731 := by norm_num
theorem hc11112731 : (K28Cubic.c1 : ZMod 1112731) ≠ 0 := by decide
theorem hpExp1112731 : ¬ 1112731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112737 : Nat.Prime 1112737 := by norm_num
theorem hc11112737 : (K28Cubic.c1 : ZMod 1112737) ≠ 0 := by decide
theorem hpExp1112737 : ¬ 1112737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112747 : Nat.Prime 1112747 := by norm_num
theorem hc11112747 : (K28Cubic.c1 : ZMod 1112747) ≠ 0 := by decide
theorem hpExp1112747 : ¬ 1112747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112777 : Nat.Prime 1112777 := by norm_num
theorem hc11112777 : (K28Cubic.c1 : ZMod 1112777) ≠ 0 := by decide
theorem hpExp1112777 : ¬ 1112777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112779 : Nat.Prime 1112779 := by norm_num
theorem hc11112779 : (K28Cubic.c1 : ZMod 1112779) ≠ 0 := by decide
theorem hpExp1112779 : ¬ 1112779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112821 : Nat.Prime 1112821 := by norm_num
theorem hc11112821 : (K28Cubic.c1 : ZMod 1112821) ≠ 0 := by decide
theorem hpExp1112821 : ¬ 1112821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112827 : Nat.Prime 1112827 := by norm_num
theorem hc11112827 : (K28Cubic.c1 : ZMod 1112827) ≠ 0 := by decide
theorem hpExp1112827 : ¬ 1112827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112831 : Nat.Prime 1112831 := by norm_num
theorem hc11112831 : (K28Cubic.c1 : ZMod 1112831) ≠ 0 := by decide
theorem hpExp1112831 : ¬ 1112831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112833 : Nat.Prime 1112833 := by norm_num
theorem hc11112833 : (K28Cubic.c1 : ZMod 1112833) ≠ 0 := by decide
theorem hpExp1112833 : ¬ 1112833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112857 : Nat.Prime 1112857 := by norm_num
theorem hc11112857 : (K28Cubic.c1 : ZMod 1112857) ≠ 0 := by decide
theorem hpExp1112857 : ¬ 1112857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112897 : Nat.Prime 1112897 := by norm_num
theorem hc11112897 : (K28Cubic.c1 : ZMod 1112897) ≠ 0 := by decide
theorem hpExp1112897 : ¬ 1112897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112911 : Nat.Prime 1112911 := by norm_num
theorem hc11112911 : (K28Cubic.c1 : ZMod 1112911) ≠ 0 := by decide
theorem hpExp1112911 : ¬ 1112911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112921 : Nat.Prime 1112921 := by norm_num
theorem hc11112921 : (K28Cubic.c1 : ZMod 1112921) ≠ 0 := by decide
theorem hpExp1112921 : ¬ 1112921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112953 : Nat.Prime 1112953 := by norm_num
theorem hc11112953 : (K28Cubic.c1 : ZMod 1112953) ≠ 0 := by decide
theorem hpExp1112953 : ¬ 1112953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1112983 : Nat.Prime 1112983 := by norm_num
theorem hc11112983 : (K28Cubic.c1 : ZMod 1112983) ≠ 0 := by decide
theorem hpExp1112983 : ¬ 1112983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1112983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113011 : Nat.Prime 1113011 := by norm_num
theorem hc11113011 : (K28Cubic.c1 : ZMod 1113011) ≠ 0 := by decide
theorem hpExp1113011 : ¬ 1113011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113019 : Nat.Prime 1113019 := by norm_num
theorem hc11113019 : (K28Cubic.c1 : ZMod 1113019) ≠ 0 := by decide
theorem hpExp1113019 : ¬ 1113019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113043 : Nat.Prime 1113043 := by norm_num
theorem hc11113043 : (K28Cubic.c1 : ZMod 1113043) ≠ 0 := by decide
theorem hpExp1113043 : ¬ 1113043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113059 : Nat.Prime 1113059 := by norm_num
theorem hc11113059 : (K28Cubic.c1 : ZMod 1113059) ≠ 0 := by decide
theorem hpExp1113059 : ¬ 1113059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113103 : Nat.Prime 1113103 := by norm_num
theorem hc11113103 : (K28Cubic.c1 : ZMod 1113103) ≠ 0 := by decide
theorem hpExp1113103 : ¬ 1113103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113149 : Nat.Prime 1113149 := by norm_num
theorem hc11113149 : (K28Cubic.c1 : ZMod 1113149) ≠ 0 := by decide
theorem hpExp1113149 : ¬ 1113149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113157 : Nat.Prime 1113157 := by norm_num
theorem hc11113157 : (K28Cubic.c1 : ZMod 1113157) ≠ 0 := by decide
theorem hpExp1113157 : ¬ 1113157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113181 : Nat.Prime 1113181 := by norm_num
theorem hc11113181 : (K28Cubic.c1 : ZMod 1113181) ≠ 0 := by decide
theorem hpExp1113181 : ¬ 1113181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113187 : Nat.Prime 1113187 := by norm_num
theorem hc11113187 : (K28Cubic.c1 : ZMod 1113187) ≠ 0 := by decide
theorem hpExp1113187 : ¬ 1113187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113197 : Nat.Prime 1113197 := by norm_num
theorem hc11113197 : (K28Cubic.c1 : ZMod 1113197) ≠ 0 := by decide
theorem hpExp1113197 : ¬ 1113197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113199 : Nat.Prime 1113199 := by norm_num
theorem hc11113199 : (K28Cubic.c1 : ZMod 1113199) ≠ 0 := by decide
theorem hpExp1113199 : ¬ 1113199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113221 : Nat.Prime 1113221 := by norm_num
theorem hc11113221 : (K28Cubic.c1 : ZMod 1113221) ≠ 0 := by decide
theorem hpExp1113221 : ¬ 1113221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113239 : Nat.Prime 1113239 := by norm_num
theorem hc11113239 : (K28Cubic.c1 : ZMod 1113239) ≠ 0 := by decide
theorem hpExp1113239 : ¬ 1113239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113253 : Nat.Prime 1113253 := by norm_num
theorem hc11113253 : (K28Cubic.c1 : ZMod 1113253) ≠ 0 := by decide
theorem hpExp1113253 : ¬ 1113253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113257 : Nat.Prime 1113257 := by norm_num
theorem hc11113257 : (K28Cubic.c1 : ZMod 1113257) ≠ 0 := by decide
theorem hpExp1113257 : ¬ 1113257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113317 : Nat.Prime 1113317 := by norm_num
theorem hc11113317 : (K28Cubic.c1 : ZMod 1113317) ≠ 0 := by decide
theorem hpExp1113317 : ¬ 1113317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113319 : Nat.Prime 1113319 := by norm_num
theorem hc11113319 : (K28Cubic.c1 : ZMod 1113319) ≠ 0 := by decide
theorem hpExp1113319 : ¬ 1113319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113349 : Nat.Prime 1113349 := by norm_num
theorem hc11113349 : (K28Cubic.c1 : ZMod 1113349) ≠ 0 := by decide
theorem hpExp1113349 : ¬ 1113349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113401 : Nat.Prime 1113401 := by norm_num
theorem hc11113401 : (K28Cubic.c1 : ZMod 1113401) ≠ 0 := by decide
theorem hpExp1113401 : ¬ 1113401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113403 : Nat.Prime 1113403 := by norm_num
theorem hc11113403 : (K28Cubic.c1 : ZMod 1113403) ≠ 0 := by decide
theorem hpExp1113403 : ¬ 1113403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113461 : Nat.Prime 1113461 := by norm_num
theorem hc11113461 : (K28Cubic.c1 : ZMod 1113461) ≠ 0 := by decide
theorem hpExp1113461 : ¬ 1113461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113481 : Nat.Prime 1113481 := by norm_num
theorem hc11113481 : (K28Cubic.c1 : ZMod 1113481) ≠ 0 := by decide
theorem hpExp1113481 : ¬ 1113481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113491 : Nat.Prime 1113491 := by norm_num
theorem hc11113491 : (K28Cubic.c1 : ZMod 1113491) ≠ 0 := by decide
theorem hpExp1113491 : ¬ 1113491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113509 : Nat.Prime 1113509 := by norm_num
theorem hc11113509 : (K28Cubic.c1 : ZMod 1113509) ≠ 0 := by decide
theorem hpExp1113509 : ¬ 1113509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113527 : Nat.Prime 1113527 := by norm_num
theorem hc11113527 : (K28Cubic.c1 : ZMod 1113527) ≠ 0 := by decide
theorem hpExp1113527 : ¬ 1113527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113557 : Nat.Prime 1113557 := by norm_num
theorem hc11113557 : (K28Cubic.c1 : ZMod 1113557) ≠ 0 := by decide
theorem hpExp1113557 : ¬ 1113557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113569 : Nat.Prime 1113569 := by norm_num
theorem hc11113569 : (K28Cubic.c1 : ZMod 1113569) ≠ 0 := by decide
theorem hpExp1113569 : ¬ 1113569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113587 : Nat.Prime 1113587 := by norm_num
theorem hc11113587 : (K28Cubic.c1 : ZMod 1113587) ≠ 0 := by decide
theorem hpExp1113587 : ¬ 1113587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113599 : Nat.Prime 1113599 := by norm_num
theorem hc11113599 : (K28Cubic.c1 : ZMod 1113599) ≠ 0 := by decide
theorem hpExp1113599 : ¬ 1113599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113617 : Nat.Prime 1113617 := by norm_num
theorem hc11113617 : (K28Cubic.c1 : ZMod 1113617) ≠ 0 := by decide
theorem hpExp1113617 : ¬ 1113617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113643 : Nat.Prime 1113643 := by norm_num
theorem hc11113643 : (K28Cubic.c1 : ZMod 1113643) ≠ 0 := by decide
theorem hpExp1113643 : ¬ 1113643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113667 : Nat.Prime 1113667 := by norm_num
theorem hc11113667 : (K28Cubic.c1 : ZMod 1113667) ≠ 0 := by decide
theorem hpExp1113667 : ¬ 1113667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113703 : Nat.Prime 1113703 := by norm_num
theorem hc11113703 : (K28Cubic.c1 : ZMod 1113703) ≠ 0 := by decide
theorem hpExp1113703 : ¬ 1113703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113719 : Nat.Prime 1113719 := by norm_num
theorem hc11113719 : (K28Cubic.c1 : ZMod 1113719) ≠ 0 := by decide
theorem hpExp1113719 : ¬ 1113719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113751 : Nat.Prime 1113751 := by norm_num
theorem hc11113751 : (K28Cubic.c1 : ZMod 1113751) ≠ 0 := by decide
theorem hpExp1113751 : ¬ 1113751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113773 : Nat.Prime 1113773 := by norm_num
theorem hc11113773 : (K28Cubic.c1 : ZMod 1113773) ≠ 0 := by decide
theorem hpExp1113773 : ¬ 1113773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113781 : Nat.Prime 1113781 := by norm_num
theorem hc11113781 : (K28Cubic.c1 : ZMod 1113781) ≠ 0 := by decide
theorem hpExp1113781 : ¬ 1113781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113787 : Nat.Prime 1113787 := by norm_num
theorem hc11113787 : (K28Cubic.c1 : ZMod 1113787) ≠ 0 := by decide
theorem hpExp1113787 : ¬ 1113787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113793 : Nat.Prime 1113793 := by norm_num
theorem hc11113793 : (K28Cubic.c1 : ZMod 1113793) ≠ 0 := by decide
theorem hpExp1113793 : ¬ 1113793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113797 : Nat.Prime 1113797 := by norm_num
theorem hc11113797 : (K28Cubic.c1 : ZMod 1113797) ≠ 0 := by decide
theorem hpExp1113797 : ¬ 1113797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113887 : Nat.Prime 1113887 := by norm_num
theorem hc11113887 : (K28Cubic.c1 : ZMod 1113887) ≠ 0 := by decide
theorem hpExp1113887 : ¬ 1113887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113899 : Nat.Prime 1113899 := by norm_num
theorem hc11113899 : (K28Cubic.c1 : ZMod 1113899) ≠ 0 := by decide
theorem hpExp1113899 : ¬ 1113899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113941 : Nat.Prime 1113941 := by norm_num
theorem hc11113941 : (K28Cubic.c1 : ZMod 1113941) ≠ 0 := by decide
theorem hpExp1113941 : ¬ 1113941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113949 : Nat.Prime 1113949 := by norm_num
theorem hc11113949 : (K28Cubic.c1 : ZMod 1113949) ≠ 0 := by decide
theorem hpExp1113949 : ¬ 1113949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113953 : Nat.Prime 1113953 := by norm_num
theorem hc11113953 : (K28Cubic.c1 : ZMod 1113953) ≠ 0 := by decide
theorem hpExp1113953 : ¬ 1113953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113961 : Nat.Prime 1113961 := by norm_num
theorem hc11113961 : (K28Cubic.c1 : ZMod 1113961) ≠ 0 := by decide
theorem hpExp1113961 : ¬ 1113961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1113971 : Nat.Prime 1113971 := by norm_num
theorem hc11113971 : (K28Cubic.c1 : ZMod 1113971) ≠ 0 := by decide
theorem hpExp1113971 : ¬ 1113971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1113971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114019 : Nat.Prime 1114019 := by norm_num
theorem hc11114019 : (K28Cubic.c1 : ZMod 1114019) ≠ 0 := by decide
theorem hpExp1114019 : ¬ 1114019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114031 : Nat.Prime 1114031 := by norm_num
theorem hc11114031 : (K28Cubic.c1 : ZMod 1114031) ≠ 0 := by decide
theorem hpExp1114031 : ¬ 1114031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114037 : Nat.Prime 1114037 := by norm_num
theorem hc11114037 : (K28Cubic.c1 : ZMod 1114037) ≠ 0 := by decide
theorem hpExp1114037 : ¬ 1114037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114039 : Nat.Prime 1114039 := by norm_num
theorem hc11114039 : (K28Cubic.c1 : ZMod 1114039) ≠ 0 := by decide
theorem hpExp1114039 : ¬ 1114039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114049 : Nat.Prime 1114049 := by norm_num
theorem hc11114049 : (K28Cubic.c1 : ZMod 1114049) ≠ 0 := by decide
theorem hpExp1114049 : ¬ 1114049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114063 : Nat.Prime 1114063 := by norm_num
theorem hc11114063 : (K28Cubic.c1 : ZMod 1114063) ≠ 0 := by decide
theorem hpExp1114063 : ¬ 1114063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114213 : Nat.Prime 1114213 := by norm_num
theorem hc11114213 : (K28Cubic.c1 : ZMod 1114213) ≠ 0 := by decide
theorem hpExp1114213 : ¬ 1114213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114241 : Nat.Prime 1114241 := by norm_num
theorem hc11114241 : (K28Cubic.c1 : ZMod 1114241) ≠ 0 := by decide
theorem hpExp1114241 : ¬ 1114241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114261 : Nat.Prime 1114261 := by norm_num
theorem hc11114261 : (K28Cubic.c1 : ZMod 1114261) ≠ 0 := by decide
theorem hpExp1114261 : ¬ 1114261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114273 : Nat.Prime 1114273 := by norm_num
theorem hc11114273 : (K28Cubic.c1 : ZMod 1114273) ≠ 0 := by decide
theorem hpExp1114273 : ¬ 1114273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114301 : Nat.Prime 1114301 := by norm_num
theorem hc11114301 : (K28Cubic.c1 : ZMod 1114301) ≠ 0 := by decide
theorem hpExp1114301 : ¬ 1114301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114303 : Nat.Prime 1114303 := by norm_num
theorem hc11114303 : (K28Cubic.c1 : ZMod 1114303) ≠ 0 := by decide
theorem hpExp1114303 : ¬ 1114303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114381 : Nat.Prime 1114381 := by norm_num
theorem hc11114381 : (K28Cubic.c1 : ZMod 1114381) ≠ 0 := by decide
theorem hpExp1114381 : ¬ 1114381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114397 : Nat.Prime 1114397 := by norm_num
theorem hc11114397 : (K28Cubic.c1 : ZMod 1114397) ≠ 0 := by decide
theorem hpExp1114397 : ¬ 1114397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114427 : Nat.Prime 1114427 := by norm_num
theorem hc11114427 : (K28Cubic.c1 : ZMod 1114427) ≠ 0 := by decide
theorem hpExp1114427 : ¬ 1114427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114447 : Nat.Prime 1114447 := by norm_num
theorem hc11114447 : (K28Cubic.c1 : ZMod 1114447) ≠ 0 := by decide
theorem hpExp1114447 : ¬ 1114447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114471 : Nat.Prime 1114471 := by norm_num
theorem hc11114471 : (K28Cubic.c1 : ZMod 1114471) ≠ 0 := by decide
theorem hpExp1114471 : ¬ 1114471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114501 : Nat.Prime 1114501 := by norm_num
theorem hc11114501 : (K28Cubic.c1 : ZMod 1114501) ≠ 0 := by decide
theorem hpExp1114501 : ¬ 1114501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114523 : Nat.Prime 1114523 := by norm_num
theorem hc11114523 : (K28Cubic.c1 : ZMod 1114523) ≠ 0 := by decide
theorem hpExp1114523 : ¬ 1114523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114541 : Nat.Prime 1114541 := by norm_num
theorem hc11114541 : (K28Cubic.c1 : ZMod 1114541) ≠ 0 := by decide
theorem hpExp1114541 : ¬ 1114541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114549 : Nat.Prime 1114549 := by norm_num
theorem hc11114549 : (K28Cubic.c1 : ZMod 1114549) ≠ 0 := by decide
theorem hpExp1114549 : ¬ 1114549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114573 : Nat.Prime 1114573 := by norm_num
theorem hc11114573 : (K28Cubic.c1 : ZMod 1114573) ≠ 0 := by decide
theorem hpExp1114573 : ¬ 1114573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114577 : Nat.Prime 1114577 := by norm_num
theorem hc11114577 : (K28Cubic.c1 : ZMod 1114577) ≠ 0 := by decide
theorem hpExp1114577 : ¬ 1114577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114591 : Nat.Prime 1114591 := by norm_num
theorem hc11114591 : (K28Cubic.c1 : ZMod 1114591) ≠ 0 := by decide
theorem hpExp1114591 : ¬ 1114591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114601 : Nat.Prime 1114601 := by norm_num
theorem hc11114601 : (K28Cubic.c1 : ZMod 1114601) ≠ 0 := by decide
theorem hpExp1114601 : ¬ 1114601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114613 : Nat.Prime 1114613 := by norm_num
theorem hc11114613 : (K28Cubic.c1 : ZMod 1114613) ≠ 0 := by decide
theorem hpExp1114613 : ¬ 1114613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114651 : Nat.Prime 1114651 := by norm_num
theorem hc11114651 : (K28Cubic.c1 : ZMod 1114651) ≠ 0 := by decide
theorem hpExp1114651 : ¬ 1114651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114657 : Nat.Prime 1114657 := by norm_num
theorem hc11114657 : (K28Cubic.c1 : ZMod 1114657) ≠ 0 := by decide
theorem hpExp1114657 : ¬ 1114657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114693 : Nat.Prime 1114693 := by norm_num
theorem hc11114693 : (K28Cubic.c1 : ZMod 1114693) ≠ 0 := by decide
theorem hpExp1114693 : ¬ 1114693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114709 : Nat.Prime 1114709 := by norm_num
theorem hc11114709 : (K28Cubic.c1 : ZMod 1114709) ≠ 0 := by decide
theorem hpExp1114709 : ¬ 1114709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114721 : Nat.Prime 1114721 := by norm_num
theorem hc11114721 : (K28Cubic.c1 : ZMod 1114721) ≠ 0 := by decide
theorem hpExp1114721 : ¬ 1114721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114801 : Nat.Prime 1114801 := by norm_num
theorem hc11114801 : (K28Cubic.c1 : ZMod 1114801) ≠ 0 := by decide
theorem hpExp1114801 : ¬ 1114801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114807 : Nat.Prime 1114807 := by norm_num
theorem hc11114807 : (K28Cubic.c1 : ZMod 1114807) ≠ 0 := by decide
theorem hpExp1114807 : ¬ 1114807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114811 : Nat.Prime 1114811 := by norm_num
theorem hc11114811 : (K28Cubic.c1 : ZMod 1114811) ≠ 0 := by decide
theorem hpExp1114811 : ¬ 1114811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114829 : Nat.Prime 1114829 := by norm_num
theorem hc11114829 : (K28Cubic.c1 : ZMod 1114829) ≠ 0 := by decide
theorem hpExp1114829 : ¬ 1114829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114849 : Nat.Prime 1114849 := by norm_num
theorem hc11114849 : (K28Cubic.c1 : ZMod 1114849) ≠ 0 := by decide
theorem hpExp1114849 : ¬ 1114849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114859 : Nat.Prime 1114859 := by norm_num
theorem hc11114859 : (K28Cubic.c1 : ZMod 1114859) ≠ 0 := by decide
theorem hpExp1114859 : ¬ 1114859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114873 : Nat.Prime 1114873 := by norm_num
theorem hc11114873 : (K28Cubic.c1 : ZMod 1114873) ≠ 0 := by decide
theorem hpExp1114873 : ¬ 1114873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114909 : Nat.Prime 1114909 := by norm_num
theorem hc11114909 : (K28Cubic.c1 : ZMod 1114909) ≠ 0 := by decide
theorem hpExp1114909 : ¬ 1114909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114937 : Nat.Prime 1114937 := by norm_num
theorem hc11114937 : (K28Cubic.c1 : ZMod 1114937) ≠ 0 := by decide
theorem hpExp1114937 : ¬ 1114937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114943 : Nat.Prime 1114943 := by norm_num
theorem hc11114943 : (K28Cubic.c1 : ZMod 1114943) ≠ 0 := by decide
theorem hpExp1114943 : ¬ 1114943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114969 : Nat.Prime 1114969 := by norm_num
theorem hc11114969 : (K28Cubic.c1 : ZMod 1114969) ≠ 0 := by decide
theorem hpExp1114969 : ¬ 1114969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114987 : Nat.Prime 1114987 := by norm_num
theorem hc11114987 : (K28Cubic.c1 : ZMod 1114987) ≠ 0 := by decide
theorem hpExp1114987 : ¬ 1114987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1114999 : Nat.Prime 1114999 := by norm_num
theorem hc11114999 : (K28Cubic.c1 : ZMod 1114999) ≠ 0 := by decide
theorem hpExp1114999 : ¬ 1114999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1114999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115011 : Nat.Prime 1115011 := by norm_num
theorem hc11115011 : (K28Cubic.c1 : ZMod 1115011) ≠ 0 := by decide
theorem hpExp1115011 : ¬ 1115011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115027 : Nat.Prime 1115027 := by norm_num
theorem hc11115027 : (K28Cubic.c1 : ZMod 1115027) ≠ 0 := by decide
theorem hpExp1115027 : ¬ 1115027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115057 : Nat.Prime 1115057 := by norm_num
theorem hc11115057 : (K28Cubic.c1 : ZMod 1115057) ≠ 0 := by decide
theorem hpExp1115057 : ¬ 1115057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115071 : Nat.Prime 1115071 := by norm_num
theorem hc11115071 : (K28Cubic.c1 : ZMod 1115071) ≠ 0 := by decide
theorem hpExp1115071 : ¬ 1115071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115089 : Nat.Prime 1115089 := by norm_num
theorem hc11115089 : (K28Cubic.c1 : ZMod 1115089) ≠ 0 := by decide
theorem hpExp1115089 : ¬ 1115089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115131 : Nat.Prime 1115131 := by norm_num
theorem hc11115131 : (K28Cubic.c1 : ZMod 1115131) ≠ 0 := by decide
theorem hpExp1115131 : ¬ 1115131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115189 : Nat.Prime 1115189 := by norm_num
theorem hc11115189 : (K28Cubic.c1 : ZMod 1115189) ≠ 0 := by decide
theorem hpExp1115189 : ¬ 1115189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115227 : Nat.Prime 1115227 := by norm_num
theorem hc11115227 : (K28Cubic.c1 : ZMod 1115227) ≠ 0 := by decide
theorem hpExp1115227 : ¬ 1115227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115237 : Nat.Prime 1115237 := by norm_num
theorem hc11115237 : (K28Cubic.c1 : ZMod 1115237) ≠ 0 := by decide
theorem hpExp1115237 : ¬ 1115237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115267 : Nat.Prime 1115267 := by norm_num
theorem hc11115267 : (K28Cubic.c1 : ZMod 1115267) ≠ 0 := by decide
theorem hpExp1115267 : ¬ 1115267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115269 : Nat.Prime 1115269 := by norm_num
theorem hc11115269 : (K28Cubic.c1 : ZMod 1115269) ≠ 0 := by decide
theorem hpExp1115269 : ¬ 1115269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115273 : Nat.Prime 1115273 := by norm_num
theorem hc11115273 : (K28Cubic.c1 : ZMod 1115273) ≠ 0 := by decide
theorem hpExp1115273 : ¬ 1115273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115297 : Nat.Prime 1115297 := by norm_num
theorem hc11115297 : (K28Cubic.c1 : ZMod 1115297) ≠ 0 := by decide
theorem hpExp1115297 : ¬ 1115297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1115299 : Nat.Prime 1115299 := by norm_num
theorem hc11115299 : (K28Cubic.c1 : ZMod 1115299) ≠ 0 := by decide
theorem hpExp1115299 : ¬ 1115299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1115299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block86528

/-- Raw-root certificates 86528 through 86783; original columns are stored explicitly. -/
def cert86528 : Fin 256 → RootCert := ![
  { original := ⟨86545, by norm_num⟩, p := 1111841, hp := Block86528.hp1111841, r := 642297, t := 528728, hrt := by decide, hc1 := Block86528.hc11111841, hpExp := Block86528.hpExp1111841, ht := by decide },
  { original := ⟨86546, by norm_num⟩, p := 1111841, hp := Block86528.hp1111841, r := 862395, t := 1027348, hrt := by decide, hc1 := Block86528.hc11111841, hpExp := Block86528.hpExp1111841, ht := by decide },
  { original := ⟨86547, by norm_num⟩, p := 1111867, hp := Block86528.hp1111867, r := 405109, t := 614449, hrt := by decide, hc1 := Block86528.hc11111867, hpExp := Block86528.hpExp1111867, ht := by decide },
  { original := ⟨86548, by norm_num⟩, p := 1111867, hp := Block86528.hp1111867, r := 737093, t := 528242, hrt := by decide, hc1 := Block86528.hc11111867, hpExp := Block86528.hpExp1111867, ht := by decide },
  { original := ⟨86549, by norm_num⟩, p := 1111867, hp := Block86528.hp1111867, r := 1095832, t := 1081043, hrt := by decide, hc1 := Block86528.hc11111867, hpExp := Block86528.hpExp1111867, ht := by decide },
  { original := ⟨86550, by norm_num⟩, p := 1111897, hp := Block86528.hp1111897, r := 829172, t := 599173, hrt := by decide, hc1 := Block86528.hc11111897, hpExp := Block86528.hpExp1111897, ht := by decide },
  { original := ⟨86551, by norm_num⟩, p := 1111921, hp := Block86528.hp1111921, r := 474556, t := 737984, hrt := by decide, hc1 := Block86528.hc11111921, hpExp := Block86528.hpExp1111921, ht := by decide },
  { original := ⟨86552, by norm_num⟩, p := 1111933, hp := Block86528.hp1111933, r := 770619, t := 653140, hrt := by decide, hc1 := Block86528.hc11111933, hpExp := Block86528.hpExp1111933, ht := by decide },
  { original := ⟨86553, by norm_num⟩, p := 1111933, hp := Block86528.hp1111933, r := 930704, t := 74050, hrt := by decide, hc1 := Block86528.hc11111933, hpExp := Block86528.hpExp1111933, ht := by decide },
  { original := ⟨86554, by norm_num⟩, p := 1111933, hp := Block86528.hp1111933, r := 1056981, t := 384743, hrt := by decide, hc1 := Block86528.hc11111933, hpExp := Block86528.hpExp1111933, ht := by decide },
  { original := ⟨86555, by norm_num⟩, p := 1111963, hp := Block86528.hp1111963, r := 66777, t := 466573, hrt := by decide, hc1 := Block86528.hc11111963, hpExp := Block86528.hpExp1111963, ht := by decide },
  { original := ⟨86556, by norm_num⟩, p := 1111991, hp := Block86528.hp1111991, r := 116806, t := 289490, hrt := by decide, hc1 := Block86528.hc11111991, hpExp := Block86528.hpExp1111991, ht := by decide },
  { original := ⟨86557, by norm_num⟩, p := 1112003, hp := Block86528.hp1112003, r := 229665, t := 886601, hrt := by decide, hc1 := Block86528.hc11112003, hpExp := Block86528.hpExp1112003, ht := by decide },
  { original := ⟨86558, by norm_num⟩, p := 1112011, hp := Block86528.hp1112011, r := 51773, t := 442960, hrt := by decide, hc1 := Block86528.hc11112011, hpExp := Block86528.hpExp1112011, ht := by decide },
  { original := ⟨86559, by norm_num⟩, p := 1112017, hp := Block86528.hp1112017, r := 754306, t := 807659, hrt := by decide, hc1 := Block86528.hc11112017, hpExp := Block86528.hpExp1112017, ht := by decide },
  { original := ⟨86560, by norm_num⟩, p := 1112087, hp := Block86528.hp1112087, r := 86715, t := 284114, hrt := by decide, hc1 := Block86528.hc11112087, hpExp := Block86528.hpExp1112087, ht := by decide },
  { original := ⟨86561, by norm_num⟩, p := 1112107, hp := Block86528.hp1112107, r := 98471, t := 295193, hrt := by decide, hc1 := Block86528.hc11112107, hpExp := Block86528.hpExp1112107, ht := by decide },
  { original := ⟨86562, by norm_num⟩, p := 1112129, hp := Block86528.hp1112129, r := 398123, t := 938632, hrt := by decide, hc1 := Block86528.hc11112129, hpExp := Block86528.hpExp1112129, ht := by decide },
  { original := ⟨86563, by norm_num⟩, p := 1112131, hp := Block86528.hp1112131, r := 73092, t := 156705, hrt := by decide, hc1 := Block86528.hc11112131, hpExp := Block86528.hpExp1112131, ht := by decide },
  { original := ⟨86564, by norm_num⟩, p := 1112131, hp := Block86528.hp1112131, r := 619890, t := 183788, hrt := by decide, hc1 := Block86528.hc11112131, hpExp := Block86528.hpExp1112131, ht := by decide },
  { original := ⟨86565, by norm_num⟩, p := 1112131, hp := Block86528.hp1112131, r := 991985, t := 771638, hrt := by decide, hc1 := Block86528.hc11112131, hpExp := Block86528.hpExp1112131, ht := by decide },
  { original := ⟨86566, by norm_num⟩, p := 1112141, hp := Block86528.hp1112141, r := 247533, t := 362724, hrt := by decide, hc1 := Block86528.hc11112141, hpExp := Block86528.hpExp1112141, ht := by decide },
  { original := ⟨86567, by norm_num⟩, p := 1112141, hp := Block86528.hp1112141, r := 301442, t := 695041, hrt := by decide, hc1 := Block86528.hc11112141, hpExp := Block86528.hpExp1112141, ht := by decide },
  { original := ⟨86568, by norm_num⟩, p := 1112141, hp := Block86528.hp1112141, r := 828405, t := 54376, hrt := by decide, hc1 := Block86528.hc11112141, hpExp := Block86528.hpExp1112141, ht := by decide },
  { original := ⟨86569, by norm_num⟩, p := 1112143, hp := Block86528.hp1112143, r := 574630, t := 91203, hrt := by decide, hc1 := Block86528.hc11112143, hpExp := Block86528.hpExp1112143, ht := by decide },
  { original := ⟨86570, by norm_num⟩, p := 1112143, hp := Block86528.hp1112143, r := 592418, t := 298086, hrt := by decide, hc1 := Block86528.hc11112143, hpExp := Block86528.hpExp1112143, ht := by decide },
  { original := ⟨86571, by norm_num⟩, p := 1112143, hp := Block86528.hp1112143, r := 968072, t := 722854, hrt := by decide, hc1 := Block86528.hc11112143, hpExp := Block86528.hpExp1112143, ht := by decide },
  { original := ⟨86572, by norm_num⟩, p := 1112197, hp := Block86528.hp1112197, r := 729878, t := 901932, hrt := by decide, hc1 := Block86528.hc11112197, hpExp := Block86528.hpExp1112197, ht := by decide },
  { original := ⟨86573, by norm_num⟩, p := 1112201, hp := Block86528.hp1112201, r := 261200, t := 1089769, hrt := by decide, hc1 := Block86528.hc11112201, hpExp := Block86528.hpExp1112201, ht := by decide },
  { original := ⟨86574, by norm_num⟩, p := 1112239, hp := Block86528.hp1112239, r := 796644, t := 694471, hrt := by decide, hc1 := Block86528.hc11112239, hpExp := Block86528.hpExp1112239, ht := by decide },
  { original := ⟨86575, by norm_num⟩, p := 1112269, hp := Block86528.hp1112269, r := 717813, t := 26259, hrt := by decide, hc1 := Block86528.hc11112269, hpExp := Block86528.hpExp1112269, ht := by decide },
  { original := ⟨86576, by norm_num⟩, p := 1112273, hp := Block86528.hp1112273, r := 36700, t := 1013742, hrt := by decide, hc1 := Block86528.hc11112273, hpExp := Block86528.hpExp1112273, ht := by decide },
  { original := ⟨86577, by norm_num⟩, p := 1112323, hp := Block86528.hp1112323, r := 743686, t := 908706, hrt := by decide, hc1 := Block86528.hc11112323, hpExp := Block86528.hpExp1112323, ht := by decide },
  { original := ⟨86578, by norm_num⟩, p := 1112323, hp := Block86528.hp1112323, r := 818044, t := 412263, hrt := by decide, hc1 := Block86528.hc11112323, hpExp := Block86528.hpExp1112323, ht := by decide },
  { original := ⟨86579, by norm_num⟩, p := 1112323, hp := Block86528.hp1112323, r := 992667, t := 903677, hrt := by decide, hc1 := Block86528.hc11112323, hpExp := Block86528.hpExp1112323, ht := by decide },
  { original := ⟨86580, by norm_num⟩, p := 1112341, hp := Block86528.hp1112341, r := 19627, t := 883541, hrt := by decide, hc1 := Block86528.hc11112341, hpExp := Block86528.hpExp1112341, ht := by decide },
  { original := ⟨86581, by norm_num⟩, p := 1112341, hp := Block86528.hp1112341, r := 322342, t := 118688, hrt := by decide, hc1 := Block86528.hc11112341, hpExp := Block86528.hpExp1112341, ht := by decide },
  { original := ⟨86582, by norm_num⟩, p := 1112341, hp := Block86528.hp1112341, r := 887175, t := 110112, hrt := by decide, hc1 := Block86528.hc11112341, hpExp := Block86528.hpExp1112341, ht := by decide },
  { original := ⟨86583, by norm_num⟩, p := 1112351, hp := Block86528.hp1112351, r := 1106978, t := 122317, hrt := by decide, hc1 := Block86528.hc11112351, hpExp := Block86528.hpExp1112351, ht := by decide },
  { original := ⟨86584, by norm_num⟩, p := 1112359, hp := Block86528.hp1112359, r := 812605, t := 711785, hrt := by decide, hc1 := Block86528.hc11112359, hpExp := Block86528.hpExp1112359, ht := by decide },
  { original := ⟨86585, by norm_num⟩, p := 1112369, hp := Block86528.hp1112369, r := 16151, t := 238220, hrt := by decide, hc1 := Block86528.hc11112369, hpExp := Block86528.hpExp1112369, ht := by decide },
  { original := ⟨86586, by norm_num⟩, p := 1112381, hp := Block86528.hp1112381, r := 636930, t := 443775, hrt := by decide, hc1 := Block86528.hc11112381, hpExp := Block86528.hpExp1112381, ht := by decide },
  { original := ⟨86587, by norm_num⟩, p := 1112383, hp := Block86528.hp1112383, r := 701005, t := 584846, hrt := by decide, hc1 := Block86528.hc11112383, hpExp := Block86528.hpExp1112383, ht := by decide },
  { original := ⟨86588, by norm_num⟩, p := 1112389, hp := Block86528.hp1112389, r := 867571, t := 795942, hrt := by decide, hc1 := Block86528.hc11112389, hpExp := Block86528.hpExp1112389, ht := by decide },
  { original := ⟨86589, by norm_num⟩, p := 1112413, hp := Block86528.hp1112413, r := 878622, t := 1061782, hrt := by decide, hc1 := Block86528.hc11112413, hpExp := Block86528.hpExp1112413, ht := by decide },
  { original := ⟨86590, by norm_num⟩, p := 1112467, hp := Block86528.hp1112467, r := 337138, t := 401968, hrt := by decide, hc1 := Block86528.hc11112467, hpExp := Block86528.hpExp1112467, ht := by decide },
  { original := ⟨86591, by norm_num⟩, p := 1112467, hp := Block86528.hp1112467, r := 651208, t := 231272, hrt := by decide, hc1 := Block86528.hc11112467, hpExp := Block86528.hpExp1112467, ht := by decide },
  { original := ⟨86592, by norm_num⟩, p := 1112467, hp := Block86528.hp1112467, r := 659835, t := 479227, hrt := by decide, hc1 := Block86528.hc11112467, hpExp := Block86528.hpExp1112467, ht := by decide },
  { original := ⟨86593, by norm_num⟩, p := 1112477, hp := Block86528.hp1112477, r := 673147, t := 914271, hrt := by decide, hc1 := Block86528.hc11112477, hpExp := Block86528.hpExp1112477, ht := by decide },
  { original := ⟨86594, by norm_num⟩, p := 1112483, hp := Block86528.hp1112483, r := 929249, t := 468932, hrt := by decide, hc1 := Block86528.hc11112483, hpExp := Block86528.hpExp1112483, ht := by decide },
  { original := ⟨86595, by norm_num⟩, p := 1112509, hp := Block86528.hp1112509, r := 365831, t := 81677, hrt := by decide, hc1 := Block86528.hc11112509, hpExp := Block86528.hpExp1112509, ht := by decide },
  { original := ⟨86596, by norm_num⟩, p := 1112543, hp := Block86528.hp1112543, r := 1056614, t := 477245, hrt := by decide, hc1 := Block86528.hc11112543, hpExp := Block86528.hpExp1112543, ht := by decide },
  { original := ⟨86597, by norm_num⟩, p := 1112549, hp := Block86528.hp1112549, r := 216986, t := 204219, hrt := by decide, hc1 := Block86528.hc11112549, hpExp := Block86528.hpExp1112549, ht := by decide },
  { original := ⟨86598, by norm_num⟩, p := 1112549, hp := Block86528.hp1112549, r := 322998, t := 635449, hrt := by decide, hc1 := Block86528.hc11112549, hpExp := Block86528.hpExp1112549, ht := by decide },
  { original := ⟨86599, by norm_num⟩, p := 1112549, hp := Block86528.hp1112549, r := 1051589, t := 272881, hrt := by decide, hc1 := Block86528.hc11112549, hpExp := Block86528.hpExp1112549, ht := by decide },
  { original := ⟨86600, by norm_num⟩, p := 1112561, hp := Block86528.hp1112561, r := 31992, t := 116092, hrt := by decide, hc1 := Block86528.hc11112561, hpExp := Block86528.hpExp1112561, ht := by decide },
  { original := ⟨86601, by norm_num⟩, p := 1112569, hp := Block86528.hp1112569, r := 336540, t := 990952, hrt := by decide, hc1 := Block86528.hc11112569, hpExp := Block86528.hpExp1112569, ht := by decide },
  { original := ⟨86602, by norm_num⟩, p := 1112569, hp := Block86528.hp1112569, r := 584328, t := 1100182, hrt := by decide, hc1 := Block86528.hc11112569, hpExp := Block86528.hpExp1112569, ht := by decide },
  { original := ⟨86603, by norm_num⟩, p := 1112569, hp := Block86528.hp1112569, r := 1088022, t := 134004, hrt := by decide, hc1 := Block86528.hc11112569, hpExp := Block86528.hpExp1112569, ht := by decide },
  { original := ⟨86604, by norm_num⟩, p := 1112581, hp := Block86528.hp1112581, r := 409009, t := 160463, hrt := by decide, hc1 := Block86528.hc11112581, hpExp := Block86528.hpExp1112581, ht := by decide },
  { original := ⟨86605, by norm_num⟩, p := 1112611, hp := Block86528.hp1112611, r := 241961, t := 965642, hrt := by decide, hc1 := Block86528.hc11112611, hpExp := Block86528.hpExp1112611, ht := by decide },
  { original := ⟨86606, by norm_num⟩, p := 1112611, hp := Block86528.hp1112611, r := 1016934, t := 503751, hrt := by decide, hc1 := Block86528.hc11112611, hpExp := Block86528.hpExp1112611, ht := by decide },
  { original := ⟨86607, by norm_num⟩, p := 1112611, hp := Block86528.hp1112611, r := 1048578, t := 755829, hrt := by decide, hc1 := Block86528.hc11112611, hpExp := Block86528.hpExp1112611, ht := by decide },
  { original := ⟨86608, by norm_num⟩, p := 1112623, hp := Block86528.hp1112623, r := 55897, t := 1027848, hrt := by decide, hc1 := Block86528.hc11112623, hpExp := Block86528.hpExp1112623, ht := by decide },
  { original := ⟨86609, by norm_num⟩, p := 1112653, hp := Block86528.hp1112653, r := 315527, t := 559440, hrt := by decide, hc1 := Block86528.hc11112653, hpExp := Block86528.hpExp1112653, ht := by decide },
  { original := ⟨86610, by norm_num⟩, p := 1112663, hp := Block86528.hp1112663, r := 101726, t := 348927, hrt := by decide, hc1 := Block86528.hc11112663, hpExp := Block86528.hpExp1112663, ht := by decide },
  { original := ⟨86611, by norm_num⟩, p := 1112677, hp := Block86528.hp1112677, r := 1016821, t := 575007, hrt := by decide, hc1 := Block86528.hc11112677, hpExp := Block86528.hpExp1112677, ht := by decide },
  { original := ⟨86612, by norm_num⟩, p := 1112689, hp := Block86528.hp1112689, r := 73946, t := 229443, hrt := by decide, hc1 := Block86528.hc11112689, hpExp := Block86528.hpExp1112689, ht := by decide },
  { original := ⟨86613, by norm_num⟩, p := 1112731, hp := Block86528.hp1112731, r := 933329, t := 48712, hrt := by decide, hc1 := Block86528.hc11112731, hpExp := Block86528.hpExp1112731, ht := by decide },
  { original := ⟨86614, by norm_num⟩, p := 1112737, hp := Block86528.hp1112737, r := 151012, t := 47297, hrt := by decide, hc1 := Block86528.hc11112737, hpExp := Block86528.hpExp1112737, ht := by decide },
  { original := ⟨86615, by norm_num⟩, p := 1112737, hp := Block86528.hp1112737, r := 345852, t := 1016417, hrt := by decide, hc1 := Block86528.hc11112737, hpExp := Block86528.hpExp1112737, ht := by decide },
  { original := ⟨86616, by norm_num⟩, p := 1112737, hp := Block86528.hp1112737, r := 603196, t := 49023, hrt := by decide, hc1 := Block86528.hc11112737, hpExp := Block86528.hpExp1112737, ht := by decide },
  { original := ⟨86617, by norm_num⟩, p := 1112747, hp := Block86528.hp1112747, r := 8758, t := 840740, hrt := by decide, hc1 := Block86528.hc11112747, hpExp := Block86528.hpExp1112747, ht := by decide },
  { original := ⟨86618, by norm_num⟩, p := 1112777, hp := Block86528.hp1112777, r := 320564, t := 23269, hrt := by decide, hc1 := Block86528.hc11112777, hpExp := Block86528.hpExp1112777, ht := by decide },
  { original := ⟨86619, by norm_num⟩, p := 1112779, hp := Block86528.hp1112779, r := 557888, t := 119724, hrt := by decide, hc1 := Block86528.hc11112779, hpExp := Block86528.hpExp1112779, ht := by decide },
  { original := ⟨86620, by norm_num⟩, p := 1112821, hp := Block86528.hp1112821, r := 104996, t := 794767, hrt := by decide, hc1 := Block86528.hc11112821, hpExp := Block86528.hpExp1112821, ht := by decide },
  { original := ⟨86621, by norm_num⟩, p := 1112821, hp := Block86528.hp1112821, r := 378724, t := 3683, hrt := by decide, hc1 := Block86528.hc11112821, hpExp := Block86528.hpExp1112821, ht := by decide },
  { original := ⟨86622, by norm_num⟩, p := 1112821, hp := Block86528.hp1112821, r := 612476, t := 314371, hrt := by decide, hc1 := Block86528.hc11112821, hpExp := Block86528.hpExp1112821, ht := by decide },
  { original := ⟨86623, by norm_num⟩, p := 1112827, hp := Block86528.hp1112827, r := 130085, t := 262817, hrt := by decide, hc1 := Block86528.hc11112827, hpExp := Block86528.hpExp1112827, ht := by decide },
  { original := ⟨86624, by norm_num⟩, p := 1112831, hp := Block86528.hp1112831, r := 88399, t := 988035, hrt := by decide, hc1 := Block86528.hc11112831, hpExp := Block86528.hpExp1112831, ht := by decide },
  { original := ⟨86625, by norm_num⟩, p := 1112831, hp := Block86528.hp1112831, r := 283598, t := 1052738, hrt := by decide, hc1 := Block86528.hc11112831, hpExp := Block86528.hpExp1112831, ht := by decide },
  { original := ⟨86626, by norm_num⟩, p := 1112831, hp := Block86528.hp1112831, r := 743857, t := 184889, hrt := by decide, hc1 := Block86528.hc11112831, hpExp := Block86528.hpExp1112831, ht := by decide },
  { original := ⟨86627, by norm_num⟩, p := 1112833, hp := Block86528.hp1112833, r := 92008, t := 192066, hrt := by decide, hc1 := Block86528.hc11112833, hpExp := Block86528.hpExp1112833, ht := by decide },
  { original := ⟨86628, by norm_num⟩, p := 1112857, hp := Block86528.hp1112857, r := 371559, t := 136748, hrt := by decide, hc1 := Block86528.hc11112857, hpExp := Block86528.hpExp1112857, ht := by decide },
  { original := ⟨86629, by norm_num⟩, p := 1112857, hp := Block86528.hp1112857, r := 559197, t := 104517, hrt := by decide, hc1 := Block86528.hc11112857, hpExp := Block86528.hpExp1112857, ht := by decide },
  { original := ⟨86630, by norm_num⟩, p := 1112857, hp := Block86528.hp1112857, r := 735151, t := 871592, hrt := by decide, hc1 := Block86528.hc11112857, hpExp := Block86528.hpExp1112857, ht := by decide },
  { original := ⟨86631, by norm_num⟩, p := 1112897, hp := Block86528.hp1112897, r := 599391, t := 661160, hrt := by decide, hc1 := Block86528.hc11112897, hpExp := Block86528.hpExp1112897, ht := by decide },
  { original := ⟨86632, by norm_num⟩, p := 1112897, hp := Block86528.hp1112897, r := 964575, t := 133219, hrt := by decide, hc1 := Block86528.hc11112897, hpExp := Block86528.hpExp1112897, ht := by decide },
  { original := ⟨86633, by norm_num⟩, p := 1112897, hp := Block86528.hp1112897, r := 978265, t := 318518, hrt := by decide, hc1 := Block86528.hc11112897, hpExp := Block86528.hpExp1112897, ht := by decide },
  { original := ⟨86634, by norm_num⟩, p := 1112911, hp := Block86528.hp1112911, r := 757830, t := 293178, hrt := by decide, hc1 := Block86528.hc11112911, hpExp := Block86528.hpExp1112911, ht := by decide },
  { original := ⟨86635, by norm_num⟩, p := 1112921, hp := Block86528.hp1112921, r := 60532, t := 358315, hrt := by decide, hc1 := Block86528.hc11112921, hpExp := Block86528.hpExp1112921, ht := by decide },
  { original := ⟨86636, by norm_num⟩, p := 1112953, hp := Block86528.hp1112953, r := 148159, t := 945141, hrt := by decide, hc1 := Block86528.hc11112953, hpExp := Block86528.hpExp1112953, ht := by decide },
  { original := ⟨86637, by norm_num⟩, p := 1112953, hp := Block86528.hp1112953, r := 196931, t := 1096984, hrt := by decide, hc1 := Block86528.hc11112953, hpExp := Block86528.hpExp1112953, ht := by decide },
  { original := ⟨86638, by norm_num⟩, p := 1112953, hp := Block86528.hp1112953, r := 424842, t := 183781, hrt := by decide, hc1 := Block86528.hc11112953, hpExp := Block86528.hpExp1112953, ht := by decide },
  { original := ⟨86639, by norm_num⟩, p := 1112983, hp := Block86528.hp1112983, r := 468730, t := 942447, hrt := by decide, hc1 := Block86528.hc11112983, hpExp := Block86528.hpExp1112983, ht := by decide },
  { original := ⟨86640, by norm_num⟩, p := 1112983, hp := Block86528.hp1112983, r := 639672, t := 302499, hrt := by decide, hc1 := Block86528.hc11112983, hpExp := Block86528.hpExp1112983, ht := by decide },
  { original := ⟨86641, by norm_num⟩, p := 1112983, hp := Block86528.hp1112983, r := 891332, t := 981020, hrt := by decide, hc1 := Block86528.hc11112983, hpExp := Block86528.hpExp1112983, ht := by decide },
  { original := ⟨86642, by norm_num⟩, p := 1113011, hp := Block86528.hp1113011, r := 59363, t := 980230, hrt := by decide, hc1 := Block86528.hc11113011, hpExp := Block86528.hpExp1113011, ht := by decide },
  { original := ⟨86643, by norm_num⟩, p := 1113011, hp := Block86528.hp1113011, r := 612518, t := 36543, hrt := by decide, hc1 := Block86528.hc11113011, hpExp := Block86528.hpExp1113011, ht := by decide },
  { original := ⟨86644, by norm_num⟩, p := 1113011, hp := Block86528.hp1113011, r := 945551, t := 96238, hrt := by decide, hc1 := Block86528.hc11113011, hpExp := Block86528.hpExp1113011, ht := by decide },
  { original := ⟨86645, by norm_num⟩, p := 1113019, hp := Block86528.hp1113019, r := 779212, t := 64854, hrt := by decide, hc1 := Block86528.hc11113019, hpExp := Block86528.hpExp1113019, ht := by decide },
  { original := ⟨86646, by norm_num⟩, p := 1113043, hp := Block86528.hp1113043, r := 302596, t := 1097846, hrt := by decide, hc1 := Block86528.hc11113043, hpExp := Block86528.hpExp1113043, ht := by decide },
  { original := ⟨86647, by norm_num⟩, p := 1113059, hp := Block86528.hp1113059, r := 738347, t := 541793, hrt := by decide, hc1 := Block86528.hc11113059, hpExp := Block86528.hpExp1113059, ht := by decide },
  { original := ⟨86648, by norm_num⟩, p := 1113103, hp := Block86528.hp1113103, r := 281511, t := 51508, hrt := by decide, hc1 := Block86528.hc11113103, hpExp := Block86528.hpExp1113103, ht := by decide },
  { original := ⟨86649, by norm_num⟩, p := 1113149, hp := Block86528.hp1113149, r := 459201, t := 1070182, hrt := by decide, hc1 := Block86528.hc11113149, hpExp := Block86528.hpExp1113149, ht := by decide },
  { original := ⟨86650, by norm_num⟩, p := 1113157, hp := Block86528.hp1113157, r := 597151, t := 569484, hrt := by decide, hc1 := Block86528.hc11113157, hpExp := Block86528.hpExp1113157, ht := by decide },
  { original := ⟨86651, by norm_num⟩, p := 1113157, hp := Block86528.hp1113157, r := 802178, t := 248612, hrt := by decide, hc1 := Block86528.hc11113157, hpExp := Block86528.hpExp1113157, ht := by decide },
  { original := ⟨86652, by norm_num⟩, p := 1113157, hp := Block86528.hp1113157, r := 975788, t := 295061, hrt := by decide, hc1 := Block86528.hc11113157, hpExp := Block86528.hpExp1113157, ht := by decide },
  { original := ⟨86653, by norm_num⟩, p := 1113181, hp := Block86528.hp1113181, r := 628113, t := 485566, hrt := by decide, hc1 := Block86528.hc11113181, hpExp := Block86528.hpExp1113181, ht := by decide },
  { original := ⟨86654, by norm_num⟩, p := 1113187, hp := Block86528.hp1113187, r := 707883, t := 1096657, hrt := by decide, hc1 := Block86528.hc11113187, hpExp := Block86528.hpExp1113187, ht := by decide },
  { original := ⟨86655, by norm_num⟩, p := 1113197, hp := Block86528.hp1113197, r := 575554, t := 247348, hrt := by decide, hc1 := Block86528.hc11113197, hpExp := Block86528.hpExp1113197, ht := by decide },
  { original := ⟨86656, by norm_num⟩, p := 1113199, hp := Block86528.hp1113199, r := 67202, t := 46140, hrt := by decide, hc1 := Block86528.hc11113199, hpExp := Block86528.hpExp1113199, ht := by decide },
  { original := ⟨86657, by norm_num⟩, p := 1113221, hp := Block86528.hp1113221, r := 620733, t := 733417, hrt := by decide, hc1 := Block86528.hc11113221, hpExp := Block86528.hpExp1113221, ht := by decide },
  { original := ⟨86658, by norm_num⟩, p := 1113239, hp := Block86528.hp1113239, r := 54432, t := 536837, hrt := by decide, hc1 := Block86528.hc11113239, hpExp := Block86528.hpExp1113239, ht := by decide },
  { original := ⟨86659, by norm_num⟩, p := 1113239, hp := Block86528.hp1113239, r := 507986, t := 712333, hrt := by decide, hc1 := Block86528.hc11113239, hpExp := Block86528.hpExp1113239, ht := by decide },
  { original := ⟨86660, by norm_num⟩, p := 1113239, hp := Block86528.hp1113239, r := 689519, t := 977308, hrt := by decide, hc1 := Block86528.hc11113239, hpExp := Block86528.hpExp1113239, ht := by decide },
  { original := ⟨86661, by norm_num⟩, p := 1113253, hp := Block86528.hp1113253, r := 1003086, t := 692645, hrt := by decide, hc1 := Block86528.hc11113253, hpExp := Block86528.hpExp1113253, ht := by decide },
  { original := ⟨86662, by norm_num⟩, p := 1113257, hp := Block86528.hp1113257, r := 507181, t := 100037, hrt := by decide, hc1 := Block86528.hc11113257, hpExp := Block86528.hpExp1113257, ht := by decide },
  { original := ⟨86663, by norm_num⟩, p := 1113317, hp := Block86528.hp1113317, r := 940082, t := 163302, hrt := by decide, hc1 := Block86528.hc11113317, hpExp := Block86528.hpExp1113317, ht := by decide },
  { original := ⟨86664, by norm_num⟩, p := 1113319, hp := Block86528.hp1113319, r := 285674, t := 70329, hrt := by decide, hc1 := Block86528.hc11113319, hpExp := Block86528.hpExp1113319, ht := by decide },
  { original := ⟨86665, by norm_num⟩, p := 1113349, hp := Block86528.hp1113349, r := 193701, t := 803014, hrt := by decide, hc1 := Block86528.hc11113349, hpExp := Block86528.hpExp1113349, ht := by decide },
  { original := ⟨86666, by norm_num⟩, p := 1113349, hp := Block86528.hp1113349, r := 268325, t := 1092911, hrt := by decide, hc1 := Block86528.hc11113349, hpExp := Block86528.hpExp1113349, ht := by decide },
  { original := ⟨86667, by norm_num⟩, p := 1113349, hp := Block86528.hp1113349, r := 1032828, t := 330773, hrt := by decide, hc1 := Block86528.hc11113349, hpExp := Block86528.hpExp1113349, ht := by decide },
  { original := ⟨86668, by norm_num⟩, p := 1113401, hp := Block86528.hp1113401, r := 142652, t := 304577, hrt := by decide, hc1 := Block86528.hc11113401, hpExp := Block86528.hpExp1113401, ht := by decide },
  { original := ⟨86669, by norm_num⟩, p := 1113401, hp := Block86528.hp1113401, r := 390683, t := 374823, hrt := by decide, hc1 := Block86528.hc11113401, hpExp := Block86528.hpExp1113401, ht := by decide },
  { original := ⟨86670, by norm_num⟩, p := 1113401, hp := Block86528.hp1113401, r := 896410, t := 434001, hrt := by decide, hc1 := Block86528.hc11113401, hpExp := Block86528.hpExp1113401, ht := by decide },
  { original := ⟨86671, by norm_num⟩, p := 1113403, hp := Block86528.hp1113403, r := 475215, t := 793291, hrt := by decide, hc1 := Block86528.hc11113403, hpExp := Block86528.hpExp1113403, ht := by decide },
  { original := ⟨86672, by norm_num⟩, p := 1113461, hp := Block86528.hp1113461, r := 210478, t := 543144, hrt := by decide, hc1 := Block86528.hc11113461, hpExp := Block86528.hpExp1113461, ht := by decide },
  { original := ⟨86673, by norm_num⟩, p := 1113481, hp := Block86528.hp1113481, r := 751227, t := 610, hrt := by decide, hc1 := Block86528.hc11113481, hpExp := Block86528.hpExp1113481, ht := by decide },
  { original := ⟨86674, by norm_num⟩, p := 1113491, hp := Block86528.hp1113491, r := 604993, t := 1034288, hrt := by decide, hc1 := Block86528.hc11113491, hpExp := Block86528.hpExp1113491, ht := by decide },
  { original := ⟨86675, by norm_num⟩, p := 1113509, hp := Block86528.hp1113509, r := 732194, t := 940478, hrt := by decide, hc1 := Block86528.hc11113509, hpExp := Block86528.hpExp1113509, ht := by decide },
  { original := ⟨86676, by norm_num⟩, p := 1113509, hp := Block86528.hp1113509, r := 790001, t := 792074, hrt := by decide, hc1 := Block86528.hc11113509, hpExp := Block86528.hpExp1113509, ht := by decide },
  { original := ⟨86677, by norm_num⟩, p := 1113509, hp := Block86528.hp1113509, r := 878915, t := 494466, hrt := by decide, hc1 := Block86528.hc11113509, hpExp := Block86528.hpExp1113509, ht := by decide },
  { original := ⟨86678, by norm_num⟩, p := 1113527, hp := Block86528.hp1113527, r := 925949, t := 662058, hrt := by decide, hc1 := Block86528.hc11113527, hpExp := Block86528.hpExp1113527, ht := by decide },
  { original := ⟨86679, by norm_num⟩, p := 1113557, hp := Block86528.hp1113557, r := 1107129, t := 548266, hrt := by decide, hc1 := Block86528.hc11113557, hpExp := Block86528.hpExp1113557, ht := by decide },
  { original := ⟨86680, by norm_num⟩, p := 1113569, hp := Block86528.hp1113569, r := 140232, t := 835287, hrt := by decide, hc1 := Block86528.hc11113569, hpExp := Block86528.hpExp1113569, ht := by decide },
  { original := ⟨86681, by norm_num⟩, p := 1113587, hp := Block86528.hp1113587, r := 832365, t := 828107, hrt := by decide, hc1 := Block86528.hc11113587, hpExp := Block86528.hpExp1113587, ht := by decide },
  { original := ⟨86682, by norm_num⟩, p := 1113599, hp := Block86528.hp1113599, r := 72708, t := 430569, hrt := by decide, hc1 := Block86528.hc11113599, hpExp := Block86528.hpExp1113599, ht := by decide },
  { original := ⟨86683, by norm_num⟩, p := 1113617, hp := Block86528.hp1113617, r := 690735, t := 509858, hrt := by decide, hc1 := Block86528.hc11113617, hpExp := Block86528.hpExp1113617, ht := by decide },
  { original := ⟨86684, by norm_num⟩, p := 1113643, hp := Block86528.hp1113643, r := 850068, t := 960419, hrt := by decide, hc1 := Block86528.hc11113643, hpExp := Block86528.hpExp1113643, ht := by decide },
  { original := ⟨86685, by norm_num⟩, p := 1113667, hp := Block86528.hp1113667, r := 376701, t := 648896, hrt := by decide, hc1 := Block86528.hc11113667, hpExp := Block86528.hpExp1113667, ht := by decide },
  { original := ⟨86686, by norm_num⟩, p := 1113667, hp := Block86528.hp1113667, r := 416155, t := 316663, hrt := by decide, hc1 := Block86528.hc11113667, hpExp := Block86528.hpExp1113667, ht := by decide },
  { original := ⟨86687, by norm_num⟩, p := 1113667, hp := Block86528.hp1113667, r := 851687, t := 148108, hrt := by decide, hc1 := Block86528.hc11113667, hpExp := Block86528.hpExp1113667, ht := by decide },
  { original := ⟨86688, by norm_num⟩, p := 1113703, hp := Block86528.hp1113703, r := 598402, t := 205952, hrt := by decide, hc1 := Block86528.hc11113703, hpExp := Block86528.hpExp1113703, ht := by decide },
  { original := ⟨86689, by norm_num⟩, p := 1113703, hp := Block86528.hp1113703, r := 633052, t := 340923, hrt := by decide, hc1 := Block86528.hc11113703, hpExp := Block86528.hpExp1113703, ht := by decide },
  { original := ⟨86690, by norm_num⟩, p := 1113703, hp := Block86528.hp1113703, r := 643304, t := 566828, hrt := by decide, hc1 := Block86528.hc11113703, hpExp := Block86528.hpExp1113703, ht := by decide },
  { original := ⟨86691, by norm_num⟩, p := 1113719, hp := Block86528.hp1113719, r := 1100736, t := 679538, hrt := by decide, hc1 := Block86528.hc11113719, hpExp := Block86528.hpExp1113719, ht := by decide },
  { original := ⟨86692, by norm_num⟩, p := 1113751, hp := Block86528.hp1113751, r := 651584, t := 356558, hrt := by decide, hc1 := Block86528.hc11113751, hpExp := Block86528.hpExp1113751, ht := by decide },
  { original := ⟨86693, by norm_num⟩, p := 1113773, hp := Block86528.hp1113773, r := 328179, t := 794315, hrt := by decide, hc1 := Block86528.hc11113773, hpExp := Block86528.hpExp1113773, ht := by decide },
  { original := ⟨86694, by norm_num⟩, p := 1113781, hp := Block86528.hp1113781, r := 511136, t := 648809, hrt := by decide, hc1 := Block86528.hc11113781, hpExp := Block86528.hpExp1113781, ht := by decide },
  { original := ⟨86695, by norm_num⟩, p := 1113787, hp := Block86528.hp1113787, r := 509219, t := 266693, hrt := by decide, hc1 := Block86528.hc11113787, hpExp := Block86528.hpExp1113787, ht := by decide },
  { original := ⟨86696, by norm_num⟩, p := 1113793, hp := Block86528.hp1113793, r := 574783, t := 484805, hrt := by decide, hc1 := Block86528.hc11113793, hpExp := Block86528.hpExp1113793, ht := by decide },
  { original := ⟨86697, by norm_num⟩, p := 1113797, hp := Block86528.hp1113797, r := 390519, t := 258501, hrt := by decide, hc1 := Block86528.hc11113797, hpExp := Block86528.hpExp1113797, ht := by decide },
  { original := ⟨86698, by norm_num⟩, p := 1113887, hp := Block86528.hp1113887, r := 62763, t := 126878, hrt := by decide, hc1 := Block86528.hc11113887, hpExp := Block86528.hpExp1113887, ht := by decide },
  { original := ⟨86699, by norm_num⟩, p := 1113887, hp := Block86528.hp1113887, r := 923366, t := 208450, hrt := by decide, hc1 := Block86528.hc11113887, hpExp := Block86528.hpExp1113887, ht := by decide },
  { original := ⟨86700, by norm_num⟩, p := 1113887, hp := Block86528.hp1113887, r := 1073633, t := 778559, hrt := by decide, hc1 := Block86528.hc11113887, hpExp := Block86528.hpExp1113887, ht := by decide },
  { original := ⟨86701, by norm_num⟩, p := 1113899, hp := Block86528.hp1113899, r := 321077, t := 821927, hrt := by decide, hc1 := Block86528.hc11113899, hpExp := Block86528.hpExp1113899, ht := by decide },
  { original := ⟨86702, by norm_num⟩, p := 1113941, hp := Block86528.hp1113941, r := 513068, t := 641087, hrt := by decide, hc1 := Block86528.hc11113941, hpExp := Block86528.hpExp1113941, ht := by decide },
  { original := ⟨86703, by norm_num⟩, p := 1113949, hp := Block86528.hp1113949, r := 373275, t := 574305, hrt := by decide, hc1 := Block86528.hc11113949, hpExp := Block86528.hpExp1113949, ht := by decide },
  { original := ⟨86704, by norm_num⟩, p := 1113949, hp := Block86528.hp1113949, r := 923036, t := 677883, hrt := by decide, hc1 := Block86528.hc11113949, hpExp := Block86528.hpExp1113949, ht := by decide },
  { original := ⟨86705, by norm_num⟩, p := 1113949, hp := Block86528.hp1113949, r := 1021010, t := 975710, hrt := by decide, hc1 := Block86528.hc11113949, hpExp := Block86528.hpExp1113949, ht := by decide },
  { original := ⟨86706, by norm_num⟩, p := 1113953, hp := Block86528.hp1113953, r := 1035508, t := 229640, hrt := by decide, hc1 := Block86528.hc11113953, hpExp := Block86528.hpExp1113953, ht := by decide },
  { original := ⟨86707, by norm_num⟩, p := 1113961, hp := Block86528.hp1113961, r := 491409, t := 524640, hrt := by decide, hc1 := Block86528.hc11113961, hpExp := Block86528.hpExp1113961, ht := by decide },
  { original := ⟨86708, by norm_num⟩, p := 1113971, hp := Block86528.hp1113971, r := 743874, t := 230170, hrt := by decide, hc1 := Block86528.hc11113971, hpExp := Block86528.hpExp1113971, ht := by decide },
  { original := ⟨86709, by norm_num⟩, p := 1114019, hp := Block86528.hp1114019, r := 879629, t := 1099425, hrt := by decide, hc1 := Block86528.hc11114019, hpExp := Block86528.hpExp1114019, ht := by decide },
  { original := ⟨86710, by norm_num⟩, p := 1114031, hp := Block86528.hp1114031, r := 101055, t := 162498, hrt := by decide, hc1 := Block86528.hc11114031, hpExp := Block86528.hpExp1114031, ht := by decide },
  { original := ⟨86711, by norm_num⟩, p := 1114031, hp := Block86528.hp1114031, r := 574011, t := 32282, hrt := by decide, hc1 := Block86528.hc11114031, hpExp := Block86528.hpExp1114031, ht := by decide },
  { original := ⟨86712, by norm_num⟩, p := 1114031, hp := Block86528.hp1114031, r := 729494, t := 919251, hrt := by decide, hc1 := Block86528.hc11114031, hpExp := Block86528.hpExp1114031, ht := by decide },
  { original := ⟨86713, by norm_num⟩, p := 1114037, hp := Block86528.hp1114037, r := 1043263, t := 768333, hrt := by decide, hc1 := Block86528.hc11114037, hpExp := Block86528.hpExp1114037, ht := by decide },
  { original := ⟨86714, by norm_num⟩, p := 1114039, hp := Block86528.hp1114039, r := 677471, t := 110750, hrt := by decide, hc1 := Block86528.hc11114039, hpExp := Block86528.hpExp1114039, ht := by decide },
  { original := ⟨86715, by norm_num⟩, p := 1114049, hp := Block86528.hp1114049, r := 453249, t := 688763, hrt := by decide, hc1 := Block86528.hc11114049, hpExp := Block86528.hpExp1114049, ht := by decide },
  { original := ⟨86716, by norm_num⟩, p := 1114049, hp := Block86528.hp1114049, r := 603934, t := 922093, hrt := by decide, hc1 := Block86528.hc11114049, hpExp := Block86528.hpExp1114049, ht := by decide },
  { original := ⟨86717, by norm_num⟩, p := 1114049, hp := Block86528.hp1114049, r := 828201, t := 617242, hrt := by decide, hc1 := Block86528.hc11114049, hpExp := Block86528.hpExp1114049, ht := by decide },
  { original := ⟨86718, by norm_num⟩, p := 1114063, hp := Block86528.hp1114063, r := 1072246, t := 490000, hrt := by decide, hc1 := Block86528.hc11114063, hpExp := Block86528.hpExp1114063, ht := by decide },
  { original := ⟨86719, by norm_num⟩, p := 1114213, hp := Block86528.hp1114213, r := 1083290, t := 1059793, hrt := by decide, hc1 := Block86528.hc11114213, hpExp := Block86528.hpExp1114213, ht := by decide },
  { original := ⟨86720, by norm_num⟩, p := 1114241, hp := Block86528.hp1114241, r := 116230, t := 847103, hrt := by decide, hc1 := Block86528.hc11114241, hpExp := Block86528.hpExp1114241, ht := by decide },
  { original := ⟨86721, by norm_num⟩, p := 1114261, hp := Block86528.hp1114261, r := 902234, t := 624852, hrt := by decide, hc1 := Block86528.hc11114261, hpExp := Block86528.hpExp1114261, ht := by decide },
  { original := ⟨86722, by norm_num⟩, p := 1114273, hp := Block86528.hp1114273, r := 917271, t := 921510, hrt := by decide, hc1 := Block86528.hc11114273, hpExp := Block86528.hpExp1114273, ht := by decide },
  { original := ⟨86723, by norm_num⟩, p := 1114273, hp := Block86528.hp1114273, r := 941664, t := 645963, hrt := by decide, hc1 := Block86528.hc11114273, hpExp := Block86528.hpExp1114273, ht := by decide },
  { original := ⟨86724, by norm_num⟩, p := 1114273, hp := Block86528.hp1114273, r := 962236, t := 661073, hrt := by decide, hc1 := Block86528.hc11114273, hpExp := Block86528.hpExp1114273, ht := by decide },
  { original := ⟨86725, by norm_num⟩, p := 1114301, hp := Block86528.hp1114301, r := 102244, t := 68353, hrt := by decide, hc1 := Block86528.hc11114301, hpExp := Block86528.hpExp1114301, ht := by decide },
  { original := ⟨86726, by norm_num⟩, p := 1114301, hp := Block86528.hp1114301, r := 414525, t := 566193, hrt := by decide, hc1 := Block86528.hc11114301, hpExp := Block86528.hpExp1114301, ht := by decide },
  { original := ⟨86727, by norm_num⟩, p := 1114301, hp := Block86528.hp1114301, r := 521635, t := 479755, hrt := by decide, hc1 := Block86528.hc11114301, hpExp := Block86528.hpExp1114301, ht := by decide },
  { original := ⟨86728, by norm_num⟩, p := 1114303, hp := Block86528.hp1114303, r := 464545, t := 98040, hrt := by decide, hc1 := Block86528.hc11114303, hpExp := Block86528.hpExp1114303, ht := by decide },
  { original := ⟨86729, by norm_num⟩, p := 1114381, hp := Block86528.hp1114381, r := 224917, t := 1017201, hrt := by decide, hc1 := Block86528.hc11114381, hpExp := Block86528.hpExp1114381, ht := by decide },
  { original := ⟨86730, by norm_num⟩, p := 1114381, hp := Block86528.hp1114381, r := 298454, t := 701118, hrt := by decide, hc1 := Block86528.hc11114381, hpExp := Block86528.hpExp1114381, ht := by decide },
  { original := ⟨86731, by norm_num⟩, p := 1114381, hp := Block86528.hp1114381, r := 638443, t := 510443, hrt := by decide, hc1 := Block86528.hc11114381, hpExp := Block86528.hpExp1114381, ht := by decide },
  { original := ⟨86732, by norm_num⟩, p := 1114397, hp := Block86528.hp1114397, r := 916616, t := 197832, hrt := by decide, hc1 := Block86528.hc11114397, hpExp := Block86528.hpExp1114397, ht := by decide },
  { original := ⟨86733, by norm_num⟩, p := 1114427, hp := Block86528.hp1114427, r := 62954, t := 515346, hrt := by decide, hc1 := Block86528.hc11114427, hpExp := Block86528.hpExp1114427, ht := by decide },
  { original := ⟨86734, by norm_num⟩, p := 1114447, hp := Block86528.hp1114447, r := 526869, t := 433528, hrt := by decide, hc1 := Block86528.hc11114447, hpExp := Block86528.hpExp1114447, ht := by decide },
  { original := ⟨86735, by norm_num⟩, p := 1114447, hp := Block86528.hp1114447, r := 588223, t := 254375, hrt := by decide, hc1 := Block86528.hc11114447, hpExp := Block86528.hpExp1114447, ht := by decide },
  { original := ⟨86736, by norm_num⟩, p := 1114447, hp := Block86528.hp1114447, r := 891887, t := 426544, hrt := by decide, hc1 := Block86528.hc11114447, hpExp := Block86528.hpExp1114447, ht := by decide },
  { original := ⟨86737, by norm_num⟩, p := 1114471, hp := Block86528.hp1114471, r := 851299, t := 392807, hrt := by decide, hc1 := Block86528.hc11114471, hpExp := Block86528.hpExp1114471, ht := by decide },
  { original := ⟨86738, by norm_num⟩, p := 1114501, hp := Block86528.hp1114501, r := 524367, t := 139512, hrt := by decide, hc1 := Block86528.hc11114501, hpExp := Block86528.hpExp1114501, ht := by decide },
  { original := ⟨86739, by norm_num⟩, p := 1114523, hp := Block86528.hp1114523, r := 193945, t := 667267, hrt := by decide, hc1 := Block86528.hc11114523, hpExp := Block86528.hpExp1114523, ht := by decide },
  { original := ⟨86740, by norm_num⟩, p := 1114541, hp := Block86528.hp1114541, r := 53315, t := 847182, hrt := by decide, hc1 := Block86528.hc11114541, hpExp := Block86528.hpExp1114541, ht := by decide },
  { original := ⟨86741, by norm_num⟩, p := 1114541, hp := Block86528.hp1114541, r := 277437, t := 1002696, hrt := by decide, hc1 := Block86528.hc11114541, hpExp := Block86528.hpExp1114541, ht := by decide },
  { original := ⟨86742, by norm_num⟩, p := 1114541, hp := Block86528.hp1114541, r := 440128, t := 379204, hrt := by decide, hc1 := Block86528.hc11114541, hpExp := Block86528.hpExp1114541, ht := by decide },
  { original := ⟨86743, by norm_num⟩, p := 1114549, hp := Block86528.hp1114549, r := 94526, t := 552716, hrt := by decide, hc1 := Block86528.hc11114549, hpExp := Block86528.hpExp1114549, ht := by decide },
  { original := ⟨86744, by norm_num⟩, p := 1114573, hp := Block86528.hp1114573, r := 912366, t := 448557, hrt := by decide, hc1 := Block86528.hc11114573, hpExp := Block86528.hpExp1114573, ht := by decide },
  { original := ⟨86745, by norm_num⟩, p := 1114577, hp := Block86528.hp1114577, r := 649078, t := 369619, hrt := by decide, hc1 := Block86528.hc11114577, hpExp := Block86528.hpExp1114577, ht := by decide },
  { original := ⟨86746, by norm_num⟩, p := 1114591, hp := Block86528.hp1114591, r := 255271, t := 196695, hrt := by decide, hc1 := Block86528.hc11114591, hpExp := Block86528.hpExp1114591, ht := by decide },
  { original := ⟨86747, by norm_num⟩, p := 1114601, hp := Block86528.hp1114601, r := 468081, t := 622528, hrt := by decide, hc1 := Block86528.hc11114601, hpExp := Block86528.hpExp1114601, ht := by decide },
  { original := ⟨86748, by norm_num⟩, p := 1114613, hp := Block86528.hp1114613, r := 143380, t := 707573, hrt := by decide, hc1 := Block86528.hc11114613, hpExp := Block86528.hpExp1114613, ht := by decide },
  { original := ⟨86749, by norm_num⟩, p := 1114613, hp := Block86528.hp1114613, r := 178385, t := 727972, hrt := by decide, hc1 := Block86528.hc11114613, hpExp := Block86528.hpExp1114613, ht := by decide },
  { original := ⟨86750, by norm_num⟩, p := 1114613, hp := Block86528.hp1114613, r := 610790, t := 793681, hrt := by decide, hc1 := Block86528.hc11114613, hpExp := Block86528.hpExp1114613, ht := by decide },
  { original := ⟨86751, by norm_num⟩, p := 1114651, hp := Block86528.hp1114651, r := 1078762, t := 492482, hrt := by decide, hc1 := Block86528.hc11114651, hpExp := Block86528.hpExp1114651, ht := by decide },
  { original := ⟨86752, by norm_num⟩, p := 1114657, hp := Block86528.hp1114657, r := 70789, t := 697599, hrt := by decide, hc1 := Block86528.hc11114657, hpExp := Block86528.hpExp1114657, ht := by decide },
  { original := ⟨86753, by norm_num⟩, p := 1114657, hp := Block86528.hp1114657, r := 243054, t := 881374, hrt := by decide, hc1 := Block86528.hc11114657, hpExp := Block86528.hpExp1114657, ht := by decide },
  { original := ⟨86754, by norm_num⟩, p := 1114657, hp := Block86528.hp1114657, r := 332396, t := 650341, hrt := by decide, hc1 := Block86528.hc11114657, hpExp := Block86528.hpExp1114657, ht := by decide },
  { original := ⟨86755, by norm_num⟩, p := 1114693, hp := Block86528.hp1114693, r := 95289, t := 304967, hrt := by decide, hc1 := Block86528.hc11114693, hpExp := Block86528.hpExp1114693, ht := by decide },
  { original := ⟨86756, by norm_num⟩, p := 1114709, hp := Block86528.hp1114709, r := 330567, t := 1061768, hrt := by decide, hc1 := Block86528.hc11114709, hpExp := Block86528.hpExp1114709, ht := by decide },
  { original := ⟨86757, by norm_num⟩, p := 1114721, hp := Block86528.hp1114721, r := 306230, t := 1051574, hrt := by decide, hc1 := Block86528.hc11114721, hpExp := Block86528.hpExp1114721, ht := by decide },
  { original := ⟨86758, by norm_num⟩, p := 1114801, hp := Block86528.hp1114801, r := 53383, t := 87084, hrt := by decide, hc1 := Block86528.hc11114801, hpExp := Block86528.hpExp1114801, ht := by decide },
  { original := ⟨86759, by norm_num⟩, p := 1114801, hp := Block86528.hp1114801, r := 221566, t := 569910, hrt := by decide, hc1 := Block86528.hc11114801, hpExp := Block86528.hpExp1114801, ht := by decide },
  { original := ⟨86760, by norm_num⟩, p := 1114801, hp := Block86528.hp1114801, r := 688078, t := 457807, hrt := by decide, hc1 := Block86528.hc11114801, hpExp := Block86528.hpExp1114801, ht := by decide },
  { original := ⟨86761, by norm_num⟩, p := 1114807, hp := Block86528.hp1114807, r := 698132, t := 1011819, hrt := by decide, hc1 := Block86528.hc11114807, hpExp := Block86528.hpExp1114807, ht := by decide },
  { original := ⟨86762, by norm_num⟩, p := 1114811, hp := Block86528.hp1114811, r := 727442, t := 92368, hrt := by decide, hc1 := Block86528.hc11114811, hpExp := Block86528.hpExp1114811, ht := by decide },
  { original := ⟨86763, by norm_num⟩, p := 1114829, hp := Block86528.hp1114829, r := 170014, t := 84705, hrt := by decide, hc1 := Block86528.hc11114829, hpExp := Block86528.hpExp1114829, ht := by decide },
  { original := ⟨86764, by norm_num⟩, p := 1114849, hp := Block86528.hp1114849, r := 605435, t := 419775, hrt := by decide, hc1 := Block86528.hc11114849, hpExp := Block86528.hpExp1114849, ht := by decide },
  { original := ⟨86765, by norm_num⟩, p := 1114859, hp := Block86528.hp1114859, r := 15333, t := 1065480, hrt := by decide, hc1 := Block86528.hc11114859, hpExp := Block86528.hpExp1114859, ht := by decide },
  { original := ⟨86766, by norm_num⟩, p := 1114859, hp := Block86528.hp1114859, r := 379828, t := 427077, hrt := by decide, hc1 := Block86528.hc11114859, hpExp := Block86528.hpExp1114859, ht := by decide },
  { original := ⟨86767, by norm_num⟩, p := 1114859, hp := Block86528.hp1114859, r := 535103, t := 737161, hrt := by decide, hc1 := Block86528.hc11114859, hpExp := Block86528.hpExp1114859, ht := by decide },
  { original := ⟨86768, by norm_num⟩, p := 1114873, hp := Block86528.hp1114873, r := 334547, t := 153019, hrt := by decide, hc1 := Block86528.hc11114873, hpExp := Block86528.hpExp1114873, ht := by decide },
  { original := ⟨86769, by norm_num⟩, p := 1114909, hp := Block86528.hp1114909, r := 1074669, t := 675587, hrt := by decide, hc1 := Block86528.hc11114909, hpExp := Block86528.hpExp1114909, ht := by decide },
  { original := ⟨86770, by norm_num⟩, p := 1114937, hp := Block86528.hp1114937, r := 273432, t := 576660, hrt := by decide, hc1 := Block86528.hc11114937, hpExp := Block86528.hpExp1114937, ht := by decide },
  { original := ⟨86771, by norm_num⟩, p := 1114937, hp := Block86528.hp1114937, r := 321212, t := 1057734, hrt := by decide, hc1 := Block86528.hc11114937, hpExp := Block86528.hpExp1114937, ht := by decide },
  { original := ⟨86772, by norm_num⟩, p := 1114937, hp := Block86528.hp1114937, r := 1057607, t := 595480, hrt := by decide, hc1 := Block86528.hc11114937, hpExp := Block86528.hpExp1114937, ht := by decide },
  { original := ⟨86773, by norm_num⟩, p := 1114943, hp := Block86528.hp1114943, r := 374199, t := 31200, hrt := by decide, hc1 := Block86528.hc11114943, hpExp := Block86528.hpExp1114943, ht := by decide },
  { original := ⟨86774, by norm_num⟩, p := 1114943, hp := Block86528.hp1114943, r := 412417, t := 1026094, hrt := by decide, hc1 := Block86528.hc11114943, hpExp := Block86528.hpExp1114943, ht := by decide },
  { original := ⟨86775, by norm_num⟩, p := 1114943, hp := Block86528.hp1114943, r := 440496, t := 57649, hrt := by decide, hc1 := Block86528.hc11114943, hpExp := Block86528.hpExp1114943, ht := by decide },
  { original := ⟨86776, by norm_num⟩, p := 1114969, hp := Block86528.hp1114969, r := 500476, t := 495023, hrt := by decide, hc1 := Block86528.hc11114969, hpExp := Block86528.hpExp1114969, ht := by decide },
  { original := ⟨86777, by norm_num⟩, p := 1114987, hp := Block86528.hp1114987, r := 63241, t := 78652, hrt := by decide, hc1 := Block86528.hc11114987, hpExp := Block86528.hpExp1114987, ht := by decide },
  { original := ⟨86778, by norm_num⟩, p := 1114987, hp := Block86528.hp1114987, r := 685865, t := 514214, hrt := by decide, hc1 := Block86528.hc11114987, hpExp := Block86528.hpExp1114987, ht := by decide },
  { original := ⟨86779, by norm_num⟩, p := 1114987, hp := Block86528.hp1114987, r := 1022283, t := 522121, hrt := by decide, hc1 := Block86528.hc11114987, hpExp := Block86528.hpExp1114987, ht := by decide },
  { original := ⟨86780, by norm_num⟩, p := 1114999, hp := Block86528.hp1114999, r := 753547, t := 282245, hrt := by decide, hc1 := Block86528.hc11114999, hpExp := Block86528.hpExp1114999, ht := by decide },
  { original := ⟨86781, by norm_num⟩, p := 1115011, hp := Block86528.hp1115011, r := 395692, t := 1112164, hrt := by decide, hc1 := Block86528.hc11115011, hpExp := Block86528.hpExp1115011, ht := by decide },
  { original := ⟨86782, by norm_num⟩, p := 1115011, hp := Block86528.hp1115011, r := 566260, t := 1053082, hrt := by decide, hc1 := Block86528.hc11115011, hpExp := Block86528.hpExp1115011, ht := by decide },
  { original := ⟨86783, by norm_num⟩, p := 1115011, hp := Block86528.hp1115011, r := 914857, t := 64776, hrt := by decide, hc1 := Block86528.hc11115011, hpExp := Block86528.hpExp1115011, ht := by decide },
  { original := ⟨86784, by norm_num⟩, p := 1115027, hp := Block86528.hp1115027, r := 99766, t := 1057200, hrt := by decide, hc1 := Block86528.hc11115027, hpExp := Block86528.hpExp1115027, ht := by decide },
  { original := ⟨86785, by norm_num⟩, p := 1115027, hp := Block86528.hp1115027, r := 789462, t := 971955, hrt := by decide, hc1 := Block86528.hc11115027, hpExp := Block86528.hpExp1115027, ht := by decide },
  { original := ⟨86786, by norm_num⟩, p := 1115027, hp := Block86528.hp1115027, r := 1052584, t := 200899, hrt := by decide, hc1 := Block86528.hc11115027, hpExp := Block86528.hpExp1115027, ht := by decide },
  { original := ⟨86787, by norm_num⟩, p := 1115057, hp := Block86528.hp1115057, r := 602831, t := 291104, hrt := by decide, hc1 := Block86528.hc11115057, hpExp := Block86528.hpExp1115057, ht := by decide },
  { original := ⟨86788, by norm_num⟩, p := 1115071, hp := Block86528.hp1115071, r := 643518, t := 726483, hrt := by decide, hc1 := Block86528.hc11115071, hpExp := Block86528.hpExp1115071, ht := by decide },
  { original := ⟨86789, by norm_num⟩, p := 1115089, hp := Block86528.hp1115089, r := 58205, t := 132995, hrt := by decide, hc1 := Block86528.hc11115089, hpExp := Block86528.hpExp1115089, ht := by decide },
  { original := ⟨86790, by norm_num⟩, p := 1115131, hp := Block86528.hp1115131, r := 678935, t := 44112, hrt := by decide, hc1 := Block86528.hc11115131, hpExp := Block86528.hpExp1115131, ht := by decide },
  { original := ⟨86791, by norm_num⟩, p := 1115189, hp := Block86528.hp1115189, r := 990532, t := 1114248, hrt := by decide, hc1 := Block86528.hc11115189, hpExp := Block86528.hpExp1115189, ht := by decide },
  { original := ⟨86792, by norm_num⟩, p := 1115227, hp := Block86528.hp1115227, r := 480805, t := 748712, hrt := by decide, hc1 := Block86528.hc11115227, hpExp := Block86528.hpExp1115227, ht := by decide },
  { original := ⟨86793, by norm_num⟩, p := 1115237, hp := Block86528.hp1115237, r := 287320, t := 821589, hrt := by decide, hc1 := Block86528.hc11115237, hpExp := Block86528.hpExp1115237, ht := by decide },
  { original := ⟨86794, by norm_num⟩, p := 1115237, hp := Block86528.hp1115237, r := 593900, t := 995116, hrt := by decide, hc1 := Block86528.hc11115237, hpExp := Block86528.hpExp1115237, ht := by decide },
  { original := ⟨86795, by norm_num⟩, p := 1115237, hp := Block86528.hp1115237, r := 843038, t := 413769, hrt := by decide, hc1 := Block86528.hc11115237, hpExp := Block86528.hpExp1115237, ht := by decide },
  { original := ⟨86796, by norm_num⟩, p := 1115267, hp := Block86528.hp1115267, r := 534185, t := 24669, hrt := by decide, hc1 := Block86528.hc11115267, hpExp := Block86528.hpExp1115267, ht := by decide },
  { original := ⟨86797, by norm_num⟩, p := 1115269, hp := Block86528.hp1115269, r := 705071, t := 293495, hrt := by decide, hc1 := Block86528.hc11115269, hpExp := Block86528.hpExp1115269, ht := by decide },
  { original := ⟨86798, by norm_num⟩, p := 1115273, hp := Block86528.hp1115273, r := 573171, t := 884164, hrt := by decide, hc1 := Block86528.hc11115273, hpExp := Block86528.hpExp1115273, ht := by decide },
  { original := ⟨86799, by norm_num⟩, p := 1115297, hp := Block86528.hp1115297, r := 556320, t := 899427, hrt := by decide, hc1 := Block86528.hc11115297, hpExp := Block86528.hpExp1115297, ht := by decide },
  { original := ⟨86800, by norm_num⟩, p := 1115299, hp := Block86528.hp1115299, r := 783667, t := 941210, hrt := by decide, hc1 := Block86528.hc11115299, hpExp := Block86528.hpExp1115299, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime86528 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert86528 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert86528_original : CertSeq 86528 cert86528 := by intro i; fin_cases i <;> rfl

theorem cert86528_rawRoot (i : Fin 256) : rawEval (cert86528 i).p (cert86528 i).r = 0 := by
  exact cert_rawRoot (cert86528 i)

@[simp] theorem prime86528_absNorm (i : Fin 256) :
    (prime86528 i).asIdeal.absNorm = (cert86528 i).p := by
  simp [prime86528]

@[simp] theorem prime86528_inertiaDeg (i : Fin 256) :
    (prime86528 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime86528]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert86528_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert86528_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime86528_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime86528_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
