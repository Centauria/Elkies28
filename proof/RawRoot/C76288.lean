import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block76288
theorem hp970481 : Nat.Prime 970481 := by norm_num
theorem hc1970481 : (K28Cubic.c1 : ZMod 970481) ≠ 0 := by decide
theorem hpExp970481 : ¬ 970481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970493 : Nat.Prime 970493 := by norm_num
theorem hc1970493 : (K28Cubic.c1 : ZMod 970493) ≠ 0 := by decide
theorem hpExp970493 : ¬ 970493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970537 : Nat.Prime 970537 := by norm_num
theorem hc1970537 : (K28Cubic.c1 : ZMod 970537) ≠ 0 := by decide
theorem hpExp970537 : ¬ 970537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970549 : Nat.Prime 970549 := by norm_num
theorem hc1970549 : (K28Cubic.c1 : ZMod 970549) ≠ 0 := by decide
theorem hpExp970549 : ¬ 970549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970561 : Nat.Prime 970561 := by norm_num
theorem hc1970561 : (K28Cubic.c1 : ZMod 970561) ≠ 0 := by decide
theorem hpExp970561 : ¬ 970561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970573 : Nat.Prime 970573 := by norm_num
theorem hc1970573 : (K28Cubic.c1 : ZMod 970573) ≠ 0 := by decide
theorem hpExp970573 : ¬ 970573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970583 : Nat.Prime 970583 := by norm_num
theorem hc1970583 : (K28Cubic.c1 : ZMod 970583) ≠ 0 := by decide
theorem hpExp970583 : ¬ 970583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970633 : Nat.Prime 970633 := by norm_num
theorem hc1970633 : (K28Cubic.c1 : ZMod 970633) ≠ 0 := by decide
theorem hpExp970633 : ¬ 970633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970657 : Nat.Prime 970657 := by norm_num
theorem hc1970657 : (K28Cubic.c1 : ZMod 970657) ≠ 0 := by decide
theorem hpExp970657 : ¬ 970657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970667 : Nat.Prime 970667 := by norm_num
theorem hc1970667 : (K28Cubic.c1 : ZMod 970667) ≠ 0 := by decide
theorem hpExp970667 : ¬ 970667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970687 : Nat.Prime 970687 := by norm_num
theorem hc1970687 : (K28Cubic.c1 : ZMod 970687) ≠ 0 := by decide
theorem hpExp970687 : ¬ 970687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970699 : Nat.Prime 970699 := by norm_num
theorem hc1970699 : (K28Cubic.c1 : ZMod 970699) ≠ 0 := by decide
theorem hpExp970699 : ¬ 970699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970747 : Nat.Prime 970747 := by norm_num
theorem hc1970747 : (K28Cubic.c1 : ZMod 970747) ≠ 0 := by decide
theorem hpExp970747 : ¬ 970747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970787 : Nat.Prime 970787 := by norm_num
theorem hc1970787 : (K28Cubic.c1 : ZMod 970787) ≠ 0 := by decide
theorem hpExp970787 : ¬ 970787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970789 : Nat.Prime 970789 := by norm_num
theorem hc1970789 : (K28Cubic.c1 : ZMod 970789) ≠ 0 := by decide
theorem hpExp970789 : ¬ 970789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970813 : Nat.Prime 970813 := by norm_num
theorem hc1970813 : (K28Cubic.c1 : ZMod 970813) ≠ 0 := by decide
theorem hpExp970813 : ¬ 970813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970817 : Nat.Prime 970817 := by norm_num
theorem hc1970817 : (K28Cubic.c1 : ZMod 970817) ≠ 0 := by decide
theorem hpExp970817 : ¬ 970817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970847 : Nat.Prime 970847 := by norm_num
theorem hc1970847 : (K28Cubic.c1 : ZMod 970847) ≠ 0 := by decide
theorem hpExp970847 : ¬ 970847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970861 : Nat.Prime 970861 := by norm_num
theorem hc1970861 : (K28Cubic.c1 : ZMod 970861) ≠ 0 := by decide
theorem hpExp970861 : ¬ 970861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970867 : Nat.Prime 970867 := by norm_num
theorem hc1970867 : (K28Cubic.c1 : ZMod 970867) ≠ 0 := by decide
theorem hpExp970867 : ¬ 970867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970877 : Nat.Prime 970877 := by norm_num
theorem hc1970877 : (K28Cubic.c1 : ZMod 970877) ≠ 0 := by decide
theorem hpExp970877 : ¬ 970877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970883 : Nat.Prime 970883 := by norm_num
theorem hc1970883 : (K28Cubic.c1 : ZMod 970883) ≠ 0 := by decide
theorem hpExp970883 : ¬ 970883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970909 : Nat.Prime 970909 := by norm_num
theorem hc1970909 : (K28Cubic.c1 : ZMod 970909) ≠ 0 := by decide
theorem hpExp970909 : ¬ 970909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970927 : Nat.Prime 970927 := by norm_num
theorem hc1970927 : (K28Cubic.c1 : ZMod 970927) ≠ 0 := by decide
theorem hpExp970927 : ¬ 970927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970939 : Nat.Prime 970939 := by norm_num
theorem hc1970939 : (K28Cubic.c1 : ZMod 970939) ≠ 0 := by decide
theorem hpExp970939 : ¬ 970939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970943 : Nat.Prime 970943 := by norm_num
theorem hc1970943 : (K28Cubic.c1 : ZMod 970943) ≠ 0 := by decide
theorem hpExp970943 : ¬ 970943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970967 : Nat.Prime 970967 := by norm_num
theorem hc1970967 : (K28Cubic.c1 : ZMod 970967) ≠ 0 := by decide
theorem hpExp970967 : ¬ 970967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971021 : Nat.Prime 971021 := by norm_num
theorem hc1971021 : (K28Cubic.c1 : ZMod 971021) ≠ 0 := by decide
theorem hpExp971021 : ¬ 971021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971039 : Nat.Prime 971039 := by norm_num
theorem hc1971039 : (K28Cubic.c1 : ZMod 971039) ≠ 0 := by decide
theorem hpExp971039 : ¬ 971039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971051 : Nat.Prime 971051 := by norm_num
theorem hc1971051 : (K28Cubic.c1 : ZMod 971051) ≠ 0 := by decide
theorem hpExp971051 : ¬ 971051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971093 : Nat.Prime 971093 := by norm_num
theorem hc1971093 : (K28Cubic.c1 : ZMod 971093) ≠ 0 := by decide
theorem hpExp971093 : ¬ 971093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971099 : Nat.Prime 971099 := by norm_num
theorem hc1971099 : (K28Cubic.c1 : ZMod 971099) ≠ 0 := by decide
theorem hpExp971099 : ¬ 971099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971111 : Nat.Prime 971111 := by norm_num
theorem hc1971111 : (K28Cubic.c1 : ZMod 971111) ≠ 0 := by decide
theorem hpExp971111 : ¬ 971111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971143 : Nat.Prime 971143 := by norm_num
theorem hc1971143 : (K28Cubic.c1 : ZMod 971143) ≠ 0 := by decide
theorem hpExp971143 : ¬ 971143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971149 : Nat.Prime 971149 := by norm_num
theorem hc1971149 : (K28Cubic.c1 : ZMod 971149) ≠ 0 := by decide
theorem hpExp971149 : ¬ 971149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971153 : Nat.Prime 971153 := by norm_num
theorem hc1971153 : (K28Cubic.c1 : ZMod 971153) ≠ 0 := by decide
theorem hpExp971153 : ¬ 971153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971207 : Nat.Prime 971207 := by norm_num
theorem hc1971207 : (K28Cubic.c1 : ZMod 971207) ≠ 0 := by decide
theorem hpExp971207 : ¬ 971207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971237 : Nat.Prime 971237 := by norm_num
theorem hc1971237 : (K28Cubic.c1 : ZMod 971237) ≠ 0 := by decide
theorem hpExp971237 : ¬ 971237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971263 : Nat.Prime 971263 := by norm_num
theorem hc1971263 : (K28Cubic.c1 : ZMod 971263) ≠ 0 := by decide
theorem hpExp971263 : ¬ 971263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971279 : Nat.Prime 971279 := by norm_num
theorem hc1971279 : (K28Cubic.c1 : ZMod 971279) ≠ 0 := by decide
theorem hpExp971279 : ¬ 971279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971291 : Nat.Prime 971291 := by norm_num
theorem hc1971291 : (K28Cubic.c1 : ZMod 971291) ≠ 0 := by decide
theorem hpExp971291 : ¬ 971291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971309 : Nat.Prime 971309 := by norm_num
theorem hc1971309 : (K28Cubic.c1 : ZMod 971309) ≠ 0 := by decide
theorem hpExp971309 : ¬ 971309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971339 : Nat.Prime 971339 := by norm_num
theorem hc1971339 : (K28Cubic.c1 : ZMod 971339) ≠ 0 := by decide
theorem hpExp971339 : ¬ 971339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971357 : Nat.Prime 971357 := by norm_num
theorem hc1971357 : (K28Cubic.c1 : ZMod 971357) ≠ 0 := by decide
theorem hpExp971357 : ¬ 971357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971371 : Nat.Prime 971371 := by norm_num
theorem hc1971371 : (K28Cubic.c1 : ZMod 971371) ≠ 0 := by decide
theorem hpExp971371 : ¬ 971371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971387 : Nat.Prime 971387 := by norm_num
theorem hc1971387 : (K28Cubic.c1 : ZMod 971387) ≠ 0 := by decide
theorem hpExp971387 : ¬ 971387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971389 : Nat.Prime 971389 := by norm_num
theorem hc1971389 : (K28Cubic.c1 : ZMod 971389) ≠ 0 := by decide
theorem hpExp971389 : ¬ 971389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971429 : Nat.Prime 971429 := by norm_num
theorem hc1971429 : (K28Cubic.c1 : ZMod 971429) ≠ 0 := by decide
theorem hpExp971429 : ¬ 971429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971441 : Nat.Prime 971441 := by norm_num
theorem hc1971441 : (K28Cubic.c1 : ZMod 971441) ≠ 0 := by decide
theorem hpExp971441 : ¬ 971441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971473 : Nat.Prime 971473 := by norm_num
theorem hc1971473 : (K28Cubic.c1 : ZMod 971473) ≠ 0 := by decide
theorem hpExp971473 : ¬ 971473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971479 : Nat.Prime 971479 := by norm_num
theorem hc1971479 : (K28Cubic.c1 : ZMod 971479) ≠ 0 := by decide
theorem hpExp971479 : ¬ 971479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971483 : Nat.Prime 971483 := by norm_num
theorem hc1971483 : (K28Cubic.c1 : ZMod 971483) ≠ 0 := by decide
theorem hpExp971483 : ¬ 971483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971491 : Nat.Prime 971491 := by norm_num
theorem hc1971491 : (K28Cubic.c1 : ZMod 971491) ≠ 0 := by decide
theorem hpExp971491 : ¬ 971491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971501 : Nat.Prime 971501 := by norm_num
theorem hc1971501 : (K28Cubic.c1 : ZMod 971501) ≠ 0 := by decide
theorem hpExp971501 : ¬ 971501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971521 : Nat.Prime 971521 := by norm_num
theorem hc1971521 : (K28Cubic.c1 : ZMod 971521) ≠ 0 := by decide
theorem hpExp971521 : ¬ 971521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971549 : Nat.Prime 971549 := by norm_num
theorem hc1971549 : (K28Cubic.c1 : ZMod 971549) ≠ 0 := by decide
theorem hpExp971549 : ¬ 971549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971561 : Nat.Prime 971561 := by norm_num
theorem hc1971561 : (K28Cubic.c1 : ZMod 971561) ≠ 0 := by decide
theorem hpExp971561 : ¬ 971561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971563 : Nat.Prime 971563 := by norm_num
theorem hc1971563 : (K28Cubic.c1 : ZMod 971563) ≠ 0 := by decide
theorem hpExp971563 : ¬ 971563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971569 : Nat.Prime 971569 := by norm_num
theorem hc1971569 : (K28Cubic.c1 : ZMod 971569) ≠ 0 := by decide
theorem hpExp971569 : ¬ 971569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971651 : Nat.Prime 971651 := by norm_num
theorem hc1971651 : (K28Cubic.c1 : ZMod 971651) ≠ 0 := by decide
theorem hpExp971651 : ¬ 971651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971653 : Nat.Prime 971653 := by norm_num
theorem hc1971653 : (K28Cubic.c1 : ZMod 971653) ≠ 0 := by decide
theorem hpExp971653 : ¬ 971653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971693 : Nat.Prime 971693 := by norm_num
theorem hc1971693 : (K28Cubic.c1 : ZMod 971693) ≠ 0 := by decide
theorem hpExp971693 : ¬ 971693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971699 : Nat.Prime 971699 := by norm_num
theorem hc1971699 : (K28Cubic.c1 : ZMod 971699) ≠ 0 := by decide
theorem hpExp971699 : ¬ 971699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971713 : Nat.Prime 971713 := by norm_num
theorem hc1971713 : (K28Cubic.c1 : ZMod 971713) ≠ 0 := by decide
theorem hpExp971713 : ¬ 971713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971723 : Nat.Prime 971723 := by norm_num
theorem hc1971723 : (K28Cubic.c1 : ZMod 971723) ≠ 0 := by decide
theorem hpExp971723 : ¬ 971723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971753 : Nat.Prime 971753 := by norm_num
theorem hc1971753 : (K28Cubic.c1 : ZMod 971753) ≠ 0 := by decide
theorem hpExp971753 : ¬ 971753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971759 : Nat.Prime 971759 := by norm_num
theorem hc1971759 : (K28Cubic.c1 : ZMod 971759) ≠ 0 := by decide
theorem hpExp971759 : ¬ 971759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971767 : Nat.Prime 971767 := by norm_num
theorem hc1971767 : (K28Cubic.c1 : ZMod 971767) ≠ 0 := by decide
theorem hpExp971767 : ¬ 971767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971821 : Nat.Prime 971821 := by norm_num
theorem hc1971821 : (K28Cubic.c1 : ZMod 971821) ≠ 0 := by decide
theorem hpExp971821 : ¬ 971821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971851 : Nat.Prime 971851 := by norm_num
theorem hc1971851 : (K28Cubic.c1 : ZMod 971851) ≠ 0 := by decide
theorem hpExp971851 : ¬ 971851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971857 : Nat.Prime 971857 := by norm_num
theorem hc1971857 : (K28Cubic.c1 : ZMod 971857) ≠ 0 := by decide
theorem hpExp971857 : ¬ 971857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971863 : Nat.Prime 971863 := by norm_num
theorem hc1971863 : (K28Cubic.c1 : ZMod 971863) ≠ 0 := by decide
theorem hpExp971863 : ¬ 971863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971899 : Nat.Prime 971899 := by norm_num
theorem hc1971899 : (K28Cubic.c1 : ZMod 971899) ≠ 0 := by decide
theorem hpExp971899 : ¬ 971899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971903 : Nat.Prime 971903 := by norm_num
theorem hc1971903 : (K28Cubic.c1 : ZMod 971903) ≠ 0 := by decide
theorem hpExp971903 : ¬ 971903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971921 : Nat.Prime 971921 := by norm_num
theorem hc1971921 : (K28Cubic.c1 : ZMod 971921) ≠ 0 := by decide
theorem hpExp971921 : ¬ 971921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971939 : Nat.Prime 971939 := by norm_num
theorem hc1971939 : (K28Cubic.c1 : ZMod 971939) ≠ 0 := by decide
theorem hpExp971939 : ¬ 971939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971959 : Nat.Prime 971959 := by norm_num
theorem hc1971959 : (K28Cubic.c1 : ZMod 971959) ≠ 0 := by decide
theorem hpExp971959 : ¬ 971959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971977 : Nat.Prime 971977 := by norm_num
theorem hc1971977 : (K28Cubic.c1 : ZMod 971977) ≠ 0 := by decide
theorem hpExp971977 : ¬ 971977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp971981 : Nat.Prime 971981 := by norm_num
theorem hc1971981 : (K28Cubic.c1 : ZMod 971981) ≠ 0 := by decide
theorem hpExp971981 : ¬ 971981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972001 : Nat.Prime 972001 := by norm_num
theorem hc1972001 : (K28Cubic.c1 : ZMod 972001) ≠ 0 := by decide
theorem hpExp972001 : ¬ 972001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972017 : Nat.Prime 972017 := by norm_num
theorem hc1972017 : (K28Cubic.c1 : ZMod 972017) ≠ 0 := by decide
theorem hpExp972017 : ¬ 972017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972029 : Nat.Prime 972029 := by norm_num
theorem hc1972029 : (K28Cubic.c1 : ZMod 972029) ≠ 0 := by decide
theorem hpExp972029 : ¬ 972029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972031 : Nat.Prime 972031 := by norm_num
theorem hc1972031 : (K28Cubic.c1 : ZMod 972031) ≠ 0 := by decide
theorem hpExp972031 : ¬ 972031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972071 : Nat.Prime 972071 := by norm_num
theorem hc1972071 : (K28Cubic.c1 : ZMod 972071) ≠ 0 := by decide
theorem hpExp972071 : ¬ 972071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972079 : Nat.Prime 972079 := by norm_num
theorem hc1972079 : (K28Cubic.c1 : ZMod 972079) ≠ 0 := by decide
theorem hpExp972079 : ¬ 972079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972091 : Nat.Prime 972091 := by norm_num
theorem hc1972091 : (K28Cubic.c1 : ZMod 972091) ≠ 0 := by decide
theorem hpExp972091 : ¬ 972091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972119 : Nat.Prime 972119 := by norm_num
theorem hc1972119 : (K28Cubic.c1 : ZMod 972119) ≠ 0 := by decide
theorem hpExp972119 : ¬ 972119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972131 : Nat.Prime 972131 := by norm_num
theorem hc1972131 : (K28Cubic.c1 : ZMod 972131) ≠ 0 := by decide
theorem hpExp972131 : ¬ 972131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972133 : Nat.Prime 972133 := by norm_num
theorem hc1972133 : (K28Cubic.c1 : ZMod 972133) ≠ 0 := by decide
theorem hpExp972133 : ¬ 972133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972137 : Nat.Prime 972137 := by norm_num
theorem hc1972137 : (K28Cubic.c1 : ZMod 972137) ≠ 0 := by decide
theorem hpExp972137 : ¬ 972137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972161 : Nat.Prime 972161 := by norm_num
theorem hc1972161 : (K28Cubic.c1 : ZMod 972161) ≠ 0 := by decide
theorem hpExp972161 : ¬ 972161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972163 : Nat.Prime 972163 := by norm_num
theorem hc1972163 : (K28Cubic.c1 : ZMod 972163) ≠ 0 := by decide
theorem hpExp972163 : ¬ 972163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972197 : Nat.Prime 972197 := by norm_num
theorem hc1972197 : (K28Cubic.c1 : ZMod 972197) ≠ 0 := by decide
theorem hpExp972197 : ¬ 972197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972227 : Nat.Prime 972227 := by norm_num
theorem hc1972227 : (K28Cubic.c1 : ZMod 972227) ≠ 0 := by decide
theorem hpExp972227 : ¬ 972227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972229 : Nat.Prime 972229 := by norm_num
theorem hc1972229 : (K28Cubic.c1 : ZMod 972229) ≠ 0 := by decide
theorem hpExp972229 : ¬ 972229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972259 : Nat.Prime 972259 := by norm_num
theorem hc1972259 : (K28Cubic.c1 : ZMod 972259) ≠ 0 := by decide
theorem hpExp972259 : ¬ 972259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972263 : Nat.Prime 972263 := by norm_num
theorem hc1972263 : (K28Cubic.c1 : ZMod 972263) ≠ 0 := by decide
theorem hpExp972263 : ¬ 972263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972271 : Nat.Prime 972271 := by norm_num
theorem hc1972271 : (K28Cubic.c1 : ZMod 972271) ≠ 0 := by decide
theorem hpExp972271 : ¬ 972271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972313 : Nat.Prime 972313 := by norm_num
theorem hc1972313 : (K28Cubic.c1 : ZMod 972313) ≠ 0 := by decide
theorem hpExp972313 : ¬ 972313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972319 : Nat.Prime 972319 := by norm_num
theorem hc1972319 : (K28Cubic.c1 : ZMod 972319) ≠ 0 := by decide
theorem hpExp972319 : ¬ 972319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972329 : Nat.Prime 972329 := by norm_num
theorem hc1972329 : (K28Cubic.c1 : ZMod 972329) ≠ 0 := by decide
theorem hpExp972329 : ¬ 972329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972337 : Nat.Prime 972337 := by norm_num
theorem hc1972337 : (K28Cubic.c1 : ZMod 972337) ≠ 0 := by decide
theorem hpExp972337 : ¬ 972337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972347 : Nat.Prime 972347 := by norm_num
theorem hc1972347 : (K28Cubic.c1 : ZMod 972347) ≠ 0 := by decide
theorem hpExp972347 : ¬ 972347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972353 : Nat.Prime 972353 := by norm_num
theorem hc1972353 : (K28Cubic.c1 : ZMod 972353) ≠ 0 := by decide
theorem hpExp972353 : ¬ 972353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972373 : Nat.Prime 972373 := by norm_num
theorem hc1972373 : (K28Cubic.c1 : ZMod 972373) ≠ 0 := by decide
theorem hpExp972373 : ¬ 972373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972403 : Nat.Prime 972403 := by norm_num
theorem hc1972403 : (K28Cubic.c1 : ZMod 972403) ≠ 0 := by decide
theorem hpExp972403 : ¬ 972403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972407 : Nat.Prime 972407 := by norm_num
theorem hc1972407 : (K28Cubic.c1 : ZMod 972407) ≠ 0 := by decide
theorem hpExp972407 : ¬ 972407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972409 : Nat.Prime 972409 := by norm_num
theorem hc1972409 : (K28Cubic.c1 : ZMod 972409) ≠ 0 := by decide
theorem hpExp972409 : ¬ 972409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972427 : Nat.Prime 972427 := by norm_num
theorem hc1972427 : (K28Cubic.c1 : ZMod 972427) ≠ 0 := by decide
theorem hpExp972427 : ¬ 972427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972431 : Nat.Prime 972431 := by norm_num
theorem hc1972431 : (K28Cubic.c1 : ZMod 972431) ≠ 0 := by decide
theorem hpExp972431 : ¬ 972431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972443 : Nat.Prime 972443 := by norm_num
theorem hc1972443 : (K28Cubic.c1 : ZMod 972443) ≠ 0 := by decide
theorem hpExp972443 : ¬ 972443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972473 : Nat.Prime 972473 := by norm_num
theorem hc1972473 : (K28Cubic.c1 : ZMod 972473) ≠ 0 := by decide
theorem hpExp972473 : ¬ 972473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972481 : Nat.Prime 972481 := by norm_num
theorem hc1972481 : (K28Cubic.c1 : ZMod 972481) ≠ 0 := by decide
theorem hpExp972481 : ¬ 972481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972533 : Nat.Prime 972533 := by norm_num
theorem hc1972533 : (K28Cubic.c1 : ZMod 972533) ≠ 0 := by decide
theorem hpExp972533 : ¬ 972533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972577 : Nat.Prime 972577 := by norm_num
theorem hc1972577 : (K28Cubic.c1 : ZMod 972577) ≠ 0 := by decide
theorem hpExp972577 : ¬ 972577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972581 : Nat.Prime 972581 := by norm_num
theorem hc1972581 : (K28Cubic.c1 : ZMod 972581) ≠ 0 := by decide
theorem hpExp972581 : ¬ 972581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972599 : Nat.Prime 972599 := by norm_num
theorem hc1972599 : (K28Cubic.c1 : ZMod 972599) ≠ 0 := by decide
theorem hpExp972599 : ¬ 972599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972613 : Nat.Prime 972613 := by norm_num
theorem hc1972613 : (K28Cubic.c1 : ZMod 972613) ≠ 0 := by decide
theorem hpExp972613 : ¬ 972613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972623 : Nat.Prime 972623 := by norm_num
theorem hc1972623 : (K28Cubic.c1 : ZMod 972623) ≠ 0 := by decide
theorem hpExp972623 : ¬ 972623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972637 : Nat.Prime 972637 := by norm_num
theorem hc1972637 : (K28Cubic.c1 : ZMod 972637) ≠ 0 := by decide
theorem hpExp972637 : ¬ 972637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972649 : Nat.Prime 972649 := by norm_num
theorem hc1972649 : (K28Cubic.c1 : ZMod 972649) ≠ 0 := by decide
theorem hpExp972649 : ¬ 972649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972683 : Nat.Prime 972683 := by norm_num
theorem hc1972683 : (K28Cubic.c1 : ZMod 972683) ≠ 0 := by decide
theorem hpExp972683 : ¬ 972683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972701 : Nat.Prime 972701 := by norm_num
theorem hc1972701 : (K28Cubic.c1 : ZMod 972701) ≠ 0 := by decide
theorem hpExp972701 : ¬ 972701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972787 : Nat.Prime 972787 := by norm_num
theorem hc1972787 : (K28Cubic.c1 : ZMod 972787) ≠ 0 := by decide
theorem hpExp972787 : ¬ 972787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972793 : Nat.Prime 972793 := by norm_num
theorem hc1972793 : (K28Cubic.c1 : ZMod 972793) ≠ 0 := by decide
theorem hpExp972793 : ¬ 972793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972799 : Nat.Prime 972799 := by norm_num
theorem hc1972799 : (K28Cubic.c1 : ZMod 972799) ≠ 0 := by decide
theorem hpExp972799 : ¬ 972799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972823 : Nat.Prime 972823 := by norm_num
theorem hc1972823 : (K28Cubic.c1 : ZMod 972823) ≠ 0 := by decide
theorem hpExp972823 : ¬ 972823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972827 : Nat.Prime 972827 := by norm_num
theorem hc1972827 : (K28Cubic.c1 : ZMod 972827) ≠ 0 := by decide
theorem hpExp972827 : ¬ 972827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972887 : Nat.Prime 972887 := by norm_num
theorem hc1972887 : (K28Cubic.c1 : ZMod 972887) ≠ 0 := by decide
theorem hpExp972887 : ¬ 972887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972899 : Nat.Prime 972899 := by norm_num
theorem hc1972899 : (K28Cubic.c1 : ZMod 972899) ≠ 0 := by decide
theorem hpExp972899 : ¬ 972899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972901 : Nat.Prime 972901 := by norm_num
theorem hc1972901 : (K28Cubic.c1 : ZMod 972901) ≠ 0 := by decide
theorem hpExp972901 : ¬ 972901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972941 : Nat.Prime 972941 := by norm_num
theorem hc1972941 : (K28Cubic.c1 : ZMod 972941) ≠ 0 := by decide
theorem hpExp972941 : ¬ 972941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972967 : Nat.Prime 972967 := by norm_num
theorem hc1972967 : (K28Cubic.c1 : ZMod 972967) ≠ 0 := by decide
theorem hpExp972967 : ¬ 972967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972977 : Nat.Prime 972977 := by norm_num
theorem hc1972977 : (K28Cubic.c1 : ZMod 972977) ≠ 0 := by decide
theorem hpExp972977 : ¬ 972977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp972991 : Nat.Prime 972991 := by norm_num
theorem hc1972991 : (K28Cubic.c1 : ZMod 972991) ≠ 0 := by decide
theorem hpExp972991 : ¬ 972991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 972991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973031 : Nat.Prime 973031 := by norm_num
theorem hc1973031 : (K28Cubic.c1 : ZMod 973031) ≠ 0 := by decide
theorem hpExp973031 : ¬ 973031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973033 : Nat.Prime 973033 := by norm_num
theorem hc1973033 : (K28Cubic.c1 : ZMod 973033) ≠ 0 := by decide
theorem hpExp973033 : ¬ 973033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973057 : Nat.Prime 973057 := by norm_num
theorem hc1973057 : (K28Cubic.c1 : ZMod 973057) ≠ 0 := by decide
theorem hpExp973057 : ¬ 973057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973067 : Nat.Prime 973067 := by norm_num
theorem hc1973067 : (K28Cubic.c1 : ZMod 973067) ≠ 0 := by decide
theorem hpExp973067 : ¬ 973067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973069 : Nat.Prime 973069 := by norm_num
theorem hc1973069 : (K28Cubic.c1 : ZMod 973069) ≠ 0 := by decide
theorem hpExp973069 : ¬ 973069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973073 : Nat.Prime 973073 := by norm_num
theorem hc1973073 : (K28Cubic.c1 : ZMod 973073) ≠ 0 := by decide
theorem hpExp973073 : ¬ 973073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973099 : Nat.Prime 973099 := by norm_num
theorem hc1973099 : (K28Cubic.c1 : ZMod 973099) ≠ 0 := by decide
theorem hpExp973099 : ¬ 973099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973129 : Nat.Prime 973129 := by norm_num
theorem hc1973129 : (K28Cubic.c1 : ZMod 973129) ≠ 0 := by decide
theorem hpExp973129 : ¬ 973129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973151 : Nat.Prime 973151 := by norm_num
theorem hc1973151 : (K28Cubic.c1 : ZMod 973151) ≠ 0 := by decide
theorem hpExp973151 : ¬ 973151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973169 : Nat.Prime 973169 := by norm_num
theorem hc1973169 : (K28Cubic.c1 : ZMod 973169) ≠ 0 := by decide
theorem hpExp973169 : ¬ 973169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973253 : Nat.Prime 973253 := by norm_num
theorem hc1973253 : (K28Cubic.c1 : ZMod 973253) ≠ 0 := by decide
theorem hpExp973253 : ¬ 973253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973277 : Nat.Prime 973277 := by norm_num
theorem hc1973277 : (K28Cubic.c1 : ZMod 973277) ≠ 0 := by decide
theorem hpExp973277 : ¬ 973277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973279 : Nat.Prime 973279 := by norm_num
theorem hc1973279 : (K28Cubic.c1 : ZMod 973279) ≠ 0 := by decide
theorem hpExp973279 : ¬ 973279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973283 : Nat.Prime 973283 := by norm_num
theorem hc1973283 : (K28Cubic.c1 : ZMod 973283) ≠ 0 := by decide
theorem hpExp973283 : ¬ 973283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973321 : Nat.Prime 973321 := by norm_num
theorem hc1973321 : (K28Cubic.c1 : ZMod 973321) ≠ 0 := by decide
theorem hpExp973321 : ¬ 973321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973331 : Nat.Prime 973331 := by norm_num
theorem hc1973331 : (K28Cubic.c1 : ZMod 973331) ≠ 0 := by decide
theorem hpExp973331 : ¬ 973331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973373 : Nat.Prime 973373 := by norm_num
theorem hc1973373 : (K28Cubic.c1 : ZMod 973373) ≠ 0 := by decide
theorem hpExp973373 : ¬ 973373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973397 : Nat.Prime 973397 := by norm_num
theorem hc1973397 : (K28Cubic.c1 : ZMod 973397) ≠ 0 := by decide
theorem hpExp973397 : ¬ 973397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973409 : Nat.Prime 973409 := by norm_num
theorem hc1973409 : (K28Cubic.c1 : ZMod 973409) ≠ 0 := by decide
theorem hpExp973409 : ¬ 973409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973411 : Nat.Prime 973411 := by norm_num
theorem hc1973411 : (K28Cubic.c1 : ZMod 973411) ≠ 0 := by decide
theorem hpExp973411 : ¬ 973411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973421 : Nat.Prime 973421 := by norm_num
theorem hc1973421 : (K28Cubic.c1 : ZMod 973421) ≠ 0 := by decide
theorem hpExp973421 : ¬ 973421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973439 : Nat.Prime 973439 := by norm_num
theorem hc1973439 : (K28Cubic.c1 : ZMod 973439) ≠ 0 := by decide
theorem hpExp973439 : ¬ 973439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973459 : Nat.Prime 973459 := by norm_num
theorem hc1973459 : (K28Cubic.c1 : ZMod 973459) ≠ 0 := by decide
theorem hpExp973459 : ¬ 973459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973487 : Nat.Prime 973487 := by norm_num
theorem hc1973487 : (K28Cubic.c1 : ZMod 973487) ≠ 0 := by decide
theorem hpExp973487 : ¬ 973487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973523 : Nat.Prime 973523 := by norm_num
theorem hc1973523 : (K28Cubic.c1 : ZMod 973523) ≠ 0 := by decide
theorem hpExp973523 : ¬ 973523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973529 : Nat.Prime 973529 := by norm_num
theorem hc1973529 : (K28Cubic.c1 : ZMod 973529) ≠ 0 := by decide
theorem hpExp973529 : ¬ 973529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973537 : Nat.Prime 973537 := by norm_num
theorem hc1973537 : (K28Cubic.c1 : ZMod 973537) ≠ 0 := by decide
theorem hpExp973537 : ¬ 973537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973547 : Nat.Prime 973547 := by norm_num
theorem hc1973547 : (K28Cubic.c1 : ZMod 973547) ≠ 0 := by decide
theorem hpExp973547 : ¬ 973547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973561 : Nat.Prime 973561 := by norm_num
theorem hc1973561 : (K28Cubic.c1 : ZMod 973561) ≠ 0 := by decide
theorem hpExp973561 : ¬ 973561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973591 : Nat.Prime 973591 := by norm_num
theorem hc1973591 : (K28Cubic.c1 : ZMod 973591) ≠ 0 := by decide
theorem hpExp973591 : ¬ 973591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973597 : Nat.Prime 973597 := by norm_num
theorem hc1973597 : (K28Cubic.c1 : ZMod 973597) ≠ 0 := by decide
theorem hpExp973597 : ¬ 973597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973657 : Nat.Prime 973657 := by norm_num
theorem hc1973657 : (K28Cubic.c1 : ZMod 973657) ≠ 0 := by decide
theorem hpExp973657 : ¬ 973657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973669 : Nat.Prime 973669 := by norm_num
theorem hc1973669 : (K28Cubic.c1 : ZMod 973669) ≠ 0 := by decide
theorem hpExp973669 : ¬ 973669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973681 : Nat.Prime 973681 := by norm_num
theorem hc1973681 : (K28Cubic.c1 : ZMod 973681) ≠ 0 := by decide
theorem hpExp973681 : ¬ 973681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973727 : Nat.Prime 973727 := by norm_num
theorem hc1973727 : (K28Cubic.c1 : ZMod 973727) ≠ 0 := by decide
theorem hpExp973727 : ¬ 973727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973757 : Nat.Prime 973757 := by norm_num
theorem hc1973757 : (K28Cubic.c1 : ZMod 973757) ≠ 0 := by decide
theorem hpExp973757 : ¬ 973757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973781 : Nat.Prime 973781 := by norm_num
theorem hc1973781 : (K28Cubic.c1 : ZMod 973781) ≠ 0 := by decide
theorem hpExp973781 : ¬ 973781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973789 : Nat.Prime 973789 := by norm_num
theorem hc1973789 : (K28Cubic.c1 : ZMod 973789) ≠ 0 := by decide
theorem hpExp973789 : ¬ 973789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973801 : Nat.Prime 973801 := by norm_num
theorem hc1973801 : (K28Cubic.c1 : ZMod 973801) ≠ 0 := by decide
theorem hpExp973801 : ¬ 973801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973837 : Nat.Prime 973837 := by norm_num
theorem hc1973837 : (K28Cubic.c1 : ZMod 973837) ≠ 0 := by decide
theorem hpExp973837 : ¬ 973837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block76288

/-- Raw-root certificates 76288 through 76543; original columns are stored explicitly. -/
def cert76288 : Fin 256 → RootCert := ![
  { original := ⟨76305, by norm_num⟩, p := 970481, hp := Block76288.hp970481, r := 419315, t := 153556, hrt := by decide, hc1 := Block76288.hc1970481, hpExp := Block76288.hpExp970481, ht := by decide },
  { original := ⟨76306, by norm_num⟩, p := 970493, hp := Block76288.hp970493, r := 456182, t := 628098, hrt := by decide, hc1 := Block76288.hc1970493, hpExp := Block76288.hpExp970493, ht := by decide },
  { original := ⟨76307, by norm_num⟩, p := 970537, hp := Block76288.hp970537, r := 212415, t := 658962, hrt := by decide, hc1 := Block76288.hc1970537, hpExp := Block76288.hpExp970537, ht := by decide },
  { original := ⟨76308, by norm_num⟩, p := 970537, hp := Block76288.hp970537, r := 664289, t := 598703, hrt := by decide, hc1 := Block76288.hc1970537, hpExp := Block76288.hpExp970537, ht := by decide },
  { original := ⟨76309, by norm_num⟩, p := 970537, hp := Block76288.hp970537, r := 680018, t := 683409, hrt := by decide, hc1 := Block76288.hc1970537, hpExp := Block76288.hpExp970537, ht := by decide },
  { original := ⟨76310, by norm_num⟩, p := 970549, hp := Block76288.hp970549, r := 833474, t := 163360, hrt := by decide, hc1 := Block76288.hc1970549, hpExp := Block76288.hpExp970549, ht := by decide },
  { original := ⟨76311, by norm_num⟩, p := 970561, hp := Block76288.hp970561, r := 211948, t := 756598, hrt := by decide, hc1 := Block76288.hc1970561, hpExp := Block76288.hpExp970561, ht := by decide },
  { original := ⟨76312, by norm_num⟩, p := 970573, hp := Block76288.hp970573, r := 186821, t := 468638, hrt := by decide, hc1 := Block76288.hc1970573, hpExp := Block76288.hpExp970573, ht := by decide },
  { original := ⟨76313, by norm_num⟩, p := 970573, hp := Block76288.hp970573, r := 565531, t := 318769, hrt := by decide, hc1 := Block76288.hc1970573, hpExp := Block76288.hpExp970573, ht := by decide },
  { original := ⟨76314, by norm_num⟩, p := 970573, hp := Block76288.hp970573, r := 780249, t := 183166, hrt := by decide, hc1 := Block76288.hc1970573, hpExp := Block76288.hpExp970573, ht := by decide },
  { original := ⟨76315, by norm_num⟩, p := 970583, hp := Block76288.hp970583, r := 685141, t := 396216, hrt := by decide, hc1 := Block76288.hc1970583, hpExp := Block76288.hpExp970583, ht := by decide },
  { original := ⟨76316, by norm_num⟩, p := 970633, hp := Block76288.hp970633, r := 730905, t := 807089, hrt := by decide, hc1 := Block76288.hc1970633, hpExp := Block76288.hpExp970633, ht := by decide },
  { original := ⟨76317, by norm_num⟩, p := 970657, hp := Block76288.hp970657, r := 478766, t := 86052, hrt := by decide, hc1 := Block76288.hc1970657, hpExp := Block76288.hpExp970657, ht := by decide },
  { original := ⟨76318, by norm_num⟩, p := 970667, hp := Block76288.hp970667, r := 499717, t := 4763, hrt := by decide, hc1 := Block76288.hc1970667, hpExp := Block76288.hpExp970667, ht := by decide },
  { original := ⟨76319, by norm_num⟩, p := 970687, hp := Block76288.hp970687, r := 96483, t := 44593, hrt := by decide, hc1 := Block76288.hc1970687, hpExp := Block76288.hpExp970687, ht := by decide },
  { original := ⟨76320, by norm_num⟩, p := 970687, hp := Block76288.hp970687, r := 629124, t := 920122, hrt := by decide, hc1 := Block76288.hc1970687, hpExp := Block76288.hpExp970687, ht := by decide },
  { original := ⟨76321, by norm_num⟩, p := 970687, hp := Block76288.hp970687, r := 924801, t := 5972, hrt := by decide, hc1 := Block76288.hc1970687, hpExp := Block76288.hpExp970687, ht := by decide },
  { original := ⟨76322, by norm_num⟩, p := 970699, hp := Block76288.hp970699, r := 730375, t := 396264, hrt := by decide, hc1 := Block76288.hc1970699, hpExp := Block76288.hpExp970699, ht := by decide },
  { original := ⟨76323, by norm_num⟩, p := 970747, hp := Block76288.hp970747, r := 702554, t := 460094, hrt := by decide, hc1 := Block76288.hc1970747, hpExp := Block76288.hpExp970747, ht := by decide },
  { original := ⟨76324, by norm_num⟩, p := 970787, hp := Block76288.hp970787, r := 539708, t := 717064, hrt := by decide, hc1 := Block76288.hc1970787, hpExp := Block76288.hpExp970787, ht := by decide },
  { original := ⟨76325, by norm_num⟩, p := 970789, hp := Block76288.hp970789, r := 14712, t := 598500, hrt := by decide, hc1 := Block76288.hc1970789, hpExp := Block76288.hpExp970789, ht := by decide },
  { original := ⟨76326, by norm_num⟩, p := 970813, hp := Block76288.hp970813, r := 435707, t := 80764, hrt := by decide, hc1 := Block76288.hc1970813, hpExp := Block76288.hpExp970813, ht := by decide },
  { original := ⟨76327, by norm_num⟩, p := 970817, hp := Block76288.hp970817, r := 569605, t := 906135, hrt := by decide, hc1 := Block76288.hc1970817, hpExp := Block76288.hpExp970817, ht := by decide },
  { original := ⟨76328, by norm_num⟩, p := 970847, hp := Block76288.hp970847, r := 142, t := 383770, hrt := by decide, hc1 := Block76288.hc1970847, hpExp := Block76288.hpExp970847, ht := by decide },
  { original := ⟨76329, by norm_num⟩, p := 970847, hp := Block76288.hp970847, r := 626456, t := 178661, hrt := by decide, hc1 := Block76288.hc1970847, hpExp := Block76288.hpExp970847, ht := by decide },
  { original := ⟨76330, by norm_num⟩, p := 970847, hp := Block76288.hp970847, r := 751497, t := 408416, hrt := by decide, hc1 := Block76288.hc1970847, hpExp := Block76288.hpExp970847, ht := by decide },
  { original := ⟨76331, by norm_num⟩, p := 970861, hp := Block76288.hp970861, r := 674543, t := 777691, hrt := by decide, hc1 := Block76288.hc1970861, hpExp := Block76288.hpExp970861, ht := by decide },
  { original := ⟨76332, by norm_num⟩, p := 970867, hp := Block76288.hp970867, r := 381338, t := 614984, hrt := by decide, hc1 := Block76288.hc1970867, hpExp := Block76288.hpExp970867, ht := by decide },
  { original := ⟨76333, by norm_num⟩, p := 970877, hp := Block76288.hp970877, r := 285026, t := 473331, hrt := by decide, hc1 := Block76288.hc1970877, hpExp := Block76288.hpExp970877, ht := by decide },
  { original := ⟨76334, by norm_num⟩, p := 970883, hp := Block76288.hp970883, r := 304102, t := 238999, hrt := by decide, hc1 := Block76288.hc1970883, hpExp := Block76288.hpExp970883, ht := by decide },
  { original := ⟨76335, by norm_num⟩, p := 970909, hp := Block76288.hp970909, r := 679014, t := 328112, hrt := by decide, hc1 := Block76288.hc1970909, hpExp := Block76288.hpExp970909, ht := by decide },
  { original := ⟨76336, by norm_num⟩, p := 970909, hp := Block76288.hp970909, r := 766025, t := 387046, hrt := by decide, hc1 := Block76288.hc1970909, hpExp := Block76288.hpExp970909, ht := by decide },
  { original := ⟨76337, by norm_num⟩, p := 970909, hp := Block76288.hp970909, r := 791109, t := 255751, hrt := by decide, hc1 := Block76288.hc1970909, hpExp := Block76288.hpExp970909, ht := by decide },
  { original := ⟨76338, by norm_num⟩, p := 970927, hp := Block76288.hp970927, r := 188419, t := 854908, hrt := by decide, hc1 := Block76288.hc1970927, hpExp := Block76288.hpExp970927, ht := by decide },
  { original := ⟨76339, by norm_num⟩, p := 970939, hp := Block76288.hp970939, r := 726444, t := 63968, hrt := by decide, hc1 := Block76288.hc1970939, hpExp := Block76288.hpExp970939, ht := by decide },
  { original := ⟨76340, by norm_num⟩, p := 970943, hp := Block76288.hp970943, r := 774446, t := 31823, hrt := by decide, hc1 := Block76288.hc1970943, hpExp := Block76288.hpExp970943, ht := by decide },
  { original := ⟨76341, by norm_num⟩, p := 970967, hp := Block76288.hp970967, r := 859807, t := 145188, hrt := by decide, hc1 := Block76288.hc1970967, hpExp := Block76288.hpExp970967, ht := by decide },
  { original := ⟨76342, by norm_num⟩, p := 971021, hp := Block76288.hp971021, r := 544923, t := 508997, hrt := by decide, hc1 := Block76288.hc1971021, hpExp := Block76288.hpExp971021, ht := by decide },
  { original := ⟨76343, by norm_num⟩, p := 971039, hp := Block76288.hp971039, r := 412939, t := 703858, hrt := by decide, hc1 := Block76288.hc1971039, hpExp := Block76288.hpExp971039, ht := by decide },
  { original := ⟨76344, by norm_num⟩, p := 971051, hp := Block76288.hp971051, r := 340746, t := 446232, hrt := by decide, hc1 := Block76288.hc1971051, hpExp := Block76288.hpExp971051, ht := by decide },
  { original := ⟨76345, by norm_num⟩, p := 971093, hp := Block76288.hp971093, r := 622693, t := 334370, hrt := by decide, hc1 := Block76288.hc1971093, hpExp := Block76288.hpExp971093, ht := by decide },
  { original := ⟨76346, by norm_num⟩, p := 971099, hp := Block76288.hp971099, r := 576661, t := 471762, hrt := by decide, hc1 := Block76288.hc1971099, hpExp := Block76288.hpExp971099, ht := by decide },
  { original := ⟨76347, by norm_num⟩, p := 971099, hp := Block76288.hp971099, r := 680686, t := 294053, hrt := by decide, hc1 := Block76288.hc1971099, hpExp := Block76288.hpExp971099, ht := by decide },
  { original := ⟨76348, by norm_num⟩, p := 971099, hp := Block76288.hp971099, r := 932394, t := 205284, hrt := by decide, hc1 := Block76288.hc1971099, hpExp := Block76288.hpExp971099, ht := by decide },
  { original := ⟨76349, by norm_num⟩, p := 971111, hp := Block76288.hp971111, r := 293594, t := 88633, hrt := by decide, hc1 := Block76288.hc1971111, hpExp := Block76288.hpExp971111, ht := by decide },
  { original := ⟨76350, by norm_num⟩, p := 971143, hp := Block76288.hp971143, r := 856339, t := 102164, hrt := by decide, hc1 := Block76288.hc1971143, hpExp := Block76288.hpExp971143, ht := by decide },
  { original := ⟨76351, by norm_num⟩, p := 971149, hp := Block76288.hp971149, r := 47095, t := 916130, hrt := by decide, hc1 := Block76288.hc1971149, hpExp := Block76288.hpExp971149, ht := by decide },
  { original := ⟨76352, by norm_num⟩, p := 971153, hp := Block76288.hp971153, r := 239042, t := 209444, hrt := by decide, hc1 := Block76288.hc1971153, hpExp := Block76288.hpExp971153, ht := by decide },
  { original := ⟨76353, by norm_num⟩, p := 971153, hp := Block76288.hp971153, r := 754559, t := 184426, hrt := by decide, hc1 := Block76288.hc1971153, hpExp := Block76288.hpExp971153, ht := by decide },
  { original := ⟨76354, by norm_num⟩, p := 971153, hp := Block76288.hp971153, r := 842163, t := 577283, hrt := by decide, hc1 := Block76288.hc1971153, hpExp := Block76288.hpExp971153, ht := by decide },
  { original := ⟨76355, by norm_num⟩, p := 971207, hp := Block76288.hp971207, r := 384675, t := 476186, hrt := by decide, hc1 := Block76288.hc1971207, hpExp := Block76288.hpExp971207, ht := by decide },
  { original := ⟨76356, by norm_num⟩, p := 971237, hp := Block76288.hp971237, r := 837050, t := 760618, hrt := by decide, hc1 := Block76288.hc1971237, hpExp := Block76288.hpExp971237, ht := by decide },
  { original := ⟨76357, by norm_num⟩, p := 971237, hp := Block76288.hp971237, r := 857245, t := 282673, hrt := by decide, hc1 := Block76288.hc1971237, hpExp := Block76288.hpExp971237, ht := by decide },
  { original := ⟨76358, by norm_num⟩, p := 971237, hp := Block76288.hp971237, r := 900043, t := 899183, hrt := by decide, hc1 := Block76288.hc1971237, hpExp := Block76288.hpExp971237, ht := by decide },
  { original := ⟨76359, by norm_num⟩, p := 971263, hp := Block76288.hp971263, r := 290406, t := 750024, hrt := by decide, hc1 := Block76288.hc1971263, hpExp := Block76288.hpExp971263, ht := by decide },
  { original := ⟨76360, by norm_num⟩, p := 971279, hp := Block76288.hp971279, r := 908849, t := 664179, hrt := by decide, hc1 := Block76288.hc1971279, hpExp := Block76288.hpExp971279, ht := by decide },
  { original := ⟨76361, by norm_num⟩, p := 971291, hp := Block76288.hp971291, r := 715692, t := 701385, hrt := by decide, hc1 := Block76288.hc1971291, hpExp := Block76288.hpExp971291, ht := by decide },
  { original := ⟨76362, by norm_num⟩, p := 971309, hp := Block76288.hp971309, r := 309862, t := 921232, hrt := by decide, hc1 := Block76288.hc1971309, hpExp := Block76288.hpExp971309, ht := by decide },
  { original := ⟨76363, by norm_num⟩, p := 971339, hp := Block76288.hp971339, r := 441515, t := 242674, hrt := by decide, hc1 := Block76288.hc1971339, hpExp := Block76288.hpExp971339, ht := by decide },
  { original := ⟨76364, by norm_num⟩, p := 971357, hp := Block76288.hp971357, r := 361172, t := 762752, hrt := by decide, hc1 := Block76288.hc1971357, hpExp := Block76288.hpExp971357, ht := by decide },
  { original := ⟨76365, by norm_num⟩, p := 971371, hp := Block76288.hp971371, r := 843307, t := 674823, hrt := by decide, hc1 := Block76288.hc1971371, hpExp := Block76288.hpExp971371, ht := by decide },
  { original := ⟨76366, by norm_num⟩, p := 971387, hp := Block76288.hp971387, r := 616271, t := 450342, hrt := by decide, hc1 := Block76288.hc1971387, hpExp := Block76288.hpExp971387, ht := by decide },
  { original := ⟨76367, by norm_num⟩, p := 971389, hp := Block76288.hp971389, r := 276054, t := 344694, hrt := by decide, hc1 := Block76288.hc1971389, hpExp := Block76288.hpExp971389, ht := by decide },
  { original := ⟨76368, by norm_num⟩, p := 971429, hp := Block76288.hp971429, r := 49506, t := 473502, hrt := by decide, hc1 := Block76288.hc1971429, hpExp := Block76288.hpExp971429, ht := by decide },
  { original := ⟨76369, by norm_num⟩, p := 971441, hp := Block76288.hp971441, r := 688945, t := 119398, hrt := by decide, hc1 := Block76288.hc1971441, hpExp := Block76288.hpExp971441, ht := by decide },
  { original := ⟨76370, by norm_num⟩, p := 971441, hp := Block76288.hp971441, r := 760834, t := 794531, hrt := by decide, hc1 := Block76288.hc1971441, hpExp := Block76288.hpExp971441, ht := by decide },
  { original := ⟨76371, by norm_num⟩, p := 971441, hp := Block76288.hp971441, r := 774283, t := 57512, hrt := by decide, hc1 := Block76288.hc1971441, hpExp := Block76288.hpExp971441, ht := by decide },
  { original := ⟨76372, by norm_num⟩, p := 971473, hp := Block76288.hp971473, r := 848084, t := 693945, hrt := by decide, hc1 := Block76288.hc1971473, hpExp := Block76288.hpExp971473, ht := by decide },
  { original := ⟨76373, by norm_num⟩, p := 971479, hp := Block76288.hp971479, r := 843116, t := 445124, hrt := by decide, hc1 := Block76288.hc1971479, hpExp := Block76288.hpExp971479, ht := by decide },
  { original := ⟨76374, by norm_num⟩, p := 971483, hp := Block76288.hp971483, r := 162028, t := 329572, hrt := by decide, hc1 := Block76288.hc1971483, hpExp := Block76288.hpExp971483, ht := by decide },
  { original := ⟨76375, by norm_num⟩, p := 971491, hp := Block76288.hp971491, r := 397088, t := 57215, hrt := by decide, hc1 := Block76288.hc1971491, hpExp := Block76288.hpExp971491, ht := by decide },
  { original := ⟨76376, by norm_num⟩, p := 971501, hp := Block76288.hp971501, r := 686540, t := 627755, hrt := by decide, hc1 := Block76288.hc1971501, hpExp := Block76288.hpExp971501, ht := by decide },
  { original := ⟨76377, by norm_num⟩, p := 971521, hp := Block76288.hp971521, r := 49584, t := 110554, hrt := by decide, hc1 := Block76288.hc1971521, hpExp := Block76288.hpExp971521, ht := by decide },
  { original := ⟨76378, by norm_num⟩, p := 971549, hp := Block76288.hp971549, r := 280253, t := 454203, hrt := by decide, hc1 := Block76288.hc1971549, hpExp := Block76288.hpExp971549, ht := by decide },
  { original := ⟨76379, by norm_num⟩, p := 971549, hp := Block76288.hp971549, r := 582935, t := 942148, hrt := by decide, hc1 := Block76288.hc1971549, hpExp := Block76288.hpExp971549, ht := by decide },
  { original := ⟨76380, by norm_num⟩, p := 971549, hp := Block76288.hp971549, r := 900063, t := 546747, hrt := by decide, hc1 := Block76288.hc1971549, hpExp := Block76288.hpExp971549, ht := by decide },
  { original := ⟨76381, by norm_num⟩, p := 971561, hp := Block76288.hp971561, r := 359191, t := 928263, hrt := by decide, hc1 := Block76288.hc1971561, hpExp := Block76288.hpExp971561, ht := by decide },
  { original := ⟨76382, by norm_num⟩, p := 971563, hp := Block76288.hp971563, r := 224015, t := 576324, hrt := by decide, hc1 := Block76288.hc1971563, hpExp := Block76288.hpExp971563, ht := by decide },
  { original := ⟨76383, by norm_num⟩, p := 971569, hp := Block76288.hp971569, r := 85393, t := 654492, hrt := by decide, hc1 := Block76288.hc1971569, hpExp := Block76288.hpExp971569, ht := by decide },
  { original := ⟨76384, by norm_num⟩, p := 971651, hp := Block76288.hp971651, r := 150601, t := 150406, hrt := by decide, hc1 := Block76288.hc1971651, hpExp := Block76288.hpExp971651, ht := by decide },
  { original := ⟨76385, by norm_num⟩, p := 971651, hp := Block76288.hp971651, r := 678966, t := 744792, hrt := by decide, hc1 := Block76288.hc1971651, hpExp := Block76288.hpExp971651, ht := by decide },
  { original := ⟨76386, by norm_num⟩, p := 971651, hp := Block76288.hp971651, r := 771156, t := 76453, hrt := by decide, hc1 := Block76288.hc1971651, hpExp := Block76288.hpExp971651, ht := by decide },
  { original := ⟨76387, by norm_num⟩, p := 971653, hp := Block76288.hp971653, r := 165396, t := 613165, hrt := by decide, hc1 := Block76288.hc1971653, hpExp := Block76288.hpExp971653, ht := by decide },
  { original := ⟨76388, by norm_num⟩, p := 971693, hp := Block76288.hp971693, r := 798415, t := 715571, hrt := by decide, hc1 := Block76288.hc1971693, hpExp := Block76288.hpExp971693, ht := by decide },
  { original := ⟨76389, by norm_num⟩, p := 971699, hp := Block76288.hp971699, r := 341773, t := 175235, hrt := by decide, hc1 := Block76288.hc1971699, hpExp := Block76288.hpExp971699, ht := by decide },
  { original := ⟨76390, by norm_num⟩, p := 971713, hp := Block76288.hp971713, r := 806906, t := 775492, hrt := by decide, hc1 := Block76288.hc1971713, hpExp := Block76288.hpExp971713, ht := by decide },
  { original := ⟨76391, by norm_num⟩, p := 971723, hp := Block76288.hp971723, r := 273699, t := 162005, hrt := by decide, hc1 := Block76288.hc1971723, hpExp := Block76288.hpExp971723, ht := by decide },
  { original := ⟨76392, by norm_num⟩, p := 971753, hp := Block76288.hp971753, r := 675790, t := 260434, hrt := by decide, hc1 := Block76288.hc1971753, hpExp := Block76288.hpExp971753, ht := by decide },
  { original := ⟨76393, by norm_num⟩, p := 971759, hp := Block76288.hp971759, r := 54078, t := 595044, hrt := by decide, hc1 := Block76288.hc1971759, hpExp := Block76288.hpExp971759, ht := by decide },
  { original := ⟨76394, by norm_num⟩, p := 971759, hp := Block76288.hp971759, r := 678154, t := 807148, hrt := by decide, hc1 := Block76288.hc1971759, hpExp := Block76288.hpExp971759, ht := by decide },
  { original := ⟨76395, by norm_num⟩, p := 971759, hp := Block76288.hp971759, r := 951862, t := 541326, hrt := by decide, hc1 := Block76288.hc1971759, hpExp := Block76288.hpExp971759, ht := by decide },
  { original := ⟨76396, by norm_num⟩, p := 971767, hp := Block76288.hp971767, r := 890880, t := 490540, hrt := by decide, hc1 := Block76288.hc1971767, hpExp := Block76288.hpExp971767, ht := by decide },
  { original := ⟨76397, by norm_num⟩, p := 971821, hp := Block76288.hp971821, r := 402533, t := 115220, hrt := by decide, hc1 := Block76288.hc1971821, hpExp := Block76288.hpExp971821, ht := by decide },
  { original := ⟨76398, by norm_num⟩, p := 971821, hp := Block76288.hp971821, r := 422563, t := 916082, hrt := by decide, hc1 := Block76288.hc1971821, hpExp := Block76288.hpExp971821, ht := by decide },
  { original := ⟨76399, by norm_num⟩, p := 971821, hp := Block76288.hp971821, r := 786345, t := 912340, hrt := by decide, hc1 := Block76288.hc1971821, hpExp := Block76288.hpExp971821, ht := by decide },
  { original := ⟨76400, by norm_num⟩, p := 971851, hp := Block76288.hp971851, r := 583062, t := 131083, hrt := by decide, hc1 := Block76288.hc1971851, hpExp := Block76288.hpExp971851, ht := by decide },
  { original := ⟨76401, by norm_num⟩, p := 971857, hp := Block76288.hp971857, r := 161719, t := 888538, hrt := by decide, hc1 := Block76288.hc1971857, hpExp := Block76288.hpExp971857, ht := by decide },
  { original := ⟨76402, by norm_num⟩, p := 971863, hp := Block76288.hp971863, r := 134435, t := 2424, hrt := by decide, hc1 := Block76288.hc1971863, hpExp := Block76288.hpExp971863, ht := by decide },
  { original := ⟨76403, by norm_num⟩, p := 971863, hp := Block76288.hp971863, r := 295267, t := 103193, hrt := by decide, hc1 := Block76288.hc1971863, hpExp := Block76288.hpExp971863, ht := by decide },
  { original := ⟨76404, by norm_num⟩, p := 971863, hp := Block76288.hp971863, r := 717920, t := 866246, hrt := by decide, hc1 := Block76288.hc1971863, hpExp := Block76288.hpExp971863, ht := by decide },
  { original := ⟨76405, by norm_num⟩, p := 971899, hp := Block76288.hp971899, r := 774395, t := 159566, hrt := by decide, hc1 := Block76288.hc1971899, hpExp := Block76288.hpExp971899, ht := by decide },
  { original := ⟨76406, by norm_num⟩, p := 971903, hp := Block76288.hp971903, r := 242786, t := 355257, hrt := by decide, hc1 := Block76288.hc1971903, hpExp := Block76288.hpExp971903, ht := by decide },
  { original := ⟨76407, by norm_num⟩, p := 971903, hp := Block76288.hp971903, r := 281830, t := 737950, hrt := by decide, hc1 := Block76288.hc1971903, hpExp := Block76288.hpExp971903, ht := by decide },
  { original := ⟨76408, by norm_num⟩, p := 971903, hp := Block76288.hp971903, r := 592640, t := 850599, hrt := by decide, hc1 := Block76288.hc1971903, hpExp := Block76288.hpExp971903, ht := by decide },
  { original := ⟨76409, by norm_num⟩, p := 971921, hp := Block76288.hp971921, r := 222627, t := 692563, hrt := by decide, hc1 := Block76288.hc1971921, hpExp := Block76288.hpExp971921, ht := by decide },
  { original := ⟨76410, by norm_num⟩, p := 971921, hp := Block76288.hp971921, r := 295632, t := 462144, hrt := by decide, hc1 := Block76288.hc1971921, hpExp := Block76288.hpExp971921, ht := by decide },
  { original := ⟨76411, by norm_num⟩, p := 971921, hp := Block76288.hp971921, r := 818521, t := 789135, hrt := by decide, hc1 := Block76288.hc1971921, hpExp := Block76288.hpExp971921, ht := by decide },
  { original := ⟨76412, by norm_num⟩, p := 971939, hp := Block76288.hp971939, r := 838925, t := 108924, hrt := by decide, hc1 := Block76288.hc1971939, hpExp := Block76288.hpExp971939, ht := by decide },
  { original := ⟨76413, by norm_num⟩, p := 971959, hp := Block76288.hp971959, r := 700528, t := 509687, hrt := by decide, hc1 := Block76288.hc1971959, hpExp := Block76288.hpExp971959, ht := by decide },
  { original := ⟨76414, by norm_num⟩, p := 971977, hp := Block76288.hp971977, r := 317639, t := 482745, hrt := by decide, hc1 := Block76288.hc1971977, hpExp := Block76288.hpExp971977, ht := by decide },
  { original := ⟨76415, by norm_num⟩, p := 971981, hp := Block76288.hp971981, r := 6014, t := 433265, hrt := by decide, hc1 := Block76288.hc1971981, hpExp := Block76288.hpExp971981, ht := by decide },
  { original := ⟨76416, by norm_num⟩, p := 972001, hp := Block76288.hp972001, r := 922265, t := 320007, hrt := by decide, hc1 := Block76288.hc1972001, hpExp := Block76288.hpExp972001, ht := by decide },
  { original := ⟨76417, by norm_num⟩, p := 972017, hp := Block76288.hp972017, r := 791816, t := 914137, hrt := by decide, hc1 := Block76288.hc1972017, hpExp := Block76288.hpExp972017, ht := by decide },
  { original := ⟨76418, by norm_num⟩, p := 972029, hp := Block76288.hp972029, r := 17182, t := 290345, hrt := by decide, hc1 := Block76288.hc1972029, hpExp := Block76288.hpExp972029, ht := by decide },
  { original := ⟨76419, by norm_num⟩, p := 972029, hp := Block76288.hp972029, r := 127489, t := 741529, hrt := by decide, hc1 := Block76288.hc1972029, hpExp := Block76288.hpExp972029, ht := by decide },
  { original := ⟨76420, by norm_num⟩, p := 972029, hp := Block76288.hp972029, r := 954340, t := 912184, hrt := by decide, hc1 := Block76288.hc1972029, hpExp := Block76288.hpExp972029, ht := by decide },
  { original := ⟨76421, by norm_num⟩, p := 972031, hp := Block76288.hp972031, r := 17317, t := 226177, hrt := by decide, hc1 := Block76288.hc1972031, hpExp := Block76288.hpExp972031, ht := by decide },
  { original := ⟨76422, by norm_num⟩, p := 972071, hp := Block76288.hp972071, r := 266761, t := 23247, hrt := by decide, hc1 := Block76288.hc1972071, hpExp := Block76288.hpExp972071, ht := by decide },
  { original := ⟨76423, by norm_num⟩, p := 972079, hp := Block76288.hp972079, r := 782982, t := 898972, hrt := by decide, hc1 := Block76288.hc1972079, hpExp := Block76288.hpExp972079, ht := by decide },
  { original := ⟨76424, by norm_num⟩, p := 972091, hp := Block76288.hp972091, r := 271512, t := 864817, hrt := by decide, hc1 := Block76288.hc1972091, hpExp := Block76288.hpExp972091, ht := by decide },
  { original := ⟨76425, by norm_num⟩, p := 972091, hp := Block76288.hp972091, r := 408202, t := 691631, hrt := by decide, hc1 := Block76288.hc1972091, hpExp := Block76288.hpExp972091, ht := by decide },
  { original := ⟨76426, by norm_num⟩, p := 972091, hp := Block76288.hp972091, r := 660036, t := 387734, hrt := by decide, hc1 := Block76288.hc1972091, hpExp := Block76288.hpExp972091, ht := by decide },
  { original := ⟨76427, by norm_num⟩, p := 972119, hp := Block76288.hp972119, r := 840938, t := 551953, hrt := by decide, hc1 := Block76288.hc1972119, hpExp := Block76288.hpExp972119, ht := by decide },
  { original := ⟨76428, by norm_num⟩, p := 972131, hp := Block76288.hp972131, r := 576044, t := 633847, hrt := by decide, hc1 := Block76288.hc1972131, hpExp := Block76288.hpExp972131, ht := by decide },
  { original := ⟨76429, by norm_num⟩, p := 972133, hp := Block76288.hp972133, r := 274167, t := 569988, hrt := by decide, hc1 := Block76288.hc1972133, hpExp := Block76288.hpExp972133, ht := by decide },
  { original := ⟨76430, by norm_num⟩, p := 972137, hp := Block76288.hp972137, r := 607896, t := 73072, hrt := by decide, hc1 := Block76288.hc1972137, hpExp := Block76288.hpExp972137, ht := by decide },
  { original := ⟨76431, by norm_num⟩, p := 972161, hp := Block76288.hp972161, r := 564255, t := 532144, hrt := by decide, hc1 := Block76288.hc1972161, hpExp := Block76288.hpExp972161, ht := by decide },
  { original := ⟨76432, by norm_num⟩, p := 972163, hp := Block76288.hp972163, r := 355957, t := 497095, hrt := by decide, hc1 := Block76288.hc1972163, hpExp := Block76288.hpExp972163, ht := by decide },
  { original := ⟨76433, by norm_num⟩, p := 972197, hp := Block76288.hp972197, r := 555257, t := 969988, hrt := by decide, hc1 := Block76288.hc1972197, hpExp := Block76288.hpExp972197, ht := by decide },
  { original := ⟨76434, by norm_num⟩, p := 972227, hp := Block76288.hp972227, r := 731457, t := 836868, hrt := by decide, hc1 := Block76288.hc1972227, hpExp := Block76288.hpExp972227, ht := by decide },
  { original := ⟨76435, by norm_num⟩, p := 972229, hp := Block76288.hp972229, r := 15228, t := 650746, hrt := by decide, hc1 := Block76288.hc1972229, hpExp := Block76288.hpExp972229, ht := by decide },
  { original := ⟨76436, by norm_num⟩, p := 972259, hp := Block76288.hp972259, r := 653830, t := 607307, hrt := by decide, hc1 := Block76288.hc1972259, hpExp := Block76288.hpExp972259, ht := by decide },
  { original := ⟨76437, by norm_num⟩, p := 972263, hp := Block76288.hp972263, r := 361537, t := 792464, hrt := by decide, hc1 := Block76288.hc1972263, hpExp := Block76288.hpExp972263, ht := by decide },
  { original := ⟨76438, by norm_num⟩, p := 972271, hp := Block76288.hp972271, r := 424528, t := 395300, hrt := by decide, hc1 := Block76288.hc1972271, hpExp := Block76288.hpExp972271, ht := by decide },
  { original := ⟨76439, by norm_num⟩, p := 972313, hp := Block76288.hp972313, r := 348980, t := 7111, hrt := by decide, hc1 := Block76288.hc1972313, hpExp := Block76288.hpExp972313, ht := by decide },
  { original := ⟨76440, by norm_num⟩, p := 972313, hp := Block76288.hp972313, r := 360042, t := 557733, hrt := by decide, hc1 := Block76288.hc1972313, hpExp := Block76288.hpExp972313, ht := by decide },
  { original := ⟨76441, by norm_num⟩, p := 972313, hp := Block76288.hp972313, r := 675292, t := 407469, hrt := by decide, hc1 := Block76288.hc1972313, hpExp := Block76288.hpExp972313, ht := by decide },
  { original := ⟨76442, by norm_num⟩, p := 972319, hp := Block76288.hp972319, r := 628183, t := 587209, hrt := by decide, hc1 := Block76288.hc1972319, hpExp := Block76288.hpExp972319, ht := by decide },
  { original := ⟨76443, by norm_num⟩, p := 972329, hp := Block76288.hp972329, r := 460723, t := 400176, hrt := by decide, hc1 := Block76288.hc1972329, hpExp := Block76288.hpExp972329, ht := by decide },
  { original := ⟨76444, by norm_num⟩, p := 972329, hp := Block76288.hp972329, r := 466673, t := 290402, hrt := by decide, hc1 := Block76288.hc1972329, hpExp := Block76288.hpExp972329, ht := by decide },
  { original := ⟨76445, by norm_num⟩, p := 972329, hp := Block76288.hp972329, r := 490827, t := 281751, hrt := by decide, hc1 := Block76288.hc1972329, hpExp := Block76288.hpExp972329, ht := by decide },
  { original := ⟨76446, by norm_num⟩, p := 972337, hp := Block76288.hp972337, r := 76175, t := 501026, hrt := by decide, hc1 := Block76288.hc1972337, hpExp := Block76288.hpExp972337, ht := by decide },
  { original := ⟨76447, by norm_num⟩, p := 972347, hp := Block76288.hp972347, r := 270454, t := 17939, hrt := by decide, hc1 := Block76288.hc1972347, hpExp := Block76288.hpExp972347, ht := by decide },
  { original := ⟨76448, by norm_num⟩, p := 972353, hp := Block76288.hp972353, r := 337636, t := 191748, hrt := by decide, hc1 := Block76288.hc1972353, hpExp := Block76288.hpExp972353, ht := by decide },
  { original := ⟨76449, by norm_num⟩, p := 972373, hp := Block76288.hp972373, r := 603500, t := 552640, hrt := by decide, hc1 := Block76288.hc1972373, hpExp := Block76288.hpExp972373, ht := by decide },
  { original := ⟨76450, by norm_num⟩, p := 972403, hp := Block76288.hp972403, r := 389101, t := 322540, hrt := by decide, hc1 := Block76288.hc1972403, hpExp := Block76288.hpExp972403, ht := by decide },
  { original := ⟨76451, by norm_num⟩, p := 972407, hp := Block76288.hp972407, r := 308554, t := 571976, hrt := by decide, hc1 := Block76288.hc1972407, hpExp := Block76288.hpExp972407, ht := by decide },
  { original := ⟨76452, by norm_num⟩, p := 972407, hp := Block76288.hp972407, r := 393949, t := 930745, hrt := by decide, hc1 := Block76288.hc1972407, hpExp := Block76288.hpExp972407, ht := by decide },
  { original := ⟨76453, by norm_num⟩, p := 972407, hp := Block76288.hp972407, r := 614097, t := 442093, hrt := by decide, hc1 := Block76288.hc1972407, hpExp := Block76288.hpExp972407, ht := by decide },
  { original := ⟨76454, by norm_num⟩, p := 972409, hp := Block76288.hp972409, r := 190905, t := 409029, hrt := by decide, hc1 := Block76288.hc1972409, hpExp := Block76288.hpExp972409, ht := by decide },
  { original := ⟨76455, by norm_num⟩, p := 972409, hp := Block76288.hp972409, r := 207073, t := 455723, hrt := by decide, hc1 := Block76288.hc1972409, hpExp := Block76288.hpExp972409, ht := by decide },
  { original := ⟨76456, by norm_num⟩, p := 972409, hp := Block76288.hp972409, r := 254196, t := 107657, hrt := by decide, hc1 := Block76288.hc1972409, hpExp := Block76288.hpExp972409, ht := by decide },
  { original := ⟨76457, by norm_num⟩, p := 972427, hp := Block76288.hp972427, r := 764724, t := 412417, hrt := by decide, hc1 := Block76288.hc1972427, hpExp := Block76288.hpExp972427, ht := by decide },
  { original := ⟨76458, by norm_num⟩, p := 972431, hp := Block76288.hp972431, r := 622670, t := 488429, hrt := by decide, hc1 := Block76288.hc1972431, hpExp := Block76288.hpExp972431, ht := by decide },
  { original := ⟨76459, by norm_num⟩, p := 972443, hp := Block76288.hp972443, r := 232011, t := 588149, hrt := by decide, hc1 := Block76288.hc1972443, hpExp := Block76288.hpExp972443, ht := by decide },
  { original := ⟨76460, by norm_num⟩, p := 972473, hp := Block76288.hp972473, r := 295333, t := 768202, hrt := by decide, hc1 := Block76288.hc1972473, hpExp := Block76288.hpExp972473, ht := by decide },
  { original := ⟨76461, by norm_num⟩, p := 972481, hp := Block76288.hp972481, r := 200852, t := 546389, hrt := by decide, hc1 := Block76288.hc1972481, hpExp := Block76288.hpExp972481, ht := by decide },
  { original := ⟨76462, by norm_num⟩, p := 972533, hp := Block76288.hp972533, r := 175493, t := 955698, hrt := by decide, hc1 := Block76288.hc1972533, hpExp := Block76288.hpExp972533, ht := by decide },
  { original := ⟨76463, by norm_num⟩, p := 972577, hp := Block76288.hp972577, r := 271346, t := 720719, hrt := by decide, hc1 := Block76288.hc1972577, hpExp := Block76288.hpExp972577, ht := by decide },
  { original := ⟨76464, by norm_num⟩, p := 972577, hp := Block76288.hp972577, r := 394136, t := 466853, hrt := by decide, hc1 := Block76288.hc1972577, hpExp := Block76288.hpExp972577, ht := by decide },
  { original := ⟨76465, by norm_num⟩, p := 972577, hp := Block76288.hp972577, r := 609943, t := 757582, hrt := by decide, hc1 := Block76288.hc1972577, hpExp := Block76288.hpExp972577, ht := by decide },
  { original := ⟨76466, by norm_num⟩, p := 972581, hp := Block76288.hp972581, r := 43849, t := 658690, hrt := by decide, hc1 := Block76288.hc1972581, hpExp := Block76288.hpExp972581, ht := by decide },
  { original := ⟨76467, by norm_num⟩, p := 972581, hp := Block76288.hp972581, r := 149115, t := 483081, hrt := by decide, hc1 := Block76288.hc1972581, hpExp := Block76288.hpExp972581, ht := by decide },
  { original := ⟨76468, by norm_num⟩, p := 972581, hp := Block76288.hp972581, r := 266908, t := 803391, hrt := by decide, hc1 := Block76288.hc1972581, hpExp := Block76288.hpExp972581, ht := by decide },
  { original := ⟨76469, by norm_num⟩, p := 972599, hp := Block76288.hp972599, r := 952412, t := 590981, hrt := by decide, hc1 := Block76288.hc1972599, hpExp := Block76288.hpExp972599, ht := by decide },
  { original := ⟨76470, by norm_num⟩, p := 972613, hp := Block76288.hp972613, r := 525731, t := 605000, hrt := by decide, hc1 := Block76288.hc1972613, hpExp := Block76288.hpExp972613, ht := by decide },
  { original := ⟨76471, by norm_num⟩, p := 972623, hp := Block76288.hp972623, r := 154682, t := 856267, hrt := by decide, hc1 := Block76288.hc1972623, hpExp := Block76288.hpExp972623, ht := by decide },
  { original := ⟨76472, by norm_num⟩, p := 972623, hp := Block76288.hp972623, r := 362063, t := 407172, hrt := by decide, hc1 := Block76288.hc1972623, hpExp := Block76288.hpExp972623, ht := by decide },
  { original := ⟨76473, by norm_num⟩, p := 972623, hp := Block76288.hp972623, r := 537494, t := 681807, hrt := by decide, hc1 := Block76288.hc1972623, hpExp := Block76288.hpExp972623, ht := by decide },
  { original := ⟨76474, by norm_num⟩, p := 972637, hp := Block76288.hp972637, r := 4240, t := 504840, hrt := by decide, hc1 := Block76288.hc1972637, hpExp := Block76288.hpExp972637, ht := by decide },
  { original := ⟨76475, by norm_num⟩, p := 972649, hp := Block76288.hp972649, r := 490054, t := 70949, hrt := by decide, hc1 := Block76288.hc1972649, hpExp := Block76288.hpExp972649, ht := by decide },
  { original := ⟨76476, by norm_num⟩, p := 972649, hp := Block76288.hp972649, r := 721377, t := 434519, hrt := by decide, hc1 := Block76288.hc1972649, hpExp := Block76288.hpExp972649, ht := by decide },
  { original := ⟨76477, by norm_num⟩, p := 972649, hp := Block76288.hp972649, r := 939235, t := 467181, hrt := by decide, hc1 := Block76288.hc1972649, hpExp := Block76288.hpExp972649, ht := by decide },
  { original := ⟨76478, by norm_num⟩, p := 972683, hp := Block76288.hp972683, r := 893633, t := 832362, hrt := by decide, hc1 := Block76288.hc1972683, hpExp := Block76288.hpExp972683, ht := by decide },
  { original := ⟨76479, by norm_num⟩, p := 972701, hp := Block76288.hp972701, r := 826557, t := 661197, hrt := by decide, hc1 := Block76288.hc1972701, hpExp := Block76288.hpExp972701, ht := by decide },
  { original := ⟨76480, by norm_num⟩, p := 972787, hp := Block76288.hp972787, r := 852976, t := 855748, hrt := by decide, hc1 := Block76288.hc1972787, hpExp := Block76288.hpExp972787, ht := by decide },
  { original := ⟨76481, by norm_num⟩, p := 972793, hp := Block76288.hp972793, r := 862946, t := 688101, hrt := by decide, hc1 := Block76288.hc1972793, hpExp := Block76288.hpExp972793, ht := by decide },
  { original := ⟨76482, by norm_num⟩, p := 972799, hp := Block76288.hp972799, r := 57139, t := 70518, hrt := by decide, hc1 := Block76288.hc1972799, hpExp := Block76288.hpExp972799, ht := by decide },
  { original := ⟨76483, by norm_num⟩, p := 972823, hp := Block76288.hp972823, r := 339264, t := 132227, hrt := by decide, hc1 := Block76288.hc1972823, hpExp := Block76288.hpExp972823, ht := by decide },
  { original := ⟨76484, by norm_num⟩, p := 972827, hp := Block76288.hp972827, r := 411637, t := 950443, hrt := by decide, hc1 := Block76288.hc1972827, hpExp := Block76288.hpExp972827, ht := by decide },
  { original := ⟨76485, by norm_num⟩, p := 972827, hp := Block76288.hp972827, r := 519427, t := 730613, hrt := by decide, hc1 := Block76288.hc1972827, hpExp := Block76288.hpExp972827, ht := by decide },
  { original := ⟨76486, by norm_num⟩, p := 972827, hp := Block76288.hp972827, r := 886178, t := 264598, hrt := by decide, hc1 := Block76288.hc1972827, hpExp := Block76288.hpExp972827, ht := by decide },
  { original := ⟨76487, by norm_num⟩, p := 972887, hp := Block76288.hp972887, r := 94667, t := 245116, hrt := by decide, hc1 := Block76288.hc1972887, hpExp := Block76288.hpExp972887, ht := by decide },
  { original := ⟨76488, by norm_num⟩, p := 972899, hp := Block76288.hp972899, r := 73588, t := 113613, hrt := by decide, hc1 := Block76288.hc1972899, hpExp := Block76288.hpExp972899, ht := by decide },
  { original := ⟨76489, by norm_num⟩, p := 972899, hp := Block76288.hp972899, r := 144652, t := 78585, hrt := by decide, hc1 := Block76288.hc1972899, hpExp := Block76288.hpExp972899, ht := by decide },
  { original := ⟨76490, by norm_num⟩, p := 972899, hp := Block76288.hp972899, r := 225059, t := 780701, hrt := by decide, hc1 := Block76288.hc1972899, hpExp := Block76288.hpExp972899, ht := by decide },
  { original := ⟨76491, by norm_num⟩, p := 972901, hp := Block76288.hp972901, r := 132676, t := 58356, hrt := by decide, hc1 := Block76288.hc1972901, hpExp := Block76288.hpExp972901, ht := by decide },
  { original := ⟨76492, by norm_num⟩, p := 972941, hp := Block76288.hp972941, r := 328211, t := 952159, hrt := by decide, hc1 := Block76288.hc1972941, hpExp := Block76288.hpExp972941, ht := by decide },
  { original := ⟨76493, by norm_num⟩, p := 972967, hp := Block76288.hp972967, r := 954635, t := 649721, hrt := by decide, hc1 := Block76288.hc1972967, hpExp := Block76288.hpExp972967, ht := by decide },
  { original := ⟨76494, by norm_num⟩, p := 972977, hp := Block76288.hp972977, r := 271391, t := 354056, hrt := by decide, hc1 := Block76288.hc1972977, hpExp := Block76288.hpExp972977, ht := by decide },
  { original := ⟨76495, by norm_num⟩, p := 972991, hp := Block76288.hp972991, r := 95420, t := 144334, hrt := by decide, hc1 := Block76288.hc1972991, hpExp := Block76288.hpExp972991, ht := by decide },
  { original := ⟨76496, by norm_num⟩, p := 972991, hp := Block76288.hp972991, r := 166705, t := 765362, hrt := by decide, hc1 := Block76288.hc1972991, hpExp := Block76288.hpExp972991, ht := by decide },
  { original := ⟨76497, by norm_num⟩, p := 972991, hp := Block76288.hp972991, r := 573320, t := 63295, hrt := by decide, hc1 := Block76288.hc1972991, hpExp := Block76288.hpExp972991, ht := by decide },
  { original := ⟨76498, by norm_num⟩, p := 973031, hp := Block76288.hp973031, r := 500047, t := 2075, hrt := by decide, hc1 := Block76288.hc1973031, hpExp := Block76288.hpExp973031, ht := by decide },
  { original := ⟨76499, by norm_num⟩, p := 973033, hp := Block76288.hp973033, r := 79420, t := 506614, hrt := by decide, hc1 := Block76288.hc1973033, hpExp := Block76288.hpExp973033, ht := by decide },
  { original := ⟨76500, by norm_num⟩, p := 973033, hp := Block76288.hp973033, r := 261334, t := 157594, hrt := by decide, hc1 := Block76288.hc1973033, hpExp := Block76288.hpExp973033, ht := by decide },
  { original := ⟨76501, by norm_num⟩, p := 973033, hp := Block76288.hp973033, r := 596731, t := 308825, hrt := by decide, hc1 := Block76288.hc1973033, hpExp := Block76288.hpExp973033, ht := by decide },
  { original := ⟨76502, by norm_num⟩, p := 973057, hp := Block76288.hp973057, r := 593462, t := 191387, hrt := by decide, hc1 := Block76288.hc1973057, hpExp := Block76288.hpExp973057, ht := by decide },
  { original := ⟨76503, by norm_num⟩, p := 973057, hp := Block76288.hp973057, r := 594251, t := 505385, hrt := by decide, hc1 := Block76288.hc1973057, hpExp := Block76288.hpExp973057, ht := by decide },
  { original := ⟨76504, by norm_num⟩, p := 973057, hp := Block76288.hp973057, r := 632759, t := 276285, hrt := by decide, hc1 := Block76288.hc1973057, hpExp := Block76288.hpExp973057, ht := by decide },
  { original := ⟨76505, by norm_num⟩, p := 973067, hp := Block76288.hp973067, r := 756733, t := 270097, hrt := by decide, hc1 := Block76288.hc1973067, hpExp := Block76288.hpExp973067, ht := by decide },
  { original := ⟨76506, by norm_num⟩, p := 973067, hp := Block76288.hp973067, r := 945800, t := 874820, hrt := by decide, hc1 := Block76288.hc1973067, hpExp := Block76288.hpExp973067, ht := by decide },
  { original := ⟨76507, by norm_num⟩, p := 973067, hp := Block76288.hp973067, r := 964044, t := 801217, hrt := by decide, hc1 := Block76288.hc1973067, hpExp := Block76288.hpExp973067, ht := by decide },
  { original := ⟨76508, by norm_num⟩, p := 973069, hp := Block76288.hp973069, r := 395888, t := 658669, hrt := by decide, hc1 := Block76288.hc1973069, hpExp := Block76288.hpExp973069, ht := by decide },
  { original := ⟨76509, by norm_num⟩, p := 973069, hp := Block76288.hp973069, r := 603100, t := 925079, hrt := by decide, hc1 := Block76288.hc1973069, hpExp := Block76288.hpExp973069, ht := by decide },
  { original := ⟨76510, by norm_num⟩, p := 973069, hp := Block76288.hp973069, r := 723411, t := 362390, hrt := by decide, hc1 := Block76288.hc1973069, hpExp := Block76288.hpExp973069, ht := by decide },
  { original := ⟨76511, by norm_num⟩, p := 973073, hp := Block76288.hp973073, r := 431672, t := 235950, hrt := by decide, hc1 := Block76288.hc1973073, hpExp := Block76288.hpExp973073, ht := by decide },
  { original := ⟨76512, by norm_num⟩, p := 973099, hp := Block76288.hp973099, r := 408011, t := 453410, hrt := by decide, hc1 := Block76288.hc1973099, hpExp := Block76288.hpExp973099, ht := by decide },
  { original := ⟨76513, by norm_num⟩, p := 973129, hp := Block76288.hp973129, r := 806601, t := 393145, hrt := by decide, hc1 := Block76288.hc1973129, hpExp := Block76288.hpExp973129, ht := by decide },
  { original := ⟨76514, by norm_num⟩, p := 973151, hp := Block76288.hp973151, r := 315009, t := 563274, hrt := by decide, hc1 := Block76288.hc1973151, hpExp := Block76288.hpExp973151, ht := by decide },
  { original := ⟨76515, by norm_num⟩, p := 973169, hp := Block76288.hp973169, r := 25157, t := 670214, hrt := by decide, hc1 := Block76288.hc1973169, hpExp := Block76288.hpExp973169, ht := by decide },
  { original := ⟨76516, by norm_num⟩, p := 973253, hp := Block76288.hp973253, r := 48205, t := 900480, hrt := by decide, hc1 := Block76288.hc1973253, hpExp := Block76288.hpExp973253, ht := by decide },
  { original := ⟨76517, by norm_num⟩, p := 973277, hp := Block76288.hp973277, r := 498166, t := 716894, hrt := by decide, hc1 := Block76288.hc1973277, hpExp := Block76288.hpExp973277, ht := by decide },
  { original := ⟨76518, by norm_num⟩, p := 973279, hp := Block76288.hp973279, r := 453440, t := 782465, hrt := by decide, hc1 := Block76288.hc1973279, hpExp := Block76288.hpExp973279, ht := by decide },
  { original := ⟨76519, by norm_num⟩, p := 973283, hp := Block76288.hp973283, r := 528616, t := 663803, hrt := by decide, hc1 := Block76288.hc1973283, hpExp := Block76288.hpExp973283, ht := by decide },
  { original := ⟨76520, by norm_num⟩, p := 973321, hp := Block76288.hp973321, r := 690705, t := 869598, hrt := by decide, hc1 := Block76288.hc1973321, hpExp := Block76288.hpExp973321, ht := by decide },
  { original := ⟨76521, by norm_num⟩, p := 973331, hp := Block76288.hp973331, r := 698030, t := 647885, hrt := by decide, hc1 := Block76288.hc1973331, hpExp := Block76288.hpExp973331, ht := by decide },
  { original := ⟨76522, by norm_num⟩, p := 973373, hp := Block76288.hp973373, r := 120440, t := 885208, hrt := by decide, hc1 := Block76288.hc1973373, hpExp := Block76288.hpExp973373, ht := by decide },
  { original := ⟨76523, by norm_num⟩, p := 973397, hp := Block76288.hp973397, r := 694741, t := 548646, hrt := by decide, hc1 := Block76288.hc1973397, hpExp := Block76288.hpExp973397, ht := by decide },
  { original := ⟨76524, by norm_num⟩, p := 973409, hp := Block76288.hp973409, r := 300536, t := 952230, hrt := by decide, hc1 := Block76288.hc1973409, hpExp := Block76288.hpExp973409, ht := by decide },
  { original := ⟨76525, by norm_num⟩, p := 973411, hp := Block76288.hp973411, r := 52037, t := 856199, hrt := by decide, hc1 := Block76288.hc1973411, hpExp := Block76288.hpExp973411, ht := by decide },
  { original := ⟨76526, by norm_num⟩, p := 973421, hp := Block76288.hp973421, r := 560143, t := 387869, hrt := by decide, hc1 := Block76288.hc1973421, hpExp := Block76288.hpExp973421, ht := by decide },
  { original := ⟨76527, by norm_num⟩, p := 973439, hp := Block76288.hp973439, r := 114571, t := 657216, hrt := by decide, hc1 := Block76288.hc1973439, hpExp := Block76288.hpExp973439, ht := by decide },
  { original := ⟨76528, by norm_num⟩, p := 973439, hp := Block76288.hp973439, r := 164763, t := 53074, hrt := by decide, hc1 := Block76288.hc1973439, hpExp := Block76288.hpExp973439, ht := by decide },
  { original := ⟨76529, by norm_num⟩, p := 973439, hp := Block76288.hp973439, r := 746337, t := 263149, hrt := by decide, hc1 := Block76288.hc1973439, hpExp := Block76288.hpExp973439, ht := by decide },
  { original := ⟨76530, by norm_num⟩, p := 973459, hp := Block76288.hp973459, r := 198380, t := 194186, hrt := by decide, hc1 := Block76288.hc1973459, hpExp := Block76288.hpExp973459, ht := by decide },
  { original := ⟨76531, by norm_num⟩, p := 973459, hp := Block76288.hp973459, r := 523643, t := 648092, hrt := by decide, hc1 := Block76288.hc1973459, hpExp := Block76288.hpExp973459, ht := by decide },
  { original := ⟨76532, by norm_num⟩, p := 973459, hp := Block76288.hp973459, r := 691432, t := 131181, hrt := by decide, hc1 := Block76288.hc1973459, hpExp := Block76288.hpExp973459, ht := by decide },
  { original := ⟨76533, by norm_num⟩, p := 973487, hp := Block76288.hp973487, r := 25698, t := 456459, hrt := by decide, hc1 := Block76288.hc1973487, hpExp := Block76288.hpExp973487, ht := by decide },
  { original := ⟨76534, by norm_num⟩, p := 973523, hp := Block76288.hp973523, r := 707995, t := 22773, hrt := by decide, hc1 := Block76288.hc1973523, hpExp := Block76288.hpExp973523, ht := by decide },
  { original := ⟨76535, by norm_num⟩, p := 973529, hp := Block76288.hp973529, r := 26692, t := 807481, hrt := by decide, hc1 := Block76288.hc1973529, hpExp := Block76288.hpExp973529, ht := by decide },
  { original := ⟨76536, by norm_num⟩, p := 973529, hp := Block76288.hp973529, r := 295189, t := 967991, hrt := by decide, hc1 := Block76288.hc1973529, hpExp := Block76288.hpExp973529, ht := by decide },
  { original := ⟨76537, by norm_num⟩, p := 973529, hp := Block76288.hp973529, r := 553679, t := 171586, hrt := by decide, hc1 := Block76288.hc1973529, hpExp := Block76288.hpExp973529, ht := by decide },
  { original := ⟨76538, by norm_num⟩, p := 973537, hp := Block76288.hp973537, r := 510466, t := 388364, hrt := by decide, hc1 := Block76288.hc1973537, hpExp := Block76288.hpExp973537, ht := by decide },
  { original := ⟨76539, by norm_num⟩, p := 973537, hp := Block76288.hp973537, r := 716510, t := 741465, hrt := by decide, hc1 := Block76288.hc1973537, hpExp := Block76288.hpExp973537, ht := by decide },
  { original := ⟨76540, by norm_num⟩, p := 973537, hp := Block76288.hp973537, r := 959983, t := 817245, hrt := by decide, hc1 := Block76288.hc1973537, hpExp := Block76288.hpExp973537, ht := by decide },
  { original := ⟨76541, by norm_num⟩, p := 973547, hp := Block76288.hp973547, r := 657400, t := 727676, hrt := by decide, hc1 := Block76288.hc1973547, hpExp := Block76288.hpExp973547, ht := by decide },
  { original := ⟨76542, by norm_num⟩, p := 973561, hp := Block76288.hp973561, r := 182215, t := 664330, hrt := by decide, hc1 := Block76288.hc1973561, hpExp := Block76288.hpExp973561, ht := by decide },
  { original := ⟨76543, by norm_num⟩, p := 973591, hp := Block76288.hp973591, r := 77639, t := 91165, hrt := by decide, hc1 := Block76288.hc1973591, hpExp := Block76288.hpExp973591, ht := by decide },
  { original := ⟨76544, by norm_num⟩, p := 973597, hp := Block76288.hp973597, r := 530849, t := 892164, hrt := by decide, hc1 := Block76288.hc1973597, hpExp := Block76288.hpExp973597, ht := by decide },
  { original := ⟨76545, by norm_num⟩, p := 973657, hp := Block76288.hp973657, r := 206549, t := 715960, hrt := by decide, hc1 := Block76288.hc1973657, hpExp := Block76288.hpExp973657, ht := by decide },
  { original := ⟨76546, by norm_num⟩, p := 973657, hp := Block76288.hp973657, r := 438501, t := 374349, hrt := by decide, hc1 := Block76288.hc1973657, hpExp := Block76288.hpExp973657, ht := by decide },
  { original := ⟨76547, by norm_num⟩, p := 973657, hp := Block76288.hp973657, r := 826130, t := 857005, hrt := by decide, hc1 := Block76288.hc1973657, hpExp := Block76288.hpExp973657, ht := by decide },
  { original := ⟨76548, by norm_num⟩, p := 973669, hp := Block76288.hp973669, r := 447703, t := 597002, hrt := by decide, hc1 := Block76288.hc1973669, hpExp := Block76288.hpExp973669, ht := by decide },
  { original := ⟨76549, by norm_num⟩, p := 973681, hp := Block76288.hp973681, r := 115641, t := 55263, hrt := by decide, hc1 := Block76288.hc1973681, hpExp := Block76288.hpExp973681, ht := by decide },
  { original := ⟨76550, by norm_num⟩, p := 973727, hp := Block76288.hp973727, r := 552268, t := 235122, hrt := by decide, hc1 := Block76288.hc1973727, hpExp := Block76288.hpExp973727, ht := by decide },
  { original := ⟨76551, by norm_num⟩, p := 973727, hp := Block76288.hp973727, r := 557551, t := 455187, hrt := by decide, hc1 := Block76288.hc1973727, hpExp := Block76288.hpExp973727, ht := by decide },
  { original := ⟨76552, by norm_num⟩, p := 973727, hp := Block76288.hp973727, r := 928383, t := 283418, hrt := by decide, hc1 := Block76288.hc1973727, hpExp := Block76288.hpExp973727, ht := by decide },
  { original := ⟨76553, by norm_num⟩, p := 973757, hp := Block76288.hp973757, r := 412435, t := 95089, hrt := by decide, hc1 := Block76288.hc1973757, hpExp := Block76288.hpExp973757, ht := by decide },
  { original := ⟨76554, by norm_num⟩, p := 973757, hp := Block76288.hp973757, r := 457005, t := 99364, hrt := by decide, hc1 := Block76288.hc1973757, hpExp := Block76288.hpExp973757, ht := by decide },
  { original := ⟨76555, by norm_num⟩, p := 973757, hp := Block76288.hp973757, r := 547354, t := 779304, hrt := by decide, hc1 := Block76288.hc1973757, hpExp := Block76288.hpExp973757, ht := by decide },
  { original := ⟨76556, by norm_num⟩, p := 973781, hp := Block76288.hp973781, r := 799947, t := 546498, hrt := by decide, hc1 := Block76288.hc1973781, hpExp := Block76288.hpExp973781, ht := by decide },
  { original := ⟨76557, by norm_num⟩, p := 973789, hp := Block76288.hp973789, r := 970951, t := 101789, hrt := by decide, hc1 := Block76288.hc1973789, hpExp := Block76288.hpExp973789, ht := by decide },
  { original := ⟨76558, by norm_num⟩, p := 973801, hp := Block76288.hp973801, r := 85832, t := 275552, hrt := by decide, hc1 := Block76288.hc1973801, hpExp := Block76288.hpExp973801, ht := by decide },
  { original := ⟨76559, by norm_num⟩, p := 973837, hp := Block76288.hp973837, r := 701220, t := 248556, hrt := by decide, hc1 := Block76288.hc1973837, hpExp := Block76288.hpExp973837, ht := by decide },
  { original := ⟨76560, by norm_num⟩, p := 973837, hp := Block76288.hp973837, r := 839215, t := 908440, hrt := by decide, hc1 := Block76288.hc1973837, hpExp := Block76288.hpExp973837, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime76288 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert76288 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert76288_original : CertSeq 76288 cert76288 := by intro i; fin_cases i <;> rfl

theorem cert76288_rawRoot (i : Fin 256) : rawEval (cert76288 i).p (cert76288 i).r = 0 := by
  exact cert_rawRoot (cert76288 i)

@[simp] theorem prime76288_absNorm (i : Fin 256) :
    (prime76288 i).asIdeal.absNorm = (cert76288 i).p := by
  simp [prime76288]

@[simp] theorem prime76288_inertiaDeg (i : Fin 256) :
    (prime76288 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime76288]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert76288_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert76288_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime76288_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime76288_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
