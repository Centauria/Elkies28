import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block86272
theorem hp1108489 : Nat.Prime 1108489 := by norm_num
theorem hc11108489 : (K28Cubic.c1 : ZMod 1108489) ≠ 0 := by decide
theorem hpExp1108489 : ¬ 1108489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108507 : Nat.Prime 1108507 := by norm_num
theorem hc11108507 : (K28Cubic.c1 : ZMod 1108507) ≠ 0 := by decide
theorem hpExp1108507 : ¬ 1108507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108537 : Nat.Prime 1108537 := by norm_num
theorem hc11108537 : (K28Cubic.c1 : ZMod 1108537) ≠ 0 := by decide
theorem hpExp1108537 : ¬ 1108537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108543 : Nat.Prime 1108543 := by norm_num
theorem hc11108543 : (K28Cubic.c1 : ZMod 1108543) ≠ 0 := by decide
theorem hpExp1108543 : ¬ 1108543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108561 : Nat.Prime 1108561 := by norm_num
theorem hc11108561 : (K28Cubic.c1 : ZMod 1108561) ≠ 0 := by decide
theorem hpExp1108561 : ¬ 1108561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108579 : Nat.Prime 1108579 := by norm_num
theorem hc11108579 : (K28Cubic.c1 : ZMod 1108579) ≠ 0 := by decide
theorem hpExp1108579 : ¬ 1108579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108603 : Nat.Prime 1108603 := by norm_num
theorem hc11108603 : (K28Cubic.c1 : ZMod 1108603) ≠ 0 := by decide
theorem hpExp1108603 : ¬ 1108603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108609 : Nat.Prime 1108609 := by norm_num
theorem hc11108609 : (K28Cubic.c1 : ZMod 1108609) ≠ 0 := by decide
theorem hpExp1108609 : ¬ 1108609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108619 : Nat.Prime 1108619 := by norm_num
theorem hc11108619 : (K28Cubic.c1 : ZMod 1108619) ≠ 0 := by decide
theorem hpExp1108619 : ¬ 1108619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108633 : Nat.Prime 1108633 := by norm_num
theorem hc11108633 : (K28Cubic.c1 : ZMod 1108633) ≠ 0 := by decide
theorem hpExp1108633 : ¬ 1108633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108693 : Nat.Prime 1108693 := by norm_num
theorem hc11108693 : (K28Cubic.c1 : ZMod 1108693) ≠ 0 := by decide
theorem hpExp1108693 : ¬ 1108693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108717 : Nat.Prime 1108717 := by norm_num
theorem hc11108717 : (K28Cubic.c1 : ZMod 1108717) ≠ 0 := by decide
theorem hpExp1108717 : ¬ 1108717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108729 : Nat.Prime 1108729 := by norm_num
theorem hc11108729 : (K28Cubic.c1 : ZMod 1108729) ≠ 0 := by decide
theorem hpExp1108729 : ¬ 1108729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108739 : Nat.Prime 1108739 := by norm_num
theorem hc11108739 : (K28Cubic.c1 : ZMod 1108739) ≠ 0 := by decide
theorem hpExp1108739 : ¬ 1108739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108753 : Nat.Prime 1108753 := by norm_num
theorem hc11108753 : (K28Cubic.c1 : ZMod 1108753) ≠ 0 := by decide
theorem hpExp1108753 : ¬ 1108753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108759 : Nat.Prime 1108759 := by norm_num
theorem hc11108759 : (K28Cubic.c1 : ZMod 1108759) ≠ 0 := by decide
theorem hpExp1108759 : ¬ 1108759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108771 : Nat.Prime 1108771 := by norm_num
theorem hc11108771 : (K28Cubic.c1 : ZMod 1108771) ≠ 0 := by decide
theorem hpExp1108771 : ¬ 1108771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108781 : Nat.Prime 1108781 := by norm_num
theorem hc11108781 : (K28Cubic.c1 : ZMod 1108781) ≠ 0 := by decide
theorem hpExp1108781 : ¬ 1108781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108801 : Nat.Prime 1108801 := by norm_num
theorem hc11108801 : (K28Cubic.c1 : ZMod 1108801) ≠ 0 := by decide
theorem hpExp1108801 : ¬ 1108801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108817 : Nat.Prime 1108817 := by norm_num
theorem hc11108817 : (K28Cubic.c1 : ZMod 1108817) ≠ 0 := by decide
theorem hpExp1108817 : ¬ 1108817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108823 : Nat.Prime 1108823 := by norm_num
theorem hc11108823 : (K28Cubic.c1 : ZMod 1108823) ≠ 0 := by decide
theorem hpExp1108823 : ¬ 1108823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108903 : Nat.Prime 1108903 := by norm_num
theorem hc11108903 : (K28Cubic.c1 : ZMod 1108903) ≠ 0 := by decide
theorem hpExp1108903 : ¬ 1108903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108909 : Nat.Prime 1108909 := by norm_num
theorem hc11108909 : (K28Cubic.c1 : ZMod 1108909) ≠ 0 := by decide
theorem hpExp1108909 : ¬ 1108909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108967 : Nat.Prime 1108967 := by norm_num
theorem hc11108967 : (K28Cubic.c1 : ZMod 1108967) ≠ 0 := by decide
theorem hpExp1108967 : ¬ 1108967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108993 : Nat.Prime 1108993 := by norm_num
theorem hc11108993 : (K28Cubic.c1 : ZMod 1108993) ≠ 0 := by decide
theorem hpExp1108993 : ¬ 1108993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108997 : Nat.Prime 1108997 := by norm_num
theorem hc11108997 : (K28Cubic.c1 : ZMod 1108997) ≠ 0 := by decide
theorem hpExp1108997 : ¬ 1108997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1108999 : Nat.Prime 1108999 := by norm_num
theorem hc11108999 : (K28Cubic.c1 : ZMod 1108999) ≠ 0 := by decide
theorem hpExp1108999 : ¬ 1108999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1108999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109033 : Nat.Prime 1109033 := by norm_num
theorem hc11109033 : (K28Cubic.c1 : ZMod 1109033) ≠ 0 := by decide
theorem hpExp1109033 : ¬ 1109033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109113 : Nat.Prime 1109113 := by norm_num
theorem hc11109113 : (K28Cubic.c1 : ZMod 1109113) ≠ 0 := by decide
theorem hpExp1109113 : ¬ 1109113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109117 : Nat.Prime 1109117 := by norm_num
theorem hc11109117 : (K28Cubic.c1 : ZMod 1109117) ≠ 0 := by decide
theorem hpExp1109117 : ¬ 1109117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109161 : Nat.Prime 1109161 := by norm_num
theorem hc11109161 : (K28Cubic.c1 : ZMod 1109161) ≠ 0 := by decide
theorem hpExp1109161 : ¬ 1109161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109167 : Nat.Prime 1109167 := by norm_num
theorem hc11109167 : (K28Cubic.c1 : ZMod 1109167) ≠ 0 := by decide
theorem hpExp1109167 : ¬ 1109167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109197 : Nat.Prime 1109197 := by norm_num
theorem hc11109197 : (K28Cubic.c1 : ZMod 1109197) ≠ 0 := by decide
theorem hpExp1109197 : ¬ 1109197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109219 : Nat.Prime 1109219 := by norm_num
theorem hc11109219 : (K28Cubic.c1 : ZMod 1109219) ≠ 0 := by decide
theorem hpExp1109219 : ¬ 1109219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109231 : Nat.Prime 1109231 := by norm_num
theorem hc11109231 : (K28Cubic.c1 : ZMod 1109231) ≠ 0 := by decide
theorem hpExp1109231 : ¬ 1109231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109243 : Nat.Prime 1109243 := by norm_num
theorem hc11109243 : (K28Cubic.c1 : ZMod 1109243) ≠ 0 := by decide
theorem hpExp1109243 : ¬ 1109243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109249 : Nat.Prime 1109249 := by norm_num
theorem hc11109249 : (K28Cubic.c1 : ZMod 1109249) ≠ 0 := by decide
theorem hpExp1109249 : ¬ 1109249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109257 : Nat.Prime 1109257 := by norm_num
theorem hc11109257 : (K28Cubic.c1 : ZMod 1109257) ≠ 0 := by decide
theorem hpExp1109257 : ¬ 1109257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109281 : Nat.Prime 1109281 := by norm_num
theorem hc11109281 : (K28Cubic.c1 : ZMod 1109281) ≠ 0 := by decide
theorem hpExp1109281 : ¬ 1109281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109291 : Nat.Prime 1109291 := by norm_num
theorem hc11109291 : (K28Cubic.c1 : ZMod 1109291) ≠ 0 := by decide
theorem hpExp1109291 : ¬ 1109291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109327 : Nat.Prime 1109327 := by norm_num
theorem hc11109327 : (K28Cubic.c1 : ZMod 1109327) ≠ 0 := by decide
theorem hpExp1109327 : ¬ 1109327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109347 : Nat.Prime 1109347 := by norm_num
theorem hc11109347 : (K28Cubic.c1 : ZMod 1109347) ≠ 0 := by decide
theorem hpExp1109347 : ¬ 1109347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109363 : Nat.Prime 1109363 := by norm_num
theorem hc11109363 : (K28Cubic.c1 : ZMod 1109363) ≠ 0 := by decide
theorem hpExp1109363 : ¬ 1109363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109387 : Nat.Prime 1109387 := by norm_num
theorem hc11109387 : (K28Cubic.c1 : ZMod 1109387) ≠ 0 := by decide
theorem hpExp1109387 : ¬ 1109387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109393 : Nat.Prime 1109393 := by norm_num
theorem hc11109393 : (K28Cubic.c1 : ZMod 1109393) ≠ 0 := by decide
theorem hpExp1109393 : ¬ 1109393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109401 : Nat.Prime 1109401 := by norm_num
theorem hc11109401 : (K28Cubic.c1 : ZMod 1109401) ≠ 0 := by decide
theorem hpExp1109401 : ¬ 1109401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109411 : Nat.Prime 1109411 := by norm_num
theorem hc11109411 : (K28Cubic.c1 : ZMod 1109411) ≠ 0 := by decide
theorem hpExp1109411 : ¬ 1109411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109431 : Nat.Prime 1109431 := by norm_num
theorem hc11109431 : (K28Cubic.c1 : ZMod 1109431) ≠ 0 := by decide
theorem hpExp1109431 : ¬ 1109431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109473 : Nat.Prime 1109473 := by norm_num
theorem hc11109473 : (K28Cubic.c1 : ZMod 1109473) ≠ 0 := by decide
theorem hpExp1109473 : ¬ 1109473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109477 : Nat.Prime 1109477 := by norm_num
theorem hc11109477 : (K28Cubic.c1 : ZMod 1109477) ≠ 0 := by decide
theorem hpExp1109477 : ¬ 1109477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109489 : Nat.Prime 1109489 := by norm_num
theorem hc11109489 : (K28Cubic.c1 : ZMod 1109489) ≠ 0 := by decide
theorem hpExp1109489 : ¬ 1109489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109491 : Nat.Prime 1109491 := by norm_num
theorem hc11109491 : (K28Cubic.c1 : ZMod 1109491) ≠ 0 := by decide
theorem hpExp1109491 : ¬ 1109491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109509 : Nat.Prime 1109509 := by norm_num
theorem hc11109509 : (K28Cubic.c1 : ZMod 1109509) ≠ 0 := by decide
theorem hpExp1109509 : ¬ 1109509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109513 : Nat.Prime 1109513 := by norm_num
theorem hc11109513 : (K28Cubic.c1 : ZMod 1109513) ≠ 0 := by decide
theorem hpExp1109513 : ¬ 1109513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109609 : Nat.Prime 1109609 := by norm_num
theorem hc11109609 : (K28Cubic.c1 : ZMod 1109609) ≠ 0 := by decide
theorem hpExp1109609 : ¬ 1109609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109611 : Nat.Prime 1109611 := by norm_num
theorem hc11109611 : (K28Cubic.c1 : ZMod 1109611) ≠ 0 := by decide
theorem hpExp1109611 : ¬ 1109611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109629 : Nat.Prime 1109629 := by norm_num
theorem hc11109629 : (K28Cubic.c1 : ZMod 1109629) ≠ 0 := by decide
theorem hpExp1109629 : ¬ 1109629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109639 : Nat.Prime 1109639 := by norm_num
theorem hc11109639 : (K28Cubic.c1 : ZMod 1109639) ≠ 0 := by decide
theorem hpExp1109639 : ¬ 1109639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109663 : Nat.Prime 1109663 := by norm_num
theorem hc11109663 : (K28Cubic.c1 : ZMod 1109663) ≠ 0 := by decide
theorem hpExp1109663 : ¬ 1109663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109723 : Nat.Prime 1109723 := by norm_num
theorem hc11109723 : (K28Cubic.c1 : ZMod 1109723) ≠ 0 := by decide
theorem hpExp1109723 : ¬ 1109723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109783 : Nat.Prime 1109783 := by norm_num
theorem hc11109783 : (K28Cubic.c1 : ZMod 1109783) ≠ 0 := by decide
theorem hpExp1109783 : ¬ 1109783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109789 : Nat.Prime 1109789 := by norm_num
theorem hc11109789 : (K28Cubic.c1 : ZMod 1109789) ≠ 0 := by decide
theorem hpExp1109789 : ¬ 1109789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109821 : Nat.Prime 1109821 := by norm_num
theorem hc11109821 : (K28Cubic.c1 : ZMod 1109821) ≠ 0 := by decide
theorem hpExp1109821 : ¬ 1109821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109851 : Nat.Prime 1109851 := by norm_num
theorem hc11109851 : (K28Cubic.c1 : ZMod 1109851) ≠ 0 := by decide
theorem hpExp1109851 : ¬ 1109851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109861 : Nat.Prime 1109861 := by norm_num
theorem hc11109861 : (K28Cubic.c1 : ZMod 1109861) ≠ 0 := by decide
theorem hpExp1109861 : ¬ 1109861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109869 : Nat.Prime 1109869 := by norm_num
theorem hc11109869 : (K28Cubic.c1 : ZMod 1109869) ≠ 0 := by decide
theorem hpExp1109869 : ¬ 1109869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109881 : Nat.Prime 1109881 := by norm_num
theorem hc11109881 : (K28Cubic.c1 : ZMod 1109881) ≠ 0 := by decide
theorem hpExp1109881 : ¬ 1109881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109887 : Nat.Prime 1109887 := by norm_num
theorem hc11109887 : (K28Cubic.c1 : ZMod 1109887) ≠ 0 := by decide
theorem hpExp1109887 : ¬ 1109887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109903 : Nat.Prime 1109903 := by norm_num
theorem hc11109903 : (K28Cubic.c1 : ZMod 1109903) ≠ 0 := by decide
theorem hpExp1109903 : ¬ 1109903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1109951 : Nat.Prime 1109951 := by norm_num
theorem hc11109951 : (K28Cubic.c1 : ZMod 1109951) ≠ 0 := by decide
theorem hpExp1109951 : ¬ 1109951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1109951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110007 : Nat.Prime 1110007 := by norm_num
theorem hc11110007 : (K28Cubic.c1 : ZMod 1110007) ≠ 0 := by decide
theorem hpExp1110007 : ¬ 1110007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110013 : Nat.Prime 1110013 := by norm_num
theorem hc11110013 : (K28Cubic.c1 : ZMod 1110013) ≠ 0 := by decide
theorem hpExp1110013 : ¬ 1110013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110023 : Nat.Prime 1110023 := by norm_num
theorem hc11110023 : (K28Cubic.c1 : ZMod 1110023) ≠ 0 := by decide
theorem hpExp1110023 : ¬ 1110023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110041 : Nat.Prime 1110041 := by norm_num
theorem hc11110041 : (K28Cubic.c1 : ZMod 1110041) ≠ 0 := by decide
theorem hpExp1110041 : ¬ 1110041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110103 : Nat.Prime 1110103 := by norm_num
theorem hc11110103 : (K28Cubic.c1 : ZMod 1110103) ≠ 0 := by decide
theorem hpExp1110103 : ¬ 1110103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110127 : Nat.Prime 1110127 := by norm_num
theorem hc11110127 : (K28Cubic.c1 : ZMod 1110127) ≠ 0 := by decide
theorem hpExp1110127 : ¬ 1110127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110133 : Nat.Prime 1110133 := by norm_num
theorem hc11110133 : (K28Cubic.c1 : ZMod 1110133) ≠ 0 := by decide
theorem hpExp1110133 : ¬ 1110133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110167 : Nat.Prime 1110167 := by norm_num
theorem hc11110167 : (K28Cubic.c1 : ZMod 1110167) ≠ 0 := by decide
theorem hpExp1110167 : ¬ 1110167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110181 : Nat.Prime 1110181 := by norm_num
theorem hc11110181 : (K28Cubic.c1 : ZMod 1110181) ≠ 0 := by decide
theorem hpExp1110181 : ¬ 1110181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110223 : Nat.Prime 1110223 := by norm_num
theorem hc11110223 : (K28Cubic.c1 : ZMod 1110223) ≠ 0 := by decide
theorem hpExp1110223 : ¬ 1110223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110269 : Nat.Prime 1110269 := by norm_num
theorem hc11110269 : (K28Cubic.c1 : ZMod 1110269) ≠ 0 := by decide
theorem hpExp1110269 : ¬ 1110269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110271 : Nat.Prime 1110271 := by norm_num
theorem hc11110271 : (K28Cubic.c1 : ZMod 1110271) ≠ 0 := by decide
theorem hpExp1110271 : ¬ 1110271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110311 : Nat.Prime 1110311 := by norm_num
theorem hc11110311 : (K28Cubic.c1 : ZMod 1110311) ≠ 0 := by decide
theorem hpExp1110311 : ¬ 1110311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110313 : Nat.Prime 1110313 := by norm_num
theorem hc11110313 : (K28Cubic.c1 : ZMod 1110313) ≠ 0 := by decide
theorem hpExp1110313 : ¬ 1110313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110331 : Nat.Prime 1110331 := by norm_num
theorem hc11110331 : (K28Cubic.c1 : ZMod 1110331) ≠ 0 := by decide
theorem hpExp1110331 : ¬ 1110331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110349 : Nat.Prime 1110349 := by norm_num
theorem hc11110349 : (K28Cubic.c1 : ZMod 1110349) ≠ 0 := by decide
theorem hpExp1110349 : ¬ 1110349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110353 : Nat.Prime 1110353 := by norm_num
theorem hc11110353 : (K28Cubic.c1 : ZMod 1110353) ≠ 0 := by decide
theorem hpExp1110353 : ¬ 1110353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110367 : Nat.Prime 1110367 := by norm_num
theorem hc11110367 : (K28Cubic.c1 : ZMod 1110367) ≠ 0 := by decide
theorem hpExp1110367 : ¬ 1110367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110397 : Nat.Prime 1110397 := by norm_num
theorem hc11110397 : (K28Cubic.c1 : ZMod 1110397) ≠ 0 := by decide
theorem hpExp1110397 : ¬ 1110397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110401 : Nat.Prime 1110401 := by norm_num
theorem hc11110401 : (K28Cubic.c1 : ZMod 1110401) ≠ 0 := by decide
theorem hpExp1110401 : ¬ 1110401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110427 : Nat.Prime 1110427 := by norm_num
theorem hc11110427 : (K28Cubic.c1 : ZMod 1110427) ≠ 0 := by decide
theorem hpExp1110427 : ¬ 1110427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110433 : Nat.Prime 1110433 := by norm_num
theorem hc11110433 : (K28Cubic.c1 : ZMod 1110433) ≠ 0 := by decide
theorem hpExp1110433 : ¬ 1110433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110467 : Nat.Prime 1110467 := by norm_num
theorem hc11110467 : (K28Cubic.c1 : ZMod 1110467) ≠ 0 := by decide
theorem hpExp1110467 : ¬ 1110467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110517 : Nat.Prime 1110517 := by norm_num
theorem hc11110517 : (K28Cubic.c1 : ZMod 1110517) ≠ 0 := by decide
theorem hpExp1110517 : ¬ 1110517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110521 : Nat.Prime 1110521 := by norm_num
theorem hc11110521 : (K28Cubic.c1 : ZMod 1110521) ≠ 0 := by decide
theorem hpExp1110521 : ¬ 1110521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110523 : Nat.Prime 1110523 := by norm_num
theorem hc11110523 : (K28Cubic.c1 : ZMod 1110523) ≠ 0 := by decide
theorem hpExp1110523 : ¬ 1110523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110533 : Nat.Prime 1110533 := by norm_num
theorem hc11110533 : (K28Cubic.c1 : ZMod 1110533) ≠ 0 := by decide
theorem hpExp1110533 : ¬ 1110533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110541 : Nat.Prime 1110541 := by norm_num
theorem hc11110541 : (K28Cubic.c1 : ZMod 1110541) ≠ 0 := by decide
theorem hpExp1110541 : ¬ 1110541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110547 : Nat.Prime 1110547 := by norm_num
theorem hc11110547 : (K28Cubic.c1 : ZMod 1110547) ≠ 0 := by decide
theorem hpExp1110547 : ¬ 1110547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110583 : Nat.Prime 1110583 := by norm_num
theorem hc11110583 : (K28Cubic.c1 : ZMod 1110583) ≠ 0 := by decide
theorem hpExp1110583 : ¬ 1110583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110589 : Nat.Prime 1110589 := by norm_num
theorem hc11110589 : (K28Cubic.c1 : ZMod 1110589) ≠ 0 := by decide
theorem hpExp1110589 : ¬ 1110589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110611 : Nat.Prime 1110611 := by norm_num
theorem hc11110611 : (K28Cubic.c1 : ZMod 1110611) ≠ 0 := by decide
theorem hpExp1110611 : ¬ 1110611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110617 : Nat.Prime 1110617 := by norm_num
theorem hc11110617 : (K28Cubic.c1 : ZMod 1110617) ≠ 0 := by decide
theorem hpExp1110617 : ¬ 1110617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110679 : Nat.Prime 1110679 := by norm_num
theorem hc11110679 : (K28Cubic.c1 : ZMod 1110679) ≠ 0 := by decide
theorem hpExp1110679 : ¬ 1110679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110709 : Nat.Prime 1110709 := by norm_num
theorem hc11110709 : (K28Cubic.c1 : ZMod 1110709) ≠ 0 := by decide
theorem hpExp1110709 : ¬ 1110709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110719 : Nat.Prime 1110719 := by norm_num
theorem hc11110719 : (K28Cubic.c1 : ZMod 1110719) ≠ 0 := by decide
theorem hpExp1110719 : ¬ 1110719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110727 : Nat.Prime 1110727 := by norm_num
theorem hc11110727 : (K28Cubic.c1 : ZMod 1110727) ≠ 0 := by decide
theorem hpExp1110727 : ¬ 1110727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110743 : Nat.Prime 1110743 := by norm_num
theorem hc11110743 : (K28Cubic.c1 : ZMod 1110743) ≠ 0 := by decide
theorem hpExp1110743 : ¬ 1110743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110779 : Nat.Prime 1110779 := by norm_num
theorem hc11110779 : (K28Cubic.c1 : ZMod 1110779) ≠ 0 := by decide
theorem hpExp1110779 : ¬ 1110779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110821 : Nat.Prime 1110821 := by norm_num
theorem hc11110821 : (K28Cubic.c1 : ZMod 1110821) ≠ 0 := by decide
theorem hpExp1110821 : ¬ 1110821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110839 : Nat.Prime 1110839 := by norm_num
theorem hc11110839 : (K28Cubic.c1 : ZMod 1110839) ≠ 0 := by decide
theorem hpExp1110839 : ¬ 1110839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110859 : Nat.Prime 1110859 := by norm_num
theorem hc11110859 : (K28Cubic.c1 : ZMod 1110859) ≠ 0 := by decide
theorem hpExp1110859 : ¬ 1110859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110881 : Nat.Prime 1110881 := by norm_num
theorem hc11110881 : (K28Cubic.c1 : ZMod 1110881) ≠ 0 := by decide
theorem hpExp1110881 : ¬ 1110881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110913 : Nat.Prime 1110913 := by norm_num
theorem hc11110913 : (K28Cubic.c1 : ZMod 1110913) ≠ 0 := by decide
theorem hpExp1110913 : ¬ 1110913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110919 : Nat.Prime 1110919 := by norm_num
theorem hc11110919 : (K28Cubic.c1 : ZMod 1110919) ≠ 0 := by decide
theorem hpExp1110919 : ¬ 1110919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110943 : Nat.Prime 1110943 := by norm_num
theorem hc11110943 : (K28Cubic.c1 : ZMod 1110943) ≠ 0 := by decide
theorem hpExp1110943 : ¬ 1110943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110953 : Nat.Prime 1110953 := by norm_num
theorem hc11110953 : (K28Cubic.c1 : ZMod 1110953) ≠ 0 := by decide
theorem hpExp1110953 : ¬ 1110953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110959 : Nat.Prime 1110959 := by norm_num
theorem hc11110959 : (K28Cubic.c1 : ZMod 1110959) ≠ 0 := by decide
theorem hpExp1110959 : ¬ 1110959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110971 : Nat.Prime 1110971 := by norm_num
theorem hc11110971 : (K28Cubic.c1 : ZMod 1110971) ≠ 0 := by decide
theorem hpExp1110971 : ¬ 1110971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110973 : Nat.Prime 1110973 := by norm_num
theorem hc11110973 : (K28Cubic.c1 : ZMod 1110973) ≠ 0 := by decide
theorem hpExp1110973 : ¬ 1110973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110979 : Nat.Prime 1110979 := by norm_num
theorem hc11110979 : (K28Cubic.c1 : ZMod 1110979) ≠ 0 := by decide
theorem hpExp1110979 : ¬ 1110979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1110997 : Nat.Prime 1110997 := by norm_num
theorem hc11110997 : (K28Cubic.c1 : ZMod 1110997) ≠ 0 := by decide
theorem hpExp1110997 : ¬ 1110997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1110997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111031 : Nat.Prime 1111031 := by norm_num
theorem hc11111031 : (K28Cubic.c1 : ZMod 1111031) ≠ 0 := by decide
theorem hpExp1111031 : ¬ 1111031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111043 : Nat.Prime 1111043 := by norm_num
theorem hc11111043 : (K28Cubic.c1 : ZMod 1111043) ≠ 0 := by decide
theorem hpExp1111043 : ¬ 1111043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111049 : Nat.Prime 1111049 := by norm_num
theorem hc11111049 : (K28Cubic.c1 : ZMod 1111049) ≠ 0 := by decide
theorem hpExp1111049 : ¬ 1111049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111057 : Nat.Prime 1111057 := by norm_num
theorem hc11111057 : (K28Cubic.c1 : ZMod 1111057) ≠ 0 := by decide
theorem hpExp1111057 : ¬ 1111057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111067 : Nat.Prime 1111067 := by norm_num
theorem hc11111067 : (K28Cubic.c1 : ZMod 1111067) ≠ 0 := by decide
theorem hpExp1111067 : ¬ 1111067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111081 : Nat.Prime 1111081 := by norm_num
theorem hc11111081 : (K28Cubic.c1 : ZMod 1111081) ≠ 0 := by decide
theorem hpExp1111081 : ¬ 1111081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111087 : Nat.Prime 1111087 := by norm_num
theorem hc11111087 : (K28Cubic.c1 : ZMod 1111087) ≠ 0 := by decide
theorem hpExp1111087 : ¬ 1111087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111091 : Nat.Prime 1111091 := by norm_num
theorem hc11111091 : (K28Cubic.c1 : ZMod 1111091) ≠ 0 := by decide
theorem hpExp1111091 : ¬ 1111091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111151 : Nat.Prime 1111151 := by norm_num
theorem hc11111151 : (K28Cubic.c1 : ZMod 1111151) ≠ 0 := by decide
theorem hpExp1111151 : ¬ 1111151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111157 : Nat.Prime 1111157 := by norm_num
theorem hc11111157 : (K28Cubic.c1 : ZMod 1111157) ≠ 0 := by decide
theorem hpExp1111157 : ¬ 1111157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111169 : Nat.Prime 1111169 := by norm_num
theorem hc11111169 : (K28Cubic.c1 : ZMod 1111169) ≠ 0 := by decide
theorem hpExp1111169 : ¬ 1111169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111181 : Nat.Prime 1111181 := by norm_num
theorem hc11111181 : (K28Cubic.c1 : ZMod 1111181) ≠ 0 := by decide
theorem hpExp1111181 : ¬ 1111181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111189 : Nat.Prime 1111189 := by norm_num
theorem hc11111189 : (K28Cubic.c1 : ZMod 1111189) ≠ 0 := by decide
theorem hpExp1111189 : ¬ 1111189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111219 : Nat.Prime 1111219 := by norm_num
theorem hc11111219 : (K28Cubic.c1 : ZMod 1111219) ≠ 0 := by decide
theorem hpExp1111219 : ¬ 1111219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111247 : Nat.Prime 1111247 := by norm_num
theorem hc11111247 : (K28Cubic.c1 : ZMod 1111247) ≠ 0 := by decide
theorem hpExp1111247 : ¬ 1111247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111289 : Nat.Prime 1111289 := by norm_num
theorem hc11111289 : (K28Cubic.c1 : ZMod 1111289) ≠ 0 := by decide
theorem hpExp1111289 : ¬ 1111289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111333 : Nat.Prime 1111333 := by norm_num
theorem hc11111333 : (K28Cubic.c1 : ZMod 1111333) ≠ 0 := by decide
theorem hpExp1111333 : ¬ 1111333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111339 : Nat.Prime 1111339 := by norm_num
theorem hc11111339 : (K28Cubic.c1 : ZMod 1111339) ≠ 0 := by decide
theorem hpExp1111339 : ¬ 1111339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111361 : Nat.Prime 1111361 := by norm_num
theorem hc11111361 : (K28Cubic.c1 : ZMod 1111361) ≠ 0 := by decide
theorem hpExp1111361 : ¬ 1111361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111379 : Nat.Prime 1111379 := by norm_num
theorem hc11111379 : (K28Cubic.c1 : ZMod 1111379) ≠ 0 := by decide
theorem hpExp1111379 : ¬ 1111379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111393 : Nat.Prime 1111393 := by norm_num
theorem hc11111393 : (K28Cubic.c1 : ZMod 1111393) ≠ 0 := by decide
theorem hpExp1111393 : ¬ 1111393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111399 : Nat.Prime 1111399 := by norm_num
theorem hc11111399 : (K28Cubic.c1 : ZMod 1111399) ≠ 0 := by decide
theorem hpExp1111399 : ¬ 1111399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111423 : Nat.Prime 1111423 := by norm_num
theorem hc11111423 : (K28Cubic.c1 : ZMod 1111423) ≠ 0 := by decide
theorem hpExp1111423 : ¬ 1111423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111427 : Nat.Prime 1111427 := by norm_num
theorem hc11111427 : (K28Cubic.c1 : ZMod 1111427) ≠ 0 := by decide
theorem hpExp1111427 : ¬ 1111427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111489 : Nat.Prime 1111489 := by norm_num
theorem hc11111489 : (K28Cubic.c1 : ZMod 1111489) ≠ 0 := by decide
theorem hpExp1111489 : ¬ 1111489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111531 : Nat.Prime 1111531 := by norm_num
theorem hc11111531 : (K28Cubic.c1 : ZMod 1111531) ≠ 0 := by decide
theorem hpExp1111531 : ¬ 1111531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111543 : Nat.Prime 1111543 := by norm_num
theorem hc11111543 : (K28Cubic.c1 : ZMod 1111543) ≠ 0 := by decide
theorem hpExp1111543 : ¬ 1111543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111547 : Nat.Prime 1111547 := by norm_num
theorem hc11111547 : (K28Cubic.c1 : ZMod 1111547) ≠ 0 := by decide
theorem hpExp1111547 : ¬ 1111547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111559 : Nat.Prime 1111559 := by norm_num
theorem hc11111559 : (K28Cubic.c1 : ZMod 1111559) ≠ 0 := by decide
theorem hpExp1111559 : ¬ 1111559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111573 : Nat.Prime 1111573 := by norm_num
theorem hc11111573 : (K28Cubic.c1 : ZMod 1111573) ≠ 0 := by decide
theorem hpExp1111573 : ¬ 1111573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111577 : Nat.Prime 1111577 := by norm_num
theorem hc11111577 : (K28Cubic.c1 : ZMod 1111577) ≠ 0 := by decide
theorem hpExp1111577 : ¬ 1111577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111637 : Nat.Prime 1111637 := by norm_num
theorem hc11111637 : (K28Cubic.c1 : ZMod 1111637) ≠ 0 := by decide
theorem hpExp1111637 : ¬ 1111637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111651 : Nat.Prime 1111651 := by norm_num
theorem hc11111651 : (K28Cubic.c1 : ZMod 1111651) ≠ 0 := by decide
theorem hpExp1111651 : ¬ 1111651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111661 : Nat.Prime 1111661 := by norm_num
theorem hc11111661 : (K28Cubic.c1 : ZMod 1111661) ≠ 0 := by decide
theorem hpExp1111661 : ¬ 1111661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111667 : Nat.Prime 1111667 := by norm_num
theorem hc11111667 : (K28Cubic.c1 : ZMod 1111667) ≠ 0 := by decide
theorem hpExp1111667 : ¬ 1111667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111673 : Nat.Prime 1111673 := by norm_num
theorem hc11111673 : (K28Cubic.c1 : ZMod 1111673) ≠ 0 := by decide
theorem hpExp1111673 : ¬ 1111673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111711 : Nat.Prime 1111711 := by norm_num
theorem hc11111711 : (K28Cubic.c1 : ZMod 1111711) ≠ 0 := by decide
theorem hpExp1111711 : ¬ 1111711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111727 : Nat.Prime 1111727 := by norm_num
theorem hc11111727 : (K28Cubic.c1 : ZMod 1111727) ≠ 0 := by decide
theorem hpExp1111727 : ¬ 1111727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111741 : Nat.Prime 1111741 := by norm_num
theorem hc11111741 : (K28Cubic.c1 : ZMod 1111741) ≠ 0 := by decide
theorem hpExp1111741 : ¬ 1111741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111757 : Nat.Prime 1111757 := by norm_num
theorem hc11111757 : (K28Cubic.c1 : ZMod 1111757) ≠ 0 := by decide
theorem hpExp1111757 : ¬ 1111757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111771 : Nat.Prime 1111771 := by norm_num
theorem hc11111771 : (K28Cubic.c1 : ZMod 1111771) ≠ 0 := by decide
theorem hpExp1111771 : ¬ 1111771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111787 : Nat.Prime 1111787 := by norm_num
theorem hc11111787 : (K28Cubic.c1 : ZMod 1111787) ≠ 0 := by decide
theorem hpExp1111787 : ¬ 1111787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111801 : Nat.Prime 1111801 := by norm_num
theorem hc11111801 : (K28Cubic.c1 : ZMod 1111801) ≠ 0 := by decide
theorem hpExp1111801 : ¬ 1111801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1111841 : Nat.Prime 1111841 := by norm_num
theorem hc11111841 : (K28Cubic.c1 : ZMod 1111841) ≠ 0 := by decide
theorem hpExp1111841 : ¬ 1111841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1111841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block86272

/-- Raw-root certificates 86272 through 86527; original columns are stored explicitly. -/
def cert86272 : Fin 256 → RootCert := ![
  { original := ⟨86289, by norm_num⟩, p := 1108489, hp := Block86272.hp1108489, r := 83984, t := 1026468, hrt := by decide, hc1 := Block86272.hc11108489, hpExp := Block86272.hpExp1108489, ht := by decide },
  { original := ⟨86290, by norm_num⟩, p := 1108489, hp := Block86272.hp1108489, r := 392139, t := 630539, hrt := by decide, hc1 := Block86272.hc11108489, hpExp := Block86272.hpExp1108489, ht := by decide },
  { original := ⟨86291, by norm_num⟩, p := 1108489, hp := Block86272.hp1108489, r := 1046664, t := 559971, hrt := by decide, hc1 := Block86272.hc11108489, hpExp := Block86272.hpExp1108489, ht := by decide },
  { original := ⟨86292, by norm_num⟩, p := 1108507, hp := Block86272.hp1108507, r := 265013, t := 610056, hrt := by decide, hc1 := Block86272.hc11108507, hpExp := Block86272.hpExp1108507, ht := by decide },
  { original := ⟨86293, by norm_num⟩, p := 1108537, hp := Block86272.hp1108537, r := 59479, t := 1028157, hrt := by decide, hc1 := Block86272.hc11108537, hpExp := Block86272.hpExp1108537, ht := by decide },
  { original := ⟨86294, by norm_num⟩, p := 1108543, hp := Block86272.hp1108543, r := 661253, t := 392590, hrt := by decide, hc1 := Block86272.hc11108543, hpExp := Block86272.hpExp1108543, ht := by decide },
  { original := ⟨86295, by norm_num⟩, p := 1108561, hp := Block86272.hp1108561, r := 402447, t := 406652, hrt := by decide, hc1 := Block86272.hc11108561, hpExp := Block86272.hpExp1108561, ht := by decide },
  { original := ⟨86296, by norm_num⟩, p := 1108579, hp := Block86272.hp1108579, r := 69389, t := 190695, hrt := by decide, hc1 := Block86272.hc11108579, hpExp := Block86272.hpExp1108579, ht := by decide },
  { original := ⟨86297, by norm_num⟩, p := 1108579, hp := Block86272.hp1108579, r := 686163, t := 662794, hrt := by decide, hc1 := Block86272.hc11108579, hpExp := Block86272.hpExp1108579, ht := by decide },
  { original := ⟨86298, by norm_num⟩, p := 1108579, hp := Block86272.hp1108579, r := 858330, t := 255090, hrt := by decide, hc1 := Block86272.hc11108579, hpExp := Block86272.hpExp1108579, ht := by decide },
  { original := ⟨86299, by norm_num⟩, p := 1108603, hp := Block86272.hp1108603, r := 612211, t := 528307, hrt := by decide, hc1 := Block86272.hc11108603, hpExp := Block86272.hpExp1108603, ht := by decide },
  { original := ⟨86300, by norm_num⟩, p := 1108609, hp := Block86272.hp1108609, r := 481006, t := 1087578, hrt := by decide, hc1 := Block86272.hc11108609, hpExp := Block86272.hpExp1108609, ht := by decide },
  { original := ⟨86301, by norm_num⟩, p := 1108609, hp := Block86272.hp1108609, r := 544117, t := 887834, hrt := by decide, hc1 := Block86272.hc11108609, hpExp := Block86272.hpExp1108609, ht := by decide },
  { original := ⟨86302, by norm_num⟩, p := 1108609, hp := Block86272.hp1108609, r := 940293, t := 241806, hrt := by decide, hc1 := Block86272.hc11108609, hpExp := Block86272.hpExp1108609, ht := by decide },
  { original := ⟨86303, by norm_num⟩, p := 1108619, hp := Block86272.hp1108619, r := 182457, t := 279529, hrt := by decide, hc1 := Block86272.hc11108619, hpExp := Block86272.hpExp1108619, ht := by decide },
  { original := ⟨86304, by norm_num⟩, p := 1108619, hp := Block86272.hp1108619, r := 289941, t := 132138, hrt := by decide, hc1 := Block86272.hc11108619, hpExp := Block86272.hpExp1108619, ht := by decide },
  { original := ⟨86305, by norm_num⟩, p := 1108619, hp := Block86272.hp1108619, r := 561077, t := 696952, hrt := by decide, hc1 := Block86272.hc11108619, hpExp := Block86272.hpExp1108619, ht := by decide },
  { original := ⟨86306, by norm_num⟩, p := 1108633, hp := Block86272.hp1108633, r := 899034, t := 257214, hrt := by decide, hc1 := Block86272.hc11108633, hpExp := Block86272.hpExp1108633, ht := by decide },
  { original := ⟨86307, by norm_num⟩, p := 1108693, hp := Block86272.hp1108693, r := 285652, t := 1013395, hrt := by decide, hc1 := Block86272.hc11108693, hpExp := Block86272.hpExp1108693, ht := by decide },
  { original := ⟨86308, by norm_num⟩, p := 1108717, hp := Block86272.hp1108717, r := 181716, t := 482987, hrt := by decide, hc1 := Block86272.hc11108717, hpExp := Block86272.hpExp1108717, ht := by decide },
  { original := ⟨86309, by norm_num⟩, p := 1108717, hp := Block86272.hp1108717, r := 402073, t := 151279, hrt := by decide, hc1 := Block86272.hc11108717, hpExp := Block86272.hpExp1108717, ht := by decide },
  { original := ⟨86310, by norm_num⟩, p := 1108717, hp := Block86272.hp1108717, r := 430904, t := 474451, hrt := by decide, hc1 := Block86272.hc11108717, hpExp := Block86272.hpExp1108717, ht := by decide },
  { original := ⟨86311, by norm_num⟩, p := 1108729, hp := Block86272.hp1108729, r := 347811, t := 1059605, hrt := by decide, hc1 := Block86272.hc11108729, hpExp := Block86272.hpExp1108729, ht := by decide },
  { original := ⟨86312, by norm_num⟩, p := 1108739, hp := Block86272.hp1108739, r := 43986, t := 24309, hrt := by decide, hc1 := Block86272.hc11108739, hpExp := Block86272.hpExp1108739, ht := by decide },
  { original := ⟨86313, by norm_num⟩, p := 1108753, hp := Block86272.hp1108753, r := 1028004, t := 884191, hrt := by decide, hc1 := Block86272.hc11108753, hpExp := Block86272.hpExp1108753, ht := by decide },
  { original := ⟨86314, by norm_num⟩, p := 1108759, hp := Block86272.hp1108759, r := 505592, t := 212157, hrt := by decide, hc1 := Block86272.hc11108759, hpExp := Block86272.hpExp1108759, ht := by decide },
  { original := ⟨86315, by norm_num⟩, p := 1108771, hp := Block86272.hp1108771, r := 645969, t := 742913, hrt := by decide, hc1 := Block86272.hc11108771, hpExp := Block86272.hpExp1108771, ht := by decide },
  { original := ⟨86316, by norm_num⟩, p := 1108781, hp := Block86272.hp1108781, r := 478071, t := 517505, hrt := by decide, hc1 := Block86272.hc11108781, hpExp := Block86272.hpExp1108781, ht := by decide },
  { original := ⟨86317, by norm_num⟩, p := 1108801, hp := Block86272.hp1108801, r := 920588, t := 569727, hrt := by decide, hc1 := Block86272.hc11108801, hpExp := Block86272.hpExp1108801, ht := by decide },
  { original := ⟨86318, by norm_num⟩, p := 1108817, hp := Block86272.hp1108817, r := 825961, t := 106702, hrt := by decide, hc1 := Block86272.hc11108817, hpExp := Block86272.hpExp1108817, ht := by decide },
  { original := ⟨86319, by norm_num⟩, p := 1108823, hp := Block86272.hp1108823, r := 710604, t := 625672, hrt := by decide, hc1 := Block86272.hc11108823, hpExp := Block86272.hpExp1108823, ht := by decide },
  { original := ⟨86320, by norm_num⟩, p := 1108903, hp := Block86272.hp1108903, r := 284752, t := 848029, hrt := by decide, hc1 := Block86272.hc11108903, hpExp := Block86272.hpExp1108903, ht := by decide },
  { original := ⟨86321, by norm_num⟩, p := 1108903, hp := Block86272.hp1108903, r := 887976, t := 968779, hrt := by decide, hc1 := Block86272.hc11108903, hpExp := Block86272.hpExp1108903, ht := by decide },
  { original := ⟨86322, by norm_num⟩, p := 1108903, hp := Block86272.hp1108903, r := 1036151, t := 400998, hrt := by decide, hc1 := Block86272.hc11108903, hpExp := Block86272.hpExp1108903, ht := by decide },
  { original := ⟨86323, by norm_num⟩, p := 1108909, hp := Block86272.hp1108909, r := 470793, t := 433369, hrt := by decide, hc1 := Block86272.hc11108909, hpExp := Block86272.hpExp1108909, ht := by decide },
  { original := ⟨86324, by norm_num⟩, p := 1108909, hp := Block86272.hp1108909, r := 978348, t := 762167, hrt := by decide, hc1 := Block86272.hc11108909, hpExp := Block86272.hpExp1108909, ht := by decide },
  { original := ⟨86325, by norm_num⟩, p := 1108909, hp := Block86272.hp1108909, r := 1088057, t := 1022282, hrt := by decide, hc1 := Block86272.hc11108909, hpExp := Block86272.hpExp1108909, ht := by decide },
  { original := ⟨86326, by norm_num⟩, p := 1108967, hp := Block86272.hp1108967, r := 842759, t := 352277, hrt := by decide, hc1 := Block86272.hc11108967, hpExp := Block86272.hpExp1108967, ht := by decide },
  { original := ⟨86327, by norm_num⟩, p := 1108993, hp := Block86272.hp1108993, r := 981114, t := 538272, hrt := by decide, hc1 := Block86272.hc11108993, hpExp := Block86272.hpExp1108993, ht := by decide },
  { original := ⟨86328, by norm_num⟩, p := 1108997, hp := Block86272.hp1108997, r := 869276, t := 951160, hrt := by decide, hc1 := Block86272.hc11108997, hpExp := Block86272.hpExp1108997, ht := by decide },
  { original := ⟨86329, by norm_num⟩, p := 1108999, hp := Block86272.hp1108999, r := 1007068, t := 164676, hrt := by decide, hc1 := Block86272.hc11108999, hpExp := Block86272.hpExp1108999, ht := by decide },
  { original := ⟨86330, by norm_num⟩, p := 1109033, hp := Block86272.hp1109033, r := 532702, t := 493873, hrt := by decide, hc1 := Block86272.hc11109033, hpExp := Block86272.hpExp1109033, ht := by decide },
  { original := ⟨86331, by norm_num⟩, p := 1109113, hp := Block86272.hp1109113, r := 942891, t := 342384, hrt := by decide, hc1 := Block86272.hc11109113, hpExp := Block86272.hpExp1109113, ht := by decide },
  { original := ⟨86332, by norm_num⟩, p := 1109117, hp := Block86272.hp1109117, r := 727675, t := 336290, hrt := by decide, hc1 := Block86272.hc11109117, hpExp := Block86272.hpExp1109117, ht := by decide },
  { original := ⟨86333, by norm_num⟩, p := 1109161, hp := Block86272.hp1109161, r := 703644, t := 365641, hrt := by decide, hc1 := Block86272.hc11109161, hpExp := Block86272.hpExp1109161, ht := by decide },
  { original := ⟨86334, by norm_num⟩, p := 1109167, hp := Block86272.hp1109167, r := 351355, t := 906626, hrt := by decide, hc1 := Block86272.hc11109167, hpExp := Block86272.hpExp1109167, ht := by decide },
  { original := ⟨86335, by norm_num⟩, p := 1109197, hp := Block86272.hp1109197, r := 865235, t := 932121, hrt := by decide, hc1 := Block86272.hc11109197, hpExp := Block86272.hpExp1109197, ht := by decide },
  { original := ⟨86336, by norm_num⟩, p := 1109219, hp := Block86272.hp1109219, r := 529730, t := 543644, hrt := by decide, hc1 := Block86272.hc11109219, hpExp := Block86272.hpExp1109219, ht := by decide },
  { original := ⟨86337, by norm_num⟩, p := 1109231, hp := Block86272.hp1109231, r := 105212, t := 184045, hrt := by decide, hc1 := Block86272.hc11109231, hpExp := Block86272.hpExp1109231, ht := by decide },
  { original := ⟨86338, by norm_num⟩, p := 1109243, hp := Block86272.hp1109243, r := 43593, t := 18353, hrt := by decide, hc1 := Block86272.hc11109243, hpExp := Block86272.hpExp1109243, ht := by decide },
  { original := ⟨86339, by norm_num⟩, p := 1109249, hp := Block86272.hp1109249, r := 169450, t := 658137, hrt := by decide, hc1 := Block86272.hc11109249, hpExp := Block86272.hpExp1109249, ht := by decide },
  { original := ⟨86340, by norm_num⟩, p := 1109257, hp := Block86272.hp1109257, r := 18858, t := 68957, hrt := by decide, hc1 := Block86272.hc11109257, hpExp := Block86272.hpExp1109257, ht := by decide },
  { original := ⟨86341, by norm_num⟩, p := 1109281, hp := Block86272.hp1109281, r := 182160, t := 764083, hrt := by decide, hc1 := Block86272.hc11109281, hpExp := Block86272.hpExp1109281, ht := by decide },
  { original := ⟨86342, by norm_num⟩, p := 1109281, hp := Block86272.hp1109281, r := 539476, t := 1004905, hrt := by decide, hc1 := Block86272.hc11109281, hpExp := Block86272.hpExp1109281, ht := by decide },
  { original := ⟨86343, by norm_num⟩, p := 1109281, hp := Block86272.hp1109281, r := 877433, t := 449574, hrt := by decide, hc1 := Block86272.hc11109281, hpExp := Block86272.hpExp1109281, ht := by decide },
  { original := ⟨86344, by norm_num⟩, p := 1109291, hp := Block86272.hp1109291, r := 742897, t := 38743, hrt := by decide, hc1 := Block86272.hc11109291, hpExp := Block86272.hpExp1109291, ht := by decide },
  { original := ⟨86345, by norm_num⟩, p := 1109327, hp := Block86272.hp1109327, r := 316917, t := 590459, hrt := by decide, hc1 := Block86272.hc11109327, hpExp := Block86272.hpExp1109327, ht := by decide },
  { original := ⟨86346, by norm_num⟩, p := 1109347, hp := Block86272.hp1109347, r := 59821, t := 68451, hrt := by decide, hc1 := Block86272.hc11109347, hpExp := Block86272.hpExp1109347, ht := by decide },
  { original := ⟨86347, by norm_num⟩, p := 1109363, hp := Block86272.hp1109363, r := 13962, t := 486110, hrt := by decide, hc1 := Block86272.hc11109363, hpExp := Block86272.hpExp1109363, ht := by decide },
  { original := ⟨86348, by norm_num⟩, p := 1109363, hp := Block86272.hp1109363, r := 820309, t := 807245, hrt := by decide, hc1 := Block86272.hc11109363, hpExp := Block86272.hpExp1109363, ht := by decide },
  { original := ⟨86349, by norm_num⟩, p := 1109363, hp := Block86272.hp1109363, r := 1029813, t := 925371, hrt := by decide, hc1 := Block86272.hc11109363, hpExp := Block86272.hpExp1109363, ht := by decide },
  { original := ⟨86350, by norm_num⟩, p := 1109387, hp := Block86272.hp1109387, r := 246987, t := 841366, hrt := by decide, hc1 := Block86272.hc11109387, hpExp := Block86272.hpExp1109387, ht := by decide },
  { original := ⟨86351, by norm_num⟩, p := 1109393, hp := Block86272.hp1109393, r := 132267, t := 167416, hrt := by decide, hc1 := Block86272.hc11109393, hpExp := Block86272.hpExp1109393, ht := by decide },
  { original := ⟨86352, by norm_num⟩, p := 1109401, hp := Block86272.hp1109401, r := 676906, t := 985633, hrt := by decide, hc1 := Block86272.hc11109401, hpExp := Block86272.hpExp1109401, ht := by decide },
  { original := ⟨86353, by norm_num⟩, p := 1109411, hp := Block86272.hp1109411, r := 782681, t := 1046847, hrt := by decide, hc1 := Block86272.hc11109411, hpExp := Block86272.hpExp1109411, ht := by decide },
  { original := ⟨86354, by norm_num⟩, p := 1109431, hp := Block86272.hp1109431, r := 269450, t := 1018177, hrt := by decide, hc1 := Block86272.hc11109431, hpExp := Block86272.hpExp1109431, ht := by decide },
  { original := ⟨86355, by norm_num⟩, p := 1109431, hp := Block86272.hp1109431, r := 378974, t := 893994, hrt := by decide, hc1 := Block86272.hc11109431, hpExp := Block86272.hpExp1109431, ht := by decide },
  { original := ⟨86356, by norm_num⟩, p := 1109431, hp := Block86272.hp1109431, r := 469662, t := 306691, hrt := by decide, hc1 := Block86272.hc11109431, hpExp := Block86272.hpExp1109431, ht := by decide },
  { original := ⟨86357, by norm_num⟩, p := 1109473, hp := Block86272.hp1109473, r := 147255, t := 696016, hrt := by decide, hc1 := Block86272.hc11109473, hpExp := Block86272.hpExp1109473, ht := by decide },
  { original := ⟨86358, by norm_num⟩, p := 1109477, hp := Block86272.hp1109477, r := 420460, t := 1053327, hrt := by decide, hc1 := Block86272.hc11109477, hpExp := Block86272.hpExp1109477, ht := by decide },
  { original := ⟨86359, by norm_num⟩, p := 1109477, hp := Block86272.hp1109477, r := 480478, t := 963647, hrt := by decide, hc1 := Block86272.hc11109477, hpExp := Block86272.hpExp1109477, ht := by decide },
  { original := ⟨86360, by norm_num⟩, p := 1109477, hp := Block86272.hp1109477, r := 719062, t := 201980, hrt := by decide, hc1 := Block86272.hc11109477, hpExp := Block86272.hpExp1109477, ht := by decide },
  { original := ⟨86361, by norm_num⟩, p := 1109489, hp := Block86272.hp1109489, r := 439564, t := 861707, hrt := by decide, hc1 := Block86272.hc11109489, hpExp := Block86272.hpExp1109489, ht := by decide },
  { original := ⟨86362, by norm_num⟩, p := 1109491, hp := Block86272.hp1109491, r := 610104, t := 821700, hrt := by decide, hc1 := Block86272.hc11109491, hpExp := Block86272.hpExp1109491, ht := by decide },
  { original := ⟨86363, by norm_num⟩, p := 1109509, hp := Block86272.hp1109509, r := 56860, t := 772795, hrt := by decide, hc1 := Block86272.hc11109509, hpExp := Block86272.hpExp1109509, ht := by decide },
  { original := ⟨86364, by norm_num⟩, p := 1109513, hp := Block86272.hp1109513, r := 315900, t := 893281, hrt := by decide, hc1 := Block86272.hc11109513, hpExp := Block86272.hpExp1109513, ht := by decide },
  { original := ⟨86365, by norm_num⟩, p := 1109609, hp := Block86272.hp1109609, r := 638666, t := 43554, hrt := by decide, hc1 := Block86272.hc11109609, hpExp := Block86272.hpExp1109609, ht := by decide },
  { original := ⟨86366, by norm_num⟩, p := 1109611, hp := Block86272.hp1109611, r := 303645, t := 1069906, hrt := by decide, hc1 := Block86272.hc11109611, hpExp := Block86272.hpExp1109611, ht := by decide },
  { original := ⟨86367, by norm_num⟩, p := 1109629, hp := Block86272.hp1109629, r := 1104287, t := 341011, hrt := by decide, hc1 := Block86272.hc11109629, hpExp := Block86272.hpExp1109629, ht := by decide },
  { original := ⟨86368, by norm_num⟩, p := 1109639, hp := Block86272.hp1109639, r := 267591, t := 712877, hrt := by decide, hc1 := Block86272.hc11109639, hpExp := Block86272.hpExp1109639, ht := by decide },
  { original := ⟨86369, by norm_num⟩, p := 1109663, hp := Block86272.hp1109663, r := 699373, t := 79547, hrt := by decide, hc1 := Block86272.hc11109663, hpExp := Block86272.hpExp1109663, ht := by decide },
  { original := ⟨86370, by norm_num⟩, p := 1109723, hp := Block86272.hp1109723, r := 350927, t := 134608, hrt := by decide, hc1 := Block86272.hc11109723, hpExp := Block86272.hpExp1109723, ht := by decide },
  { original := ⟨86371, by norm_num⟩, p := 1109723, hp := Block86272.hp1109723, r := 516403, t := 424020, hrt := by decide, hc1 := Block86272.hc11109723, hpExp := Block86272.hpExp1109723, ht := by decide },
  { original := ⟨86372, by norm_num⟩, p := 1109723, hp := Block86272.hp1109723, r := 1102119, t := 551095, hrt := by decide, hc1 := Block86272.hc11109723, hpExp := Block86272.hpExp1109723, ht := by decide },
  { original := ⟨86373, by norm_num⟩, p := 1109783, hp := Block86272.hp1109783, r := 988637, t := 629828, hrt := by decide, hc1 := Block86272.hc11109783, hpExp := Block86272.hpExp1109783, ht := by decide },
  { original := ⟨86374, by norm_num⟩, p := 1109789, hp := Block86272.hp1109789, r := 96869, t := 1008709, hrt := by decide, hc1 := Block86272.hc11109789, hpExp := Block86272.hpExp1109789, ht := by decide },
  { original := ⟨86375, by norm_num⟩, p := 1109821, hp := Block86272.hp1109821, r := 1023172, t := 740867, hrt := by decide, hc1 := Block86272.hc11109821, hpExp := Block86272.hpExp1109821, ht := by decide },
  { original := ⟨86376, by norm_num⟩, p := 1109851, hp := Block86272.hp1109851, r := 953019, t := 275673, hrt := by decide, hc1 := Block86272.hc11109851, hpExp := Block86272.hpExp1109851, ht := by decide },
  { original := ⟨86377, by norm_num⟩, p := 1109861, hp := Block86272.hp1109861, r := 810207, t := 902849, hrt := by decide, hc1 := Block86272.hc11109861, hpExp := Block86272.hpExp1109861, ht := by decide },
  { original := ⟨86378, by norm_num⟩, p := 1109869, hp := Block86272.hp1109869, r := 952460, t := 308520, hrt := by decide, hc1 := Block86272.hc11109869, hpExp := Block86272.hpExp1109869, ht := by decide },
  { original := ⟨86379, by norm_num⟩, p := 1109881, hp := Block86272.hp1109881, r := 499209, t := 760828, hrt := by decide, hc1 := Block86272.hc11109881, hpExp := Block86272.hpExp1109881, ht := by decide },
  { original := ⟨86380, by norm_num⟩, p := 1109887, hp := Block86272.hp1109887, r := 743093, t := 793908, hrt := by decide, hc1 := Block86272.hc11109887, hpExp := Block86272.hpExp1109887, ht := by decide },
  { original := ⟨86381, by norm_num⟩, p := 1109903, hp := Block86272.hp1109903, r := 1023153, t := 59691, hrt := by decide, hc1 := Block86272.hc11109903, hpExp := Block86272.hpExp1109903, ht := by decide },
  { original := ⟨86382, by norm_num⟩, p := 1109951, hp := Block86272.hp1109951, r := 1109076, t := 873364, hrt := by decide, hc1 := Block86272.hc11109951, hpExp := Block86272.hpExp1109951, ht := by decide },
  { original := ⟨86383, by norm_num⟩, p := 1110007, hp := Block86272.hp1110007, r := 871550, t := 233378, hrt := by decide, hc1 := Block86272.hc11110007, hpExp := Block86272.hpExp1110007, ht := by decide },
  { original := ⟨86384, by norm_num⟩, p := 1110013, hp := Block86272.hp1110013, r := 428541, t := 912495, hrt := by decide, hc1 := Block86272.hc11110013, hpExp := Block86272.hpExp1110013, ht := by decide },
  { original := ⟨86385, by norm_num⟩, p := 1110023, hp := Block86272.hp1110023, r := 228436, t := 1005990, hrt := by decide, hc1 := Block86272.hc11110023, hpExp := Block86272.hpExp1110023, ht := by decide },
  { original := ⟨86386, by norm_num⟩, p := 1110041, hp := Block86272.hp1110041, r := 153193, t := 856968, hrt := by decide, hc1 := Block86272.hc11110041, hpExp := Block86272.hpExp1110041, ht := by decide },
  { original := ⟨86387, by norm_num⟩, p := 1110041, hp := Block86272.hp1110041, r := 506542, t := 689440, hrt := by decide, hc1 := Block86272.hc11110041, hpExp := Block86272.hpExp1110041, ht := by decide },
  { original := ⟨86388, by norm_num⟩, p := 1110041, hp := Block86272.hp1110041, r := 653458, t := 673674, hrt := by decide, hc1 := Block86272.hc11110041, hpExp := Block86272.hpExp1110041, ht := by decide },
  { original := ⟨86389, by norm_num⟩, p := 1110103, hp := Block86272.hp1110103, r := 803969, t := 451434, hrt := by decide, hc1 := Block86272.hc11110103, hpExp := Block86272.hpExp1110103, ht := by decide },
  { original := ⟨86390, by norm_num⟩, p := 1110127, hp := Block86272.hp1110127, r := 590434, t := 267512, hrt := by decide, hc1 := Block86272.hc11110127, hpExp := Block86272.hpExp1110127, ht := by decide },
  { original := ⟨86391, by norm_num⟩, p := 1110133, hp := Block86272.hp1110133, r := 802114, t := 398676, hrt := by decide, hc1 := Block86272.hc11110133, hpExp := Block86272.hpExp1110133, ht := by decide },
  { original := ⟨86392, by norm_num⟩, p := 1110167, hp := Block86272.hp1110167, r := 1012696, t := 1079321, hrt := by decide, hc1 := Block86272.hc11110167, hpExp := Block86272.hpExp1110167, ht := by decide },
  { original := ⟨86393, by norm_num⟩, p := 1110181, hp := Block86272.hp1110181, r := 676966, t := 845358, hrt := by decide, hc1 := Block86272.hc11110181, hpExp := Block86272.hpExp1110181, ht := by decide },
  { original := ⟨86394, by norm_num⟩, p := 1110223, hp := Block86272.hp1110223, r := 882501, t := 456221, hrt := by decide, hc1 := Block86272.hc11110223, hpExp := Block86272.hpExp1110223, ht := by decide },
  { original := ⟨86395, by norm_num⟩, p := 1110223, hp := Block86272.hp1110223, r := 1000523, t := 580444, hrt := by decide, hc1 := Block86272.hc11110223, hpExp := Block86272.hpExp1110223, ht := by decide },
  { original := ⟨86396, by norm_num⟩, p := 1110223, hp := Block86272.hp1110223, r := 1096998, t := 73558, hrt := by decide, hc1 := Block86272.hc11110223, hpExp := Block86272.hpExp1110223, ht := by decide },
  { original := ⟨86397, by norm_num⟩, p := 1110269, hp := Block86272.hp1110269, r := 875511, t := 1013660, hrt := by decide, hc1 := Block86272.hc11110269, hpExp := Block86272.hpExp1110269, ht := by decide },
  { original := ⟨86398, by norm_num⟩, p := 1110271, hp := Block86272.hp1110271, r := 44097, t := 933084, hrt := by decide, hc1 := Block86272.hc11110271, hpExp := Block86272.hpExp1110271, ht := by decide },
  { original := ⟨86399, by norm_num⟩, p := 1110311, hp := Block86272.hp1110311, r := 100458, t := 967023, hrt := by decide, hc1 := Block86272.hc11110311, hpExp := Block86272.hpExp1110311, ht := by decide },
  { original := ⟨86400, by norm_num⟩, p := 1110313, hp := Block86272.hp1110313, r := 697057, t := 862519, hrt := by decide, hc1 := Block86272.hc11110313, hpExp := Block86272.hpExp1110313, ht := by decide },
  { original := ⟨86401, by norm_num⟩, p := 1110313, hp := Block86272.hp1110313, r := 721672, t := 357413, hrt := by decide, hc1 := Block86272.hc11110313, hpExp := Block86272.hpExp1110313, ht := by decide },
  { original := ⟨86402, by norm_num⟩, p := 1110313, hp := Block86272.hp1110313, r := 1001636, t := 1000694, hrt := by decide, hc1 := Block86272.hc11110313, hpExp := Block86272.hpExp1110313, ht := by decide },
  { original := ⟨86403, by norm_num⟩, p := 1110331, hp := Block86272.hp1110331, r := 637107, t := 502750, hrt := by decide, hc1 := Block86272.hc11110331, hpExp := Block86272.hpExp1110331, ht := by decide },
  { original := ⟨86404, by norm_num⟩, p := 1110349, hp := Block86272.hp1110349, r := 253822, t := 858200, hrt := by decide, hc1 := Block86272.hc11110349, hpExp := Block86272.hpExp1110349, ht := by decide },
  { original := ⟨86405, by norm_num⟩, p := 1110349, hp := Block86272.hp1110349, r := 611528, t := 420789, hrt := by decide, hc1 := Block86272.hc11110349, hpExp := Block86272.hpExp1110349, ht := by decide },
  { original := ⟨86406, by norm_num⟩, p := 1110349, hp := Block86272.hp1110349, r := 1041749, t := 941709, hrt := by decide, hc1 := Block86272.hc11110349, hpExp := Block86272.hpExp1110349, ht := by decide },
  { original := ⟨86407, by norm_num⟩, p := 1110353, hp := Block86272.hp1110353, r := 869300, t := 512089, hrt := by decide, hc1 := Block86272.hc11110353, hpExp := Block86272.hpExp1110353, ht := by decide },
  { original := ⟨86408, by norm_num⟩, p := 1110367, hp := Block86272.hp1110367, r := 511507, t := 977673, hrt := by decide, hc1 := Block86272.hc11110367, hpExp := Block86272.hpExp1110367, ht := by decide },
  { original := ⟨86409, by norm_num⟩, p := 1110397, hp := Block86272.hp1110397, r := 95042, t := 97861, hrt := by decide, hc1 := Block86272.hc11110397, hpExp := Block86272.hpExp1110397, ht := by decide },
  { original := ⟨86410, by norm_num⟩, p := 1110401, hp := Block86272.hp1110401, r := 546354, t := 834585, hrt := by decide, hc1 := Block86272.hc11110401, hpExp := Block86272.hpExp1110401, ht := by decide },
  { original := ⟨86411, by norm_num⟩, p := 1110427, hp := Block86272.hp1110427, r := 1028270, t := 1075406, hrt := by decide, hc1 := Block86272.hc11110427, hpExp := Block86272.hpExp1110427, ht := by decide },
  { original := ⟨86412, by norm_num⟩, p := 1110433, hp := Block86272.hp1110433, r := 954463, t := 461630, hrt := by decide, hc1 := Block86272.hc11110433, hpExp := Block86272.hpExp1110433, ht := by decide },
  { original := ⟨86413, by norm_num⟩, p := 1110467, hp := Block86272.hp1110467, r := 16698, t := 671898, hrt := by decide, hc1 := Block86272.hc11110467, hpExp := Block86272.hpExp1110467, ht := by decide },
  { original := ⟨86414, by norm_num⟩, p := 1110517, hp := Block86272.hp1110517, r := 57961, t := 830163, hrt := by decide, hc1 := Block86272.hc11110517, hpExp := Block86272.hpExp1110517, ht := by decide },
  { original := ⟨86415, by norm_num⟩, p := 1110517, hp := Block86272.hp1110517, r := 226977, t := 173519, hrt := by decide, hc1 := Block86272.hc11110517, hpExp := Block86272.hpExp1110517, ht := by decide },
  { original := ⟨86416, by norm_num⟩, p := 1110517, hp := Block86272.hp1110517, r := 776477, t := 106835, hrt := by decide, hc1 := Block86272.hc11110517, hpExp := Block86272.hpExp1110517, ht := by decide },
  { original := ⟨86417, by norm_num⟩, p := 1110521, hp := Block86272.hp1110521, r := 124568, t := 223640, hrt := by decide, hc1 := Block86272.hc11110521, hpExp := Block86272.hpExp1110521, ht := by decide },
  { original := ⟨86418, by norm_num⟩, p := 1110521, hp := Block86272.hp1110521, r := 902404, t := 320833, hrt := by decide, hc1 := Block86272.hc11110521, hpExp := Block86272.hpExp1110521, ht := by decide },
  { original := ⟨86419, by norm_num⟩, p := 1110521, hp := Block86272.hp1110521, r := 975148, t := 566048, hrt := by decide, hc1 := Block86272.hc11110521, hpExp := Block86272.hpExp1110521, ht := by decide },
  { original := ⟨86420, by norm_num⟩, p := 1110523, hp := Block86272.hp1110523, r := 187897, t := 561626, hrt := by decide, hc1 := Block86272.hc11110523, hpExp := Block86272.hpExp1110523, ht := by decide },
  { original := ⟨86421, by norm_num⟩, p := 1110523, hp := Block86272.hp1110523, r := 437636, t := 174672, hrt := by decide, hc1 := Block86272.hc11110523, hpExp := Block86272.hpExp1110523, ht := by decide },
  { original := ⟨86422, by norm_num⟩, p := 1110523, hp := Block86272.hp1110523, r := 822424, t := 374225, hrt := by decide, hc1 := Block86272.hc11110523, hpExp := Block86272.hpExp1110523, ht := by decide },
  { original := ⟨86423, by norm_num⟩, p := 1110533, hp := Block86272.hp1110533, r := 6428, t := 1083519, hrt := by decide, hc1 := Block86272.hc11110533, hpExp := Block86272.hpExp1110533, ht := by decide },
  { original := ⟨86424, by norm_num⟩, p := 1110533, hp := Block86272.hp1110533, r := 188073, t := 678280, hrt := by decide, hc1 := Block86272.hc11110533, hpExp := Block86272.hpExp1110533, ht := by decide },
  { original := ⟨86425, by norm_num⟩, p := 1110533, hp := Block86272.hp1110533, r := 1066562, t := 459267, hrt := by decide, hc1 := Block86272.hc11110533, hpExp := Block86272.hpExp1110533, ht := by decide },
  { original := ⟨86426, by norm_num⟩, p := 1110541, hp := Block86272.hp1110541, r := 193366, t := 677532, hrt := by decide, hc1 := Block86272.hc11110541, hpExp := Block86272.hpExp1110541, ht := by decide },
  { original := ⟨86427, by norm_num⟩, p := 1110541, hp := Block86272.hp1110541, r := 505259, t := 811529, hrt := by decide, hc1 := Block86272.hc11110541, hpExp := Block86272.hpExp1110541, ht := by decide },
  { original := ⟨86428, by norm_num⟩, p := 1110541, hp := Block86272.hp1110541, r := 760402, t := 732021, hrt := by decide, hc1 := Block86272.hc11110541, hpExp := Block86272.hpExp1110541, ht := by decide },
  { original := ⟨86429, by norm_num⟩, p := 1110547, hp := Block86272.hp1110547, r := 663762, t := 526769, hrt := by decide, hc1 := Block86272.hc11110547, hpExp := Block86272.hpExp1110547, ht := by decide },
  { original := ⟨86430, by norm_num⟩, p := 1110583, hp := Block86272.hp1110583, r := 520666, t := 450708, hrt := by decide, hc1 := Block86272.hc11110583, hpExp := Block86272.hpExp1110583, ht := by decide },
  { original := ⟨86431, by norm_num⟩, p := 1110589, hp := Block86272.hp1110589, r := 581383, t := 184451, hrt := by decide, hc1 := Block86272.hc11110589, hpExp := Block86272.hpExp1110589, ht := by decide },
  { original := ⟨86432, by norm_num⟩, p := 1110611, hp := Block86272.hp1110611, r := 585442, t := 756551, hrt := by decide, hc1 := Block86272.hc11110611, hpExp := Block86272.hpExp1110611, ht := by decide },
  { original := ⟨86433, by norm_num⟩, p := 1110617, hp := Block86272.hp1110617, r := 596830, t := 173840, hrt := by decide, hc1 := Block86272.hc11110617, hpExp := Block86272.hpExp1110617, ht := by decide },
  { original := ⟨86434, by norm_num⟩, p := 1110617, hp := Block86272.hp1110617, r := 802022, t := 493904, hrt := by decide, hc1 := Block86272.hc11110617, hpExp := Block86272.hpExp1110617, ht := by decide },
  { original := ⟨86435, by norm_num⟩, p := 1110617, hp := Block86272.hp1110617, r := 872101, t := 442873, hrt := by decide, hc1 := Block86272.hc11110617, hpExp := Block86272.hpExp1110617, ht := by decide },
  { original := ⟨86436, by norm_num⟩, p := 1110679, hp := Block86272.hp1110679, r := 43366, t := 125341, hrt := by decide, hc1 := Block86272.hc11110679, hpExp := Block86272.hpExp1110679, ht := by decide },
  { original := ⟨86437, by norm_num⟩, p := 1110709, hp := Block86272.hp1110709, r := 74054, t := 297044, hrt := by decide, hc1 := Block86272.hc11110709, hpExp := Block86272.hpExp1110709, ht := by decide },
  { original := ⟨86438, by norm_num⟩, p := 1110719, hp := Block86272.hp1110719, r := 613640, t := 131450, hrt := by decide, hc1 := Block86272.hc11110719, hpExp := Block86272.hpExp1110719, ht := by decide },
  { original := ⟨86439, by norm_num⟩, p := 1110719, hp := Block86272.hp1110719, r := 648050, t := 600008, hrt := by decide, hc1 := Block86272.hc11110719, hpExp := Block86272.hpExp1110719, ht := by decide },
  { original := ⟨86440, by norm_num⟩, p := 1110719, hp := Block86272.hp1110719, r := 726109, t := 379261, hrt := by decide, hc1 := Block86272.hc11110719, hpExp := Block86272.hpExp1110719, ht := by decide },
  { original := ⟨86441, by norm_num⟩, p := 1110727, hp := Block86272.hp1110727, r := 621866, t := 799874, hrt := by decide, hc1 := Block86272.hc11110727, hpExp := Block86272.hpExp1110727, ht := by decide },
  { original := ⟨86442, by norm_num⟩, p := 1110743, hp := Block86272.hp1110743, r := 299229, t := 732740, hrt := by decide, hc1 := Block86272.hc11110743, hpExp := Block86272.hpExp1110743, ht := by decide },
  { original := ⟨86443, by norm_num⟩, p := 1110779, hp := Block86272.hp1110779, r := 1023109, t := 99885, hrt := by decide, hc1 := Block86272.hc11110779, hpExp := Block86272.hpExp1110779, ht := by decide },
  { original := ⟨86444, by norm_num⟩, p := 1110821, hp := Block86272.hp1110821, r := 649081, t := 286702, hrt := by decide, hc1 := Block86272.hc11110821, hpExp := Block86272.hpExp1110821, ht := by decide },
  { original := ⟨86445, by norm_num⟩, p := 1110839, hp := Block86272.hp1110839, r := 59198, t := 998579, hrt := by decide, hc1 := Block86272.hc11110839, hpExp := Block86272.hpExp1110839, ht := by decide },
  { original := ⟨86446, by norm_num⟩, p := 1110859, hp := Block86272.hp1110859, r := 589992, t := 248769, hrt := by decide, hc1 := Block86272.hc11110859, hpExp := Block86272.hpExp1110859, ht := by decide },
  { original := ⟨86447, by norm_num⟩, p := 1110859, hp := Block86272.hp1110859, r := 839146, t := 1083526, hrt := by decide, hc1 := Block86272.hc11110859, hpExp := Block86272.hpExp1110859, ht := by decide },
  { original := ⟨86448, by norm_num⟩, p := 1110859, hp := Block86272.hp1110859, r := 963465, t := 889423, hrt := by decide, hc1 := Block86272.hc11110859, hpExp := Block86272.hpExp1110859, ht := by decide },
  { original := ⟨86449, by norm_num⟩, p := 1110881, hp := Block86272.hp1110881, r := 238905, t := 284237, hrt := by decide, hc1 := Block86272.hc11110881, hpExp := Block86272.hpExp1110881, ht := by decide },
  { original := ⟨86450, by norm_num⟩, p := 1110913, hp := Block86272.hp1110913, r := 257940, t := 473886, hrt := by decide, hc1 := Block86272.hc11110913, hpExp := Block86272.hpExp1110913, ht := by decide },
  { original := ⟨86451, by norm_num⟩, p := 1110919, hp := Block86272.hp1110919, r := 577882, t := 328341, hrt := by decide, hc1 := Block86272.hc11110919, hpExp := Block86272.hpExp1110919, ht := by decide },
  { original := ⟨86452, by norm_num⟩, p := 1110943, hp := Block86272.hp1110943, r := 168681, t := 112486, hrt := by decide, hc1 := Block86272.hc11110943, hpExp := Block86272.hpExp1110943, ht := by decide },
  { original := ⟨86453, by norm_num⟩, p := 1110943, hp := Block86272.hp1110943, r := 694399, t := 445242, hrt := by decide, hc1 := Block86272.hc11110943, hpExp := Block86272.hpExp1110943, ht := by decide },
  { original := ⟨86454, by norm_num⟩, p := 1110943, hp := Block86272.hp1110943, r := 720870, t := 553215, hrt := by decide, hc1 := Block86272.hc11110943, hpExp := Block86272.hpExp1110943, ht := by decide },
  { original := ⟨86455, by norm_num⟩, p := 1110953, hp := Block86272.hp1110953, r := 35850, t := 829729, hrt := by decide, hc1 := Block86272.hc11110953, hpExp := Block86272.hpExp1110953, ht := by decide },
  { original := ⟨86456, by norm_num⟩, p := 1110959, hp := Block86272.hp1110959, r := 86664, t := 1001499, hrt := by decide, hc1 := Block86272.hc11110959, hpExp := Block86272.hpExp1110959, ht := by decide },
  { original := ⟨86457, by norm_num⟩, p := 1110959, hp := Block86272.hp1110959, r := 543075, t := 195646, hrt := by decide, hc1 := Block86272.hc11110959, hpExp := Block86272.hpExp1110959, ht := by decide },
  { original := ⟨86458, by norm_num⟩, p := 1110959, hp := Block86272.hp1110959, r := 919716, t := 1024773, hrt := by decide, hc1 := Block86272.hc11110959, hpExp := Block86272.hpExp1110959, ht := by decide },
  { original := ⟨86459, by norm_num⟩, p := 1110971, hp := Block86272.hp1110971, r := 183603, t := 665871, hrt := by decide, hc1 := Block86272.hc11110971, hpExp := Block86272.hpExp1110971, ht := by decide },
  { original := ⟨86460, by norm_num⟩, p := 1110973, hp := Block86272.hp1110973, r := 214871, t := 722736, hrt := by decide, hc1 := Block86272.hc11110973, hpExp := Block86272.hpExp1110973, ht := by decide },
  { original := ⟨86461, by norm_num⟩, p := 1110973, hp := Block86272.hp1110973, r := 427357, t := 676687, hrt := by decide, hc1 := Block86272.hc11110973, hpExp := Block86272.hpExp1110973, ht := by decide },
  { original := ⟨86462, by norm_num⟩, p := 1110973, hp := Block86272.hp1110973, r := 697645, t := 822523, hrt := by decide, hc1 := Block86272.hc11110973, hpExp := Block86272.hpExp1110973, ht := by decide },
  { original := ⟨86463, by norm_num⟩, p := 1110979, hp := Block86272.hp1110979, r := 831307, t := 250321, hrt := by decide, hc1 := Block86272.hc11110979, hpExp := Block86272.hpExp1110979, ht := by decide },
  { original := ⟨86464, by norm_num⟩, p := 1110997, hp := Block86272.hp1110997, r := 1073666, t := 317484, hrt := by decide, hc1 := Block86272.hc11110997, hpExp := Block86272.hpExp1110997, ht := by decide },
  { original := ⟨86465, by norm_num⟩, p := 1111031, hp := Block86272.hp1111031, r := 751380, t := 93505, hrt := by decide, hc1 := Block86272.hc11111031, hpExp := Block86272.hpExp1111031, ht := by decide },
  { original := ⟨86466, by norm_num⟩, p := 1111043, hp := Block86272.hp1111043, r := 777831, t := 1077705, hrt := by decide, hc1 := Block86272.hc11111043, hpExp := Block86272.hpExp1111043, ht := by decide },
  { original := ⟨86467, by norm_num⟩, p := 1111049, hp := Block86272.hp1111049, r := 357837, t := 848766, hrt := by decide, hc1 := Block86272.hc11111049, hpExp := Block86272.hpExp1111049, ht := by decide },
  { original := ⟨86468, by norm_num⟩, p := 1111049, hp := Block86272.hp1111049, r := 419541, t := 621407, hrt := by decide, hc1 := Block86272.hc11111049, hpExp := Block86272.hpExp1111049, ht := by decide },
  { original := ⟨86469, by norm_num⟩, p := 1111049, hp := Block86272.hp1111049, r := 848464, t := 751925, hrt := by decide, hc1 := Block86272.hc11111049, hpExp := Block86272.hpExp1111049, ht := by decide },
  { original := ⟨86470, by norm_num⟩, p := 1111057, hp := Block86272.hp1111057, r := 541117, t := 590845, hrt := by decide, hc1 := Block86272.hc11111057, hpExp := Block86272.hpExp1111057, ht := by decide },
  { original := ⟨86471, by norm_num⟩, p := 1111067, hp := Block86272.hp1111067, r := 554861, t := 259854, hrt := by decide, hc1 := Block86272.hc11111067, hpExp := Block86272.hpExp1111067, ht := by decide },
  { original := ⟨86472, by norm_num⟩, p := 1111081, hp := Block86272.hp1111081, r := 207619, t := 221973, hrt := by decide, hc1 := Block86272.hc11111081, hpExp := Block86272.hpExp1111081, ht := by decide },
  { original := ⟨86473, by norm_num⟩, p := 1111081, hp := Block86272.hp1111081, r := 448756, t := 646047, hrt := by decide, hc1 := Block86272.hc11111081, hpExp := Block86272.hpExp1111081, ht := by decide },
  { original := ⟨86474, by norm_num⟩, p := 1111081, hp := Block86272.hp1111081, r := 903010, t := 243061, hrt := by decide, hc1 := Block86272.hc11111081, hpExp := Block86272.hpExp1111081, ht := by decide },
  { original := ⟨86475, by norm_num⟩, p := 1111087, hp := Block86272.hp1111087, r := 920254, t := 523472, hrt := by decide, hc1 := Block86272.hc11111087, hpExp := Block86272.hpExp1111087, ht := by decide },
  { original := ⟨86476, by norm_num⟩, p := 1111091, hp := Block86272.hp1111091, r := 875659, t := 794582, hrt := by decide, hc1 := Block86272.hc11111091, hpExp := Block86272.hpExp1111091, ht := by decide },
  { original := ⟨86477, by norm_num⟩, p := 1111151, hp := Block86272.hp1111151, r := 121345, t := 745076, hrt := by decide, hc1 := Block86272.hc11111151, hpExp := Block86272.hpExp1111151, ht := by decide },
  { original := ⟨86478, by norm_num⟩, p := 1111151, hp := Block86272.hp1111151, r := 391875, t := 880793, hrt := by decide, hc1 := Block86272.hc11111151, hpExp := Block86272.hpExp1111151, ht := by decide },
  { original := ⟨86479, by norm_num⟩, p := 1111151, hp := Block86272.hp1111151, r := 428647, t := 596433, hrt := by decide, hc1 := Block86272.hc11111151, hpExp := Block86272.hpExp1111151, ht := by decide },
  { original := ⟨86480, by norm_num⟩, p := 1111157, hp := Block86272.hp1111157, r := 1797, t := 1093017, hrt := by decide, hc1 := Block86272.hc11111157, hpExp := Block86272.hpExp1111157, ht := by decide },
  { original := ⟨86481, by norm_num⟩, p := 1111157, hp := Block86272.hp1111157, r := 797818, t := 515122, hrt := by decide, hc1 := Block86272.hc11111157, hpExp := Block86272.hpExp1111157, ht := by decide },
  { original := ⟨86482, by norm_num⟩, p := 1111157, hp := Block86272.hp1111157, r := 1090239, t := 614175, hrt := by decide, hc1 := Block86272.hc11111157, hpExp := Block86272.hpExp1111157, ht := by decide },
  { original := ⟨86483, by norm_num⟩, p := 1111169, hp := Block86272.hp1111169, r := 763959, t := 116089, hrt := by decide, hc1 := Block86272.hc11111169, hpExp := Block86272.hpExp1111169, ht := by decide },
  { original := ⟨86484, by norm_num⟩, p := 1111181, hp := Block86272.hp1111181, r := 447892, t := 849491, hrt := by decide, hc1 := Block86272.hc11111181, hpExp := Block86272.hpExp1111181, ht := by decide },
  { original := ⟨86485, by norm_num⟩, p := 1111181, hp := Block86272.hp1111181, r := 515379, t := 996567, hrt := by decide, hc1 := Block86272.hc11111181, hpExp := Block86272.hpExp1111181, ht := by decide },
  { original := ⟨86486, by norm_num⟩, p := 1111181, hp := Block86272.hp1111181, r := 655887, t := 376304, hrt := by decide, hc1 := Block86272.hc11111181, hpExp := Block86272.hpExp1111181, ht := by decide },
  { original := ⟨86487, by norm_num⟩, p := 1111189, hp := Block86272.hp1111189, r := 1007696, t := 620145, hrt := by decide, hc1 := Block86272.hc11111189, hpExp := Block86272.hpExp1111189, ht := by decide },
  { original := ⟨86488, by norm_num⟩, p := 1111219, hp := Block86272.hp1111219, r := 775021, t := 568340, hrt := by decide, hc1 := Block86272.hc11111219, hpExp := Block86272.hpExp1111219, ht := by decide },
  { original := ⟨86489, by norm_num⟩, p := 1111219, hp := Block86272.hp1111219, r := 816794, t := 441463, hrt := by decide, hc1 := Block86272.hc11111219, hpExp := Block86272.hpExp1111219, ht := by decide },
  { original := ⟨86490, by norm_num⟩, p := 1111219, hp := Block86272.hp1111219, r := 1061780, t := 101416, hrt := by decide, hc1 := Block86272.hc11111219, hpExp := Block86272.hpExp1111219, ht := by decide },
  { original := ⟨86491, by norm_num⟩, p := 1111247, hp := Block86272.hp1111247, r := 429763, t := 359503, hrt := by decide, hc1 := Block86272.hc11111247, hpExp := Block86272.hpExp1111247, ht := by decide },
  { original := ⟨86492, by norm_num⟩, p := 1111289, hp := Block86272.hp1111289, r := 1026065, t := 608657, hrt := by decide, hc1 := Block86272.hc11111289, hpExp := Block86272.hpExp1111289, ht := by decide },
  { original := ⟨86493, by norm_num⟩, p := 1111333, hp := Block86272.hp1111333, r := 724459, t := 224277, hrt := by decide, hc1 := Block86272.hc11111333, hpExp := Block86272.hpExp1111333, ht := by decide },
  { original := ⟨86494, by norm_num⟩, p := 1111339, hp := Block86272.hp1111339, r := 830413, t := 754022, hrt := by decide, hc1 := Block86272.hc11111339, hpExp := Block86272.hpExp1111339, ht := by decide },
  { original := ⟨86495, by norm_num⟩, p := 1111361, hp := Block86272.hp1111361, r := 192026, t := 342241, hrt := by decide, hc1 := Block86272.hc11111361, hpExp := Block86272.hpExp1111361, ht := by decide },
  { original := ⟨86496, by norm_num⟩, p := 1111361, hp := Block86272.hp1111361, r := 254925, t := 520740, hrt := by decide, hc1 := Block86272.hc11111361, hpExp := Block86272.hpExp1111361, ht := by decide },
  { original := ⟨86497, by norm_num⟩, p := 1111361, hp := Block86272.hp1111361, r := 1016734, t := 248380, hrt := by decide, hc1 := Block86272.hc11111361, hpExp := Block86272.hpExp1111361, ht := by decide },
  { original := ⟨86498, by norm_num⟩, p := 1111379, hp := Block86272.hp1111379, r := 308699, t := 899759, hrt := by decide, hc1 := Block86272.hc11111379, hpExp := Block86272.hpExp1111379, ht := by decide },
  { original := ⟨86499, by norm_num⟩, p := 1111379, hp := Block86272.hp1111379, r := 752153, t := 474562, hrt := by decide, hc1 := Block86272.hc11111379, hpExp := Block86272.hpExp1111379, ht := by decide },
  { original := ⟨86500, by norm_num⟩, p := 1111379, hp := Block86272.hp1111379, r := 958330, t := 848437, hrt := by decide, hc1 := Block86272.hc11111379, hpExp := Block86272.hpExp1111379, ht := by decide },
  { original := ⟨86501, by norm_num⟩, p := 1111393, hp := Block86272.hp1111393, r := 17460, t := 511449, hrt := by decide, hc1 := Block86272.hc11111393, hpExp := Block86272.hpExp1111393, ht := by decide },
  { original := ⟨86502, by norm_num⟩, p := 1111399, hp := Block86272.hp1111399, r := 891799, t := 870616, hrt := by decide, hc1 := Block86272.hc11111399, hpExp := Block86272.hpExp1111399, ht := by decide },
  { original := ⟨86503, by norm_num⟩, p := 1111423, hp := Block86272.hp1111423, r := 257156, t := 336416, hrt := by decide, hc1 := Block86272.hc11111423, hpExp := Block86272.hpExp1111423, ht := by decide },
  { original := ⟨86504, by norm_num⟩, p := 1111423, hp := Block86272.hp1111423, r := 617525, t := 101508, hrt := by decide, hc1 := Block86272.hc11111423, hpExp := Block86272.hpExp1111423, ht := by decide },
  { original := ⟨86505, by norm_num⟩, p := 1111423, hp := Block86272.hp1111423, r := 730840, t := 673499, hrt := by decide, hc1 := Block86272.hc11111423, hpExp := Block86272.hpExp1111423, ht := by decide },
  { original := ⟨86506, by norm_num⟩, p := 1111427, hp := Block86272.hp1111427, r := 720848, t := 764240, hrt := by decide, hc1 := Block86272.hc11111427, hpExp := Block86272.hpExp1111427, ht := by decide },
  { original := ⟨86507, by norm_num⟩, p := 1111489, hp := Block86272.hp1111489, r := 564646, t := 384250, hrt := by decide, hc1 := Block86272.hc11111489, hpExp := Block86272.hpExp1111489, ht := by decide },
  { original := ⟨86508, by norm_num⟩, p := 1111489, hp := Block86272.hp1111489, r := 701944, t := 602415, hrt := by decide, hc1 := Block86272.hc11111489, hpExp := Block86272.hpExp1111489, ht := by decide },
  { original := ⟨86509, by norm_num⟩, p := 1111489, hp := Block86272.hp1111489, r := 756646, t := 124824, hrt := by decide, hc1 := Block86272.hc11111489, hpExp := Block86272.hpExp1111489, ht := by decide },
  { original := ⟨86510, by norm_num⟩, p := 1111531, hp := Block86272.hp1111531, r := 67845, t := 895008, hrt := by decide, hc1 := Block86272.hc11111531, hpExp := Block86272.hpExp1111531, ht := by decide },
  { original := ⟨86511, by norm_num⟩, p := 1111531, hp := Block86272.hp1111531, r := 583004, t := 931743, hrt := by decide, hc1 := Block86272.hc11111531, hpExp := Block86272.hpExp1111531, ht := by decide },
  { original := ⟨86512, by norm_num⟩, p := 1111531, hp := Block86272.hp1111531, r := 1003211, t := 396311, hrt := by decide, hc1 := Block86272.hc11111531, hpExp := Block86272.hpExp1111531, ht := by decide },
  { original := ⟨86513, by norm_num⟩, p := 1111543, hp := Block86272.hp1111543, r := 320327, t := 664511, hrt := by decide, hc1 := Block86272.hc11111543, hpExp := Block86272.hpExp1111543, ht := by decide },
  { original := ⟨86514, by norm_num⟩, p := 1111543, hp := Block86272.hp1111543, r := 648113, t := 687563, hrt := by decide, hc1 := Block86272.hc11111543, hpExp := Block86272.hpExp1111543, ht := by decide },
  { original := ⟨86515, by norm_num⟩, p := 1111543, hp := Block86272.hp1111543, r := 903663, t := 871012, hrt := by decide, hc1 := Block86272.hc11111543, hpExp := Block86272.hpExp1111543, ht := by decide },
  { original := ⟨86516, by norm_num⟩, p := 1111547, hp := Block86272.hp1111547, r := 758099, t := 396400, hrt := by decide, hc1 := Block86272.hc11111547, hpExp := Block86272.hpExp1111547, ht := by decide },
  { original := ⟨86517, by norm_num⟩, p := 1111559, hp := Block86272.hp1111559, r := 67080, t := 1028364, hrt := by decide, hc1 := Block86272.hc11111559, hpExp := Block86272.hpExp1111559, ht := by decide },
  { original := ⟨86518, by norm_num⟩, p := 1111559, hp := Block86272.hp1111559, r := 275173, t := 615076, hrt := by decide, hc1 := Block86272.hc11111559, hpExp := Block86272.hpExp1111559, ht := by decide },
  { original := ⟨86519, by norm_num⟩, p := 1111559, hp := Block86272.hp1111559, r := 1088818, t := 579678, hrt := by decide, hc1 := Block86272.hc11111559, hpExp := Block86272.hpExp1111559, ht := by decide },
  { original := ⟨86520, by norm_num⟩, p := 1111573, hp := Block86272.hp1111573, r := 180343, t := 772289, hrt := by decide, hc1 := Block86272.hc11111573, hpExp := Block86272.hpExp1111573, ht := by decide },
  { original := ⟨86521, by norm_num⟩, p := 1111573, hp := Block86272.hp1111573, r := 306958, t := 219379, hrt := by decide, hc1 := Block86272.hc11111573, hpExp := Block86272.hpExp1111573, ht := by decide },
  { original := ⟨86522, by norm_num⟩, p := 1111573, hp := Block86272.hp1111573, r := 502029, t := 119905, hrt := by decide, hc1 := Block86272.hc11111573, hpExp := Block86272.hpExp1111573, ht := by decide },
  { original := ⟨86523, by norm_num⟩, p := 1111577, hp := Block86272.hp1111577, r := 3780, t := 10664, hrt := by decide, hc1 := Block86272.hc11111577, hpExp := Block86272.hpExp1111577, ht := by decide },
  { original := ⟨86524, by norm_num⟩, p := 1111577, hp := Block86272.hp1111577, r := 136577, t := 1110685, hrt := by decide, hc1 := Block86272.hc11111577, hpExp := Block86272.hpExp1111577, ht := by decide },
  { original := ⟨86525, by norm_num⟩, p := 1111577, hp := Block86272.hp1111577, r := 499491, t := 1101805, hrt := by decide, hc1 := Block86272.hc11111577, hpExp := Block86272.hpExp1111577, ht := by decide },
  { original := ⟨86526, by norm_num⟩, p := 1111637, hp := Block86272.hp1111637, r := 275579, t := 190237, hrt := by decide, hc1 := Block86272.hc11111637, hpExp := Block86272.hpExp1111637, ht := by decide },
  { original := ⟨86527, by norm_num⟩, p := 1111637, hp := Block86272.hp1111637, r := 585750, t := 228266, hrt := by decide, hc1 := Block86272.hc11111637, hpExp := Block86272.hpExp1111637, ht := by decide },
  { original := ⟨86528, by norm_num⟩, p := 1111637, hp := Block86272.hp1111637, r := 789297, t := 693134, hrt := by decide, hc1 := Block86272.hc11111637, hpExp := Block86272.hpExp1111637, ht := by decide },
  { original := ⟨86529, by norm_num⟩, p := 1111651, hp := Block86272.hp1111651, r := 795128, t := 128105, hrt := by decide, hc1 := Block86272.hc11111651, hpExp := Block86272.hpExp1111651, ht := by decide },
  { original := ⟨86530, by norm_num⟩, p := 1111661, hp := Block86272.hp1111661, r := 965587, t := 505987, hrt := by decide, hc1 := Block86272.hc11111661, hpExp := Block86272.hpExp1111661, ht := by decide },
  { original := ⟨86531, by norm_num⟩, p := 1111667, hp := Block86272.hp1111667, r := 335957, t := 892449, hrt := by decide, hc1 := Block86272.hc11111667, hpExp := Block86272.hpExp1111667, ht := by decide },
  { original := ⟨86532, by norm_num⟩, p := 1111673, hp := Block86272.hp1111673, r := 33522, t := 927018, hrt := by decide, hc1 := Block86272.hc11111673, hpExp := Block86272.hpExp1111673, ht := by decide },
  { original := ⟨86533, by norm_num⟩, p := 1111673, hp := Block86272.hp1111673, r := 338514, t := 1099390, hrt := by decide, hc1 := Block86272.hc11111673, hpExp := Block86272.hpExp1111673, ht := by decide },
  { original := ⟨86534, by norm_num⟩, p := 1111673, hp := Block86272.hp1111673, r := 863282, t := 196938, hrt := by decide, hc1 := Block86272.hc11111673, hpExp := Block86272.hpExp1111673, ht := by decide },
  { original := ⟨86535, by norm_num⟩, p := 1111711, hp := Block86272.hp1111711, r := 800380, t := 626314, hrt := by decide, hc1 := Block86272.hc11111711, hpExp := Block86272.hpExp1111711, ht := by decide },
  { original := ⟨86536, by norm_num⟩, p := 1111727, hp := Block86272.hp1111727, r := 521297, t := 497882, hrt := by decide, hc1 := Block86272.hc11111727, hpExp := Block86272.hpExp1111727, ht := by decide },
  { original := ⟨86537, by norm_num⟩, p := 1111741, hp := Block86272.hp1111741, r := 586804, t := 946809, hrt := by decide, hc1 := Block86272.hc11111741, hpExp := Block86272.hpExp1111741, ht := by decide },
  { original := ⟨86538, by norm_num⟩, p := 1111757, hp := Block86272.hp1111757, r := 548222, t := 368675, hrt := by decide, hc1 := Block86272.hc11111757, hpExp := Block86272.hpExp1111757, ht := by decide },
  { original := ⟨86539, by norm_num⟩, p := 1111771, hp := Block86272.hp1111771, r := 638395, t := 328281, hrt := by decide, hc1 := Block86272.hc11111771, hpExp := Block86272.hpExp1111771, ht := by decide },
  { original := ⟨86540, by norm_num⟩, p := 1111787, hp := Block86272.hp1111787, r := 699831, t := 48852, hrt := by decide, hc1 := Block86272.hc11111787, hpExp := Block86272.hpExp1111787, ht := by decide },
  { original := ⟨86541, by norm_num⟩, p := 1111787, hp := Block86272.hp1111787, r := 858142, t := 1098083, hrt := by decide, hc1 := Block86272.hc11111787, hpExp := Block86272.hpExp1111787, ht := by decide },
  { original := ⟨86542, by norm_num⟩, p := 1111787, hp := Block86272.hp1111787, r := 1038241, t := 1076639, hrt := by decide, hc1 := Block86272.hc11111787, hpExp := Block86272.hpExp1111787, ht := by decide },
  { original := ⟨86543, by norm_num⟩, p := 1111801, hp := Block86272.hp1111801, r := 673719, t := 746367, hrt := by decide, hc1 := Block86272.hc11111801, hpExp := Block86272.hpExp1111801, ht := by decide },
  { original := ⟨86544, by norm_num⟩, p := 1111841, hp := Block86272.hp1111841, r := 57964, t := 667606, hrt := by decide, hc1 := Block86272.hc11111841, hpExp := Block86272.hpExp1111841, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime86272 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert86272 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert86272_original : CertSeq 86272 cert86272 := by intro i; fin_cases i <;> rfl

theorem cert86272_rawRoot (i : Fin 256) : rawEval (cert86272 i).p (cert86272 i).r = 0 := by
  exact cert_rawRoot (cert86272 i)

@[simp] theorem prime86272_absNorm (i : Fin 256) :
    (prime86272 i).asIdeal.absNorm = (cert86272 i).p := by
  simp [prime86272]

@[simp] theorem prime86272_inertiaDeg (i : Fin 256) :
    (prime86272 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime86272]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert86272_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert86272_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime86272_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime86272_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
