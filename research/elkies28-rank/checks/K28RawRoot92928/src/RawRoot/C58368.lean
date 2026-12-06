import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block58368
theorem hp727399 : Nat.Prime 727399 := by norm_num
theorem hc1727399 : (K28Cubic.c1 : ZMod 727399) ≠ 0 := by decide
theorem hpExp727399 : ¬ 727399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727409 : Nat.Prime 727409 := by norm_num
theorem hc1727409 : (K28Cubic.c1 : ZMod 727409) ≠ 0 := by decide
theorem hpExp727409 : ¬ 727409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727427 : Nat.Prime 727427 := by norm_num
theorem hc1727427 : (K28Cubic.c1 : ZMod 727427) ≠ 0 := by decide
theorem hpExp727427 : ¬ 727427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727451 : Nat.Prime 727451 := by norm_num
theorem hc1727451 : (K28Cubic.c1 : ZMod 727451) ≠ 0 := by decide
theorem hpExp727451 : ¬ 727451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727459 : Nat.Prime 727459 := by norm_num
theorem hc1727459 : (K28Cubic.c1 : ZMod 727459) ≠ 0 := by decide
theorem hpExp727459 : ¬ 727459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727471 : Nat.Prime 727471 := by norm_num
theorem hc1727471 : (K28Cubic.c1 : ZMod 727471) ≠ 0 := by decide
theorem hpExp727471 : ¬ 727471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727487 : Nat.Prime 727487 := by norm_num
theorem hc1727487 : (K28Cubic.c1 : ZMod 727487) ≠ 0 := by decide
theorem hpExp727487 : ¬ 727487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727499 : Nat.Prime 727499 := by norm_num
theorem hc1727499 : (K28Cubic.c1 : ZMod 727499) ≠ 0 := by decide
theorem hpExp727499 : ¬ 727499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727541 : Nat.Prime 727541 := by norm_num
theorem hc1727541 : (K28Cubic.c1 : ZMod 727541) ≠ 0 := by decide
theorem hpExp727541 : ¬ 727541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727577 : Nat.Prime 727577 := by norm_num
theorem hc1727577 : (K28Cubic.c1 : ZMod 727577) ≠ 0 := by decide
theorem hpExp727577 : ¬ 727577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727613 : Nat.Prime 727613 := by norm_num
theorem hc1727613 : (K28Cubic.c1 : ZMod 727613) ≠ 0 := by decide
theorem hpExp727613 : ¬ 727613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727633 : Nat.Prime 727633 := by norm_num
theorem hc1727633 : (K28Cubic.c1 : ZMod 727633) ≠ 0 := by decide
theorem hpExp727633 : ¬ 727633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727667 : Nat.Prime 727667 := by norm_num
theorem hc1727667 : (K28Cubic.c1 : ZMod 727667) ≠ 0 := by decide
theorem hpExp727667 : ¬ 727667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727703 : Nat.Prime 727703 := by norm_num
theorem hc1727703 : (K28Cubic.c1 : ZMod 727703) ≠ 0 := by decide
theorem hpExp727703 : ¬ 727703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727717 : Nat.Prime 727717 := by norm_num
theorem hc1727717 : (K28Cubic.c1 : ZMod 727717) ≠ 0 := by decide
theorem hpExp727717 : ¬ 727717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727729 : Nat.Prime 727729 := by norm_num
theorem hc1727729 : (K28Cubic.c1 : ZMod 727729) ≠ 0 := by decide
theorem hpExp727729 : ¬ 727729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727733 : Nat.Prime 727733 := by norm_num
theorem hc1727733 : (K28Cubic.c1 : ZMod 727733) ≠ 0 := by decide
theorem hpExp727733 : ¬ 727733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727759 : Nat.Prime 727759 := by norm_num
theorem hc1727759 : (K28Cubic.c1 : ZMod 727759) ≠ 0 := by decide
theorem hpExp727759 : ¬ 727759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727763 : Nat.Prime 727763 := by norm_num
theorem hc1727763 : (K28Cubic.c1 : ZMod 727763) ≠ 0 := by decide
theorem hpExp727763 : ¬ 727763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727777 : Nat.Prime 727777 := by norm_num
theorem hc1727777 : (K28Cubic.c1 : ZMod 727777) ≠ 0 := by decide
theorem hpExp727777 : ¬ 727777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727781 : Nat.Prime 727781 := by norm_num
theorem hc1727781 : (K28Cubic.c1 : ZMod 727781) ≠ 0 := by decide
theorem hpExp727781 : ¬ 727781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727817 : Nat.Prime 727817 := by norm_num
theorem hc1727817 : (K28Cubic.c1 : ZMod 727817) ≠ 0 := by decide
theorem hpExp727817 : ¬ 727817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727823 : Nat.Prime 727823 := by norm_num
theorem hc1727823 : (K28Cubic.c1 : ZMod 727823) ≠ 0 := by decide
theorem hpExp727823 : ¬ 727823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727843 : Nat.Prime 727843 := by norm_num
theorem hc1727843 : (K28Cubic.c1 : ZMod 727843) ≠ 0 := by decide
theorem hpExp727843 : ¬ 727843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727847 : Nat.Prime 727847 := by norm_num
theorem hc1727847 : (K28Cubic.c1 : ZMod 727847) ≠ 0 := by decide
theorem hpExp727847 : ¬ 727847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727877 : Nat.Prime 727877 := by norm_num
theorem hc1727877 : (K28Cubic.c1 : ZMod 727877) ≠ 0 := by decide
theorem hpExp727877 : ¬ 727877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727879 : Nat.Prime 727879 := by norm_num
theorem hc1727879 : (K28Cubic.c1 : ZMod 727879) ≠ 0 := by decide
theorem hpExp727879 : ¬ 727879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727891 : Nat.Prime 727891 := by norm_num
theorem hc1727891 : (K28Cubic.c1 : ZMod 727891) ≠ 0 := by decide
theorem hpExp727891 : ¬ 727891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727939 : Nat.Prime 727939 := by norm_num
theorem hc1727939 : (K28Cubic.c1 : ZMod 727939) ≠ 0 := by decide
theorem hpExp727939 : ¬ 727939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727981 : Nat.Prime 727981 := by norm_num
theorem hc1727981 : (K28Cubic.c1 : ZMod 727981) ≠ 0 := by decide
theorem hpExp727981 : ¬ 727981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727997 : Nat.Prime 727997 := by norm_num
theorem hc1727997 : (K28Cubic.c1 : ZMod 727997) ≠ 0 := by decide
theorem hpExp727997 : ¬ 727997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728003 : Nat.Prime 728003 := by norm_num
theorem hc1728003 : (K28Cubic.c1 : ZMod 728003) ≠ 0 := by decide
theorem hpExp728003 : ¬ 728003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728027 : Nat.Prime 728027 := by norm_num
theorem hc1728027 : (K28Cubic.c1 : ZMod 728027) ≠ 0 := by decide
theorem hpExp728027 : ¬ 728027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728047 : Nat.Prime 728047 := by norm_num
theorem hc1728047 : (K28Cubic.c1 : ZMod 728047) ≠ 0 := by decide
theorem hpExp728047 : ¬ 728047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728087 : Nat.Prime 728087 := by norm_num
theorem hc1728087 : (K28Cubic.c1 : ZMod 728087) ≠ 0 := by decide
theorem hpExp728087 : ¬ 728087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728113 : Nat.Prime 728113 := by norm_num
theorem hc1728113 : (K28Cubic.c1 : ZMod 728113) ≠ 0 := by decide
theorem hpExp728113 : ¬ 728113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728173 : Nat.Prime 728173 := by norm_num
theorem hc1728173 : (K28Cubic.c1 : ZMod 728173) ≠ 0 := by decide
theorem hpExp728173 : ¬ 728173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728191 : Nat.Prime 728191 := by norm_num
theorem hc1728191 : (K28Cubic.c1 : ZMod 728191) ≠ 0 := by decide
theorem hpExp728191 : ¬ 728191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728207 : Nat.Prime 728207 := by norm_num
theorem hc1728207 : (K28Cubic.c1 : ZMod 728207) ≠ 0 := by decide
theorem hpExp728207 : ¬ 728207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728209 : Nat.Prime 728209 := by norm_num
theorem hc1728209 : (K28Cubic.c1 : ZMod 728209) ≠ 0 := by decide
theorem hpExp728209 : ¬ 728209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728267 : Nat.Prime 728267 := by norm_num
theorem hc1728267 : (K28Cubic.c1 : ZMod 728267) ≠ 0 := by decide
theorem hpExp728267 : ¬ 728267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728269 : Nat.Prime 728269 := by norm_num
theorem hc1728269 : (K28Cubic.c1 : ZMod 728269) ≠ 0 := by decide
theorem hpExp728269 : ¬ 728269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728293 : Nat.Prime 728293 := by norm_num
theorem hc1728293 : (K28Cubic.c1 : ZMod 728293) ≠ 0 := by decide
theorem hpExp728293 : ¬ 728293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728303 : Nat.Prime 728303 := by norm_num
theorem hc1728303 : (K28Cubic.c1 : ZMod 728303) ≠ 0 := by decide
theorem hpExp728303 : ¬ 728303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728317 : Nat.Prime 728317 := by norm_num
theorem hc1728317 : (K28Cubic.c1 : ZMod 728317) ≠ 0 := by decide
theorem hpExp728317 : ¬ 728317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728369 : Nat.Prime 728369 := by norm_num
theorem hc1728369 : (K28Cubic.c1 : ZMod 728369) ≠ 0 := by decide
theorem hpExp728369 : ¬ 728369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728381 : Nat.Prime 728381 := by norm_num
theorem hc1728381 : (K28Cubic.c1 : ZMod 728381) ≠ 0 := by decide
theorem hpExp728381 : ¬ 728381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728417 : Nat.Prime 728417 := by norm_num
theorem hc1728417 : (K28Cubic.c1 : ZMod 728417) ≠ 0 := by decide
theorem hpExp728417 : ¬ 728417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728437 : Nat.Prime 728437 := by norm_num
theorem hc1728437 : (K28Cubic.c1 : ZMod 728437) ≠ 0 := by decide
theorem hpExp728437 : ¬ 728437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728471 : Nat.Prime 728471 := by norm_num
theorem hc1728471 : (K28Cubic.c1 : ZMod 728471) ≠ 0 := by decide
theorem hpExp728471 : ¬ 728471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728489 : Nat.Prime 728489 := by norm_num
theorem hc1728489 : (K28Cubic.c1 : ZMod 728489) ≠ 0 := by decide
theorem hpExp728489 : ¬ 728489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728527 : Nat.Prime 728527 := by norm_num
theorem hc1728527 : (K28Cubic.c1 : ZMod 728527) ≠ 0 := by decide
theorem hpExp728527 : ¬ 728527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728537 : Nat.Prime 728537 := by norm_num
theorem hc1728537 : (K28Cubic.c1 : ZMod 728537) ≠ 0 := by decide
theorem hpExp728537 : ¬ 728537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728551 : Nat.Prime 728551 := by norm_num
theorem hc1728551 : (K28Cubic.c1 : ZMod 728551) ≠ 0 := by decide
theorem hpExp728551 : ¬ 728551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728561 : Nat.Prime 728561 := by norm_num
theorem hc1728561 : (K28Cubic.c1 : ZMod 728561) ≠ 0 := by decide
theorem hpExp728561 : ¬ 728561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728579 : Nat.Prime 728579 := by norm_num
theorem hc1728579 : (K28Cubic.c1 : ZMod 728579) ≠ 0 := by decide
theorem hpExp728579 : ¬ 728579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728627 : Nat.Prime 728627 := by norm_num
theorem hc1728627 : (K28Cubic.c1 : ZMod 728627) ≠ 0 := by decide
theorem hpExp728627 : ¬ 728627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728639 : Nat.Prime 728639 := by norm_num
theorem hc1728639 : (K28Cubic.c1 : ZMod 728639) ≠ 0 := by decide
theorem hpExp728639 : ¬ 728639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728647 : Nat.Prime 728647 := by norm_num
theorem hc1728647 : (K28Cubic.c1 : ZMod 728647) ≠ 0 := by decide
theorem hpExp728647 : ¬ 728647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728659 : Nat.Prime 728659 := by norm_num
theorem hc1728659 : (K28Cubic.c1 : ZMod 728659) ≠ 0 := by decide
theorem hpExp728659 : ¬ 728659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728681 : Nat.Prime 728681 := by norm_num
theorem hc1728681 : (K28Cubic.c1 : ZMod 728681) ≠ 0 := by decide
theorem hpExp728681 : ¬ 728681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728699 : Nat.Prime 728699 := by norm_num
theorem hc1728699 : (K28Cubic.c1 : ZMod 728699) ≠ 0 := by decide
theorem hpExp728699 : ¬ 728699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728701 : Nat.Prime 728701 := by norm_num
theorem hc1728701 : (K28Cubic.c1 : ZMod 728701) ≠ 0 := by decide
theorem hpExp728701 : ¬ 728701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728723 : Nat.Prime 728723 := by norm_num
theorem hc1728723 : (K28Cubic.c1 : ZMod 728723) ≠ 0 := by decide
theorem hpExp728723 : ¬ 728723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728729 : Nat.Prime 728729 := by norm_num
theorem hc1728729 : (K28Cubic.c1 : ZMod 728729) ≠ 0 := by decide
theorem hpExp728729 : ¬ 728729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728731 : Nat.Prime 728731 := by norm_num
theorem hc1728731 : (K28Cubic.c1 : ZMod 728731) ≠ 0 := by decide
theorem hpExp728731 : ¬ 728731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728743 : Nat.Prime 728743 := by norm_num
theorem hc1728743 : (K28Cubic.c1 : ZMod 728743) ≠ 0 := by decide
theorem hpExp728743 : ¬ 728743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728771 : Nat.Prime 728771 := by norm_num
theorem hc1728771 : (K28Cubic.c1 : ZMod 728771) ≠ 0 := by decide
theorem hpExp728771 : ¬ 728771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728809 : Nat.Prime 728809 := by norm_num
theorem hc1728809 : (K28Cubic.c1 : ZMod 728809) ≠ 0 := by decide
theorem hpExp728809 : ¬ 728809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728831 : Nat.Prime 728831 := by norm_num
theorem hc1728831 : (K28Cubic.c1 : ZMod 728831) ≠ 0 := by decide
theorem hpExp728831 : ¬ 728831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728837 : Nat.Prime 728837 := by norm_num
theorem hc1728837 : (K28Cubic.c1 : ZMod 728837) ≠ 0 := by decide
theorem hpExp728837 : ¬ 728837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728839 : Nat.Prime 728839 := by norm_num
theorem hc1728839 : (K28Cubic.c1 : ZMod 728839) ≠ 0 := by decide
theorem hpExp728839 : ¬ 728839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728869 : Nat.Prime 728869 := by norm_num
theorem hc1728869 : (K28Cubic.c1 : ZMod 728869) ≠ 0 := by decide
theorem hpExp728869 : ¬ 728869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728873 : Nat.Prime 728873 := by norm_num
theorem hc1728873 : (K28Cubic.c1 : ZMod 728873) ≠ 0 := by decide
theorem hpExp728873 : ¬ 728873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728891 : Nat.Prime 728891 := by norm_num
theorem hc1728891 : (K28Cubic.c1 : ZMod 728891) ≠ 0 := by decide
theorem hpExp728891 : ¬ 728891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728921 : Nat.Prime 728921 := by norm_num
theorem hc1728921 : (K28Cubic.c1 : ZMod 728921) ≠ 0 := by decide
theorem hpExp728921 : ¬ 728921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728927 : Nat.Prime 728927 := by norm_num
theorem hc1728927 : (K28Cubic.c1 : ZMod 728927) ≠ 0 := by decide
theorem hpExp728927 : ¬ 728927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728953 : Nat.Prime 728953 := by norm_num
theorem hc1728953 : (K28Cubic.c1 : ZMod 728953) ≠ 0 := by decide
theorem hpExp728953 : ¬ 728953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728969 : Nat.Prime 728969 := by norm_num
theorem hc1728969 : (K28Cubic.c1 : ZMod 728969) ≠ 0 := by decide
theorem hpExp728969 : ¬ 728969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728971 : Nat.Prime 728971 := by norm_num
theorem hc1728971 : (K28Cubic.c1 : ZMod 728971) ≠ 0 := by decide
theorem hpExp728971 : ¬ 728971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp728993 : Nat.Prime 728993 := by norm_num
theorem hc1728993 : (K28Cubic.c1 : ZMod 728993) ≠ 0 := by decide
theorem hpExp728993 : ¬ 728993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 728993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729019 : Nat.Prime 729019 := by norm_num
theorem hc1729019 : (K28Cubic.c1 : ZMod 729019) ≠ 0 := by decide
theorem hpExp729019 : ¬ 729019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729023 : Nat.Prime 729023 := by norm_num
theorem hc1729023 : (K28Cubic.c1 : ZMod 729023) ≠ 0 := by decide
theorem hpExp729023 : ¬ 729023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729037 : Nat.Prime 729037 := by norm_num
theorem hc1729037 : (K28Cubic.c1 : ZMod 729037) ≠ 0 := by decide
theorem hpExp729037 : ¬ 729037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729059 : Nat.Prime 729059 := by norm_num
theorem hc1729059 : (K28Cubic.c1 : ZMod 729059) ≠ 0 := by decide
theorem hpExp729059 : ¬ 729059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729073 : Nat.Prime 729073 := by norm_num
theorem hc1729073 : (K28Cubic.c1 : ZMod 729073) ≠ 0 := by decide
theorem hpExp729073 : ¬ 729073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729139 : Nat.Prime 729139 := by norm_num
theorem hc1729139 : (K28Cubic.c1 : ZMod 729139) ≠ 0 := by decide
theorem hpExp729139 : ¬ 729139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729143 : Nat.Prime 729143 := by norm_num
theorem hc1729143 : (K28Cubic.c1 : ZMod 729143) ≠ 0 := by decide
theorem hpExp729143 : ¬ 729143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729199 : Nat.Prime 729199 := by norm_num
theorem hc1729199 : (K28Cubic.c1 : ZMod 729199) ≠ 0 := by decide
theorem hpExp729199 : ¬ 729199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729203 : Nat.Prime 729203 := by norm_num
theorem hc1729203 : (K28Cubic.c1 : ZMod 729203) ≠ 0 := by decide
theorem hpExp729203 : ¬ 729203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729269 : Nat.Prime 729269 := by norm_num
theorem hc1729269 : (K28Cubic.c1 : ZMod 729269) ≠ 0 := by decide
theorem hpExp729269 : ¬ 729269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729271 : Nat.Prime 729271 := by norm_num
theorem hc1729271 : (K28Cubic.c1 : ZMod 729271) ≠ 0 := by decide
theorem hpExp729271 : ¬ 729271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729293 : Nat.Prime 729293 := by norm_num
theorem hc1729293 : (K28Cubic.c1 : ZMod 729293) ≠ 0 := by decide
theorem hpExp729293 : ¬ 729293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729329 : Nat.Prime 729329 := by norm_num
theorem hc1729329 : (K28Cubic.c1 : ZMod 729329) ≠ 0 := by decide
theorem hpExp729329 : ¬ 729329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729331 : Nat.Prime 729331 := by norm_num
theorem hc1729331 : (K28Cubic.c1 : ZMod 729331) ≠ 0 := by decide
theorem hpExp729331 : ¬ 729331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729359 : Nat.Prime 729359 := by norm_num
theorem hc1729359 : (K28Cubic.c1 : ZMod 729359) ≠ 0 := by decide
theorem hpExp729359 : ¬ 729359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729367 : Nat.Prime 729367 := by norm_num
theorem hc1729367 : (K28Cubic.c1 : ZMod 729367) ≠ 0 := by decide
theorem hpExp729367 : ¬ 729367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729371 : Nat.Prime 729371 := by norm_num
theorem hc1729371 : (K28Cubic.c1 : ZMod 729371) ≠ 0 := by decide
theorem hpExp729371 : ¬ 729371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729373 : Nat.Prime 729373 := by norm_num
theorem hc1729373 : (K28Cubic.c1 : ZMod 729373) ≠ 0 := by decide
theorem hpExp729373 : ¬ 729373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729389 : Nat.Prime 729389 := by norm_num
theorem hc1729389 : (K28Cubic.c1 : ZMod 729389) ≠ 0 := by decide
theorem hpExp729389 : ¬ 729389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729403 : Nat.Prime 729403 := by norm_num
theorem hc1729403 : (K28Cubic.c1 : ZMod 729403) ≠ 0 := by decide
theorem hpExp729403 : ¬ 729403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729413 : Nat.Prime 729413 := by norm_num
theorem hc1729413 : (K28Cubic.c1 : ZMod 729413) ≠ 0 := by decide
theorem hpExp729413 : ¬ 729413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729451 : Nat.Prime 729451 := by norm_num
theorem hc1729451 : (K28Cubic.c1 : ZMod 729451) ≠ 0 := by decide
theorem hpExp729451 : ¬ 729451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729457 : Nat.Prime 729457 := by norm_num
theorem hc1729457 : (K28Cubic.c1 : ZMod 729457) ≠ 0 := by decide
theorem hpExp729457 : ¬ 729457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729473 : Nat.Prime 729473 := by norm_num
theorem hc1729473 : (K28Cubic.c1 : ZMod 729473) ≠ 0 := by decide
theorem hpExp729473 : ¬ 729473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729493 : Nat.Prime 729493 := by norm_num
theorem hc1729493 : (K28Cubic.c1 : ZMod 729493) ≠ 0 := by decide
theorem hpExp729493 : ¬ 729493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729503 : Nat.Prime 729503 := by norm_num
theorem hc1729503 : (K28Cubic.c1 : ZMod 729503) ≠ 0 := by decide
theorem hpExp729503 : ¬ 729503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729511 : Nat.Prime 729511 := by norm_num
theorem hc1729511 : (K28Cubic.c1 : ZMod 729511) ≠ 0 := by decide
theorem hpExp729511 : ¬ 729511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729527 : Nat.Prime 729527 := by norm_num
theorem hc1729527 : (K28Cubic.c1 : ZMod 729527) ≠ 0 := by decide
theorem hpExp729527 : ¬ 729527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729569 : Nat.Prime 729569 := by norm_num
theorem hc1729569 : (K28Cubic.c1 : ZMod 729569) ≠ 0 := by decide
theorem hpExp729569 : ¬ 729569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729571 : Nat.Prime 729571 := by norm_num
theorem hc1729571 : (K28Cubic.c1 : ZMod 729571) ≠ 0 := by decide
theorem hpExp729571 : ¬ 729571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729577 : Nat.Prime 729577 := by norm_num
theorem hc1729577 : (K28Cubic.c1 : ZMod 729577) ≠ 0 := by decide
theorem hpExp729577 : ¬ 729577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729587 : Nat.Prime 729587 := by norm_num
theorem hc1729587 : (K28Cubic.c1 : ZMod 729587) ≠ 0 := by decide
theorem hpExp729587 : ¬ 729587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729601 : Nat.Prime 729601 := by norm_num
theorem hc1729601 : (K28Cubic.c1 : ZMod 729601) ≠ 0 := by decide
theorem hpExp729601 : ¬ 729601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729607 : Nat.Prime 729607 := by norm_num
theorem hc1729607 : (K28Cubic.c1 : ZMod 729607) ≠ 0 := by decide
theorem hpExp729607 : ¬ 729607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729613 : Nat.Prime 729613 := by norm_num
theorem hc1729613 : (K28Cubic.c1 : ZMod 729613) ≠ 0 := by decide
theorem hpExp729613 : ¬ 729613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729637 : Nat.Prime 729637 := by norm_num
theorem hc1729637 : (K28Cubic.c1 : ZMod 729637) ≠ 0 := by decide
theorem hpExp729637 : ¬ 729637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729643 : Nat.Prime 729643 := by norm_num
theorem hc1729643 : (K28Cubic.c1 : ZMod 729643) ≠ 0 := by decide
theorem hpExp729643 : ¬ 729643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729649 : Nat.Prime 729649 := by norm_num
theorem hc1729649 : (K28Cubic.c1 : ZMod 729649) ≠ 0 := by decide
theorem hpExp729649 : ¬ 729649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729671 : Nat.Prime 729671 := by norm_num
theorem hc1729671 : (K28Cubic.c1 : ZMod 729671) ≠ 0 := by decide
theorem hpExp729671 : ¬ 729671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729679 : Nat.Prime 729679 := by norm_num
theorem hc1729679 : (K28Cubic.c1 : ZMod 729679) ≠ 0 := by decide
theorem hpExp729679 : ¬ 729679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729713 : Nat.Prime 729713 := by norm_num
theorem hc1729713 : (K28Cubic.c1 : ZMod 729713) ≠ 0 := by decide
theorem hpExp729713 : ¬ 729713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729779 : Nat.Prime 729779 := by norm_num
theorem hc1729779 : (K28Cubic.c1 : ZMod 729779) ≠ 0 := by decide
theorem hpExp729779 : ¬ 729779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729787 : Nat.Prime 729787 := by norm_num
theorem hc1729787 : (K28Cubic.c1 : ZMod 729787) ≠ 0 := by decide
theorem hpExp729787 : ¬ 729787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729791 : Nat.Prime 729791 := by norm_num
theorem hc1729791 : (K28Cubic.c1 : ZMod 729791) ≠ 0 := by decide
theorem hpExp729791 : ¬ 729791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729821 : Nat.Prime 729821 := by norm_num
theorem hc1729821 : (K28Cubic.c1 : ZMod 729821) ≠ 0 := by decide
theorem hpExp729821 : ¬ 729821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729851 : Nat.Prime 729851 := by norm_num
theorem hc1729851 : (K28Cubic.c1 : ZMod 729851) ≠ 0 := by decide
theorem hpExp729851 : ¬ 729851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729919 : Nat.Prime 729919 := by norm_num
theorem hc1729919 : (K28Cubic.c1 : ZMod 729919) ≠ 0 := by decide
theorem hpExp729919 : ¬ 729919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729931 : Nat.Prime 729931 := by norm_num
theorem hc1729931 : (K28Cubic.c1 : ZMod 729931) ≠ 0 := by decide
theorem hpExp729931 : ¬ 729931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729941 : Nat.Prime 729941 := by norm_num
theorem hc1729941 : (K28Cubic.c1 : ZMod 729941) ≠ 0 := by decide
theorem hpExp729941 : ¬ 729941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729943 : Nat.Prime 729943 := by norm_num
theorem hc1729943 : (K28Cubic.c1 : ZMod 729943) ≠ 0 := by decide
theorem hpExp729943 : ¬ 729943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729977 : Nat.Prime 729977 := by norm_num
theorem hc1729977 : (K28Cubic.c1 : ZMod 729977) ≠ 0 := by decide
theorem hpExp729977 : ¬ 729977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729979 : Nat.Prime 729979 := by norm_num
theorem hc1729979 : (K28Cubic.c1 : ZMod 729979) ≠ 0 := by decide
theorem hpExp729979 : ¬ 729979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp729991 : Nat.Prime 729991 := by norm_num
theorem hc1729991 : (K28Cubic.c1 : ZMod 729991) ≠ 0 := by decide
theorem hpExp729991 : ¬ 729991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 729991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730021 : Nat.Prime 730021 := by norm_num
theorem hc1730021 : (K28Cubic.c1 : ZMod 730021) ≠ 0 := by decide
theorem hpExp730021 : ¬ 730021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730033 : Nat.Prime 730033 := by norm_num
theorem hc1730033 : (K28Cubic.c1 : ZMod 730033) ≠ 0 := by decide
theorem hpExp730033 : ¬ 730033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730049 : Nat.Prime 730049 := by norm_num
theorem hc1730049 : (K28Cubic.c1 : ZMod 730049) ≠ 0 := by decide
theorem hpExp730049 : ¬ 730049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730069 : Nat.Prime 730069 := by norm_num
theorem hc1730069 : (K28Cubic.c1 : ZMod 730069) ≠ 0 := by decide
theorem hpExp730069 : ¬ 730069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730111 : Nat.Prime 730111 := by norm_num
theorem hc1730111 : (K28Cubic.c1 : ZMod 730111) ≠ 0 := by decide
theorem hpExp730111 : ¬ 730111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730157 : Nat.Prime 730157 := by norm_num
theorem hc1730157 : (K28Cubic.c1 : ZMod 730157) ≠ 0 := by decide
theorem hpExp730157 : ¬ 730157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730187 : Nat.Prime 730187 := by norm_num
theorem hc1730187 : (K28Cubic.c1 : ZMod 730187) ≠ 0 := by decide
theorem hpExp730187 : ¬ 730187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730217 : Nat.Prime 730217 := by norm_num
theorem hc1730217 : (K28Cubic.c1 : ZMod 730217) ≠ 0 := by decide
theorem hpExp730217 : ¬ 730217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730253 : Nat.Prime 730253 := by norm_num
theorem hc1730253 : (K28Cubic.c1 : ZMod 730253) ≠ 0 := by decide
theorem hpExp730253 : ¬ 730253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730277 : Nat.Prime 730277 := by norm_num
theorem hc1730277 : (K28Cubic.c1 : ZMod 730277) ≠ 0 := by decide
theorem hpExp730277 : ¬ 730277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730339 : Nat.Prime 730339 := by norm_num
theorem hc1730339 : (K28Cubic.c1 : ZMod 730339) ≠ 0 := by decide
theorem hpExp730339 : ¬ 730339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730397 : Nat.Prime 730397 := by norm_num
theorem hc1730397 : (K28Cubic.c1 : ZMod 730397) ≠ 0 := by decide
theorem hpExp730397 : ¬ 730397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730399 : Nat.Prime 730399 := by norm_num
theorem hc1730399 : (K28Cubic.c1 : ZMod 730399) ≠ 0 := by decide
theorem hpExp730399 : ¬ 730399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730421 : Nat.Prime 730421 := by norm_num
theorem hc1730421 : (K28Cubic.c1 : ZMod 730421) ≠ 0 := by decide
theorem hpExp730421 : ¬ 730421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730451 : Nat.Prime 730451 := by norm_num
theorem hc1730451 : (K28Cubic.c1 : ZMod 730451) ≠ 0 := by decide
theorem hpExp730451 : ¬ 730451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730487 : Nat.Prime 730487 := by norm_num
theorem hc1730487 : (K28Cubic.c1 : ZMod 730487) ≠ 0 := by decide
theorem hpExp730487 : ¬ 730487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730553 : Nat.Prime 730553 := by norm_num
theorem hc1730553 : (K28Cubic.c1 : ZMod 730553) ≠ 0 := by decide
theorem hpExp730553 : ¬ 730553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730559 : Nat.Prime 730559 := by norm_num
theorem hc1730559 : (K28Cubic.c1 : ZMod 730559) ≠ 0 := by decide
theorem hpExp730559 : ¬ 730559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730589 : Nat.Prime 730589 := by norm_num
theorem hc1730589 : (K28Cubic.c1 : ZMod 730589) ≠ 0 := by decide
theorem hpExp730589 : ¬ 730589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730591 : Nat.Prime 730591 := by norm_num
theorem hc1730591 : (K28Cubic.c1 : ZMod 730591) ≠ 0 := by decide
theorem hpExp730591 : ¬ 730591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730603 : Nat.Prime 730603 := by norm_num
theorem hc1730603 : (K28Cubic.c1 : ZMod 730603) ≠ 0 := by decide
theorem hpExp730603 : ¬ 730603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730633 : Nat.Prime 730633 := by norm_num
theorem hc1730633 : (K28Cubic.c1 : ZMod 730633) ≠ 0 := by decide
theorem hpExp730633 : ¬ 730633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730637 : Nat.Prime 730637 := by norm_num
theorem hc1730637 : (K28Cubic.c1 : ZMod 730637) ≠ 0 := by decide
theorem hpExp730637 : ¬ 730637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730669 : Nat.Prime 730669 := by norm_num
theorem hc1730669 : (K28Cubic.c1 : ZMod 730669) ≠ 0 := by decide
theorem hpExp730669 : ¬ 730669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730679 : Nat.Prime 730679 := by norm_num
theorem hc1730679 : (K28Cubic.c1 : ZMod 730679) ≠ 0 := by decide
theorem hpExp730679 : ¬ 730679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730727 : Nat.Prime 730727 := by norm_num
theorem hc1730727 : (K28Cubic.c1 : ZMod 730727) ≠ 0 := by decide
theorem hpExp730727 : ¬ 730727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730747 : Nat.Prime 730747 := by norm_num
theorem hc1730747 : (K28Cubic.c1 : ZMod 730747) ≠ 0 := by decide
theorem hpExp730747 : ¬ 730747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730757 : Nat.Prime 730757 := by norm_num
theorem hc1730757 : (K28Cubic.c1 : ZMod 730757) ≠ 0 := by decide
theorem hpExp730757 : ¬ 730757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730777 : Nat.Prime 730777 := by norm_num
theorem hc1730777 : (K28Cubic.c1 : ZMod 730777) ≠ 0 := by decide
theorem hpExp730777 : ¬ 730777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730783 : Nat.Prime 730783 := by norm_num
theorem hc1730783 : (K28Cubic.c1 : ZMod 730783) ≠ 0 := by decide
theorem hpExp730783 : ¬ 730783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730799 : Nat.Prime 730799 := by norm_num
theorem hc1730799 : (K28Cubic.c1 : ZMod 730799) ≠ 0 := by decide
theorem hpExp730799 : ¬ 730799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730837 : Nat.Prime 730837 := by norm_num
theorem hc1730837 : (K28Cubic.c1 : ZMod 730837) ≠ 0 := by decide
theorem hpExp730837 : ¬ 730837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730843 : Nat.Prime 730843 := by norm_num
theorem hc1730843 : (K28Cubic.c1 : ZMod 730843) ≠ 0 := by decide
theorem hpExp730843 : ¬ 730843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730867 : Nat.Prime 730867 := by norm_num
theorem hc1730867 : (K28Cubic.c1 : ZMod 730867) ≠ 0 := by decide
theorem hpExp730867 : ¬ 730867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730889 : Nat.Prime 730889 := by norm_num
theorem hc1730889 : (K28Cubic.c1 : ZMod 730889) ≠ 0 := by decide
theorem hpExp730889 : ¬ 730889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730901 : Nat.Prime 730901 := by norm_num
theorem hc1730901 : (K28Cubic.c1 : ZMod 730901) ≠ 0 := by decide
theorem hpExp730901 : ¬ 730901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730909 : Nat.Prime 730909 := by norm_num
theorem hc1730909 : (K28Cubic.c1 : ZMod 730909) ≠ 0 := by decide
theorem hpExp730909 : ¬ 730909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730913 : Nat.Prime 730913 := by norm_num
theorem hc1730913 : (K28Cubic.c1 : ZMod 730913) ≠ 0 := by decide
theorem hpExp730913 : ¬ 730913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730943 : Nat.Prime 730943 := by norm_num
theorem hc1730943 : (K28Cubic.c1 : ZMod 730943) ≠ 0 := by decide
theorem hpExp730943 : ¬ 730943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730969 : Nat.Prime 730969 := by norm_num
theorem hc1730969 : (K28Cubic.c1 : ZMod 730969) ≠ 0 := by decide
theorem hpExp730969 : ¬ 730969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730973 : Nat.Prime 730973 := by norm_num
theorem hc1730973 : (K28Cubic.c1 : ZMod 730973) ≠ 0 := by decide
theorem hpExp730973 : ¬ 730973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block58368

/-- Raw-root certificates 58368 through 58623; original columns are stored explicitly. -/
def cert58368 : Fin 256 → RootCert := ![
  { original := ⟨58385, by norm_num⟩, p := 727399, hp := Block58368.hp727399, r := 79442, t := 681649, hrt := by decide, hc1 := Block58368.hc1727399, hpExp := Block58368.hpExp727399, ht := by decide },
  { original := ⟨58386, by norm_num⟩, p := 727409, hp := Block58368.hp727409, r := 119086, t := 344793, hrt := by decide, hc1 := Block58368.hc1727409, hpExp := Block58368.hpExp727409, ht := by decide },
  { original := ⟨58387, by norm_num⟩, p := 727427, hp := Block58368.hp727427, r := 497823, t := 721298, hrt := by decide, hc1 := Block58368.hc1727427, hpExp := Block58368.hpExp727427, ht := by decide },
  { original := ⟨58388, by norm_num⟩, p := 727451, hp := Block58368.hp727451, r := 723573, t := 13593, hrt := by decide, hc1 := Block58368.hc1727451, hpExp := Block58368.hpExp727451, ht := by decide },
  { original := ⟨58389, by norm_num⟩, p := 727459, hp := Block58368.hp727459, r := 659102, t := 427487, hrt := by decide, hc1 := Block58368.hc1727459, hpExp := Block58368.hpExp727459, ht := by decide },
  { original := ⟨58390, by norm_num⟩, p := 727471, hp := Block58368.hp727471, r := 490432, t := 484338, hrt := by decide, hc1 := Block58368.hc1727471, hpExp := Block58368.hpExp727471, ht := by decide },
  { original := ⟨58391, by norm_num⟩, p := 727487, hp := Block58368.hp727487, r := 423597, t := 29101, hrt := by decide, hc1 := Block58368.hc1727487, hpExp := Block58368.hpExp727487, ht := by decide },
  { original := ⟨58392, by norm_num⟩, p := 727499, hp := Block58368.hp727499, r := 238093, t := 206072, hrt := by decide, hc1 := Block58368.hc1727499, hpExp := Block58368.hpExp727499, ht := by decide },
  { original := ⟨58393, by norm_num⟩, p := 727541, hp := Block58368.hp727541, r := 276009, t := 374831, hrt := by decide, hc1 := Block58368.hc1727541, hpExp := Block58368.hpExp727541, ht := by decide },
  { original := ⟨58394, by norm_num⟩, p := 727577, hp := Block58368.hp727577, r := 317902, t := 536270, hrt := by decide, hc1 := Block58368.hc1727577, hpExp := Block58368.hpExp727577, ht := by decide },
  { original := ⟨58395, by norm_num⟩, p := 727577, hp := Block58368.hp727577, r := 425592, t := 139248, hrt := by decide, hc1 := Block58368.hc1727577, hpExp := Block58368.hpExp727577, ht := by decide },
  { original := ⟨58396, by norm_num⟩, p := 727577, hp := Block58368.hp727577, r := 607500, t := 52059, hrt := by decide, hc1 := Block58368.hc1727577, hpExp := Block58368.hpExp727577, ht := by decide },
  { original := ⟨58397, by norm_num⟩, p := 727613, hp := Block58368.hp727613, r := 354978, t := 44585, hrt := by decide, hc1 := Block58368.hc1727613, hpExp := Block58368.hpExp727613, ht := by decide },
  { original := ⟨58398, by norm_num⟩, p := 727633, hp := Block58368.hp727633, r := 512248, t := 230220, hrt := by decide, hc1 := Block58368.hc1727633, hpExp := Block58368.hpExp727633, ht := by decide },
  { original := ⟨58399, by norm_num⟩, p := 727667, hp := Block58368.hp727667, r := 241302, t := 403822, hrt := by decide, hc1 := Block58368.hc1727667, hpExp := Block58368.hpExp727667, ht := by decide },
  { original := ⟨58400, by norm_num⟩, p := 727703, hp := Block58368.hp727703, r := 191891, t := 526268, hrt := by decide, hc1 := Block58368.hc1727703, hpExp := Block58368.hpExp727703, ht := by decide },
  { original := ⟨58401, by norm_num⟩, p := 727717, hp := Block58368.hp727717, r := 110505, t := 343678, hrt := by decide, hc1 := Block58368.hc1727717, hpExp := Block58368.hpExp727717, ht := by decide },
  { original := ⟨58402, by norm_num⟩, p := 727717, hp := Block58368.hp727717, r := 188645, t := 132003, hrt := by decide, hc1 := Block58368.hc1727717, hpExp := Block58368.hpExp727717, ht := by decide },
  { original := ⟨58403, by norm_num⟩, p := 727717, hp := Block58368.hp727717, r := 394734, t := 252036, hrt := by decide, hc1 := Block58368.hc1727717, hpExp := Block58368.hpExp727717, ht := by decide },
  { original := ⟨58404, by norm_num⟩, p := 727729, hp := Block58368.hp727729, r := 593460, t := 639206, hrt := by decide, hc1 := Block58368.hc1727729, hpExp := Block58368.hpExp727729, ht := by decide },
  { original := ⟨58405, by norm_num⟩, p := 727733, hp := Block58368.hp727733, r := 440603, t := 257969, hrt := by decide, hc1 := Block58368.hc1727733, hpExp := Block58368.hpExp727733, ht := by decide },
  { original := ⟨58406, by norm_num⟩, p := 727759, hp := Block58368.hp727759, r := 456514, t := 36815, hrt := by decide, hc1 := Block58368.hc1727759, hpExp := Block58368.hpExp727759, ht := by decide },
  { original := ⟨58407, by norm_num⟩, p := 727763, hp := Block58368.hp727763, r := 205918, t := 205833, hrt := by decide, hc1 := Block58368.hc1727763, hpExp := Block58368.hpExp727763, ht := by decide },
  { original := ⟨58408, by norm_num⟩, p := 727763, hp := Block58368.hp727763, r := 496621, t := 126246, hrt := by decide, hc1 := Block58368.hc1727763, hpExp := Block58368.hpExp727763, ht := by decide },
  { original := ⟨58409, by norm_num⟩, p := 727763, hp := Block58368.hp727763, r := 705482, t := 395684, hrt := by decide, hc1 := Block58368.hc1727763, hpExp := Block58368.hpExp727763, ht := by decide },
  { original := ⟨58410, by norm_num⟩, p := 727777, hp := Block58368.hp727777, r := 119592, t := 713325, hrt := by decide, hc1 := Block58368.hc1727777, hpExp := Block58368.hpExp727777, ht := by decide },
  { original := ⟨58411, by norm_num⟩, p := 727781, hp := Block58368.hp727781, r := 705971, t := 655044, hrt := by decide, hc1 := Block58368.hc1727781, hpExp := Block58368.hpExp727781, ht := by decide },
  { original := ⟨58412, by norm_num⟩, p := 727817, hp := Block58368.hp727817, r := 446204, t := 14405, hrt := by decide, hc1 := Block58368.hc1727817, hpExp := Block58368.hpExp727817, ht := by decide },
  { original := ⟨58413, by norm_num⟩, p := 727823, hp := Block58368.hp727823, r := 389110, t := 28666, hrt := by decide, hc1 := Block58368.hc1727823, hpExp := Block58368.hpExp727823, ht := by decide },
  { original := ⟨58414, by norm_num⟩, p := 727843, hp := Block58368.hp727843, r := 12765, t := 342830, hrt := by decide, hc1 := Block58368.hc1727843, hpExp := Block58368.hpExp727843, ht := by decide },
  { original := ⟨58415, by norm_num⟩, p := 727843, hp := Block58368.hp727843, r := 282009, t := 308588, hrt := by decide, hc1 := Block58368.hc1727843, hpExp := Block58368.hpExp727843, ht := by decide },
  { original := ⟨58416, by norm_num⟩, p := 727843, hp := Block58368.hp727843, r := 316270, t := 76425, hrt := by decide, hc1 := Block58368.hc1727843, hpExp := Block58368.hpExp727843, ht := by decide },
  { original := ⟨58417, by norm_num⟩, p := 727847, hp := Block58368.hp727847, r := 202201, t := 128587, hrt := by decide, hc1 := Block58368.hc1727847, hpExp := Block58368.hpExp727847, ht := by decide },
  { original := ⟨58418, by norm_num⟩, p := 727877, hp := Block58368.hp727877, r := 28590, t := 433992, hrt := by decide, hc1 := Block58368.hc1727877, hpExp := Block58368.hpExp727877, ht := by decide },
  { original := ⟨58419, by norm_num⟩, p := 727877, hp := Block58368.hp727877, r := 97145, t := 387122, hrt := by decide, hc1 := Block58368.hc1727877, hpExp := Block58368.hpExp727877, ht := by decide },
  { original := ⟨58420, by norm_num⟩, p := 727877, hp := Block58368.hp727877, r := 440158, t := 634640, hrt := by decide, hc1 := Block58368.hc1727877, hpExp := Block58368.hpExp727877, ht := by decide },
  { original := ⟨58421, by norm_num⟩, p := 727879, hp := Block58368.hp727879, r := 559907, t := 211846, hrt := by decide, hc1 := Block58368.hc1727879, hpExp := Block58368.hpExp727879, ht := by decide },
  { original := ⟨58422, by norm_num⟩, p := 727891, hp := Block58368.hp727891, r := 118210, t := 531596, hrt := by decide, hc1 := Block58368.hc1727891, hpExp := Block58368.hpExp727891, ht := by decide },
  { original := ⟨58423, by norm_num⟩, p := 727939, hp := Block58368.hp727939, r := 611267, t := 365648, hrt := by decide, hc1 := Block58368.hc1727939, hpExp := Block58368.hpExp727939, ht := by decide },
  { original := ⟨58424, by norm_num⟩, p := 727981, hp := Block58368.hp727981, r := 229605, t := 304474, hrt := by decide, hc1 := Block58368.hc1727981, hpExp := Block58368.hpExp727981, ht := by decide },
  { original := ⟨58425, by norm_num⟩, p := 727981, hp := Block58368.hp727981, r := 479025, t := 10737, hrt := by decide, hc1 := Block58368.hc1727981, hpExp := Block58368.hpExp727981, ht := by decide },
  { original := ⟨58426, by norm_num⟩, p := 727981, hp := Block58368.hp727981, r := 679265, t := 412770, hrt := by decide, hc1 := Block58368.hc1727981, hpExp := Block58368.hpExp727981, ht := by decide },
  { original := ⟨58427, by norm_num⟩, p := 727997, hp := Block58368.hp727997, r := 393954, t := 415081, hrt := by decide, hc1 := Block58368.hc1727997, hpExp := Block58368.hpExp727997, ht := by decide },
  { original := ⟨58428, by norm_num⟩, p := 728003, hp := Block58368.hp728003, r := 82696, t := 262801, hrt := by decide, hc1 := Block58368.hc1728003, hpExp := Block58368.hpExp728003, ht := by decide },
  { original := ⟨58429, by norm_num⟩, p := 728027, hp := Block58368.hp728027, r := 329149, t := 76753, hrt := by decide, hc1 := Block58368.hc1728027, hpExp := Block58368.hpExp728027, ht := by decide },
  { original := ⟨58430, by norm_num⟩, p := 728047, hp := Block58368.hp728047, r := 430385, t := 163509, hrt := by decide, hc1 := Block58368.hc1728047, hpExp := Block58368.hpExp728047, ht := by decide },
  { original := ⟨58431, by norm_num⟩, p := 728087, hp := Block58368.hp728087, r := 232611, t := 140287, hrt := by decide, hc1 := Block58368.hc1728087, hpExp := Block58368.hpExp728087, ht := by decide },
  { original := ⟨58432, by norm_num⟩, p := 728113, hp := Block58368.hp728113, r := 704101, t := 659775, hrt := by decide, hc1 := Block58368.hc1728113, hpExp := Block58368.hpExp728113, ht := by decide },
  { original := ⟨58433, by norm_num⟩, p := 728173, hp := Block58368.hp728173, r := 482660, t := 427048, hrt := by decide, hc1 := Block58368.hc1728173, hpExp := Block58368.hpExp728173, ht := by decide },
  { original := ⟨58434, by norm_num⟩, p := 728191, hp := Block58368.hp728191, r := 15531, t := 461269, hrt := by decide, hc1 := Block58368.hc1728191, hpExp := Block58368.hpExp728191, ht := by decide },
  { original := ⟨58435, by norm_num⟩, p := 728191, hp := Block58368.hp728191, r := 26783, t := 670984, hrt := by decide, hc1 := Block58368.hc1728191, hpExp := Block58368.hpExp728191, ht := by decide },
  { original := ⟨58436, by norm_num⟩, p := 728191, hp := Block58368.hp728191, r := 411948, t := 324129, hrt := by decide, hc1 := Block58368.hc1728191, hpExp := Block58368.hpExp728191, ht := by decide },
  { original := ⟨58437, by norm_num⟩, p := 728207, hp := Block58368.hp728207, r := 159718, t := 46923, hrt := by decide, hc1 := Block58368.hc1728207, hpExp := Block58368.hpExp728207, ht := by decide },
  { original := ⟨58438, by norm_num⟩, p := 728207, hp := Block58368.hp728207, r := 262974, t := 579763, hrt := by decide, hc1 := Block58368.hc1728207, hpExp := Block58368.hpExp728207, ht := by decide },
  { original := ⟨58439, by norm_num⟩, p := 728207, hp := Block58368.hp728207, r := 559652, t := 101521, hrt := by decide, hc1 := Block58368.hc1728207, hpExp := Block58368.hpExp728207, ht := by decide },
  { original := ⟨58440, by norm_num⟩, p := 728209, hp := Block58368.hp728209, r := 119923, t := 348020, hrt := by decide, hc1 := Block58368.hc1728209, hpExp := Block58368.hpExp728209, ht := by decide },
  { original := ⟨58441, by norm_num⟩, p := 728267, hp := Block58368.hp728267, r := 491306, t := 314979, hrt := by decide, hc1 := Block58368.hc1728267, hpExp := Block58368.hpExp728267, ht := by decide },
  { original := ⟨58442, by norm_num⟩, p := 728269, hp := Block58368.hp728269, r := 499151, t := 505197, hrt := by decide, hc1 := Block58368.hc1728269, hpExp := Block58368.hpExp728269, ht := by decide },
  { original := ⟨58443, by norm_num⟩, p := 728293, hp := Block58368.hp728293, r := 205647, t := 44797, hrt := by decide, hc1 := Block58368.hc1728293, hpExp := Block58368.hpExp728293, ht := by decide },
  { original := ⟨58444, by norm_num⟩, p := 728293, hp := Block58368.hp728293, r := 226632, t := 380690, hrt := by decide, hc1 := Block58368.hc1728293, hpExp := Block58368.hpExp728293, ht := by decide },
  { original := ⟨58445, by norm_num⟩, p := 728293, hp := Block58368.hp728293, r := 463205, t := 302806, hrt := by decide, hc1 := Block58368.hc1728293, hpExp := Block58368.hpExp728293, ht := by decide },
  { original := ⟨58446, by norm_num⟩, p := 728303, hp := Block58368.hp728303, r := 151042, t := 191147, hrt := by decide, hc1 := Block58368.hc1728303, hpExp := Block58368.hpExp728303, ht := by decide },
  { original := ⟨58447, by norm_num⟩, p := 728303, hp := Block58368.hp728303, r := 257056, t := 542259, hrt := by decide, hc1 := Block58368.hc1728303, hpExp := Block58368.hpExp728303, ht := by decide },
  { original := ⟨58448, by norm_num⟩, p := 728303, hp := Block58368.hp728303, r := 572164, t := 723200, hrt := by decide, hc1 := Block58368.hc1728303, hpExp := Block58368.hpExp728303, ht := by decide },
  { original := ⟨58449, by norm_num⟩, p := 728317, hp := Block58368.hp728317, r := 104514, t := 529413, hrt := by decide, hc1 := Block58368.hc1728317, hpExp := Block58368.hpExp728317, ht := by decide },
  { original := ⟨58450, by norm_num⟩, p := 728369, hp := Block58368.hp728369, r := 200909, t := 716417, hrt := by decide, hc1 := Block58368.hc1728369, hpExp := Block58368.hpExp728369, ht := by decide },
  { original := ⟨58451, by norm_num⟩, p := 728381, hp := Block58368.hp728381, r := 367242, t := 151651, hrt := by decide, hc1 := Block58368.hc1728381, hpExp := Block58368.hpExp728381, ht := by decide },
  { original := ⟨58452, by norm_num⟩, p := 728417, hp := Block58368.hp728417, r := 543454, t := 100480, hrt := by decide, hc1 := Block58368.hc1728417, hpExp := Block58368.hpExp728417, ht := by decide },
  { original := ⟨58453, by norm_num⟩, p := 728437, hp := Block58368.hp728437, r := 623096, t := 402167, hrt := by decide, hc1 := Block58368.hc1728437, hpExp := Block58368.hpExp728437, ht := by decide },
  { original := ⟨58454, by norm_num⟩, p := 728471, hp := Block58368.hp728471, r := 568898, t := 289925, hrt := by decide, hc1 := Block58368.hc1728471, hpExp := Block58368.hpExp728471, ht := by decide },
  { original := ⟨58455, by norm_num⟩, p := 728489, hp := Block58368.hp728489, r := 703309, t := 5893, hrt := by decide, hc1 := Block58368.hc1728489, hpExp := Block58368.hpExp728489, ht := by decide },
  { original := ⟨58456, by norm_num⟩, p := 728527, hp := Block58368.hp728527, r := 4095, t := 212985, hrt := by decide, hc1 := Block58368.hc1728527, hpExp := Block58368.hpExp728527, ht := by decide },
  { original := ⟨58457, by norm_num⟩, p := 728537, hp := Block58368.hp728537, r := 577371, t := 430843, hrt := by decide, hc1 := Block58368.hc1728537, hpExp := Block58368.hpExp728537, ht := by decide },
  { original := ⟨58458, by norm_num⟩, p := 728551, hp := Block58368.hp728551, r := 677924, t := 97556, hrt := by decide, hc1 := Block58368.hc1728551, hpExp := Block58368.hpExp728551, ht := by decide },
  { original := ⟨58459, by norm_num⟩, p := 728561, hp := Block58368.hp728561, r := 331160, t := 366328, hrt := by decide, hc1 := Block58368.hc1728561, hpExp := Block58368.hpExp728561, ht := by decide },
  { original := ⟨58460, by norm_num⟩, p := 728579, hp := Block58368.hp728579, r := 357826, t := 725495, hrt := by decide, hc1 := Block58368.hc1728579, hpExp := Block58368.hpExp728579, ht := by decide },
  { original := ⟨58461, by norm_num⟩, p := 728627, hp := Block58368.hp728627, r := 322250, t := 290268, hrt := by decide, hc1 := Block58368.hc1728627, hpExp := Block58368.hpExp728627, ht := by decide },
  { original := ⟨58462, by norm_num⟩, p := 728627, hp := Block58368.hp728627, r := 331131, t := 49541, hrt := by decide, hc1 := Block58368.hc1728627, hpExp := Block58368.hpExp728627, ht := by decide },
  { original := ⟨58463, by norm_num⟩, p := 728627, hp := Block58368.hp728627, r := 605922, t := 388818, hrt := by decide, hc1 := Block58368.hc1728627, hpExp := Block58368.hpExp728627, ht := by decide },
  { original := ⟨58464, by norm_num⟩, p := 728639, hp := Block58368.hp728639, r := 592676, t := 369547, hrt := by decide, hc1 := Block58368.hc1728639, hpExp := Block58368.hpExp728639, ht := by decide },
  { original := ⟨58465, by norm_num⟩, p := 728647, hp := Block58368.hp728647, r := 621234, t := 266861, hrt := by decide, hc1 := Block58368.hc1728647, hpExp := Block58368.hpExp728647, ht := by decide },
  { original := ⟨58466, by norm_num⟩, p := 728659, hp := Block58368.hp728659, r := 545423, t := 595635, hrt := by decide, hc1 := Block58368.hc1728659, hpExp := Block58368.hpExp728659, ht := by decide },
  { original := ⟨58467, by norm_num⟩, p := 728681, hp := Block58368.hp728681, r := 116136, t := 613137, hrt := by decide, hc1 := Block58368.hc1728681, hpExp := Block58368.hpExp728681, ht := by decide },
  { original := ⟨58468, by norm_num⟩, p := 728681, hp := Block58368.hp728681, r := 492429, t := 625741, hrt := by decide, hc1 := Block58368.hc1728681, hpExp := Block58368.hpExp728681, ht := by decide },
  { original := ⟨58469, by norm_num⟩, p := 728681, hp := Block58368.hp728681, r := 597204, t := 218484, hrt := by decide, hc1 := Block58368.hc1728681, hpExp := Block58368.hpExp728681, ht := by decide },
  { original := ⟨58470, by norm_num⟩, p := 728699, hp := Block58368.hp728699, r := 133536, t := 72526, hrt := by decide, hc1 := Block58368.hc1728699, hpExp := Block58368.hpExp728699, ht := by decide },
  { original := ⟨58471, by norm_num⟩, p := 728701, hp := Block58368.hp728701, r := 561012, t := 83930, hrt := by decide, hc1 := Block58368.hc1728701, hpExp := Block58368.hpExp728701, ht := by decide },
  { original := ⟨58472, by norm_num⟩, p := 728723, hp := Block58368.hp728723, r := 223781, t := 141021, hrt := by decide, hc1 := Block58368.hc1728723, hpExp := Block58368.hpExp728723, ht := by decide },
  { original := ⟨58473, by norm_num⟩, p := 728723, hp := Block58368.hp728723, r := 225231, t := 511077, hrt := by decide, hc1 := Block58368.hc1728723, hpExp := Block58368.hpExp728723, ht := by decide },
  { original := ⟨58474, by norm_num⟩, p := 728723, hp := Block58368.hp728723, r := 277895, t := 76625, hrt := by decide, hc1 := Block58368.hc1728723, hpExp := Block58368.hpExp728723, ht := by decide },
  { original := ⟨58475, by norm_num⟩, p := 728729, hp := Block58368.hp728729, r := 516593, t := 129084, hrt := by decide, hc1 := Block58368.hc1728729, hpExp := Block58368.hpExp728729, ht := by decide },
  { original := ⟨58476, by norm_num⟩, p := 728731, hp := Block58368.hp728731, r := 93157, t := 638735, hrt := by decide, hc1 := Block58368.hc1728731, hpExp := Block58368.hpExp728731, ht := by decide },
  { original := ⟨58477, by norm_num⟩, p := 728731, hp := Block58368.hp728731, r := 262763, t := 48143, hrt := by decide, hc1 := Block58368.hc1728731, hpExp := Block58368.hpExp728731, ht := by decide },
  { original := ⟨58478, by norm_num⟩, p := 728731, hp := Block58368.hp728731, r := 556120, t := 41853, hrt := by decide, hc1 := Block58368.hc1728731, hpExp := Block58368.hpExp728731, ht := by decide },
  { original := ⟨58479, by norm_num⟩, p := 728743, hp := Block58368.hp728743, r := 115775, t := 150505, hrt := by decide, hc1 := Block58368.hc1728743, hpExp := Block58368.hpExp728743, ht := by decide },
  { original := ⟨58480, by norm_num⟩, p := 728771, hp := Block58368.hp728771, r := 113418, t := 590788, hrt := by decide, hc1 := Block58368.hc1728771, hpExp := Block58368.hpExp728771, ht := by decide },
  { original := ⟨58481, by norm_num⟩, p := 728771, hp := Block58368.hp728771, r := 374539, t := 572156, hrt := by decide, hc1 := Block58368.hc1728771, hpExp := Block58368.hpExp728771, ht := by decide },
  { original := ⟨58482, by norm_num⟩, p := 728771, hp := Block58368.hp728771, r := 438683, t := 294598, hrt := by decide, hc1 := Block58368.hc1728771, hpExp := Block58368.hpExp728771, ht := by decide },
  { original := ⟨58483, by norm_num⟩, p := 728809, hp := Block58368.hp728809, r := 297989, t := 475548, hrt := by decide, hc1 := Block58368.hc1728809, hpExp := Block58368.hpExp728809, ht := by decide },
  { original := ⟨58484, by norm_num⟩, p := 728831, hp := Block58368.hp728831, r := 206385, t := 335548, hrt := by decide, hc1 := Block58368.hc1728831, hpExp := Block58368.hpExp728831, ht := by decide },
  { original := ⟨58485, by norm_num⟩, p := 728831, hp := Block58368.hp728831, r := 236813, t := 473884, hrt := by decide, hc1 := Block58368.hc1728831, hpExp := Block58368.hpExp728831, ht := by decide },
  { original := ⟨58486, by norm_num⟩, p := 728831, hp := Block58368.hp728831, r := 240052, t := 648230, hrt := by decide, hc1 := Block58368.hc1728831, hpExp := Block58368.hpExp728831, ht := by decide },
  { original := ⟨58487, by norm_num⟩, p := 728837, hp := Block58368.hp728837, r := 17155, t := 643745, hrt := by decide, hc1 := Block58368.hc1728837, hpExp := Block58368.hpExp728837, ht := by decide },
  { original := ⟨58488, by norm_num⟩, p := 728839, hp := Block58368.hp728839, r := 7260, t := 438583, hrt := by decide, hc1 := Block58368.hc1728839, hpExp := Block58368.hpExp728839, ht := by decide },
  { original := ⟨58489, by norm_num⟩, p := 728839, hp := Block58368.hp728839, r := 179612, t := 273697, hrt := by decide, hc1 := Block58368.hc1728839, hpExp := Block58368.hpExp728839, ht := by decide },
  { original := ⟨58490, by norm_num⟩, p := 728839, hp := Block58368.hp728839, r := 453335, t := 16559, hrt := by decide, hc1 := Block58368.hc1728839, hpExp := Block58368.hpExp728839, ht := by decide },
  { original := ⟨58491, by norm_num⟩, p := 728869, hp := Block58368.hp728869, r := 26246, t := 533448, hrt := by decide, hc1 := Block58368.hc1728869, hpExp := Block58368.hpExp728869, ht := by decide },
  { original := ⟨58492, by norm_num⟩, p := 728873, hp := Block58368.hp728873, r := 402415, t := 133637, hrt := by decide, hc1 := Block58368.hc1728873, hpExp := Block58368.hpExp728873, ht := by decide },
  { original := ⟨58493, by norm_num⟩, p := 728891, hp := Block58368.hp728891, r := 585, t := 585421, hrt := by decide, hc1 := Block58368.hc1728891, hpExp := Block58368.hpExp728891, ht := by decide },
  { original := ⟨58494, by norm_num⟩, p := 728891, hp := Block58368.hp728891, r := 134477, t := 22628, hrt := by decide, hc1 := Block58368.hc1728891, hpExp := Block58368.hpExp728891, ht := by decide },
  { original := ⟨58495, by norm_num⟩, p := 728891, hp := Block58368.hp728891, r := 202431, t := 120842, hrt := by decide, hc1 := Block58368.hc1728891, hpExp := Block58368.hpExp728891, ht := by decide },
  { original := ⟨58496, by norm_num⟩, p := 728921, hp := Block58368.hp728921, r := 372855, t := 495645, hrt := by decide, hc1 := Block58368.hc1728921, hpExp := Block58368.hpExp728921, ht := by decide },
  { original := ⟨58497, by norm_num⟩, p := 728921, hp := Block58368.hp728921, r := 459858, t := 617486, hrt := by decide, hc1 := Block58368.hc1728921, hpExp := Block58368.hpExp728921, ht := by decide },
  { original := ⟨58498, by norm_num⟩, p := 728921, hp := Block58368.hp728921, r := 623385, t := 344711, hrt := by decide, hc1 := Block58368.hc1728921, hpExp := Block58368.hpExp728921, ht := by decide },
  { original := ⟨58499, by norm_num⟩, p := 728927, hp := Block58368.hp728927, r := 509892, t := 181382, hrt := by decide, hc1 := Block58368.hc1728927, hpExp := Block58368.hpExp728927, ht := by decide },
  { original := ⟨58500, by norm_num⟩, p := 728953, hp := Block58368.hp728953, r := 530838, t := 224956, hrt := by decide, hc1 := Block58368.hc1728953, hpExp := Block58368.hpExp728953, ht := by decide },
  { original := ⟨58501, by norm_num⟩, p := 728969, hp := Block58368.hp728969, r := 542638, t := 519270, hrt := by decide, hc1 := Block58368.hc1728969, hpExp := Block58368.hpExp728969, ht := by decide },
  { original := ⟨58502, by norm_num⟩, p := 728971, hp := Block58368.hp728971, r := 487729, t := 60310, hrt := by decide, hc1 := Block58368.hc1728971, hpExp := Block58368.hpExp728971, ht := by decide },
  { original := ⟨58503, by norm_num⟩, p := 728993, hp := Block58368.hp728993, r := 181174, t := 310126, hrt := by decide, hc1 := Block58368.hc1728993, hpExp := Block58368.hpExp728993, ht := by decide },
  { original := ⟨58504, by norm_num⟩, p := 728993, hp := Block58368.hp728993, r := 410416, t := 416621, hrt := by decide, hc1 := Block58368.hc1728993, hpExp := Block58368.hpExp728993, ht := by decide },
  { original := ⟨58505, by norm_num⟩, p := 728993, hp := Block58368.hp728993, r := 577709, t := 2246, hrt := by decide, hc1 := Block58368.hc1728993, hpExp := Block58368.hpExp728993, ht := by decide },
  { original := ⟨58506, by norm_num⟩, p := 729019, hp := Block58368.hp729019, r := 210368, t := 441127, hrt := by decide, hc1 := Block58368.hc1729019, hpExp := Block58368.hpExp729019, ht := by decide },
  { original := ⟨58507, by norm_num⟩, p := 729023, hp := Block58368.hp729023, r := 445720, t := 248250, hrt := by decide, hc1 := Block58368.hc1729023, hpExp := Block58368.hpExp729023, ht := by decide },
  { original := ⟨58508, by norm_num⟩, p := 729037, hp := Block58368.hp729037, r := 324578, t := 191409, hrt := by decide, hc1 := Block58368.hc1729037, hpExp := Block58368.hpExp729037, ht := by decide },
  { original := ⟨58509, by norm_num⟩, p := 729059, hp := Block58368.hp729059, r := 583241, t := 448737, hrt := by decide, hc1 := Block58368.hc1729059, hpExp := Block58368.hpExp729059, ht := by decide },
  { original := ⟨58510, by norm_num⟩, p := 729073, hp := Block58368.hp729073, r := 569023, t := 78745, hrt := by decide, hc1 := Block58368.hc1729073, hpExp := Block58368.hpExp729073, ht := by decide },
  { original := ⟨58511, by norm_num⟩, p := 729139, hp := Block58368.hp729139, r := 491504, t := 31380, hrt := by decide, hc1 := Block58368.hc1729139, hpExp := Block58368.hpExp729139, ht := by decide },
  { original := ⟨58512, by norm_num⟩, p := 729139, hp := Block58368.hp729139, r := 629886, t := 358684, hrt := by decide, hc1 := Block58368.hc1729139, hpExp := Block58368.hpExp729139, ht := by decide },
  { original := ⟨58513, by norm_num⟩, p := 729139, hp := Block58368.hp729139, r := 671465, t := 339075, hrt := by decide, hc1 := Block58368.hc1729139, hpExp := Block58368.hpExp729139, ht := by decide },
  { original := ⟨58514, by norm_num⟩, p := 729143, hp := Block58368.hp729143, r := 44199, t := 666727, hrt := by decide, hc1 := Block58368.hc1729143, hpExp := Block58368.hpExp729143, ht := by decide },
  { original := ⟨58515, by norm_num⟩, p := 729199, hp := Block58368.hp729199, r := 214145, t := 231097, hrt := by decide, hc1 := Block58368.hc1729199, hpExp := Block58368.hpExp729199, ht := by decide },
  { original := ⟨58516, by norm_num⟩, p := 729203, hp := Block58368.hp729203, r := 367770, t := 537819, hrt := by decide, hc1 := Block58368.hc1729203, hpExp := Block58368.hpExp729203, ht := by decide },
  { original := ⟨58517, by norm_num⟩, p := 729269, hp := Block58368.hp729269, r := 259018, t := 418245, hrt := by decide, hc1 := Block58368.hc1729269, hpExp := Block58368.hpExp729269, ht := by decide },
  { original := ⟨58518, by norm_num⟩, p := 729271, hp := Block58368.hp729271, r := 7943, t := 12421, hrt := by decide, hc1 := Block58368.hc1729271, hpExp := Block58368.hpExp729271, ht := by decide },
  { original := ⟨58519, by norm_num⟩, p := 729271, hp := Block58368.hp729271, r := 356977, t := 534595, hrt := by decide, hc1 := Block58368.hc1729271, hpExp := Block58368.hpExp729271, ht := by decide },
  { original := ⟨58520, by norm_num⟩, p := 729271, hp := Block58368.hp729271, r := 396305, t := 182255, hrt := by decide, hc1 := Block58368.hc1729271, hpExp := Block58368.hpExp729271, ht := by decide },
  { original := ⟨58521, by norm_num⟩, p := 729293, hp := Block58368.hp729293, r := 504979, t := 304244, hrt := by decide, hc1 := Block58368.hc1729293, hpExp := Block58368.hpExp729293, ht := by decide },
  { original := ⟨58522, by norm_num⟩, p := 729329, hp := Block58368.hp729329, r := 29625, t := 118528, hrt := by decide, hc1 := Block58368.hc1729329, hpExp := Block58368.hpExp729329, ht := by decide },
  { original := ⟨58523, by norm_num⟩, p := 729329, hp := Block58368.hp729329, r := 213742, t := 9273, hrt := by decide, hc1 := Block58368.hc1729329, hpExp := Block58368.hpExp729329, ht := by decide },
  { original := ⟨58524, by norm_num⟩, p := 729329, hp := Block58368.hp729329, r := 506608, t := 601528, hrt := by decide, hc1 := Block58368.hc1729329, hpExp := Block58368.hpExp729329, ht := by decide },
  { original := ⟨58525, by norm_num⟩, p := 729331, hp := Block58368.hp729331, r := 167932, t := 2665, hrt := by decide, hc1 := Block58368.hc1729331, hpExp := Block58368.hpExp729331, ht := by decide },
  { original := ⟨58526, by norm_num⟩, p := 729359, hp := Block58368.hp729359, r := 237622, t := 200492, hrt := by decide, hc1 := Block58368.hc1729359, hpExp := Block58368.hpExp729359, ht := by decide },
  { original := ⟨58527, by norm_num⟩, p := 729367, hp := Block58368.hp729367, r := 320861, t := 19766, hrt := by decide, hc1 := Block58368.hc1729367, hpExp := Block58368.hpExp729367, ht := by decide },
  { original := ⟨58528, by norm_num⟩, p := 729371, hp := Block58368.hp729371, r := 508345, t := 471226, hrt := by decide, hc1 := Block58368.hc1729371, hpExp := Block58368.hpExp729371, ht := by decide },
  { original := ⟨58529, by norm_num⟩, p := 729371, hp := Block58368.hp729371, r := 530056, t := 238523, hrt := by decide, hc1 := Block58368.hc1729371, hpExp := Block58368.hpExp729371, ht := by decide },
  { original := ⟨58530, by norm_num⟩, p := 729371, hp := Block58368.hp729371, r := 530968, t := 19622, hrt := by decide, hc1 := Block58368.hc1729371, hpExp := Block58368.hpExp729371, ht := by decide },
  { original := ⟨58531, by norm_num⟩, p := 729373, hp := Block58368.hp729373, r := 299842, t := 368160, hrt := by decide, hc1 := Block58368.hc1729373, hpExp := Block58368.hpExp729373, ht := by decide },
  { original := ⟨58532, by norm_num⟩, p := 729373, hp := Block58368.hp729373, r := 300206, t := 228608, hrt := by decide, hc1 := Block58368.hc1729373, hpExp := Block58368.hpExp729373, ht := by decide },
  { original := ⟨58533, by norm_num⟩, p := 729373, hp := Block58368.hp729373, r := 579825, t := 132605, hrt := by decide, hc1 := Block58368.hc1729373, hpExp := Block58368.hpExp729373, ht := by decide },
  { original := ⟨58534, by norm_num⟩, p := 729389, hp := Block58368.hp729389, r := 298229, t := 518425, hrt := by decide, hc1 := Block58368.hc1729389, hpExp := Block58368.hpExp729389, ht := by decide },
  { original := ⟨58535, by norm_num⟩, p := 729403, hp := Block58368.hp729403, r := 462448, t := 236152, hrt := by decide, hc1 := Block58368.hc1729403, hpExp := Block58368.hpExp729403, ht := by decide },
  { original := ⟨58536, by norm_num⟩, p := 729413, hp := Block58368.hp729413, r := 678094, t := 569317, hrt := by decide, hc1 := Block58368.hc1729413, hpExp := Block58368.hpExp729413, ht := by decide },
  { original := ⟨58537, by norm_num⟩, p := 729451, hp := Block58368.hp729451, r := 283129, t := 200786, hrt := by decide, hc1 := Block58368.hc1729451, hpExp := Block58368.hpExp729451, ht := by decide },
  { original := ⟨58538, by norm_num⟩, p := 729457, hp := Block58368.hp729457, r := 86100, t := 693091, hrt := by decide, hc1 := Block58368.hc1729457, hpExp := Block58368.hpExp729457, ht := by decide },
  { original := ⟨58539, by norm_num⟩, p := 729473, hp := Block58368.hp729473, r := 97451, t := 239439, hrt := by decide, hc1 := Block58368.hc1729473, hpExp := Block58368.hpExp729473, ht := by decide },
  { original := ⟨58540, by norm_num⟩, p := 729473, hp := Block58368.hp729473, r := 369688, t := 666071, hrt := by decide, hc1 := Block58368.hc1729473, hpExp := Block58368.hpExp729473, ht := by decide },
  { original := ⟨58541, by norm_num⟩, p := 729473, hp := Block58368.hp729473, r := 707067, t := 553436, hrt := by decide, hc1 := Block58368.hc1729473, hpExp := Block58368.hpExp729473, ht := by decide },
  { original := ⟨58542, by norm_num⟩, p := 729493, hp := Block58368.hp729493, r := 246740, t := 8162, hrt := by decide, hc1 := Block58368.hc1729493, hpExp := Block58368.hpExp729493, ht := by decide },
  { original := ⟨58543, by norm_num⟩, p := 729493, hp := Block58368.hp729493, r := 378528, t := 557211, hrt := by decide, hc1 := Block58368.hc1729493, hpExp := Block58368.hpExp729493, ht := by decide },
  { original := ⟨58544, by norm_num⟩, p := 729493, hp := Block58368.hp729493, r := 533603, t := 164120, hrt := by decide, hc1 := Block58368.hc1729493, hpExp := Block58368.hpExp729493, ht := by decide },
  { original := ⟨58545, by norm_num⟩, p := 729503, hp := Block58368.hp729503, r := 320173, t := 661527, hrt := by decide, hc1 := Block58368.hc1729503, hpExp := Block58368.hpExp729503, ht := by decide },
  { original := ⟨58546, by norm_num⟩, p := 729511, hp := Block58368.hp729511, r := 499778, t := 567789, hrt := by decide, hc1 := Block58368.hc1729511, hpExp := Block58368.hpExp729511, ht := by decide },
  { original := ⟨58547, by norm_num⟩, p := 729527, hp := Block58368.hp729527, r := 640821, t := 5910, hrt := by decide, hc1 := Block58368.hc1729527, hpExp := Block58368.hpExp729527, ht := by decide },
  { original := ⟨58548, by norm_num⟩, p := 729569, hp := Block58368.hp729569, r := 35246, t := 348415, hrt := by decide, hc1 := Block58368.hc1729569, hpExp := Block58368.hpExp729569, ht := by decide },
  { original := ⟨58549, by norm_num⟩, p := 729571, hp := Block58368.hp729571, r := 598658, t := 287793, hrt := by decide, hc1 := Block58368.hc1729571, hpExp := Block58368.hpExp729571, ht := by decide },
  { original := ⟨58550, by norm_num⟩, p := 729577, hp := Block58368.hp729577, r := 319367, t := 587972, hrt := by decide, hc1 := Block58368.hc1729577, hpExp := Block58368.hpExp729577, ht := by decide },
  { original := ⟨58551, by norm_num⟩, p := 729587, hp := Block58368.hp729587, r := 411117, t := 216748, hrt := by decide, hc1 := Block58368.hc1729587, hpExp := Block58368.hpExp729587, ht := by decide },
  { original := ⟨58552, by norm_num⟩, p := 729587, hp := Block58368.hp729587, r := 418367, t := 377302, hrt := by decide, hc1 := Block58368.hc1729587, hpExp := Block58368.hpExp729587, ht := by decide },
  { original := ⟨58553, by norm_num⟩, p := 729587, hp := Block58368.hp729587, r := 575312, t := 135537, hrt := by decide, hc1 := Block58368.hc1729587, hpExp := Block58368.hpExp729587, ht := by decide },
  { original := ⟨58554, by norm_num⟩, p := 729601, hp := Block58368.hp729601, r := 70670, t := 228017, hrt := by decide, hc1 := Block58368.hc1729601, hpExp := Block58368.hpExp729601, ht := by decide },
  { original := ⟨58555, by norm_num⟩, p := 729607, hp := Block58368.hp729607, r := 71776, t := 626324, hrt := by decide, hc1 := Block58368.hc1729607, hpExp := Block58368.hpExp729607, ht := by decide },
  { original := ⟨58556, by norm_num⟩, p := 729607, hp := Block58368.hp729607, r := 270017, t := 176807, hrt := by decide, hc1 := Block58368.hc1729607, hpExp := Block58368.hpExp729607, ht := by decide },
  { original := ⟨58557, by norm_num⟩, p := 729607, hp := Block58368.hp729607, r := 582516, t := 656083, hrt := by decide, hc1 := Block58368.hc1729607, hpExp := Block58368.hpExp729607, ht := by decide },
  { original := ⟨58558, by norm_num⟩, p := 729613, hp := Block58368.hp729613, r := 171763, t := 723920, hrt := by decide, hc1 := Block58368.hc1729613, hpExp := Block58368.hpExp729613, ht := by decide },
  { original := ⟨58559, by norm_num⟩, p := 729637, hp := Block58368.hp729637, r := 625256, t := 17332, hrt := by decide, hc1 := Block58368.hc1729637, hpExp := Block58368.hpExp729637, ht := by decide },
  { original := ⟨58560, by norm_num⟩, p := 729643, hp := Block58368.hp729643, r := 207054, t := 478879, hrt := by decide, hc1 := Block58368.hc1729643, hpExp := Block58368.hpExp729643, ht := by decide },
  { original := ⟨58561, by norm_num⟩, p := 729649, hp := Block58368.hp729649, r := 301032, t := 356835, hrt := by decide, hc1 := Block58368.hc1729649, hpExp := Block58368.hpExp729649, ht := by decide },
  { original := ⟨58562, by norm_num⟩, p := 729649, hp := Block58368.hp729649, r := 533538, t := 401773, hrt := by decide, hc1 := Block58368.hc1729649, hpExp := Block58368.hpExp729649, ht := by decide },
  { original := ⟨58563, by norm_num⟩, p := 729649, hp := Block58368.hp729649, r := 684366, t := 700690, hrt := by decide, hc1 := Block58368.hc1729649, hpExp := Block58368.hpExp729649, ht := by decide },
  { original := ⟨58564, by norm_num⟩, p := 729671, hp := Block58368.hp729671, r := 227221, t := 130795, hrt := by decide, hc1 := Block58368.hc1729671, hpExp := Block58368.hpExp729671, ht := by decide },
  { original := ⟨58565, by norm_num⟩, p := 729679, hp := Block58368.hp729679, r := 614282, t := 273564, hrt := by decide, hc1 := Block58368.hc1729679, hpExp := Block58368.hpExp729679, ht := by decide },
  { original := ⟨58566, by norm_num⟩, p := 729713, hp := Block58368.hp729713, r := 2006, t := 188574, hrt := by decide, hc1 := Block58368.hc1729713, hpExp := Block58368.hpExp729713, ht := by decide },
  { original := ⟨58567, by norm_num⟩, p := 729713, hp := Block58368.hp729713, r := 276077, t := 253953, hrt := by decide, hc1 := Block58368.hc1729713, hpExp := Block58368.hpExp729713, ht := by decide },
  { original := ⟨58568, by norm_num⟩, p := 729713, hp := Block58368.hp729713, r := 320933, t := 287186, hrt := by decide, hc1 := Block58368.hc1729713, hpExp := Block58368.hpExp729713, ht := by decide },
  { original := ⟨58569, by norm_num⟩, p := 729779, hp := Block58368.hp729779, r := 325878, t := 153635, hrt := by decide, hc1 := Block58368.hc1729779, hpExp := Block58368.hpExp729779, ht := by decide },
  { original := ⟨58570, by norm_num⟩, p := 729787, hp := Block58368.hp729787, r := 598721, t := 520315, hrt := by decide, hc1 := Block58368.hc1729787, hpExp := Block58368.hpExp729787, ht := by decide },
  { original := ⟨58571, by norm_num⟩, p := 729791, hp := Block58368.hp729791, r := 203332, t := 403745, hrt := by decide, hc1 := Block58368.hc1729791, hpExp := Block58368.hpExp729791, ht := by decide },
  { original := ⟨58572, by norm_num⟩, p := 729821, hp := Block58368.hp729821, r := 170692, t := 558390, hrt := by decide, hc1 := Block58368.hc1729821, hpExp := Block58368.hpExp729821, ht := by decide },
  { original := ⟨58573, by norm_num⟩, p := 729851, hp := Block58368.hp729851, r := 8140, t := 290944, hrt := by decide, hc1 := Block58368.hc1729851, hpExp := Block58368.hpExp729851, ht := by decide },
  { original := ⟨58574, by norm_num⟩, p := 729851, hp := Block58368.hp729851, r := 36106, t := 316604, hrt := by decide, hc1 := Block58368.hc1729851, hpExp := Block58368.hpExp729851, ht := by decide },
  { original := ⟨58575, by norm_num⟩, p := 729851, hp := Block58368.hp729851, r := 551521, t := 122303, hrt := by decide, hc1 := Block58368.hc1729851, hpExp := Block58368.hpExp729851, ht := by decide },
  { original := ⟨58576, by norm_num⟩, p := 729919, hp := Block58368.hp729919, r := 499869, t := 80965, hrt := by decide, hc1 := Block58368.hc1729919, hpExp := Block58368.hpExp729919, ht := by decide },
  { original := ⟨58577, by norm_num⟩, p := 729931, hp := Block58368.hp729931, r := 482964, t := 234245, hrt := by decide, hc1 := Block58368.hc1729931, hpExp := Block58368.hpExp729931, ht := by decide },
  { original := ⟨58578, by norm_num⟩, p := 729941, hp := Block58368.hp729941, r := 525531, t := 155675, hrt := by decide, hc1 := Block58368.hc1729941, hpExp := Block58368.hpExp729941, ht := by decide },
  { original := ⟨58579, by norm_num⟩, p := 729943, hp := Block58368.hp729943, r := 241383, t := 659669, hrt := by decide, hc1 := Block58368.hc1729943, hpExp := Block58368.hpExp729943, ht := by decide },
  { original := ⟨58580, by norm_num⟩, p := 729977, hp := Block58368.hp729977, r := 352211, t := 361092, hrt := by decide, hc1 := Block58368.hc1729977, hpExp := Block58368.hpExp729977, ht := by decide },
  { original := ⟨58581, by norm_num⟩, p := 729979, hp := Block58368.hp729979, r := 106877, t := 526371, hrt := by decide, hc1 := Block58368.hc1729979, hpExp := Block58368.hpExp729979, ht := by decide },
  { original := ⟨58582, by norm_num⟩, p := 729991, hp := Block58368.hp729991, r := 647961, t := 484493, hrt := by decide, hc1 := Block58368.hc1729991, hpExp := Block58368.hpExp729991, ht := by decide },
  { original := ⟨58583, by norm_num⟩, p := 730021, hp := Block58368.hp730021, r := 554981, t := 92888, hrt := by decide, hc1 := Block58368.hc1730021, hpExp := Block58368.hpExp730021, ht := by decide },
  { original := ⟨58584, by norm_num⟩, p := 730033, hp := Block58368.hp730033, r := 483509, t := 329130, hrt := by decide, hc1 := Block58368.hc1730033, hpExp := Block58368.hpExp730033, ht := by decide },
  { original := ⟨58585, by norm_num⟩, p := 730049, hp := Block58368.hp730049, r := 229050, t := 625129, hrt := by decide, hc1 := Block58368.hc1730049, hpExp := Block58368.hpExp730049, ht := by decide },
  { original := ⟨58586, by norm_num⟩, p := 730069, hp := Block58368.hp730069, r := 439013, t := 143440, hrt := by decide, hc1 := Block58368.hc1730069, hpExp := Block58368.hpExp730069, ht := by decide },
  { original := ⟨58587, by norm_num⟩, p := 730111, hp := Block58368.hp730111, r := 126512, t := 480160, hrt := by decide, hc1 := Block58368.hc1730111, hpExp := Block58368.hpExp730111, ht := by decide },
  { original := ⟨58588, by norm_num⟩, p := 730157, hp := Block58368.hp730157, r := 621537, t := 602899, hrt := by decide, hc1 := Block58368.hc1730157, hpExp := Block58368.hpExp730157, ht := by decide },
  { original := ⟨58589, by norm_num⟩, p := 730187, hp := Block58368.hp730187, r := 144280, t := 380436, hrt := by decide, hc1 := Block58368.hc1730187, hpExp := Block58368.hpExp730187, ht := by decide },
  { original := ⟨58590, by norm_num⟩, p := 730217, hp := Block58368.hp730217, r := 679327, t := 508571, hrt := by decide, hc1 := Block58368.hc1730217, hpExp := Block58368.hpExp730217, ht := by decide },
  { original := ⟨58591, by norm_num⟩, p := 730253, hp := Block58368.hp730253, r := 532700, t := 493064, hrt := by decide, hc1 := Block58368.hc1730253, hpExp := Block58368.hpExp730253, ht := by decide },
  { original := ⟨58592, by norm_num⟩, p := 730277, hp := Block58368.hp730277, r := 71009, t := 682004, hrt := by decide, hc1 := Block58368.hc1730277, hpExp := Block58368.hpExp730277, ht := by decide },
  { original := ⟨58593, by norm_num⟩, p := 730339, hp := Block58368.hp730339, r := 97486, t := 700399, hrt := by decide, hc1 := Block58368.hc1730339, hpExp := Block58368.hpExp730339, ht := by decide },
  { original := ⟨58594, by norm_num⟩, p := 730397, hp := Block58368.hp730397, r := 305170, t := 529190, hrt := by decide, hc1 := Block58368.hc1730397, hpExp := Block58368.hpExp730397, ht := by decide },
  { original := ⟨58595, by norm_num⟩, p := 730399, hp := Block58368.hp730399, r := 514948, t := 378007, hrt := by decide, hc1 := Block58368.hc1730399, hpExp := Block58368.hpExp730399, ht := by decide },
  { original := ⟨58596, by norm_num⟩, p := 730421, hp := Block58368.hp730421, r := 463525, t := 348366, hrt := by decide, hc1 := Block58368.hc1730421, hpExp := Block58368.hpExp730421, ht := by decide },
  { original := ⟨58597, by norm_num⟩, p := 730451, hp := Block58368.hp730451, r := 710238, t := 679344, hrt := by decide, hc1 := Block58368.hc1730451, hpExp := Block58368.hpExp730451, ht := by decide },
  { original := ⟨58598, by norm_num⟩, p := 730487, hp := Block58368.hp730487, r := 627745, t := 475742, hrt := by decide, hc1 := Block58368.hc1730487, hpExp := Block58368.hpExp730487, ht := by decide },
  { original := ⟨58599, by norm_num⟩, p := 730553, hp := Block58368.hp730553, r := 107964, t := 629683, hrt := by decide, hc1 := Block58368.hc1730553, hpExp := Block58368.hpExp730553, ht := by decide },
  { original := ⟨58600, by norm_num⟩, p := 730559, hp := Block58368.hp730559, r := 337108, t := 443350, hrt := by decide, hc1 := Block58368.hc1730559, hpExp := Block58368.hpExp730559, ht := by decide },
  { original := ⟨58601, by norm_num⟩, p := 730589, hp := Block58368.hp730589, r := 96733, t := 489098, hrt := by decide, hc1 := Block58368.hc1730589, hpExp := Block58368.hpExp730589, ht := by decide },
  { original := ⟨58602, by norm_num⟩, p := 730589, hp := Block58368.hp730589, r := 178176, t := 532643, hrt := by decide, hc1 := Block58368.hc1730589, hpExp := Block58368.hpExp730589, ht := by decide },
  { original := ⟨58603, by norm_num⟩, p := 730589, hp := Block58368.hp730589, r := 708552, t := 439437, hrt := by decide, hc1 := Block58368.hc1730589, hpExp := Block58368.hpExp730589, ht := by decide },
  { original := ⟨58604, by norm_num⟩, p := 730591, hp := Block58368.hp730591, r := 270204, t := 684857, hrt := by decide, hc1 := Block58368.hc1730591, hpExp := Block58368.hpExp730591, ht := by decide },
  { original := ⟨58605, by norm_num⟩, p := 730603, hp := Block58368.hp730603, r := 77853, t := 164213, hrt := by decide, hc1 := Block58368.hc1730603, hpExp := Block58368.hpExp730603, ht := by decide },
  { original := ⟨58606, by norm_num⟩, p := 730603, hp := Block58368.hp730603, r := 680902, t := 420523, hrt := by decide, hc1 := Block58368.hc1730603, hpExp := Block58368.hpExp730603, ht := by decide },
  { original := ⟨58607, by norm_num⟩, p := 730603, hp := Block58368.hp730603, r := 718652, t := 145867, hrt := by decide, hc1 := Block58368.hc1730603, hpExp := Block58368.hpExp730603, ht := by decide },
  { original := ⟨58608, by norm_num⟩, p := 730633, hp := Block58368.hp730633, r := 47509, t := 197337, hrt := by decide, hc1 := Block58368.hc1730633, hpExp := Block58368.hpExp730633, ht := by decide },
  { original := ⟨58609, by norm_num⟩, p := 730633, hp := Block58368.hp730633, r := 253879, t := 510270, hrt := by decide, hc1 := Block58368.hc1730633, hpExp := Block58368.hpExp730633, ht := by decide },
  { original := ⟨58610, by norm_num⟩, p := 730633, hp := Block58368.hp730633, r := 526863, t := 23026, hrt := by decide, hc1 := Block58368.hc1730633, hpExp := Block58368.hpExp730633, ht := by decide },
  { original := ⟨58611, by norm_num⟩, p := 730637, hp := Block58368.hp730637, r := 573384, t := 687291, hrt := by decide, hc1 := Block58368.hc1730637, hpExp := Block58368.hpExp730637, ht := by decide },
  { original := ⟨58612, by norm_num⟩, p := 730669, hp := Block58368.hp730669, r := 410856, t := 95768, hrt := by decide, hc1 := Block58368.hc1730669, hpExp := Block58368.hpExp730669, ht := by decide },
  { original := ⟨58613, by norm_num⟩, p := 730679, hp := Block58368.hp730679, r := 355349, t := 727627, hrt := by decide, hc1 := Block58368.hc1730679, hpExp := Block58368.hpExp730679, ht := by decide },
  { original := ⟨58614, by norm_num⟩, p := 730727, hp := Block58368.hp730727, r := 481276, t := 288408, hrt := by decide, hc1 := Block58368.hc1730727, hpExp := Block58368.hpExp730727, ht := by decide },
  { original := ⟨58615, by norm_num⟩, p := 730727, hp := Block58368.hp730727, r := 524835, t := 467843, hrt := by decide, hc1 := Block58368.hc1730727, hpExp := Block58368.hpExp730727, ht := by decide },
  { original := ⟨58616, by norm_num⟩, p := 730727, hp := Block58368.hp730727, r := 551078, t := 705203, hrt := by decide, hc1 := Block58368.hc1730727, hpExp := Block58368.hpExp730727, ht := by decide },
  { original := ⟨58617, by norm_num⟩, p := 730747, hp := Block58368.hp730747, r := 607711, t := 90555, hrt := by decide, hc1 := Block58368.hc1730747, hpExp := Block58368.hpExp730747, ht := by decide },
  { original := ⟨58618, by norm_num⟩, p := 730757, hp := Block58368.hp730757, r := 108768, t := 661394, hrt := by decide, hc1 := Block58368.hc1730757, hpExp := Block58368.hpExp730757, ht := by decide },
  { original := ⟨58619, by norm_num⟩, p := 730777, hp := Block58368.hp730777, r := 508740, t := 328111, hrt := by decide, hc1 := Block58368.hc1730777, hpExp := Block58368.hpExp730777, ht := by decide },
  { original := ⟨58620, by norm_num⟩, p := 730777, hp := Block58368.hp730777, r := 523975, t := 139311, hrt := by decide, hc1 := Block58368.hc1730777, hpExp := Block58368.hpExp730777, ht := by decide },
  { original := ⟨58621, by norm_num⟩, p := 730777, hp := Block58368.hp730777, r := 617776, t := 263355, hrt := by decide, hc1 := Block58368.hc1730777, hpExp := Block58368.hpExp730777, ht := by decide },
  { original := ⟨58622, by norm_num⟩, p := 730783, hp := Block58368.hp730783, r := 24609, t := 153284, hrt := by decide, hc1 := Block58368.hc1730783, hpExp := Block58368.hpExp730783, ht := by decide },
  { original := ⟨58623, by norm_num⟩, p := 730783, hp := Block58368.hp730783, r := 623031, t := 445711, hrt := by decide, hc1 := Block58368.hc1730783, hpExp := Block58368.hpExp730783, ht := by decide },
  { original := ⟨58624, by norm_num⟩, p := 730783, hp := Block58368.hp730783, r := 679630, t := 131788, hrt := by decide, hc1 := Block58368.hc1730783, hpExp := Block58368.hpExp730783, ht := by decide },
  { original := ⟨58625, by norm_num⟩, p := 730799, hp := Block58368.hp730799, r := 226534, t := 89409, hrt := by decide, hc1 := Block58368.hc1730799, hpExp := Block58368.hpExp730799, ht := by decide },
  { original := ⟨58626, by norm_num⟩, p := 730837, hp := Block58368.hp730837, r := 663165, t := 209298, hrt := by decide, hc1 := Block58368.hc1730837, hpExp := Block58368.hpExp730837, ht := by decide },
  { original := ⟨58627, by norm_num⟩, p := 730843, hp := Block58368.hp730843, r := 534673, t := 53213, hrt := by decide, hc1 := Block58368.hc1730843, hpExp := Block58368.hpExp730843, ht := by decide },
  { original := ⟨58628, by norm_num⟩, p := 730867, hp := Block58368.hp730867, r := 468378, t := 649923, hrt := by decide, hc1 := Block58368.hc1730867, hpExp := Block58368.hpExp730867, ht := by decide },
  { original := ⟨58629, by norm_num⟩, p := 730889, hp := Block58368.hp730889, r := 51503, t := 21563, hrt := by decide, hc1 := Block58368.hc1730889, hpExp := Block58368.hpExp730889, ht := by decide },
  { original := ⟨58630, by norm_num⟩, p := 730889, hp := Block58368.hp730889, r := 185577, t := 594444, hrt := by decide, hc1 := Block58368.hc1730889, hpExp := Block58368.hpExp730889, ht := by decide },
  { original := ⟨58631, by norm_num⟩, p := 730889, hp := Block58368.hp730889, r := 616570, t := 114882, hrt := by decide, hc1 := Block58368.hc1730889, hpExp := Block58368.hpExp730889, ht := by decide },
  { original := ⟨58632, by norm_num⟩, p := 730901, hp := Block58368.hp730901, r := 586251, t := 142924, hrt := by decide, hc1 := Block58368.hc1730901, hpExp := Block58368.hpExp730901, ht := by decide },
  { original := ⟨58633, by norm_num⟩, p := 730909, hp := Block58368.hp730909, r := 600787, t := 526365, hrt := by decide, hc1 := Block58368.hc1730909, hpExp := Block58368.hpExp730909, ht := by decide },
  { original := ⟨58634, by norm_num⟩, p := 730913, hp := Block58368.hp730913, r := 116334, t := 287975, hrt := by decide, hc1 := Block58368.hc1730913, hpExp := Block58368.hpExp730913, ht := by decide },
  { original := ⟨58635, by norm_num⟩, p := 730913, hp := Block58368.hp730913, r := 322553, t := 496896, hrt := by decide, hc1 := Block58368.hc1730913, hpExp := Block58368.hpExp730913, ht := by decide },
  { original := ⟨58636, by norm_num⟩, p := 730913, hp := Block58368.hp730913, r := 532711, t := 676955, hrt := by decide, hc1 := Block58368.hc1730913, hpExp := Block58368.hpExp730913, ht := by decide },
  { original := ⟨58637, by norm_num⟩, p := 730943, hp := Block58368.hp730943, r := 710655, t := 316215, hrt := by decide, hc1 := Block58368.hc1730943, hpExp := Block58368.hpExp730943, ht := by decide },
  { original := ⟨58638, by norm_num⟩, p := 730969, hp := Block58368.hp730969, r := 170924, t := 434180, hrt := by decide, hc1 := Block58368.hc1730969, hpExp := Block58368.hpExp730969, ht := by decide },
  { original := ⟨58639, by norm_num⟩, p := 730973, hp := Block58368.hp730973, r := 102182, t := 218081, hrt := by decide, hc1 := Block58368.hc1730973, hpExp := Block58368.hpExp730973, ht := by decide },
  { original := ⟨58640, by norm_num⟩, p := 730973, hp := Block58368.hp730973, r := 448217, t := 267550, hrt := by decide, hc1 := Block58368.hc1730973, hpExp := Block58368.hpExp730973, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime58368 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert58368 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert58368_original : CertSeq 58368 cert58368 := by intro i; fin_cases i <;> rfl

theorem cert58368_rawRoot (i : Fin 256) : rawEval (cert58368 i).p (cert58368 i).r = 0 := by
  exact cert_rawRoot (cert58368 i)

@[simp] theorem prime58368_absNorm (i : Fin 256) :
    (prime58368 i).asIdeal.absNorm = (cert58368 i).p := by
  simp [prime58368]

@[simp] theorem prime58368_inertiaDeg (i : Fin 256) :
    (prime58368 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime58368]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert58368_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert58368_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime58368_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime58368_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
