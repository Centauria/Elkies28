import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block38912
theorem hp467329 : Nat.Prime 467329 := by norm_num
theorem hc1467329 : (K28Cubic.c1 : ZMod 467329) ≠ 0 := by decide
theorem hpExp467329 : ¬ 467329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467333 : Nat.Prime 467333 := by norm_num
theorem hc1467333 : (K28Cubic.c1 : ZMod 467333) ≠ 0 := by decide
theorem hpExp467333 : ¬ 467333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467353 : Nat.Prime 467353 := by norm_num
theorem hc1467353 : (K28Cubic.c1 : ZMod 467353) ≠ 0 := by decide
theorem hpExp467353 : ¬ 467353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467417 : Nat.Prime 467417 := by norm_num
theorem hc1467417 : (K28Cubic.c1 : ZMod 467417) ≠ 0 := by decide
theorem hpExp467417 : ¬ 467417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467431 : Nat.Prime 467431 := by norm_num
theorem hc1467431 : (K28Cubic.c1 : ZMod 467431) ≠ 0 := by decide
theorem hpExp467431 : ¬ 467431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467437 : Nat.Prime 467437 := by norm_num
theorem hc1467437 : (K28Cubic.c1 : ZMod 467437) ≠ 0 := by decide
theorem hpExp467437 : ¬ 467437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467447 : Nat.Prime 467447 := by norm_num
theorem hc1467447 : (K28Cubic.c1 : ZMod 467447) ≠ 0 := by decide
theorem hpExp467447 : ¬ 467447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467471 : Nat.Prime 467471 := by norm_num
theorem hc1467471 : (K28Cubic.c1 : ZMod 467471) ≠ 0 := by decide
theorem hpExp467471 : ¬ 467471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467473 : Nat.Prime 467473 := by norm_num
theorem hc1467473 : (K28Cubic.c1 : ZMod 467473) ≠ 0 := by decide
theorem hpExp467473 : ¬ 467473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467477 : Nat.Prime 467477 := by norm_num
theorem hc1467477 : (K28Cubic.c1 : ZMod 467477) ≠ 0 := by decide
theorem hpExp467477 : ¬ 467477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467491 : Nat.Prime 467491 := by norm_num
theorem hc1467491 : (K28Cubic.c1 : ZMod 467491) ≠ 0 := by decide
theorem hpExp467491 : ¬ 467491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467497 : Nat.Prime 467497 := by norm_num
theorem hc1467497 : (K28Cubic.c1 : ZMod 467497) ≠ 0 := by decide
theorem hpExp467497 : ¬ 467497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467503 : Nat.Prime 467503 := by norm_num
theorem hc1467503 : (K28Cubic.c1 : ZMod 467503) ≠ 0 := by decide
theorem hpExp467503 : ¬ 467503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467527 : Nat.Prime 467527 := by norm_num
theorem hc1467527 : (K28Cubic.c1 : ZMod 467527) ≠ 0 := by decide
theorem hpExp467527 : ¬ 467527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467531 : Nat.Prime 467531 := by norm_num
theorem hc1467531 : (K28Cubic.c1 : ZMod 467531) ≠ 0 := by decide
theorem hpExp467531 : ¬ 467531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467543 : Nat.Prime 467543 := by norm_num
theorem hc1467543 : (K28Cubic.c1 : ZMod 467543) ≠ 0 := by decide
theorem hpExp467543 : ¬ 467543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467557 : Nat.Prime 467557 := by norm_num
theorem hc1467557 : (K28Cubic.c1 : ZMod 467557) ≠ 0 := by decide
theorem hpExp467557 : ¬ 467557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467611 : Nat.Prime 467611 := by norm_num
theorem hc1467611 : (K28Cubic.c1 : ZMod 467611) ≠ 0 := by decide
theorem hpExp467611 : ¬ 467611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467617 : Nat.Prime 467617 := by norm_num
theorem hc1467617 : (K28Cubic.c1 : ZMod 467617) ≠ 0 := by decide
theorem hpExp467617 : ¬ 467617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467627 : Nat.Prime 467627 := by norm_num
theorem hc1467627 : (K28Cubic.c1 : ZMod 467627) ≠ 0 := by decide
theorem hpExp467627 : ¬ 467627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467633 : Nat.Prime 467633 := by norm_num
theorem hc1467633 : (K28Cubic.c1 : ZMod 467633) ≠ 0 := by decide
theorem hpExp467633 : ¬ 467633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467651 : Nat.Prime 467651 := by norm_num
theorem hc1467651 : (K28Cubic.c1 : ZMod 467651) ≠ 0 := by decide
theorem hpExp467651 : ¬ 467651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467657 : Nat.Prime 467657 := by norm_num
theorem hc1467657 : (K28Cubic.c1 : ZMod 467657) ≠ 0 := by decide
theorem hpExp467657 : ¬ 467657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467671 : Nat.Prime 467671 := by norm_num
theorem hc1467671 : (K28Cubic.c1 : ZMod 467671) ≠ 0 := by decide
theorem hpExp467671 : ¬ 467671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467681 : Nat.Prime 467681 := by norm_num
theorem hc1467681 : (K28Cubic.c1 : ZMod 467681) ≠ 0 := by decide
theorem hpExp467681 : ¬ 467681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467699 : Nat.Prime 467699 := by norm_num
theorem hc1467699 : (K28Cubic.c1 : ZMod 467699) ≠ 0 := by decide
theorem hpExp467699 : ¬ 467699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467713 : Nat.Prime 467713 := by norm_num
theorem hc1467713 : (K28Cubic.c1 : ZMod 467713) ≠ 0 := by decide
theorem hpExp467713 : ¬ 467713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467729 : Nat.Prime 467729 := by norm_num
theorem hc1467729 : (K28Cubic.c1 : ZMod 467729) ≠ 0 := by decide
theorem hpExp467729 : ¬ 467729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467737 : Nat.Prime 467737 := by norm_num
theorem hc1467737 : (K28Cubic.c1 : ZMod 467737) ≠ 0 := by decide
theorem hpExp467737 : ¬ 467737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467743 : Nat.Prime 467743 := by norm_num
theorem hc1467743 : (K28Cubic.c1 : ZMod 467743) ≠ 0 := by decide
theorem hpExp467743 : ¬ 467743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467749 : Nat.Prime 467749 := by norm_num
theorem hc1467749 : (K28Cubic.c1 : ZMod 467749) ≠ 0 := by decide
theorem hpExp467749 : ¬ 467749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467773 : Nat.Prime 467773 := by norm_num
theorem hc1467773 : (K28Cubic.c1 : ZMod 467773) ≠ 0 := by decide
theorem hpExp467773 : ¬ 467773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467783 : Nat.Prime 467783 := by norm_num
theorem hc1467783 : (K28Cubic.c1 : ZMod 467783) ≠ 0 := by decide
theorem hpExp467783 : ¬ 467783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467813 : Nat.Prime 467813 := by norm_num
theorem hc1467813 : (K28Cubic.c1 : ZMod 467813) ≠ 0 := by decide
theorem hpExp467813 : ¬ 467813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467827 : Nat.Prime 467827 := by norm_num
theorem hc1467827 : (K28Cubic.c1 : ZMod 467827) ≠ 0 := by decide
theorem hpExp467827 : ¬ 467827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467833 : Nat.Prime 467833 := by norm_num
theorem hc1467833 : (K28Cubic.c1 : ZMod 467833) ≠ 0 := by decide
theorem hpExp467833 : ¬ 467833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467867 : Nat.Prime 467867 := by norm_num
theorem hc1467867 : (K28Cubic.c1 : ZMod 467867) ≠ 0 := by decide
theorem hpExp467867 : ¬ 467867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467869 : Nat.Prime 467869 := by norm_num
theorem hc1467869 : (K28Cubic.c1 : ZMod 467869) ≠ 0 := by decide
theorem hpExp467869 : ¬ 467869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467879 : Nat.Prime 467879 := by norm_num
theorem hc1467879 : (K28Cubic.c1 : ZMod 467879) ≠ 0 := by decide
theorem hpExp467879 : ¬ 467879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467881 : Nat.Prime 467881 := by norm_num
theorem hc1467881 : (K28Cubic.c1 : ZMod 467881) ≠ 0 := by decide
theorem hpExp467881 : ¬ 467881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467893 : Nat.Prime 467893 := by norm_num
theorem hc1467893 : (K28Cubic.c1 : ZMod 467893) ≠ 0 := by decide
theorem hpExp467893 : ¬ 467893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467899 : Nat.Prime 467899 := by norm_num
theorem hc1467899 : (K28Cubic.c1 : ZMod 467899) ≠ 0 := by decide
theorem hpExp467899 : ¬ 467899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467941 : Nat.Prime 467941 := by norm_num
theorem hc1467941 : (K28Cubic.c1 : ZMod 467941) ≠ 0 := by decide
theorem hpExp467941 : ¬ 467941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467953 : Nat.Prime 467953 := by norm_num
theorem hc1467953 : (K28Cubic.c1 : ZMod 467953) ≠ 0 := by decide
theorem hpExp467953 : ¬ 467953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467977 : Nat.Prime 467977 := by norm_num
theorem hc1467977 : (K28Cubic.c1 : ZMod 467977) ≠ 0 := by decide
theorem hpExp467977 : ¬ 467977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468001 : Nat.Prime 468001 := by norm_num
theorem hc1468001 : (K28Cubic.c1 : ZMod 468001) ≠ 0 := by decide
theorem hpExp468001 : ¬ 468001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468011 : Nat.Prime 468011 := by norm_num
theorem hc1468011 : (K28Cubic.c1 : ZMod 468011) ≠ 0 := by decide
theorem hpExp468011 : ¬ 468011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468029 : Nat.Prime 468029 := by norm_num
theorem hc1468029 : (K28Cubic.c1 : ZMod 468029) ≠ 0 := by decide
theorem hpExp468029 : ¬ 468029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468059 : Nat.Prime 468059 := by norm_num
theorem hc1468059 : (K28Cubic.c1 : ZMod 468059) ≠ 0 := by decide
theorem hpExp468059 : ¬ 468059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468067 : Nat.Prime 468067 := by norm_num
theorem hc1468067 : (K28Cubic.c1 : ZMod 468067) ≠ 0 := by decide
theorem hpExp468067 : ¬ 468067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468107 : Nat.Prime 468107 := by norm_num
theorem hc1468107 : (K28Cubic.c1 : ZMod 468107) ≠ 0 := by decide
theorem hpExp468107 : ¬ 468107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468109 : Nat.Prime 468109 := by norm_num
theorem hc1468109 : (K28Cubic.c1 : ZMod 468109) ≠ 0 := by decide
theorem hpExp468109 : ¬ 468109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468113 : Nat.Prime 468113 := by norm_num
theorem hc1468113 : (K28Cubic.c1 : ZMod 468113) ≠ 0 := by decide
theorem hpExp468113 : ¬ 468113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468121 : Nat.Prime 468121 := by norm_num
theorem hc1468121 : (K28Cubic.c1 : ZMod 468121) ≠ 0 := by decide
theorem hpExp468121 : ¬ 468121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468133 : Nat.Prime 468133 := by norm_num
theorem hc1468133 : (K28Cubic.c1 : ZMod 468133) ≠ 0 := by decide
theorem hpExp468133 : ¬ 468133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468137 : Nat.Prime 468137 := by norm_num
theorem hc1468137 : (K28Cubic.c1 : ZMod 468137) ≠ 0 := by decide
theorem hpExp468137 : ¬ 468137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468187 : Nat.Prime 468187 := by norm_num
theorem hc1468187 : (K28Cubic.c1 : ZMod 468187) ≠ 0 := by decide
theorem hpExp468187 : ¬ 468187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468239 : Nat.Prime 468239 := by norm_num
theorem hc1468239 : (K28Cubic.c1 : ZMod 468239) ≠ 0 := by decide
theorem hpExp468239 : ¬ 468239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468253 : Nat.Prime 468253 := by norm_num
theorem hc1468253 : (K28Cubic.c1 : ZMod 468253) ≠ 0 := by decide
theorem hpExp468253 : ¬ 468253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468271 : Nat.Prime 468271 := by norm_num
theorem hc1468271 : (K28Cubic.c1 : ZMod 468271) ≠ 0 := by decide
theorem hpExp468271 : ¬ 468271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468277 : Nat.Prime 468277 := by norm_num
theorem hc1468277 : (K28Cubic.c1 : ZMod 468277) ≠ 0 := by decide
theorem hpExp468277 : ¬ 468277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468289 : Nat.Prime 468289 := by norm_num
theorem hc1468289 : (K28Cubic.c1 : ZMod 468289) ≠ 0 := by decide
theorem hpExp468289 : ¬ 468289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468319 : Nat.Prime 468319 := by norm_num
theorem hc1468319 : (K28Cubic.c1 : ZMod 468319) ≠ 0 := by decide
theorem hpExp468319 : ¬ 468319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468323 : Nat.Prime 468323 := by norm_num
theorem hc1468323 : (K28Cubic.c1 : ZMod 468323) ≠ 0 := by decide
theorem hpExp468323 : ¬ 468323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468359 : Nat.Prime 468359 := by norm_num
theorem hc1468359 : (K28Cubic.c1 : ZMod 468359) ≠ 0 := by decide
theorem hpExp468359 : ¬ 468359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468371 : Nat.Prime 468371 := by norm_num
theorem hc1468371 : (K28Cubic.c1 : ZMod 468371) ≠ 0 := by decide
theorem hpExp468371 : ¬ 468371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468389 : Nat.Prime 468389 := by norm_num
theorem hc1468389 : (K28Cubic.c1 : ZMod 468389) ≠ 0 := by decide
theorem hpExp468389 : ¬ 468389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468451 : Nat.Prime 468451 := by norm_num
theorem hc1468451 : (K28Cubic.c1 : ZMod 468451) ≠ 0 := by decide
theorem hpExp468451 : ¬ 468451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468463 : Nat.Prime 468463 := by norm_num
theorem hc1468463 : (K28Cubic.c1 : ZMod 468463) ≠ 0 := by decide
theorem hpExp468463 : ¬ 468463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468473 : Nat.Prime 468473 := by norm_num
theorem hc1468473 : (K28Cubic.c1 : ZMod 468473) ≠ 0 := by decide
theorem hpExp468473 : ¬ 468473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468493 : Nat.Prime 468493 := by norm_num
theorem hc1468493 : (K28Cubic.c1 : ZMod 468493) ≠ 0 := by decide
theorem hpExp468493 : ¬ 468493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468499 : Nat.Prime 468499 := by norm_num
theorem hc1468499 : (K28Cubic.c1 : ZMod 468499) ≠ 0 := by decide
theorem hpExp468499 : ¬ 468499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468551 : Nat.Prime 468551 := by norm_num
theorem hc1468551 : (K28Cubic.c1 : ZMod 468551) ≠ 0 := by decide
theorem hpExp468551 : ¬ 468551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468593 : Nat.Prime 468593 := by norm_num
theorem hc1468593 : (K28Cubic.c1 : ZMod 468593) ≠ 0 := by decide
theorem hpExp468593 : ¬ 468593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468613 : Nat.Prime 468613 := by norm_num
theorem hc1468613 : (K28Cubic.c1 : ZMod 468613) ≠ 0 := by decide
theorem hpExp468613 : ¬ 468613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468619 : Nat.Prime 468619 := by norm_num
theorem hc1468619 : (K28Cubic.c1 : ZMod 468619) ≠ 0 := by decide
theorem hpExp468619 : ¬ 468619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468623 : Nat.Prime 468623 := by norm_num
theorem hc1468623 : (K28Cubic.c1 : ZMod 468623) ≠ 0 := by decide
theorem hpExp468623 : ¬ 468623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468647 : Nat.Prime 468647 := by norm_num
theorem hc1468647 : (K28Cubic.c1 : ZMod 468647) ≠ 0 := by decide
theorem hpExp468647 : ¬ 468647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468661 : Nat.Prime 468661 := by norm_num
theorem hc1468661 : (K28Cubic.c1 : ZMod 468661) ≠ 0 := by decide
theorem hpExp468661 : ¬ 468661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468683 : Nat.Prime 468683 := by norm_num
theorem hc1468683 : (K28Cubic.c1 : ZMod 468683) ≠ 0 := by decide
theorem hpExp468683 : ¬ 468683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468691 : Nat.Prime 468691 := by norm_num
theorem hc1468691 : (K28Cubic.c1 : ZMod 468691) ≠ 0 := by decide
theorem hpExp468691 : ¬ 468691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468697 : Nat.Prime 468697 := by norm_num
theorem hc1468697 : (K28Cubic.c1 : ZMod 468697) ≠ 0 := by decide
theorem hpExp468697 : ¬ 468697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468703 : Nat.Prime 468703 := by norm_num
theorem hc1468703 : (K28Cubic.c1 : ZMod 468703) ≠ 0 := by decide
theorem hpExp468703 : ¬ 468703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468709 : Nat.Prime 468709 := by norm_num
theorem hc1468709 : (K28Cubic.c1 : ZMod 468709) ≠ 0 := by decide
theorem hpExp468709 : ¬ 468709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468737 : Nat.Prime 468737 := by norm_num
theorem hc1468737 : (K28Cubic.c1 : ZMod 468737) ≠ 0 := by decide
theorem hpExp468737 : ¬ 468737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468773 : Nat.Prime 468773 := by norm_num
theorem hc1468773 : (K28Cubic.c1 : ZMod 468773) ≠ 0 := by decide
theorem hpExp468773 : ¬ 468773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468803 : Nat.Prime 468803 := by norm_num
theorem hc1468803 : (K28Cubic.c1 : ZMod 468803) ≠ 0 := by decide
theorem hpExp468803 : ¬ 468803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468817 : Nat.Prime 468817 := by norm_num
theorem hc1468817 : (K28Cubic.c1 : ZMod 468817) ≠ 0 := by decide
theorem hpExp468817 : ¬ 468817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468841 : Nat.Prime 468841 := by norm_num
theorem hc1468841 : (K28Cubic.c1 : ZMod 468841) ≠ 0 := by decide
theorem hpExp468841 : ¬ 468841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468859 : Nat.Prime 468859 := by norm_num
theorem hc1468859 : (K28Cubic.c1 : ZMod 468859) ≠ 0 := by decide
theorem hpExp468859 : ¬ 468859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468883 : Nat.Prime 468883 := by norm_num
theorem hc1468883 : (K28Cubic.c1 : ZMod 468883) ≠ 0 := by decide
theorem hpExp468883 : ¬ 468883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468887 : Nat.Prime 468887 := by norm_num
theorem hc1468887 : (K28Cubic.c1 : ZMod 468887) ≠ 0 := by decide
theorem hpExp468887 : ¬ 468887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468889 : Nat.Prime 468889 := by norm_num
theorem hc1468889 : (K28Cubic.c1 : ZMod 468889) ≠ 0 := by decide
theorem hpExp468889 : ¬ 468889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468893 : Nat.Prime 468893 := by norm_num
theorem hc1468893 : (K28Cubic.c1 : ZMod 468893) ≠ 0 := by decide
theorem hpExp468893 : ¬ 468893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468899 : Nat.Prime 468899 := by norm_num
theorem hc1468899 : (K28Cubic.c1 : ZMod 468899) ≠ 0 := by decide
theorem hpExp468899 : ¬ 468899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468913 : Nat.Prime 468913 := by norm_num
theorem hc1468913 : (K28Cubic.c1 : ZMod 468913) ≠ 0 := by decide
theorem hpExp468913 : ¬ 468913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468953 : Nat.Prime 468953 := by norm_num
theorem hc1468953 : (K28Cubic.c1 : ZMod 468953) ≠ 0 := by decide
theorem hpExp468953 : ¬ 468953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp468983 : Nat.Prime 468983 := by norm_num
theorem hc1468983 : (K28Cubic.c1 : ZMod 468983) ≠ 0 := by decide
theorem hpExp468983 : ¬ 468983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 468983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469009 : Nat.Prime 469009 := by norm_num
theorem hc1469009 : (K28Cubic.c1 : ZMod 469009) ≠ 0 := by decide
theorem hpExp469009 : ¬ 469009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469031 : Nat.Prime 469031 := by norm_num
theorem hc1469031 : (K28Cubic.c1 : ZMod 469031) ≠ 0 := by decide
theorem hpExp469031 : ¬ 469031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469037 : Nat.Prime 469037 := by norm_num
theorem hc1469037 : (K28Cubic.c1 : ZMod 469037) ≠ 0 := by decide
theorem hpExp469037 : ¬ 469037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469069 : Nat.Prime 469069 := by norm_num
theorem hc1469069 : (K28Cubic.c1 : ZMod 469069) ≠ 0 := by decide
theorem hpExp469069 : ¬ 469069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469099 : Nat.Prime 469099 := by norm_num
theorem hc1469099 : (K28Cubic.c1 : ZMod 469099) ≠ 0 := by decide
theorem hpExp469099 : ¬ 469099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469121 : Nat.Prime 469121 := by norm_num
theorem hc1469121 : (K28Cubic.c1 : ZMod 469121) ≠ 0 := by decide
theorem hpExp469121 : ¬ 469121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469127 : Nat.Prime 469127 := by norm_num
theorem hc1469127 : (K28Cubic.c1 : ZMod 469127) ≠ 0 := by decide
theorem hpExp469127 : ¬ 469127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469141 : Nat.Prime 469141 := by norm_num
theorem hc1469141 : (K28Cubic.c1 : ZMod 469141) ≠ 0 := by decide
theorem hpExp469141 : ¬ 469141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469169 : Nat.Prime 469169 := by norm_num
theorem hc1469169 : (K28Cubic.c1 : ZMod 469169) ≠ 0 := by decide
theorem hpExp469169 : ¬ 469169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469193 : Nat.Prime 469193 := by norm_num
theorem hc1469193 : (K28Cubic.c1 : ZMod 469193) ≠ 0 := by decide
theorem hpExp469193 : ¬ 469193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469207 : Nat.Prime 469207 := by norm_num
theorem hc1469207 : (K28Cubic.c1 : ZMod 469207) ≠ 0 := by decide
theorem hpExp469207 : ¬ 469207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469219 : Nat.Prime 469219 := by norm_num
theorem hc1469219 : (K28Cubic.c1 : ZMod 469219) ≠ 0 := by decide
theorem hpExp469219 : ¬ 469219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469229 : Nat.Prime 469229 := by norm_num
theorem hc1469229 : (K28Cubic.c1 : ZMod 469229) ≠ 0 := by decide
theorem hpExp469229 : ¬ 469229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469241 : Nat.Prime 469241 := by norm_num
theorem hc1469241 : (K28Cubic.c1 : ZMod 469241) ≠ 0 := by decide
theorem hpExp469241 : ¬ 469241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469267 : Nat.Prime 469267 := by norm_num
theorem hc1469267 : (K28Cubic.c1 : ZMod 469267) ≠ 0 := by decide
theorem hpExp469267 : ¬ 469267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469279 : Nat.Prime 469279 := by norm_num
theorem hc1469279 : (K28Cubic.c1 : ZMod 469279) ≠ 0 := by decide
theorem hpExp469279 : ¬ 469279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469283 : Nat.Prime 469283 := by norm_num
theorem hc1469283 : (K28Cubic.c1 : ZMod 469283) ≠ 0 := by decide
theorem hpExp469283 : ¬ 469283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469303 : Nat.Prime 469303 := by norm_num
theorem hc1469303 : (K28Cubic.c1 : ZMod 469303) ≠ 0 := by decide
theorem hpExp469303 : ¬ 469303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469321 : Nat.Prime 469321 := by norm_num
theorem hc1469321 : (K28Cubic.c1 : ZMod 469321) ≠ 0 := by decide
theorem hpExp469321 : ¬ 469321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469331 : Nat.Prime 469331 := by norm_num
theorem hc1469331 : (K28Cubic.c1 : ZMod 469331) ≠ 0 := by decide
theorem hpExp469331 : ¬ 469331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469363 : Nat.Prime 469363 := by norm_num
theorem hc1469363 : (K28Cubic.c1 : ZMod 469363) ≠ 0 := by decide
theorem hpExp469363 : ¬ 469363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469367 : Nat.Prime 469367 := by norm_num
theorem hc1469367 : (K28Cubic.c1 : ZMod 469367) ≠ 0 := by decide
theorem hpExp469367 : ¬ 469367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469369 : Nat.Prime 469369 := by norm_num
theorem hc1469369 : (K28Cubic.c1 : ZMod 469369) ≠ 0 := by decide
theorem hpExp469369 : ¬ 469369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469397 : Nat.Prime 469397 := by norm_num
theorem hc1469397 : (K28Cubic.c1 : ZMod 469397) ≠ 0 := by decide
theorem hpExp469397 : ¬ 469397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469439 : Nat.Prime 469439 := by norm_num
theorem hc1469439 : (K28Cubic.c1 : ZMod 469439) ≠ 0 := by decide
theorem hpExp469439 : ¬ 469439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469487 : Nat.Prime 469487 := by norm_num
theorem hc1469487 : (K28Cubic.c1 : ZMod 469487) ≠ 0 := by decide
theorem hpExp469487 : ¬ 469487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469529 : Nat.Prime 469529 := by norm_num
theorem hc1469529 : (K28Cubic.c1 : ZMod 469529) ≠ 0 := by decide
theorem hpExp469529 : ¬ 469529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469541 : Nat.Prime 469541 := by norm_num
theorem hc1469541 : (K28Cubic.c1 : ZMod 469541) ≠ 0 := by decide
theorem hpExp469541 : ¬ 469541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469561 : Nat.Prime 469561 := by norm_num
theorem hc1469561 : (K28Cubic.c1 : ZMod 469561) ≠ 0 := by decide
theorem hpExp469561 : ¬ 469561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469589 : Nat.Prime 469589 := by norm_num
theorem hc1469589 : (K28Cubic.c1 : ZMod 469589) ≠ 0 := by decide
theorem hpExp469589 : ¬ 469589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469627 : Nat.Prime 469627 := by norm_num
theorem hc1469627 : (K28Cubic.c1 : ZMod 469627) ≠ 0 := by decide
theorem hpExp469627 : ¬ 469627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469631 : Nat.Prime 469631 := by norm_num
theorem hc1469631 : (K28Cubic.c1 : ZMod 469631) ≠ 0 := by decide
theorem hpExp469631 : ¬ 469631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469673 : Nat.Prime 469673 := by norm_num
theorem hc1469673 : (K28Cubic.c1 : ZMod 469673) ≠ 0 := by decide
theorem hpExp469673 : ¬ 469673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469717 : Nat.Prime 469717 := by norm_num
theorem hc1469717 : (K28Cubic.c1 : ZMod 469717) ≠ 0 := by decide
theorem hpExp469717 : ¬ 469717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469723 : Nat.Prime 469723 := by norm_num
theorem hc1469723 : (K28Cubic.c1 : ZMod 469723) ≠ 0 := by decide
theorem hpExp469723 : ¬ 469723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469753 : Nat.Prime 469753 := by norm_num
theorem hc1469753 : (K28Cubic.c1 : ZMod 469753) ≠ 0 := by decide
theorem hpExp469753 : ¬ 469753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469757 : Nat.Prime 469757 := by norm_num
theorem hc1469757 : (K28Cubic.c1 : ZMod 469757) ≠ 0 := by decide
theorem hpExp469757 : ¬ 469757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469793 : Nat.Prime 469793 := by norm_num
theorem hc1469793 : (K28Cubic.c1 : ZMod 469793) ≠ 0 := by decide
theorem hpExp469793 : ¬ 469793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469811 : Nat.Prime 469811 := by norm_num
theorem hc1469811 : (K28Cubic.c1 : ZMod 469811) ≠ 0 := by decide
theorem hpExp469811 : ¬ 469811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469823 : Nat.Prime 469823 := by norm_num
theorem hc1469823 : (K28Cubic.c1 : ZMod 469823) ≠ 0 := by decide
theorem hpExp469823 : ¬ 469823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469841 : Nat.Prime 469841 := by norm_num
theorem hc1469841 : (K28Cubic.c1 : ZMod 469841) ≠ 0 := by decide
theorem hpExp469841 : ¬ 469841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469849 : Nat.Prime 469849 := by norm_num
theorem hc1469849 : (K28Cubic.c1 : ZMod 469849) ≠ 0 := by decide
theorem hpExp469849 : ¬ 469849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469877 : Nat.Prime 469877 := by norm_num
theorem hc1469877 : (K28Cubic.c1 : ZMod 469877) ≠ 0 := by decide
theorem hpExp469877 : ¬ 469877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469879 : Nat.Prime 469879 := by norm_num
theorem hc1469879 : (K28Cubic.c1 : ZMod 469879) ≠ 0 := by decide
theorem hpExp469879 : ¬ 469879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469939 : Nat.Prime 469939 := by norm_num
theorem hc1469939 : (K28Cubic.c1 : ZMod 469939) ≠ 0 := by decide
theorem hpExp469939 : ¬ 469939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469957 : Nat.Prime 469957 := by norm_num
theorem hc1469957 : (K28Cubic.c1 : ZMod 469957) ≠ 0 := by decide
theorem hpExp469957 : ¬ 469957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp469979 : Nat.Prime 469979 := by norm_num
theorem hc1469979 : (K28Cubic.c1 : ZMod 469979) ≠ 0 := by decide
theorem hpExp469979 : ¬ 469979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 469979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470059 : Nat.Prime 470059 := by norm_num
theorem hc1470059 : (K28Cubic.c1 : ZMod 470059) ≠ 0 := by decide
theorem hpExp470059 : ¬ 470059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470081 : Nat.Prime 470081 := by norm_num
theorem hc1470081 : (K28Cubic.c1 : ZMod 470081) ≠ 0 := by decide
theorem hpExp470081 : ¬ 470081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470083 : Nat.Prime 470083 := by norm_num
theorem hc1470083 : (K28Cubic.c1 : ZMod 470083) ≠ 0 := by decide
theorem hpExp470083 : ¬ 470083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470087 : Nat.Prime 470087 := by norm_num
theorem hc1470087 : (K28Cubic.c1 : ZMod 470087) ≠ 0 := by decide
theorem hpExp470087 : ¬ 470087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470149 : Nat.Prime 470149 := by norm_num
theorem hc1470149 : (K28Cubic.c1 : ZMod 470149) ≠ 0 := by decide
theorem hpExp470149 : ¬ 470149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470167 : Nat.Prime 470167 := by norm_num
theorem hc1470167 : (K28Cubic.c1 : ZMod 470167) ≠ 0 := by decide
theorem hpExp470167 : ¬ 470167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470179 : Nat.Prime 470179 := by norm_num
theorem hc1470179 : (K28Cubic.c1 : ZMod 470179) ≠ 0 := by decide
theorem hpExp470179 : ¬ 470179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470201 : Nat.Prime 470201 := by norm_num
theorem hc1470201 : (K28Cubic.c1 : ZMod 470201) ≠ 0 := by decide
theorem hpExp470201 : ¬ 470201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470209 : Nat.Prime 470209 := by norm_num
theorem hc1470209 : (K28Cubic.c1 : ZMod 470209) ≠ 0 := by decide
theorem hpExp470209 : ¬ 470209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470213 : Nat.Prime 470213 := by norm_num
theorem hc1470213 : (K28Cubic.c1 : ZMod 470213) ≠ 0 := by decide
theorem hpExp470213 : ¬ 470213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470227 : Nat.Prime 470227 := by norm_num
theorem hc1470227 : (K28Cubic.c1 : ZMod 470227) ≠ 0 := by decide
theorem hpExp470227 : ¬ 470227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470251 : Nat.Prime 470251 := by norm_num
theorem hc1470251 : (K28Cubic.c1 : ZMod 470251) ≠ 0 := by decide
theorem hpExp470251 : ¬ 470251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470263 : Nat.Prime 470263 := by norm_num
theorem hc1470263 : (K28Cubic.c1 : ZMod 470263) ≠ 0 := by decide
theorem hpExp470263 : ¬ 470263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block38912

/-- Raw-root certificates 38912 through 39167; original columns are stored explicitly. -/
def cert38912 : Fin 256 → RootCert := ![
  { original := ⟨38929, by norm_num⟩, p := 467329, hp := Block38912.hp467329, r := 220571, t := 55125, hrt := by decide, hc1 := Block38912.hc1467329, hpExp := Block38912.hpExp467329, ht := by decide },
  { original := ⟨38930, by norm_num⟩, p := 467329, hp := Block38912.hp467329, r := 368452, t := 280631, hrt := by decide, hc1 := Block38912.hc1467329, hpExp := Block38912.hpExp467329, ht := by decide },
  { original := ⟨38931, by norm_num⟩, p := 467329, hp := Block38912.hp467329, r := 417870, t := 131573, hrt := by decide, hc1 := Block38912.hc1467329, hpExp := Block38912.hpExp467329, ht := by decide },
  { original := ⟨38932, by norm_num⟩, p := 467333, hp := Block38912.hp467333, r := 356789, t := 364595, hrt := by decide, hc1 := Block38912.hc1467333, hpExp := Block38912.hpExp467333, ht := by decide },
  { original := ⟨38933, by norm_num⟩, p := 467353, hp := Block38912.hp467353, r := 233243, t := 162704, hrt := by decide, hc1 := Block38912.hc1467353, hpExp := Block38912.hpExp467353, ht := by decide },
  { original := ⟨38934, by norm_num⟩, p := 467353, hp := Block38912.hp467353, r := 257654, t := 100087, hrt := by decide, hc1 := Block38912.hc1467353, hpExp := Block38912.hpExp467353, ht := by decide },
  { original := ⟨38935, by norm_num⟩, p := 467353, hp := Block38912.hp467353, r := 408801, t := 204562, hrt := by decide, hc1 := Block38912.hc1467353, hpExp := Block38912.hpExp467353, ht := by decide },
  { original := ⟨38936, by norm_num⟩, p := 467417, hp := Block38912.hp467417, r := 39646, t := 430271, hrt := by decide, hc1 := Block38912.hc1467417, hpExp := Block38912.hpExp467417, ht := by decide },
  { original := ⟨38937, by norm_num⟩, p := 467431, hp := Block38912.hp467431, r := 353923, t := 409286, hrt := by decide, hc1 := Block38912.hc1467431, hpExp := Block38912.hpExp467431, ht := by decide },
  { original := ⟨38938, by norm_num⟩, p := 467437, hp := Block38912.hp467437, r := 309071, t := 176901, hrt := by decide, hc1 := Block38912.hc1467437, hpExp := Block38912.hpExp467437, ht := by decide },
  { original := ⟨38939, by norm_num⟩, p := 467447, hp := Block38912.hp467447, r := 111537, t := 254938, hrt := by decide, hc1 := Block38912.hc1467447, hpExp := Block38912.hpExp467447, ht := by decide },
  { original := ⟨38940, by norm_num⟩, p := 467471, hp := Block38912.hp467471, r := 381863, t := 349311, hrt := by decide, hc1 := Block38912.hc1467471, hpExp := Block38912.hpExp467471, ht := by decide },
  { original := ⟨38941, by norm_num⟩, p := 467473, hp := Block38912.hp467473, r := 296696, t := 417606, hrt := by decide, hc1 := Block38912.hc1467473, hpExp := Block38912.hpExp467473, ht := by decide },
  { original := ⟨38942, by norm_num⟩, p := 467477, hp := Block38912.hp467477, r := 316642, t := 245418, hrt := by decide, hc1 := Block38912.hc1467477, hpExp := Block38912.hpExp467477, ht := by decide },
  { original := ⟨38943, by norm_num⟩, p := 467491, hp := Block38912.hp467491, r := 300821, t := 109146, hrt := by decide, hc1 := Block38912.hc1467491, hpExp := Block38912.hpExp467491, ht := by decide },
  { original := ⟨38944, by norm_num⟩, p := 467497, hp := Block38912.hp467497, r := 233145, t := 302476, hrt := by decide, hc1 := Block38912.hc1467497, hpExp := Block38912.hpExp467497, ht := by decide },
  { original := ⟨38945, by norm_num⟩, p := 467503, hp := Block38912.hp467503, r := 80172, t := 171708, hrt := by decide, hc1 := Block38912.hc1467503, hpExp := Block38912.hpExp467503, ht := by decide },
  { original := ⟨38946, by norm_num⟩, p := 467503, hp := Block38912.hp467503, r := 256653, t := 286341, hrt := by decide, hc1 := Block38912.hc1467503, hpExp := Block38912.hpExp467503, ht := by decide },
  { original := ⟨38947, by norm_num⟩, p := 467503, hp := Block38912.hp467503, r := 342696, t := 9454, hrt := by decide, hc1 := Block38912.hc1467503, hpExp := Block38912.hpExp467503, ht := by decide },
  { original := ⟨38948, by norm_num⟩, p := 467527, hp := Block38912.hp467527, r := 48173, t := 373714, hrt := by decide, hc1 := Block38912.hc1467527, hpExp := Block38912.hpExp467527, ht := by decide },
  { original := ⟨38949, by norm_num⟩, p := 467527, hp := Block38912.hp467527, r := 48588, t := 451807, hrt := by decide, hc1 := Block38912.hc1467527, hpExp := Block38912.hpExp467527, ht := by decide },
  { original := ⟨38950, by norm_num⟩, p := 467527, hp := Block38912.hp467527, r := 134332, t := 109533, hrt := by decide, hc1 := Block38912.hc1467527, hpExp := Block38912.hpExp467527, ht := by decide },
  { original := ⟨38951, by norm_num⟩, p := 467531, hp := Block38912.hp467531, r := 417409, t := 134807, hrt := by decide, hc1 := Block38912.hc1467531, hpExp := Block38912.hpExp467531, ht := by decide },
  { original := ⟨38952, by norm_num⟩, p := 467543, hp := Block38912.hp467543, r := 78450, t := 356828, hrt := by decide, hc1 := Block38912.hc1467543, hpExp := Block38912.hpExp467543, ht := by decide },
  { original := ⟨38953, by norm_num⟩, p := 467543, hp := Block38912.hp467543, r := 326110, t := 365988, hrt := by decide, hc1 := Block38912.hc1467543, hpExp := Block38912.hpExp467543, ht := by decide },
  { original := ⟨38954, by norm_num⟩, p := 467543, hp := Block38912.hp467543, r := 386072, t := 212270, hrt := by decide, hc1 := Block38912.hc1467543, hpExp := Block38912.hpExp467543, ht := by decide },
  { original := ⟨38955, by norm_num⟩, p := 467557, hp := Block38912.hp467557, r := 309707, t := 244121, hrt := by decide, hc1 := Block38912.hc1467557, hpExp := Block38912.hpExp467557, ht := by decide },
  { original := ⟨38956, by norm_num⟩, p := 467611, hp := Block38912.hp467611, r := 412177, t := 80586, hrt := by decide, hc1 := Block38912.hc1467611, hpExp := Block38912.hpExp467611, ht := by decide },
  { original := ⟨38957, by norm_num⟩, p := 467617, hp := Block38912.hp467617, r := 202646, t := 275671, hrt := by decide, hc1 := Block38912.hc1467617, hpExp := Block38912.hpExp467617, ht := by decide },
  { original := ⟨38958, by norm_num⟩, p := 467617, hp := Block38912.hp467617, r := 349078, t := 4397, hrt := by decide, hc1 := Block38912.hc1467617, hpExp := Block38912.hpExp467617, ht := by decide },
  { original := ⟨38959, by norm_num⟩, p := 467617, hp := Block38912.hp467617, r := 365052, t := 187549, hrt := by decide, hc1 := Block38912.hc1467617, hpExp := Block38912.hpExp467617, ht := by decide },
  { original := ⟨38960, by norm_num⟩, p := 467627, hp := Block38912.hp467627, r := 453115, t := 444530, hrt := by decide, hc1 := Block38912.hc1467627, hpExp := Block38912.hpExp467627, ht := by decide },
  { original := ⟨38961, by norm_num⟩, p := 467633, hp := Block38912.hp467633, r := 164409, t := 37106, hrt := by decide, hc1 := Block38912.hc1467633, hpExp := Block38912.hpExp467633, ht := by decide },
  { original := ⟨38962, by norm_num⟩, p := 467651, hp := Block38912.hp467651, r := 204678, t := 327509, hrt := by decide, hc1 := Block38912.hc1467651, hpExp := Block38912.hpExp467651, ht := by decide },
  { original := ⟨38963, by norm_num⟩, p := 467651, hp := Block38912.hp467651, r := 311027, t := 147477, hrt := by decide, hc1 := Block38912.hc1467651, hpExp := Block38912.hpExp467651, ht := by decide },
  { original := ⟨38964, by norm_num⟩, p := 467651, hp := Block38912.hp467651, r := 417596, t := 460316, hrt := by decide, hc1 := Block38912.hc1467651, hpExp := Block38912.hpExp467651, ht := by decide },
  { original := ⟨38965, by norm_num⟩, p := 467657, hp := Block38912.hp467657, r := 46142, t := 246202, hrt := by decide, hc1 := Block38912.hc1467657, hpExp := Block38912.hpExp467657, ht := by decide },
  { original := ⟨38966, by norm_num⟩, p := 467671, hp := Block38912.hp467671, r := 14389, t := 162760, hrt := by decide, hc1 := Block38912.hc1467671, hpExp := Block38912.hpExp467671, ht := by decide },
  { original := ⟨38967, by norm_num⟩, p := 467671, hp := Block38912.hp467671, r := 31043, t := 153963, hrt := by decide, hc1 := Block38912.hc1467671, hpExp := Block38912.hpExp467671, ht := by decide },
  { original := ⟨38968, by norm_num⟩, p := 467671, hp := Block38912.hp467671, r := 256578, t := 150948, hrt := by decide, hc1 := Block38912.hc1467671, hpExp := Block38912.hpExp467671, ht := by decide },
  { original := ⟨38969, by norm_num⟩, p := 467681, hp := Block38912.hp467681, r := 52510, t := 313124, hrt := by decide, hc1 := Block38912.hc1467681, hpExp := Block38912.hpExp467681, ht := by decide },
  { original := ⟨38970, by norm_num⟩, p := 467681, hp := Block38912.hp467681, r := 239966, t := 263822, hrt := by decide, hc1 := Block38912.hc1467681, hpExp := Block38912.hpExp467681, ht := by decide },
  { original := ⟨38971, by norm_num⟩, p := 467681, hp := Block38912.hp467681, r := 401559, t := 358416, hrt := by decide, hc1 := Block38912.hc1467681, hpExp := Block38912.hpExp467681, ht := by decide },
  { original := ⟨38972, by norm_num⟩, p := 467699, hp := Block38912.hp467699, r := 194160, t := 157307, hrt := by decide, hc1 := Block38912.hc1467699, hpExp := Block38912.hpExp467699, ht := by decide },
  { original := ⟨38973, by norm_num⟩, p := 467699, hp := Block38912.hp467699, r := 326317, t := 416862, hrt := by decide, hc1 := Block38912.hc1467699, hpExp := Block38912.hpExp467699, ht := by decide },
  { original := ⟨38974, by norm_num⟩, p := 467699, hp := Block38912.hp467699, r := 459180, t := 361229, hrt := by decide, hc1 := Block38912.hc1467699, hpExp := Block38912.hpExp467699, ht := by decide },
  { original := ⟨38975, by norm_num⟩, p := 467713, hp := Block38912.hp467713, r := 9160, t := 18535, hrt := by decide, hc1 := Block38912.hc1467713, hpExp := Block38912.hpExp467713, ht := by decide },
  { original := ⟨38976, by norm_num⟩, p := 467729, hp := Block38912.hp467729, r := 21810, t := 463493, hrt := by decide, hc1 := Block38912.hc1467729, hpExp := Block38912.hpExp467729, ht := by decide },
  { original := ⟨38977, by norm_num⟩, p := 467729, hp := Block38912.hp467729, r := 116067, t := 221883, hrt := by decide, hc1 := Block38912.hc1467729, hpExp := Block38912.hpExp467729, ht := by decide },
  { original := ⟨38978, by norm_num⟩, p := 467729, hp := Block38912.hp467729, r := 290847, t := 250082, hrt := by decide, hc1 := Block38912.hc1467729, hpExp := Block38912.hpExp467729, ht := by decide },
  { original := ⟨38979, by norm_num⟩, p := 467737, hp := Block38912.hp467737, r := 292386, t := 267000, hrt := by decide, hc1 := Block38912.hc1467737, hpExp := Block38912.hpExp467737, ht := by decide },
  { original := ⟨38980, by norm_num⟩, p := 467743, hp := Block38912.hp467743, r := 77638, t := 370094, hrt := by decide, hc1 := Block38912.hc1467743, hpExp := Block38912.hpExp467743, ht := by decide },
  { original := ⟨38981, by norm_num⟩, p := 467743, hp := Block38912.hp467743, r := 405475, t := 57886, hrt := by decide, hc1 := Block38912.hc1467743, hpExp := Block38912.hpExp467743, ht := by decide },
  { original := ⟨38982, by norm_num⟩, p := 467743, hp := Block38912.hp467743, r := 461275, t := 39763, hrt := by decide, hc1 := Block38912.hc1467743, hpExp := Block38912.hpExp467743, ht := by decide },
  { original := ⟨38983, by norm_num⟩, p := 467749, hp := Block38912.hp467749, r := 265053, t := 69200, hrt := by decide, hc1 := Block38912.hc1467749, hpExp := Block38912.hpExp467749, ht := by decide },
  { original := ⟨38984, by norm_num⟩, p := 467773, hp := Block38912.hp467773, r := 118914, t := 278318, hrt := by decide, hc1 := Block38912.hc1467773, hpExp := Block38912.hpExp467773, ht := by decide },
  { original := ⟨38985, by norm_num⟩, p := 467773, hp := Block38912.hp467773, r := 194273, t := 436005, hrt := by decide, hc1 := Block38912.hc1467773, hpExp := Block38912.hpExp467773, ht := by decide },
  { original := ⟨38986, by norm_num⟩, p := 467773, hp := Block38912.hp467773, r := 308987, t := 221223, hrt := by decide, hc1 := Block38912.hc1467773, hpExp := Block38912.hpExp467773, ht := by decide },
  { original := ⟨38987, by norm_num⟩, p := 467783, hp := Block38912.hp467783, r := 249864, t := 254631, hrt := by decide, hc1 := Block38912.hc1467783, hpExp := Block38912.hpExp467783, ht := by decide },
  { original := ⟨38988, by norm_num⟩, p := 467813, hp := Block38912.hp467813, r := 127958, t := 230775, hrt := by decide, hc1 := Block38912.hc1467813, hpExp := Block38912.hpExp467813, ht := by decide },
  { original := ⟨38989, by norm_num⟩, p := 467813, hp := Block38912.hp467813, r := 190249, t := 224905, hrt := by decide, hc1 := Block38912.hc1467813, hpExp := Block38912.hpExp467813, ht := by decide },
  { original := ⟨38990, by norm_num⟩, p := 467813, hp := Block38912.hp467813, r := 243435, t := 12133, hrt := by decide, hc1 := Block38912.hc1467813, hpExp := Block38912.hpExp467813, ht := by decide },
  { original := ⟨38991, by norm_num⟩, p := 467827, hp := Block38912.hp467827, r := 151959, t := 455192, hrt := by decide, hc1 := Block38912.hc1467827, hpExp := Block38912.hpExp467827, ht := by decide },
  { original := ⟨38992, by norm_num⟩, p := 467833, hp := Block38912.hp467833, r := 22032, t := 246549, hrt := by decide, hc1 := Block38912.hc1467833, hpExp := Block38912.hpExp467833, ht := by decide },
  { original := ⟨38993, by norm_num⟩, p := 467867, hp := Block38912.hp467867, r := 61201, t := 350319, hrt := by decide, hc1 := Block38912.hc1467867, hpExp := Block38912.hpExp467867, ht := by decide },
  { original := ⟨38994, by norm_num⟩, p := 467869, hp := Block38912.hp467869, r := 444777, t := 78155, hrt := by decide, hc1 := Block38912.hc1467869, hpExp := Block38912.hpExp467869, ht := by decide },
  { original := ⟨38995, by norm_num⟩, p := 467879, hp := Block38912.hp467879, r := 601, t := 12515, hrt := by decide, hc1 := Block38912.hc1467879, hpExp := Block38912.hpExp467879, ht := by decide },
  { original := ⟨38996, by norm_num⟩, p := 467881, hp := Block38912.hp467881, r := 16002, t := 137768, hrt := by decide, hc1 := Block38912.hc1467881, hpExp := Block38912.hpExp467881, ht := by decide },
  { original := ⟨38997, by norm_num⟩, p := 467893, hp := Block38912.hp467893, r := 64141, t := 252224, hrt := by decide, hc1 := Block38912.hc1467893, hpExp := Block38912.hpExp467893, ht := by decide },
  { original := ⟨38998, by norm_num⟩, p := 467893, hp := Block38912.hp467893, r := 232235, t := 145311, hrt := by decide, hc1 := Block38912.hc1467893, hpExp := Block38912.hpExp467893, ht := by decide },
  { original := ⟨38999, by norm_num⟩, p := 467893, hp := Block38912.hp467893, r := 354395, t := 70358, hrt := by decide, hc1 := Block38912.hc1467893, hpExp := Block38912.hpExp467893, ht := by decide },
  { original := ⟨39000, by norm_num⟩, p := 467899, hp := Block38912.hp467899, r := 30212, t := 136609, hrt := by decide, hc1 := Block38912.hc1467899, hpExp := Block38912.hpExp467899, ht := by decide },
  { original := ⟨39001, by norm_num⟩, p := 467941, hp := Block38912.hp467941, r := 372875, t := 462028, hrt := by decide, hc1 := Block38912.hc1467941, hpExp := Block38912.hpExp467941, ht := by decide },
  { original := ⟨39002, by norm_num⟩, p := 467953, hp := Block38912.hp467953, r := 267204, t := 388134, hrt := by decide, hc1 := Block38912.hc1467953, hpExp := Block38912.hpExp467953, ht := by decide },
  { original := ⟨39003, by norm_num⟩, p := 467977, hp := Block38912.hp467977, r := 413594, t := 449389, hrt := by decide, hc1 := Block38912.hc1467977, hpExp := Block38912.hpExp467977, ht := by decide },
  { original := ⟨39004, by norm_num⟩, p := 468001, hp := Block38912.hp468001, r := 96054, t := 102873, hrt := by decide, hc1 := Block38912.hc1468001, hpExp := Block38912.hpExp468001, ht := by decide },
  { original := ⟨39005, by norm_num⟩, p := 468011, hp := Block38912.hp468011, r := 363578, t := 106328, hrt := by decide, hc1 := Block38912.hc1468011, hpExp := Block38912.hpExp468011, ht := by decide },
  { original := ⟨39006, by norm_num⟩, p := 468029, hp := Block38912.hp468029, r := 242003, t := 98987, hrt := by decide, hc1 := Block38912.hc1468029, hpExp := Block38912.hpExp468029, ht := by decide },
  { original := ⟨39007, by norm_num⟩, p := 468059, hp := Block38912.hp468059, r := 58898, t := 77621, hrt := by decide, hc1 := Block38912.hc1468059, hpExp := Block38912.hpExp468059, ht := by decide },
  { original := ⟨39008, by norm_num⟩, p := 468059, hp := Block38912.hp468059, r := 309832, t := 115974, hrt := by decide, hc1 := Block38912.hc1468059, hpExp := Block38912.hpExp468059, ht := by decide },
  { original := ⟨39009, by norm_num⟩, p := 468059, hp := Block38912.hp468059, r := 453449, t := 274464, hrt := by decide, hc1 := Block38912.hc1468059, hpExp := Block38912.hpExp468059, ht := by decide },
  { original := ⟨39010, by norm_num⟩, p := 468067, hp := Block38912.hp468067, r := 201270, t := 372168, hrt := by decide, hc1 := Block38912.hc1468067, hpExp := Block38912.hpExp468067, ht := by decide },
  { original := ⟨39011, by norm_num⟩, p := 468107, hp := Block38912.hp468107, r := 261743, t := 246935, hrt := by decide, hc1 := Block38912.hc1468107, hpExp := Block38912.hpExp468107, ht := by decide },
  { original := ⟨39012, by norm_num⟩, p := 468109, hp := Block38912.hp468109, r := 78266, t := 53755, hrt := by decide, hc1 := Block38912.hc1468109, hpExp := Block38912.hpExp468109, ht := by decide },
  { original := ⟨39013, by norm_num⟩, p := 468113, hp := Block38912.hp468113, r := 139337, t := 102774, hrt := by decide, hc1 := Block38912.hc1468113, hpExp := Block38912.hpExp468113, ht := by decide },
  { original := ⟨39014, by norm_num⟩, p := 468121, hp := Block38912.hp468121, r := 62189, t := 78880, hrt := by decide, hc1 := Block38912.hc1468121, hpExp := Block38912.hpExp468121, ht := by decide },
  { original := ⟨39015, by norm_num⟩, p := 468121, hp := Block38912.hp468121, r := 110797, t := 425326, hrt := by decide, hc1 := Block38912.hc1468121, hpExp := Block38912.hpExp468121, ht := by decide },
  { original := ⟨39016, by norm_num⟩, p := 468121, hp := Block38912.hp468121, r := 168346, t := 432036, hrt := by decide, hc1 := Block38912.hc1468121, hpExp := Block38912.hpExp468121, ht := by decide },
  { original := ⟨39017, by norm_num⟩, p := 468133, hp := Block38912.hp468133, r := 169075, t := 62860, hrt := by decide, hc1 := Block38912.hc1468133, hpExp := Block38912.hpExp468133, ht := by decide },
  { original := ⟨39018, by norm_num⟩, p := 468133, hp := Block38912.hp468133, r := 266684, t := 228815, hrt := by decide, hc1 := Block38912.hc1468133, hpExp := Block38912.hpExp468133, ht := by decide },
  { original := ⟨39019, by norm_num⟩, p := 468133, hp := Block38912.hp468133, r := 280927, t := 176458, hrt := by decide, hc1 := Block38912.hc1468133, hpExp := Block38912.hpExp468133, ht := by decide },
  { original := ⟨39020, by norm_num⟩, p := 468137, hp := Block38912.hp468137, r := 172995, t := 238440, hrt := by decide, hc1 := Block38912.hc1468137, hpExp := Block38912.hpExp468137, ht := by decide },
  { original := ⟨39021, by norm_num⟩, p := 468187, hp := Block38912.hp468187, r := 420862, t := 67440, hrt := by decide, hc1 := Block38912.hc1468187, hpExp := Block38912.hpExp468187, ht := by decide },
  { original := ⟨39022, by norm_num⟩, p := 468239, hp := Block38912.hp468239, r := 301560, t := 407800, hrt := by decide, hc1 := Block38912.hc1468239, hpExp := Block38912.hpExp468239, ht := by decide },
  { original := ⟨39023, by norm_num⟩, p := 468253, hp := Block38912.hp468253, r := 340194, t := 25817, hrt := by decide, hc1 := Block38912.hc1468253, hpExp := Block38912.hpExp468253, ht := by decide },
  { original := ⟨39024, by norm_num⟩, p := 468271, hp := Block38912.hp468271, r := 80287, t := 6324, hrt := by decide, hc1 := Block38912.hc1468271, hpExp := Block38912.hpExp468271, ht := by decide },
  { original := ⟨39025, by norm_num⟩, p := 468271, hp := Block38912.hp468271, r := 312069, t := 305189, hrt := by decide, hc1 := Block38912.hc1468271, hpExp := Block38912.hpExp468271, ht := by decide },
  { original := ⟨39026, by norm_num⟩, p := 468271, hp := Block38912.hp468271, r := 446131, t := 156758, hrt := by decide, hc1 := Block38912.hc1468271, hpExp := Block38912.hpExp468271, ht := by decide },
  { original := ⟨39027, by norm_num⟩, p := 468277, hp := Block38912.hp468277, r := 255085, t := 9083, hrt := by decide, hc1 := Block38912.hc1468277, hpExp := Block38912.hpExp468277, ht := by decide },
  { original := ⟨39028, by norm_num⟩, p := 468289, hp := Block38912.hp468289, r := 105176, t := 394418, hrt := by decide, hc1 := Block38912.hc1468289, hpExp := Block38912.hpExp468289, ht := by decide },
  { original := ⟨39029, by norm_num⟩, p := 468319, hp := Block38912.hp468319, r := 87002, t := 264650, hrt := by decide, hc1 := Block38912.hc1468319, hpExp := Block38912.hpExp468319, ht := by decide },
  { original := ⟨39030, by norm_num⟩, p := 468323, hp := Block38912.hp468323, r := 264204, t := 202517, hrt := by decide, hc1 := Block38912.hc1468323, hpExp := Block38912.hpExp468323, ht := by decide },
  { original := ⟨39031, by norm_num⟩, p := 468359, hp := Block38912.hp468359, r := 194518, t := 379019, hrt := by decide, hc1 := Block38912.hc1468359, hpExp := Block38912.hpExp468359, ht := by decide },
  { original := ⟨39032, by norm_num⟩, p := 468371, hp := Block38912.hp468371, r := 177753, t := 373334, hrt := by decide, hc1 := Block38912.hc1468371, hpExp := Block38912.hpExp468371, ht := by decide },
  { original := ⟨39033, by norm_num⟩, p := 468389, hp := Block38912.hp468389, r := 341285, t := 30291, hrt := by decide, hc1 := Block38912.hc1468389, hpExp := Block38912.hpExp468389, ht := by decide },
  { original := ⟨39034, by norm_num⟩, p := 468389, hp := Block38912.hp468389, r := 350441, t := 90801, hrt := by decide, hc1 := Block38912.hc1468389, hpExp := Block38912.hpExp468389, ht := by decide },
  { original := ⟨39035, by norm_num⟩, p := 468389, hp := Block38912.hp468389, r := 397891, t := 347297, hrt := by decide, hc1 := Block38912.hc1468389, hpExp := Block38912.hpExp468389, ht := by decide },
  { original := ⟨39036, by norm_num⟩, p := 468451, hp := Block38912.hp468451, r := 441849, t := 182702, hrt := by decide, hc1 := Block38912.hc1468451, hpExp := Block38912.hpExp468451, ht := by decide },
  { original := ⟨39037, by norm_num⟩, p := 468463, hp := Block38912.hp468463, r := 338155, t := 442107, hrt := by decide, hc1 := Block38912.hc1468463, hpExp := Block38912.hpExp468463, ht := by decide },
  { original := ⟨39038, by norm_num⟩, p := 468463, hp := Block38912.hp468463, r := 366653, t := 270578, hrt := by decide, hc1 := Block38912.hc1468463, hpExp := Block38912.hpExp468463, ht := by decide },
  { original := ⟨39039, by norm_num⟩, p := 468463, hp := Block38912.hp468463, r := 394507, t := 224241, hrt := by decide, hc1 := Block38912.hc1468463, hpExp := Block38912.hpExp468463, ht := by decide },
  { original := ⟨39040, by norm_num⟩, p := 468473, hp := Block38912.hp468473, r := 140560, t := 354697, hrt := by decide, hc1 := Block38912.hc1468473, hpExp := Block38912.hpExp468473, ht := by decide },
  { original := ⟨39041, by norm_num⟩, p := 468493, hp := Block38912.hp468493, r := 67106, t := 227837, hrt := by decide, hc1 := Block38912.hc1468493, hpExp := Block38912.hpExp468493, ht := by decide },
  { original := ⟨39042, by norm_num⟩, p := 468499, hp := Block38912.hp468499, r := 283177, t := 348621, hrt := by decide, hc1 := Block38912.hc1468499, hpExp := Block38912.hpExp468499, ht := by decide },
  { original := ⟨39043, by norm_num⟩, p := 468551, hp := Block38912.hp468551, r := 326568, t := 150061, hrt := by decide, hc1 := Block38912.hc1468551, hpExp := Block38912.hpExp468551, ht := by decide },
  { original := ⟨39044, by norm_num⟩, p := 468593, hp := Block38912.hp468593, r := 412028, t := 233614, hrt := by decide, hc1 := Block38912.hc1468593, hpExp := Block38912.hpExp468593, ht := by decide },
  { original := ⟨39045, by norm_num⟩, p := 468613, hp := Block38912.hp468613, r := 418779, t := 146781, hrt := by decide, hc1 := Block38912.hc1468613, hpExp := Block38912.hpExp468613, ht := by decide },
  { original := ⟨39046, by norm_num⟩, p := 468619, hp := Block38912.hp468619, r := 113421, t := 46921, hrt := by decide, hc1 := Block38912.hc1468619, hpExp := Block38912.hpExp468619, ht := by decide },
  { original := ⟨39047, by norm_num⟩, p := 468619, hp := Block38912.hp468619, r := 251438, t := 258436, hrt := by decide, hc1 := Block38912.hc1468619, hpExp := Block38912.hpExp468619, ht := by decide },
  { original := ⟨39048, by norm_num⟩, p := 468619, hp := Block38912.hp468619, r := 253823, t := 163262, hrt := by decide, hc1 := Block38912.hc1468619, hpExp := Block38912.hpExp468619, ht := by decide },
  { original := ⟨39049, by norm_num⟩, p := 468623, hp := Block38912.hp468623, r := 174267, t := 91007, hrt := by decide, hc1 := Block38912.hc1468623, hpExp := Block38912.hpExp468623, ht := by decide },
  { original := ⟨39050, by norm_num⟩, p := 468647, hp := Block38912.hp468647, r := 401217, t := 159285, hrt := by decide, hc1 := Block38912.hc1468647, hpExp := Block38912.hpExp468647, ht := by decide },
  { original := ⟨39051, by norm_num⟩, p := 468661, hp := Block38912.hp468661, r := 105480, t := 442447, hrt := by decide, hc1 := Block38912.hc1468661, hpExp := Block38912.hpExp468661, ht := by decide },
  { original := ⟨39052, by norm_num⟩, p := 468661, hp := Block38912.hp468661, r := 218799, t := 452265, hrt := by decide, hc1 := Block38912.hc1468661, hpExp := Block38912.hpExp468661, ht := by decide },
  { original := ⟨39053, by norm_num⟩, p := 468661, hp := Block38912.hp468661, r := 336859, t := 42610, hrt := by decide, hc1 := Block38912.hc1468661, hpExp := Block38912.hpExp468661, ht := by decide },
  { original := ⟨39054, by norm_num⟩, p := 468683, hp := Block38912.hp468683, r := 64705, t := 328926, hrt := by decide, hc1 := Block38912.hc1468683, hpExp := Block38912.hpExp468683, ht := by decide },
  { original := ⟨39055, by norm_num⟩, p := 468691, hp := Block38912.hp468691, r := 306140, t := 3670, hrt := by decide, hc1 := Block38912.hc1468691, hpExp := Block38912.hpExp468691, ht := by decide },
  { original := ⟨39056, by norm_num⟩, p := 468697, hp := Block38912.hp468697, r := 285772, t := 365108, hrt := by decide, hc1 := Block38912.hc1468697, hpExp := Block38912.hpExp468697, ht := by decide },
  { original := ⟨39057, by norm_num⟩, p := 468703, hp := Block38912.hp468703, r := 10365, t := 424766, hrt := by decide, hc1 := Block38912.hc1468703, hpExp := Block38912.hpExp468703, ht := by decide },
  { original := ⟨39058, by norm_num⟩, p := 468703, hp := Block38912.hp468703, r := 102185, t := 149443, hrt := by decide, hc1 := Block38912.hc1468703, hpExp := Block38912.hpExp468703, ht := by decide },
  { original := ⟨39059, by norm_num⟩, p := 468703, hp := Block38912.hp468703, r := 153459, t := 363197, hrt := by decide, hc1 := Block38912.hc1468703, hpExp := Block38912.hpExp468703, ht := by decide },
  { original := ⟨39060, by norm_num⟩, p := 468709, hp := Block38912.hp468709, r := 634, t := 188160, hrt := by decide, hc1 := Block38912.hc1468709, hpExp := Block38912.hpExp468709, ht := by decide },
  { original := ⟨39061, by norm_num⟩, p := 468737, hp := Block38912.hp468737, r := 463363, t := 313751, hrt := by decide, hc1 := Block38912.hc1468737, hpExp := Block38912.hpExp468737, ht := by decide },
  { original := ⟨39062, by norm_num⟩, p := 468773, hp := Block38912.hp468773, r := 73538, t := 467855, hrt := by decide, hc1 := Block38912.hc1468773, hpExp := Block38912.hpExp468773, ht := by decide },
  { original := ⟨39063, by norm_num⟩, p := 468773, hp := Block38912.hp468773, r := 192396, t := 91536, hrt := by decide, hc1 := Block38912.hc1468773, hpExp := Block38912.hpExp468773, ht := by decide },
  { original := ⟨39064, by norm_num⟩, p := 468773, hp := Block38912.hp468773, r := 307222, t := 378155, hrt := by decide, hc1 := Block38912.hc1468773, hpExp := Block38912.hpExp468773, ht := by decide },
  { original := ⟨39065, by norm_num⟩, p := 468803, hp := Block38912.hp468803, r := 331006, t := 459514, hrt := by decide, hc1 := Block38912.hc1468803, hpExp := Block38912.hpExp468803, ht := by decide },
  { original := ⟨39066, by norm_num⟩, p := 468817, hp := Block38912.hp468817, r := 6628, t := 135534, hrt := by decide, hc1 := Block38912.hc1468817, hpExp := Block38912.hpExp468817, ht := by decide },
  { original := ⟨39067, by norm_num⟩, p := 468841, hp := Block38912.hp468841, r := 334432, t := 374527, hrt := by decide, hc1 := Block38912.hc1468841, hpExp := Block38912.hpExp468841, ht := by decide },
  { original := ⟨39068, by norm_num⟩, p := 468859, hp := Block38912.hp468859, r := 17290, t := 178718, hrt := by decide, hc1 := Block38912.hc1468859, hpExp := Block38912.hpExp468859, ht := by decide },
  { original := ⟨39069, by norm_num⟩, p := 468883, hp := Block38912.hp468883, r := 224257, t := 121799, hrt := by decide, hc1 := Block38912.hc1468883, hpExp := Block38912.hpExp468883, ht := by decide },
  { original := ⟨39070, by norm_num⟩, p := 468887, hp := Block38912.hp468887, r := 440318, t := 424364, hrt := by decide, hc1 := Block38912.hc1468887, hpExp := Block38912.hpExp468887, ht := by decide },
  { original := ⟨39071, by norm_num⟩, p := 468889, hp := Block38912.hp468889, r := 218814, t := 196621, hrt := by decide, hc1 := Block38912.hc1468889, hpExp := Block38912.hpExp468889, ht := by decide },
  { original := ⟨39072, by norm_num⟩, p := 468893, hp := Block38912.hp468893, r := 456305, t := 330563, hrt := by decide, hc1 := Block38912.hc1468893, hpExp := Block38912.hpExp468893, ht := by decide },
  { original := ⟨39073, by norm_num⟩, p := 468899, hp := Block38912.hp468899, r := 38398, t := 66668, hrt := by decide, hc1 := Block38912.hc1468899, hpExp := Block38912.hpExp468899, ht := by decide },
  { original := ⟨39074, by norm_num⟩, p := 468899, hp := Block38912.hp468899, r := 69237, t := 144757, hrt := by decide, hc1 := Block38912.hc1468899, hpExp := Block38912.hpExp468899, ht := by decide },
  { original := ⟨39075, by norm_num⟩, p := 468899, hp := Block38912.hp468899, r := 431921, t := 257474, hrt := by decide, hc1 := Block38912.hc1468899, hpExp := Block38912.hpExp468899, ht := by decide },
  { original := ⟨39076, by norm_num⟩, p := 468913, hp := Block38912.hp468913, r := 43449, t := 127603, hrt := by decide, hc1 := Block38912.hc1468913, hpExp := Block38912.hpExp468913, ht := by decide },
  { original := ⟨39077, by norm_num⟩, p := 468913, hp := Block38912.hp468913, r := 340822, t := 232171, hrt := by decide, hc1 := Block38912.hc1468913, hpExp := Block38912.hpExp468913, ht := by decide },
  { original := ⟨39078, by norm_num⟩, p := 468913, hp := Block38912.hp468913, r := 415226, t := 109139, hrt := by decide, hc1 := Block38912.hc1468913, hpExp := Block38912.hpExp468913, ht := by decide },
  { original := ⟨39079, by norm_num⟩, p := 468953, hp := Block38912.hp468953, r := 302354, t := 8702, hrt := by decide, hc1 := Block38912.hc1468953, hpExp := Block38912.hpExp468953, ht := by decide },
  { original := ⟨39080, by norm_num⟩, p := 468953, hp := Block38912.hp468953, r := 325400, t := 10899, hrt := by decide, hc1 := Block38912.hc1468953, hpExp := Block38912.hpExp468953, ht := by decide },
  { original := ⟨39081, by norm_num⟩, p := 468953, hp := Block38912.hp468953, r := 403336, t := 449352, hrt := by decide, hc1 := Block38912.hc1468953, hpExp := Block38912.hpExp468953, ht := by decide },
  { original := ⟨39082, by norm_num⟩, p := 468983, hp := Block38912.hp468983, r := 161975, t := 269498, hrt := by decide, hc1 := Block38912.hc1468983, hpExp := Block38912.hpExp468983, ht := by decide },
  { original := ⟨39083, by norm_num⟩, p := 468983, hp := Block38912.hp468983, r := 254435, t := 193425, hrt := by decide, hc1 := Block38912.hc1468983, hpExp := Block38912.hpExp468983, ht := by decide },
  { original := ⟨39084, by norm_num⟩, p := 468983, hp := Block38912.hp468983, r := 268676, t := 6060, hrt := by decide, hc1 := Block38912.hc1468983, hpExp := Block38912.hpExp468983, ht := by decide },
  { original := ⟨39085, by norm_num⟩, p := 469009, hp := Block38912.hp469009, r := 4520, t := 180823, hrt := by decide, hc1 := Block38912.hc1469009, hpExp := Block38912.hpExp469009, ht := by decide },
  { original := ⟨39086, by norm_num⟩, p := 469009, hp := Block38912.hp469009, r := 9926, t := 140440, hrt := by decide, hc1 := Block38912.hc1469009, hpExp := Block38912.hpExp469009, ht := by decide },
  { original := ⟨39087, by norm_num⟩, p := 469009, hp := Block38912.hp469009, r := 146156, t := 147746, hrt := by decide, hc1 := Block38912.hc1469009, hpExp := Block38912.hpExp469009, ht := by decide },
  { original := ⟨39088, by norm_num⟩, p := 469031, hp := Block38912.hp469031, r := 335358, t := 161193, hrt := by decide, hc1 := Block38912.hc1469031, hpExp := Block38912.hpExp469031, ht := by decide },
  { original := ⟨39089, by norm_num⟩, p := 469037, hp := Block38912.hp469037, r := 193385, t := 335176, hrt := by decide, hc1 := Block38912.hc1469037, hpExp := Block38912.hpExp469037, ht := by decide },
  { original := ⟨39090, by norm_num⟩, p := 469069, hp := Block38912.hp469069, r := 406499, t := 247526, hrt := by decide, hc1 := Block38912.hc1469069, hpExp := Block38912.hpExp469069, ht := by decide },
  { original := ⟨39091, by norm_num⟩, p := 469099, hp := Block38912.hp469099, r := 422345, t := 382276, hrt := by decide, hc1 := Block38912.hc1469099, hpExp := Block38912.hpExp469099, ht := by decide },
  { original := ⟨39092, by norm_num⟩, p := 469121, hp := Block38912.hp469121, r := 465461, t := 123113, hrt := by decide, hc1 := Block38912.hc1469121, hpExp := Block38912.hpExp469121, ht := by decide },
  { original := ⟨39093, by norm_num⟩, p := 469127, hp := Block38912.hp469127, r := 16442, t := 267809, hrt := by decide, hc1 := Block38912.hc1469127, hpExp := Block38912.hpExp469127, ht := by decide },
  { original := ⟨39094, by norm_num⟩, p := 469127, hp := Block38912.hp469127, r := 191564, t := 357585, hrt := by decide, hc1 := Block38912.hc1469127, hpExp := Block38912.hpExp469127, ht := by decide },
  { original := ⟨39095, by norm_num⟩, p := 469127, hp := Block38912.hp469127, r := 340797, t := 312860, hrt := by decide, hc1 := Block38912.hc1469127, hpExp := Block38912.hpExp469127, ht := by decide },
  { original := ⟨39096, by norm_num⟩, p := 469141, hp := Block38912.hp469141, r := 275147, t := 294875, hrt := by decide, hc1 := Block38912.hc1469141, hpExp := Block38912.hpExp469141, ht := by decide },
  { original := ⟨39097, by norm_num⟩, p := 469169, hp := Block38912.hp469169, r := 256976, t := 83564, hrt := by decide, hc1 := Block38912.hc1469169, hpExp := Block38912.hpExp469169, ht := by decide },
  { original := ⟨39098, by norm_num⟩, p := 469193, hp := Block38912.hp469193, r := 196249, t := 131875, hrt := by decide, hc1 := Block38912.hc1469193, hpExp := Block38912.hpExp469193, ht := by decide },
  { original := ⟨39099, by norm_num⟩, p := 469207, hp := Block38912.hp469207, r := 422123, t := 130061, hrt := by decide, hc1 := Block38912.hc1469207, hpExp := Block38912.hpExp469207, ht := by decide },
  { original := ⟨39100, by norm_num⟩, p := 469219, hp := Block38912.hp469219, r := 163751, t := 48895, hrt := by decide, hc1 := Block38912.hc1469219, hpExp := Block38912.hpExp469219, ht := by decide },
  { original := ⟨39101, by norm_num⟩, p := 469229, hp := Block38912.hp469229, r := 114646, t := 30603, hrt := by decide, hc1 := Block38912.hc1469229, hpExp := Block38912.hpExp469229, ht := by decide },
  { original := ⟨39102, by norm_num⟩, p := 469229, hp := Block38912.hp469229, r := 130802, t := 50840, hrt := by decide, hc1 := Block38912.hc1469229, hpExp := Block38912.hpExp469229, ht := by decide },
  { original := ⟨39103, by norm_num⟩, p := 469229, hp := Block38912.hp469229, r := 253074, t := 387786, hrt := by decide, hc1 := Block38912.hc1469229, hpExp := Block38912.hpExp469229, ht := by decide },
  { original := ⟨39104, by norm_num⟩, p := 469241, hp := Block38912.hp469241, r := 257302, t := 118598, hrt := by decide, hc1 := Block38912.hc1469241, hpExp := Block38912.hpExp469241, ht := by decide },
  { original := ⟨39105, by norm_num⟩, p := 469267, hp := Block38912.hp469267, r := 364902, t := 455098, hrt := by decide, hc1 := Block38912.hc1469267, hpExp := Block38912.hpExp469267, ht := by decide },
  { original := ⟨39106, by norm_num⟩, p := 469279, hp := Block38912.hp469279, r := 378753, t := 133156, hrt := by decide, hc1 := Block38912.hc1469279, hpExp := Block38912.hpExp469279, ht := by decide },
  { original := ⟨39107, by norm_num⟩, p := 469283, hp := Block38912.hp469283, r := 278858, t := 35672, hrt := by decide, hc1 := Block38912.hc1469283, hpExp := Block38912.hpExp469283, ht := by decide },
  { original := ⟨39108, by norm_num⟩, p := 469303, hp := Block38912.hp469303, r := 15188, t := 103830, hrt := by decide, hc1 := Block38912.hc1469303, hpExp := Block38912.hpExp469303, ht := by decide },
  { original := ⟨39109, by norm_num⟩, p := 469303, hp := Block38912.hp469303, r := 109415, t := 206179, hrt := by decide, hc1 := Block38912.hc1469303, hpExp := Block38912.hpExp469303, ht := by decide },
  { original := ⟨39110, by norm_num⟩, p := 469303, hp := Block38912.hp469303, r := 256734, t := 159294, hrt := by decide, hc1 := Block38912.hc1469303, hpExp := Block38912.hpExp469303, ht := by decide },
  { original := ⟨39111, by norm_num⟩, p := 469321, hp := Block38912.hp469321, r := 401721, t := 465746, hrt := by decide, hc1 := Block38912.hc1469321, hpExp := Block38912.hpExp469321, ht := by decide },
  { original := ⟨39112, by norm_num⟩, p := 469331, hp := Block38912.hp469331, r := 360642, t := 235454, hrt := by decide, hc1 := Block38912.hc1469331, hpExp := Block38912.hpExp469331, ht := by decide },
  { original := ⟨39113, by norm_num⟩, p := 469363, hp := Block38912.hp469363, r := 440250, t := 377939, hrt := by decide, hc1 := Block38912.hc1469363, hpExp := Block38912.hpExp469363, ht := by decide },
  { original := ⟨39114, by norm_num⟩, p := 469367, hp := Block38912.hp469367, r := 233160, t := 387611, hrt := by decide, hc1 := Block38912.hc1469367, hpExp := Block38912.hpExp469367, ht := by decide },
  { original := ⟨39115, by norm_num⟩, p := 469369, hp := Block38912.hp469369, r := 67174, t := 426387, hrt := by decide, hc1 := Block38912.hc1469369, hpExp := Block38912.hpExp469369, ht := by decide },
  { original := ⟨39116, by norm_num⟩, p := 469369, hp := Block38912.hp469369, r := 397673, t := 427022, hrt := by decide, hc1 := Block38912.hc1469369, hpExp := Block38912.hpExp469369, ht := by decide },
  { original := ⟨39117, by norm_num⟩, p := 469369, hp := Block38912.hp469369, r := 405140, t := 85329, hrt := by decide, hc1 := Block38912.hc1469369, hpExp := Block38912.hpExp469369, ht := by decide },
  { original := ⟨39118, by norm_num⟩, p := 469397, hp := Block38912.hp469397, r := 158047, t := 270367, hrt := by decide, hc1 := Block38912.hc1469397, hpExp := Block38912.hpExp469397, ht := by decide },
  { original := ⟨39119, by norm_num⟩, p := 469439, hp := Block38912.hp469439, r := 233168, t := 461459, hrt := by decide, hc1 := Block38912.hc1469439, hpExp := Block38912.hpExp469439, ht := by decide },
  { original := ⟨39120, by norm_num⟩, p := 469487, hp := Block38912.hp469487, r := 382216, t := 309533, hrt := by decide, hc1 := Block38912.hc1469487, hpExp := Block38912.hpExp469487, ht := by decide },
  { original := ⟨39121, by norm_num⟩, p := 469529, hp := Block38912.hp469529, r := 17390, t := 286017, hrt := by decide, hc1 := Block38912.hc1469529, hpExp := Block38912.hpExp469529, ht := by decide },
  { original := ⟨39122, by norm_num⟩, p := 469541, hp := Block38912.hp469541, r := 28083, t := 21358, hrt := by decide, hc1 := Block38912.hc1469541, hpExp := Block38912.hpExp469541, ht := by decide },
  { original := ⟨39123, by norm_num⟩, p := 469541, hp := Block38912.hp469541, r := 46589, t := 171511, hrt := by decide, hc1 := Block38912.hc1469541, hpExp := Block38912.hpExp469541, ht := by decide },
  { original := ⟨39124, by norm_num⟩, p := 469541, hp := Block38912.hp469541, r := 361057, t := 276672, hrt := by decide, hc1 := Block38912.hc1469541, hpExp := Block38912.hpExp469541, ht := by decide },
  { original := ⟨39125, by norm_num⟩, p := 469561, hp := Block38912.hp469561, r := 132971, t := 300978, hrt := by decide, hc1 := Block38912.hc1469561, hpExp := Block38912.hpExp469561, ht := by decide },
  { original := ⟨39126, by norm_num⟩, p := 469589, hp := Block38912.hp469589, r := 373153, t := 300847, hrt := by decide, hc1 := Block38912.hc1469589, hpExp := Block38912.hpExp469589, ht := by decide },
  { original := ⟨39127, by norm_num⟩, p := 469627, hp := Block38912.hp469627, r := 198412, t := 279214, hrt := by decide, hc1 := Block38912.hc1469627, hpExp := Block38912.hpExp469627, ht := by decide },
  { original := ⟨39128, by norm_num⟩, p := 469631, hp := Block38912.hp469631, r := 467490, t := 335339, hrt := by decide, hc1 := Block38912.hc1469631, hpExp := Block38912.hpExp469631, ht := by decide },
  { original := ⟨39129, by norm_num⟩, p := 469673, hp := Block38912.hp469673, r := 196416, t := 96250, hrt := by decide, hc1 := Block38912.hc1469673, hpExp := Block38912.hpExp469673, ht := by decide },
  { original := ⟨39130, by norm_num⟩, p := 469673, hp := Block38912.hp469673, r := 249589, t := 87594, hrt := by decide, hc1 := Block38912.hc1469673, hpExp := Block38912.hpExp469673, ht := by decide },
  { original := ⟨39131, by norm_num⟩, p := 469673, hp := Block38912.hp469673, r := 332295, t := 285829, hrt := by decide, hc1 := Block38912.hc1469673, hpExp := Block38912.hpExp469673, ht := by decide },
  { original := ⟨39132, by norm_num⟩, p := 469717, hp := Block38912.hp469717, r := 159713, t := 234270, hrt := by decide, hc1 := Block38912.hc1469717, hpExp := Block38912.hpExp469717, ht := by decide },
  { original := ⟨39133, by norm_num⟩, p := 469717, hp := Block38912.hp469717, r := 224881, t := 422565, hrt := by decide, hc1 := Block38912.hc1469717, hpExp := Block38912.hpExp469717, ht := by decide },
  { original := ⟨39134, by norm_num⟩, p := 469717, hp := Block38912.hp469717, r := 381005, t := 282599, hrt := by decide, hc1 := Block38912.hc1469717, hpExp := Block38912.hpExp469717, ht := by decide },
  { original := ⟨39135, by norm_num⟩, p := 469723, hp := Block38912.hp469723, r := 269487, t := 410678, hrt := by decide, hc1 := Block38912.hc1469723, hpExp := Block38912.hpExp469723, ht := by decide },
  { original := ⟨39136, by norm_num⟩, p := 469753, hp := Block38912.hp469753, r := 292775, t := 266342, hrt := by decide, hc1 := Block38912.hc1469753, hpExp := Block38912.hpExp469753, ht := by decide },
  { original := ⟨39137, by norm_num⟩, p := 469757, hp := Block38912.hp469757, r := 139386, t := 196273, hrt := by decide, hc1 := Block38912.hc1469757, hpExp := Block38912.hpExp469757, ht := by decide },
  { original := ⟨39138, by norm_num⟩, p := 469793, hp := Block38912.hp469793, r := 446585, t := 349837, hrt := by decide, hc1 := Block38912.hc1469793, hpExp := Block38912.hpExp469793, ht := by decide },
  { original := ⟨39139, by norm_num⟩, p := 469811, hp := Block38912.hp469811, r := 51039, t := 308603, hrt := by decide, hc1 := Block38912.hc1469811, hpExp := Block38912.hpExp469811, ht := by decide },
  { original := ⟨39140, by norm_num⟩, p := 469823, hp := Block38912.hp469823, r := 178691, t := 34866, hrt := by decide, hc1 := Block38912.hc1469823, hpExp := Block38912.hpExp469823, ht := by decide },
  { original := ⟨39141, by norm_num⟩, p := 469841, hp := Block38912.hp469841, r := 213460, t := 48910, hrt := by decide, hc1 := Block38912.hc1469841, hpExp := Block38912.hpExp469841, ht := by decide },
  { original := ⟨39142, by norm_num⟩, p := 469849, hp := Block38912.hp469849, r := 350174, t := 155978, hrt := by decide, hc1 := Block38912.hc1469849, hpExp := Block38912.hpExp469849, ht := by decide },
  { original := ⟨39143, by norm_num⟩, p := 469849, hp := Block38912.hp469849, r := 428200, t := 57541, hrt := by decide, hc1 := Block38912.hc1469849, hpExp := Block38912.hpExp469849, ht := by decide },
  { original := ⟨39144, by norm_num⟩, p := 469849, hp := Block38912.hp469849, r := 453893, t := 256330, hrt := by decide, hc1 := Block38912.hc1469849, hpExp := Block38912.hpExp469849, ht := by decide },
  { original := ⟨39145, by norm_num⟩, p := 469877, hp := Block38912.hp469877, r := 276436, t := 105564, hrt := by decide, hc1 := Block38912.hc1469877, hpExp := Block38912.hpExp469877, ht := by decide },
  { original := ⟨39146, by norm_num⟩, p := 469877, hp := Block38912.hp469877, r := 364057, t := 319529, hrt := by decide, hc1 := Block38912.hc1469877, hpExp := Block38912.hpExp469877, ht := by decide },
  { original := ⟨39147, by norm_num⟩, p := 469877, hp := Block38912.hp469877, r := 403688, t := 44784, hrt := by decide, hc1 := Block38912.hc1469877, hpExp := Block38912.hpExp469877, ht := by decide },
  { original := ⟨39148, by norm_num⟩, p := 469879, hp := Block38912.hp469879, r := 190008, t := 95026, hrt := by decide, hc1 := Block38912.hc1469879, hpExp := Block38912.hpExp469879, ht := by decide },
  { original := ⟨39149, by norm_num⟩, p := 469939, hp := Block38912.hp469939, r := 54504, t := 71231, hrt := by decide, hc1 := Block38912.hc1469939, hpExp := Block38912.hpExp469939, ht := by decide },
  { original := ⟨39150, by norm_num⟩, p := 469939, hp := Block38912.hp469939, r := 410023, t := 176430, hrt := by decide, hc1 := Block38912.hc1469939, hpExp := Block38912.hpExp469939, ht := by decide },
  { original := ⟨39151, by norm_num⟩, p := 469939, hp := Block38912.hp469939, r := 410568, t := 222278, hrt := by decide, hc1 := Block38912.hc1469939, hpExp := Block38912.hpExp469939, ht := by decide },
  { original := ⟨39152, by norm_num⟩, p := 469957, hp := Block38912.hp469957, r := 293452, t := 261406, hrt := by decide, hc1 := Block38912.hc1469957, hpExp := Block38912.hpExp469957, ht := by decide },
  { original := ⟨39153, by norm_num⟩, p := 469979, hp := Block38912.hp469979, r := 375525, t := 301831, hrt := by decide, hc1 := Block38912.hc1469979, hpExp := Block38912.hpExp469979, ht := by decide },
  { original := ⟨39154, by norm_num⟩, p := 470059, hp := Block38912.hp470059, r := 115257, t := 390896, hrt := by decide, hc1 := Block38912.hc1470059, hpExp := Block38912.hpExp470059, ht := by decide },
  { original := ⟨39155, by norm_num⟩, p := 470059, hp := Block38912.hp470059, r := 157436, t := 170459, hrt := by decide, hc1 := Block38912.hc1470059, hpExp := Block38912.hpExp470059, ht := by decide },
  { original := ⟨39156, by norm_num⟩, p := 470059, hp := Block38912.hp470059, r := 280242, t := 378763, hrt := by decide, hc1 := Block38912.hc1470059, hpExp := Block38912.hpExp470059, ht := by decide },
  { original := ⟨39157, by norm_num⟩, p := 470081, hp := Block38912.hp470081, r := 10390, t := 105526, hrt := by decide, hc1 := Block38912.hc1470081, hpExp := Block38912.hpExp470081, ht := by decide },
  { original := ⟨39158, by norm_num⟩, p := 470081, hp := Block38912.hp470081, r := 21788, t := 123074, hrt := by decide, hc1 := Block38912.hc1470081, hpExp := Block38912.hpExp470081, ht := by decide },
  { original := ⟨39159, by norm_num⟩, p := 470081, hp := Block38912.hp470081, r := 338131, t := 241481, hrt := by decide, hc1 := Block38912.hc1470081, hpExp := Block38912.hpExp470081, ht := by decide },
  { original := ⟨39160, by norm_num⟩, p := 470083, hp := Block38912.hp470083, r := 379639, t := 285671, hrt := by decide, hc1 := Block38912.hc1470083, hpExp := Block38912.hpExp470083, ht := by decide },
  { original := ⟨39161, by norm_num⟩, p := 470087, hp := Block38912.hp470087, r := 185810, t := 23903, hrt := by decide, hc1 := Block38912.hc1470087, hpExp := Block38912.hpExp470087, ht := by decide },
  { original := ⟨39162, by norm_num⟩, p := 470087, hp := Block38912.hp470087, r := 438751, t := 217693, hrt := by decide, hc1 := Block38912.hc1470087, hpExp := Block38912.hpExp470087, ht := by decide },
  { original := ⟨39163, by norm_num⟩, p := 470087, hp := Block38912.hp470087, r := 453005, t := 228491, hrt := by decide, hc1 := Block38912.hc1470087, hpExp := Block38912.hpExp470087, ht := by decide },
  { original := ⟨39164, by norm_num⟩, p := 470149, hp := Block38912.hp470149, r := 304012, t := 10724, hrt := by decide, hc1 := Block38912.hc1470149, hpExp := Block38912.hpExp470149, ht := by decide },
  { original := ⟨39165, by norm_num⟩, p := 470167, hp := Block38912.hp470167, r := 29547, t := 379430, hrt := by decide, hc1 := Block38912.hc1470167, hpExp := Block38912.hpExp470167, ht := by decide },
  { original := ⟨39166, by norm_num⟩, p := 470167, hp := Block38912.hp470167, r := 266286, t := 466593, hrt := by decide, hc1 := Block38912.hc1470167, hpExp := Block38912.hpExp470167, ht := by decide },
  { original := ⟨39167, by norm_num⟩, p := 470167, hp := Block38912.hp470167, r := 344043, t := 94311, hrt := by decide, hc1 := Block38912.hc1470167, hpExp := Block38912.hpExp470167, ht := by decide },
  { original := ⟨39168, by norm_num⟩, p := 470179, hp := Block38912.hp470179, r := 27227, t := 216855, hrt := by decide, hc1 := Block38912.hc1470179, hpExp := Block38912.hpExp470179, ht := by decide },
  { original := ⟨39169, by norm_num⟩, p := 470179, hp := Block38912.hp470179, r := 133669, t := 210129, hrt := by decide, hc1 := Block38912.hc1470179, hpExp := Block38912.hpExp470179, ht := by decide },
  { original := ⟨39170, by norm_num⟩, p := 470179, hp := Block38912.hp470179, r := 331607, t := 43195, hrt := by decide, hc1 := Block38912.hc1470179, hpExp := Block38912.hpExp470179, ht := by decide },
  { original := ⟨39171, by norm_num⟩, p := 470201, hp := Block38912.hp470201, r := 114352, t := 205465, hrt := by decide, hc1 := Block38912.hc1470201, hpExp := Block38912.hpExp470201, ht := by decide },
  { original := ⟨39172, by norm_num⟩, p := 470201, hp := Block38912.hp470201, r := 116700, t := 466533, hrt := by decide, hc1 := Block38912.hc1470201, hpExp := Block38912.hpExp470201, ht := by decide },
  { original := ⟨39173, by norm_num⟩, p := 470201, hp := Block38912.hp470201, r := 419954, t := 268404, hrt := by decide, hc1 := Block38912.hc1470201, hpExp := Block38912.hpExp470201, ht := by decide },
  { original := ⟨39174, by norm_num⟩, p := 470209, hp := Block38912.hp470209, r := 365036, t := 459326, hrt := by decide, hc1 := Block38912.hc1470209, hpExp := Block38912.hpExp470209, ht := by decide },
  { original := ⟨39175, by norm_num⟩, p := 470213, hp := Block38912.hp470213, r := 355087, t := 142333, hrt := by decide, hc1 := Block38912.hc1470213, hpExp := Block38912.hpExp470213, ht := by decide },
  { original := ⟨39176, by norm_num⟩, p := 470213, hp := Block38912.hp470213, r := 392551, t := 98116, hrt := by decide, hc1 := Block38912.hc1470213, hpExp := Block38912.hpExp470213, ht := by decide },
  { original := ⟨39177, by norm_num⟩, p := 470213, hp := Block38912.hp470213, r := 414968, t := 229764, hrt := by decide, hc1 := Block38912.hc1470213, hpExp := Block38912.hpExp470213, ht := by decide },
  { original := ⟨39178, by norm_num⟩, p := 470227, hp := Block38912.hp470227, r := 30640, t := 271035, hrt := by decide, hc1 := Block38912.hc1470227, hpExp := Block38912.hpExp470227, ht := by decide },
  { original := ⟨39179, by norm_num⟩, p := 470227, hp := Block38912.hp470227, r := 52712, t := 202959, hrt := by decide, hc1 := Block38912.hc1470227, hpExp := Block38912.hpExp470227, ht := by decide },
  { original := ⟨39180, by norm_num⟩, p := 470227, hp := Block38912.hp470227, r := 179694, t := 466460, hrt := by decide, hc1 := Block38912.hc1470227, hpExp := Block38912.hpExp470227, ht := by decide },
  { original := ⟨39181, by norm_num⟩, p := 470251, hp := Block38912.hp470251, r := 380627, t := 409739, hrt := by decide, hc1 := Block38912.hc1470251, hpExp := Block38912.hpExp470251, ht := by decide },
  { original := ⟨39182, by norm_num⟩, p := 470263, hp := Block38912.hp470263, r := 146514, t := 330352, hrt := by decide, hc1 := Block38912.hc1470263, hpExp := Block38912.hpExp470263, ht := by decide },
  { original := ⟨39183, by norm_num⟩, p := 470263, hp := Block38912.hp470263, r := 195501, t := 28242, hrt := by decide, hc1 := Block38912.hc1470263, hpExp := Block38912.hpExp470263, ht := by decide },
  { original := ⟨39184, by norm_num⟩, p := 470263, hp := Block38912.hp470263, r := 389550, t := 111669, hrt := by decide, hc1 := Block38912.hc1470263, hpExp := Block38912.hpExp470263, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime38912 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert38912 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert38912_original : CertSeq 38912 cert38912 := by intro i; fin_cases i <;> rfl

theorem cert38912_rawRoot (i : Fin 256) : rawEval (cert38912 i).p (cert38912 i).r = 0 := by
  exact cert_rawRoot (cert38912 i)

@[simp] theorem prime38912_absNorm (i : Fin 256) :
    (prime38912 i).asIdeal.absNorm = (cert38912 i).p := by
  simp [prime38912]

@[simp] theorem prime38912_inertiaDeg (i : Fin 256) :
    (prime38912 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime38912]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert38912_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert38912_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime38912_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime38912_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
