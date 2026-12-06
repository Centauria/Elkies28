import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block80640
theorem hp1030349 : Nat.Prime 1030349 := by norm_num
theorem hc11030349 : (K28Cubic.c1 : ZMod 1030349) ≠ 0 := by decide
theorem hpExp1030349 : ¬ 1030349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030357 : Nat.Prime 1030357 := by norm_num
theorem hc11030357 : (K28Cubic.c1 : ZMod 1030357) ≠ 0 := by decide
theorem hpExp1030357 : ¬ 1030357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030361 : Nat.Prime 1030361 := by norm_num
theorem hc11030361 : (K28Cubic.c1 : ZMod 1030361) ≠ 0 := by decide
theorem hpExp1030361 : ¬ 1030361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030369 : Nat.Prime 1030369 := by norm_num
theorem hc11030369 : (K28Cubic.c1 : ZMod 1030369) ≠ 0 := by decide
theorem hpExp1030369 : ¬ 1030369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030411 : Nat.Prime 1030411 := by norm_num
theorem hc11030411 : (K28Cubic.c1 : ZMod 1030411) ≠ 0 := by decide
theorem hpExp1030411 : ¬ 1030411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030417 : Nat.Prime 1030417 := by norm_num
theorem hc11030417 : (K28Cubic.c1 : ZMod 1030417) ≠ 0 := by decide
theorem hpExp1030417 : ¬ 1030417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030441 : Nat.Prime 1030441 := by norm_num
theorem hc11030441 : (K28Cubic.c1 : ZMod 1030441) ≠ 0 := by decide
theorem hpExp1030441 : ¬ 1030441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030451 : Nat.Prime 1030451 := by norm_num
theorem hc11030451 : (K28Cubic.c1 : ZMod 1030451) ≠ 0 := by decide
theorem hpExp1030451 : ¬ 1030451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030529 : Nat.Prime 1030529 := by norm_num
theorem hc11030529 : (K28Cubic.c1 : ZMod 1030529) ≠ 0 := by decide
theorem hpExp1030529 : ¬ 1030529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030571 : Nat.Prime 1030571 := by norm_num
theorem hc11030571 : (K28Cubic.c1 : ZMod 1030571) ≠ 0 := by decide
theorem hpExp1030571 : ¬ 1030571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030637 : Nat.Prime 1030637 := by norm_num
theorem hc11030637 : (K28Cubic.c1 : ZMod 1030637) ≠ 0 := by decide
theorem hpExp1030637 : ¬ 1030637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030639 : Nat.Prime 1030639 := by norm_num
theorem hc11030639 : (K28Cubic.c1 : ZMod 1030639) ≠ 0 := by decide
theorem hpExp1030639 : ¬ 1030639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030643 : Nat.Prime 1030643 := by norm_num
theorem hc11030643 : (K28Cubic.c1 : ZMod 1030643) ≠ 0 := by decide
theorem hpExp1030643 : ¬ 1030643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030681 : Nat.Prime 1030681 := by norm_num
theorem hc11030681 : (K28Cubic.c1 : ZMod 1030681) ≠ 0 := by decide
theorem hpExp1030681 : ¬ 1030681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030703 : Nat.Prime 1030703 := by norm_num
theorem hc11030703 : (K28Cubic.c1 : ZMod 1030703) ≠ 0 := by decide
theorem hpExp1030703 : ¬ 1030703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030723 : Nat.Prime 1030723 := by norm_num
theorem hc11030723 : (K28Cubic.c1 : ZMod 1030723) ≠ 0 := by decide
theorem hpExp1030723 : ¬ 1030723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030739 : Nat.Prime 1030739 := by norm_num
theorem hc11030739 : (K28Cubic.c1 : ZMod 1030739) ≠ 0 := by decide
theorem hpExp1030739 : ¬ 1030739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030741 : Nat.Prime 1030741 := by norm_num
theorem hc11030741 : (K28Cubic.c1 : ZMod 1030741) ≠ 0 := by decide
theorem hpExp1030741 : ¬ 1030741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030751 : Nat.Prime 1030751 := by norm_num
theorem hc11030751 : (K28Cubic.c1 : ZMod 1030751) ≠ 0 := by decide
theorem hpExp1030751 : ¬ 1030751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030759 : Nat.Prime 1030759 := by norm_num
theorem hc11030759 : (K28Cubic.c1 : ZMod 1030759) ≠ 0 := by decide
theorem hpExp1030759 : ¬ 1030759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030763 : Nat.Prime 1030763 := by norm_num
theorem hc11030763 : (K28Cubic.c1 : ZMod 1030763) ≠ 0 := by decide
theorem hpExp1030763 : ¬ 1030763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030787 : Nat.Prime 1030787 := by norm_num
theorem hc11030787 : (K28Cubic.c1 : ZMod 1030787) ≠ 0 := by decide
theorem hpExp1030787 : ¬ 1030787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030793 : Nat.Prime 1030793 := by norm_num
theorem hc11030793 : (K28Cubic.c1 : ZMod 1030793) ≠ 0 := by decide
theorem hpExp1030793 : ¬ 1030793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030811 : Nat.Prime 1030811 := by norm_num
theorem hc11030811 : (K28Cubic.c1 : ZMod 1030811) ≠ 0 := by decide
theorem hpExp1030811 : ¬ 1030811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030867 : Nat.Prime 1030867 := by norm_num
theorem hc11030867 : (K28Cubic.c1 : ZMod 1030867) ≠ 0 := by decide
theorem hpExp1030867 : ¬ 1030867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030889 : Nat.Prime 1030889 := by norm_num
theorem hc11030889 : (K28Cubic.c1 : ZMod 1030889) ≠ 0 := by decide
theorem hpExp1030889 : ¬ 1030889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030933 : Nat.Prime 1030933 := by norm_num
theorem hc11030933 : (K28Cubic.c1 : ZMod 1030933) ≠ 0 := by decide
theorem hpExp1030933 : ¬ 1030933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030949 : Nat.Prime 1030949 := by norm_num
theorem hc11030949 : (K28Cubic.c1 : ZMod 1030949) ≠ 0 := by decide
theorem hpExp1030949 : ¬ 1030949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030951 : Nat.Prime 1030951 := by norm_num
theorem hc11030951 : (K28Cubic.c1 : ZMod 1030951) ≠ 0 := by decide
theorem hpExp1030951 : ¬ 1030951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030957 : Nat.Prime 1030957 := by norm_num
theorem hc11030957 : (K28Cubic.c1 : ZMod 1030957) ≠ 0 := by decide
theorem hpExp1030957 : ¬ 1030957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1030987 : Nat.Prime 1030987 := by norm_num
theorem hc11030987 : (K28Cubic.c1 : ZMod 1030987) ≠ 0 := by decide
theorem hpExp1030987 : ¬ 1030987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1030987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031003 : Nat.Prime 1031003 := by norm_num
theorem hc11031003 : (K28Cubic.c1 : ZMod 1031003) ≠ 0 := by decide
theorem hpExp1031003 : ¬ 1031003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031053 : Nat.Prime 1031053 := by norm_num
theorem hc11031053 : (K28Cubic.c1 : ZMod 1031053) ≠ 0 := by decide
theorem hpExp1031053 : ¬ 1031053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031057 : Nat.Prime 1031057 := by norm_num
theorem hc11031057 : (K28Cubic.c1 : ZMod 1031057) ≠ 0 := by decide
theorem hpExp1031057 : ¬ 1031057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031081 : Nat.Prime 1031081 := by norm_num
theorem hc11031081 : (K28Cubic.c1 : ZMod 1031081) ≠ 0 := by decide
theorem hpExp1031081 : ¬ 1031081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031117 : Nat.Prime 1031117 := by norm_num
theorem hc11031117 : (K28Cubic.c1 : ZMod 1031117) ≠ 0 := by decide
theorem hpExp1031117 : ¬ 1031117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031119 : Nat.Prime 1031119 := by norm_num
theorem hc11031119 : (K28Cubic.c1 : ZMod 1031119) ≠ 0 := by decide
theorem hpExp1031119 : ¬ 1031119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031161 : Nat.Prime 1031161 := by norm_num
theorem hc11031161 : (K28Cubic.c1 : ZMod 1031161) ≠ 0 := by decide
theorem hpExp1031161 : ¬ 1031161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031231 : Nat.Prime 1031231 := by norm_num
theorem hc11031231 : (K28Cubic.c1 : ZMod 1031231) ≠ 0 := by decide
theorem hpExp1031231 : ¬ 1031231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031281 : Nat.Prime 1031281 := by norm_num
theorem hc11031281 : (K28Cubic.c1 : ZMod 1031281) ≠ 0 := by decide
theorem hpExp1031281 : ¬ 1031281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031291 : Nat.Prime 1031291 := by norm_num
theorem hc11031291 : (K28Cubic.c1 : ZMod 1031291) ≠ 0 := by decide
theorem hpExp1031291 : ¬ 1031291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031299 : Nat.Prime 1031299 := by norm_num
theorem hc11031299 : (K28Cubic.c1 : ZMod 1031299) ≠ 0 := by decide
theorem hpExp1031299 : ¬ 1031299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031309 : Nat.Prime 1031309 := by norm_num
theorem hc11031309 : (K28Cubic.c1 : ZMod 1031309) ≠ 0 := by decide
theorem hpExp1031309 : ¬ 1031309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031357 : Nat.Prime 1031357 := by norm_num
theorem hc11031357 : (K28Cubic.c1 : ZMod 1031357) ≠ 0 := by decide
theorem hpExp1031357 : ¬ 1031357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031399 : Nat.Prime 1031399 := by norm_num
theorem hc11031399 : (K28Cubic.c1 : ZMod 1031399) ≠ 0 := by decide
theorem hpExp1031399 : ¬ 1031399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031411 : Nat.Prime 1031411 := by norm_num
theorem hc11031411 : (K28Cubic.c1 : ZMod 1031411) ≠ 0 := by decide
theorem hpExp1031411 : ¬ 1031411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031413 : Nat.Prime 1031413 := by norm_num
theorem hc11031413 : (K28Cubic.c1 : ZMod 1031413) ≠ 0 := by decide
theorem hpExp1031413 : ¬ 1031413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031431 : Nat.Prime 1031431 := by norm_num
theorem hc11031431 : (K28Cubic.c1 : ZMod 1031431) ≠ 0 := by decide
theorem hpExp1031431 : ¬ 1031431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031479 : Nat.Prime 1031479 := by norm_num
theorem hc11031479 : (K28Cubic.c1 : ZMod 1031479) ≠ 0 := by decide
theorem hpExp1031479 : ¬ 1031479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031483 : Nat.Prime 1031483 := by norm_num
theorem hc11031483 : (K28Cubic.c1 : ZMod 1031483) ≠ 0 := by decide
theorem hpExp1031483 : ¬ 1031483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031521 : Nat.Prime 1031521 := by norm_num
theorem hc11031521 : (K28Cubic.c1 : ZMod 1031521) ≠ 0 := by decide
theorem hpExp1031521 : ¬ 1031521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031531 : Nat.Prime 1031531 := by norm_num
theorem hc11031531 : (K28Cubic.c1 : ZMod 1031531) ≠ 0 := by decide
theorem hpExp1031531 : ¬ 1031531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031533 : Nat.Prime 1031533 := by norm_num
theorem hc11031533 : (K28Cubic.c1 : ZMod 1031533) ≠ 0 := by decide
theorem hpExp1031533 : ¬ 1031533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031549 : Nat.Prime 1031549 := by norm_num
theorem hc11031549 : (K28Cubic.c1 : ZMod 1031549) ≠ 0 := by decide
theorem hpExp1031549 : ¬ 1031549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031609 : Nat.Prime 1031609 := by norm_num
theorem hc11031609 : (K28Cubic.c1 : ZMod 1031609) ≠ 0 := by decide
theorem hpExp1031609 : ¬ 1031609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031623 : Nat.Prime 1031623 := by norm_num
theorem hc11031623 : (K28Cubic.c1 : ZMod 1031623) ≠ 0 := by decide
theorem hpExp1031623 : ¬ 1031623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031629 : Nat.Prime 1031629 := by norm_num
theorem hc11031629 : (K28Cubic.c1 : ZMod 1031629) ≠ 0 := by decide
theorem hpExp1031629 : ¬ 1031629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031633 : Nat.Prime 1031633 := by norm_num
theorem hc11031633 : (K28Cubic.c1 : ZMod 1031633) ≠ 0 := by decide
theorem hpExp1031633 : ¬ 1031633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031669 : Nat.Prime 1031669 := by norm_num
theorem hc11031669 : (K28Cubic.c1 : ZMod 1031669) ≠ 0 := by decide
theorem hpExp1031669 : ¬ 1031669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031677 : Nat.Prime 1031677 := by norm_num
theorem hc11031677 : (K28Cubic.c1 : ZMod 1031677) ≠ 0 := by decide
theorem hpExp1031677 : ¬ 1031677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031707 : Nat.Prime 1031707 := by norm_num
theorem hc11031707 : (K28Cubic.c1 : ZMod 1031707) ≠ 0 := by decide
theorem hpExp1031707 : ¬ 1031707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031717 : Nat.Prime 1031717 := by norm_num
theorem hc11031717 : (K28Cubic.c1 : ZMod 1031717) ≠ 0 := by decide
theorem hpExp1031717 : ¬ 1031717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031729 : Nat.Prime 1031729 := by norm_num
theorem hc11031729 : (K28Cubic.c1 : ZMod 1031729) ≠ 0 := by decide
theorem hpExp1031729 : ¬ 1031729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031753 : Nat.Prime 1031753 := by norm_num
theorem hc11031753 : (K28Cubic.c1 : ZMod 1031753) ≠ 0 := by decide
theorem hpExp1031753 : ¬ 1031753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031759 : Nat.Prime 1031759 := by norm_num
theorem hc11031759 : (K28Cubic.c1 : ZMod 1031759) ≠ 0 := by decide
theorem hpExp1031759 : ¬ 1031759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031813 : Nat.Prime 1031813 := by norm_num
theorem hc11031813 : (K28Cubic.c1 : ZMod 1031813) ≠ 0 := by decide
theorem hpExp1031813 : ¬ 1031813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031831 : Nat.Prime 1031831 := by norm_num
theorem hc11031831 : (K28Cubic.c1 : ZMod 1031831) ≠ 0 := by decide
theorem hpExp1031831 : ¬ 1031831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031837 : Nat.Prime 1031837 := by norm_num
theorem hc11031837 : (K28Cubic.c1 : ZMod 1031837) ≠ 0 := by decide
theorem hpExp1031837 : ¬ 1031837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031869 : Nat.Prime 1031869 := by norm_num
theorem hc11031869 : (K28Cubic.c1 : ZMod 1031869) ≠ 0 := by decide
theorem hpExp1031869 : ¬ 1031869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031981 : Nat.Prime 1031981 := by norm_num
theorem hc11031981 : (K28Cubic.c1 : ZMod 1031981) ≠ 0 := by decide
theorem hpExp1031981 : ¬ 1031981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1031999 : Nat.Prime 1031999 := by norm_num
theorem hc11031999 : (K28Cubic.c1 : ZMod 1031999) ≠ 0 := by decide
theorem hpExp1031999 : ¬ 1031999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1031999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032007 : Nat.Prime 1032007 := by norm_num
theorem hc11032007 : (K28Cubic.c1 : ZMod 1032007) ≠ 0 := by decide
theorem hpExp1032007 : ¬ 1032007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032047 : Nat.Prime 1032047 := by norm_num
theorem hc11032047 : (K28Cubic.c1 : ZMod 1032047) ≠ 0 := by decide
theorem hpExp1032047 : ¬ 1032047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032049 : Nat.Prime 1032049 := by norm_num
theorem hc11032049 : (K28Cubic.c1 : ZMod 1032049) ≠ 0 := by decide
theorem hpExp1032049 : ¬ 1032049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032067 : Nat.Prime 1032067 := by norm_num
theorem hc11032067 : (K28Cubic.c1 : ZMod 1032067) ≠ 0 := by decide
theorem hpExp1032067 : ¬ 1032067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032107 : Nat.Prime 1032107 := by norm_num
theorem hc11032107 : (K28Cubic.c1 : ZMod 1032107) ≠ 0 := by decide
theorem hpExp1032107 : ¬ 1032107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032131 : Nat.Prime 1032131 := by norm_num
theorem hc11032131 : (K28Cubic.c1 : ZMod 1032131) ≠ 0 := by decide
theorem hpExp1032131 : ¬ 1032131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032191 : Nat.Prime 1032191 := by norm_num
theorem hc11032191 : (K28Cubic.c1 : ZMod 1032191) ≠ 0 := by decide
theorem hpExp1032191 : ¬ 1032191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032221 : Nat.Prime 1032221 := by norm_num
theorem hc11032221 : (K28Cubic.c1 : ZMod 1032221) ≠ 0 := by decide
theorem hpExp1032221 : ¬ 1032221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032259 : Nat.Prime 1032259 := by norm_num
theorem hc11032259 : (K28Cubic.c1 : ZMod 1032259) ≠ 0 := by decide
theorem hpExp1032259 : ¬ 1032259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032299 : Nat.Prime 1032299 := by norm_num
theorem hc11032299 : (K28Cubic.c1 : ZMod 1032299) ≠ 0 := by decide
theorem hpExp1032299 : ¬ 1032299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032307 : Nat.Prime 1032307 := by norm_num
theorem hc11032307 : (K28Cubic.c1 : ZMod 1032307) ≠ 0 := by decide
theorem hpExp1032307 : ¬ 1032307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032329 : Nat.Prime 1032329 := by norm_num
theorem hc11032329 : (K28Cubic.c1 : ZMod 1032329) ≠ 0 := by decide
theorem hpExp1032329 : ¬ 1032329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032349 : Nat.Prime 1032349 := by norm_num
theorem hc11032349 : (K28Cubic.c1 : ZMod 1032349) ≠ 0 := by decide
theorem hpExp1032349 : ¬ 1032349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032377 : Nat.Prime 1032377 := by norm_num
theorem hc11032377 : (K28Cubic.c1 : ZMod 1032377) ≠ 0 := by decide
theorem hpExp1032377 : ¬ 1032377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032391 : Nat.Prime 1032391 := by norm_num
theorem hc11032391 : (K28Cubic.c1 : ZMod 1032391) ≠ 0 := by decide
theorem hpExp1032391 : ¬ 1032391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032397 : Nat.Prime 1032397 := by norm_num
theorem hc11032397 : (K28Cubic.c1 : ZMod 1032397) ≠ 0 := by decide
theorem hpExp1032397 : ¬ 1032397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032407 : Nat.Prime 1032407 := by norm_num
theorem hc11032407 : (K28Cubic.c1 : ZMod 1032407) ≠ 0 := by decide
theorem hpExp1032407 : ¬ 1032407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032419 : Nat.Prime 1032419 := by norm_num
theorem hc11032419 : (K28Cubic.c1 : ZMod 1032419) ≠ 0 := by decide
theorem hpExp1032419 : ¬ 1032419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032457 : Nat.Prime 1032457 := by norm_num
theorem hc11032457 : (K28Cubic.c1 : ZMod 1032457) ≠ 0 := by decide
theorem hpExp1032457 : ¬ 1032457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032463 : Nat.Prime 1032463 := by norm_num
theorem hc11032463 : (K28Cubic.c1 : ZMod 1032463) ≠ 0 := by decide
theorem hpExp1032463 : ¬ 1032463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032491 : Nat.Prime 1032491 := by norm_num
theorem hc11032491 : (K28Cubic.c1 : ZMod 1032491) ≠ 0 := by decide
theorem hpExp1032491 : ¬ 1032491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032497 : Nat.Prime 1032497 := by norm_num
theorem hc11032497 : (K28Cubic.c1 : ZMod 1032497) ≠ 0 := by decide
theorem hpExp1032497 : ¬ 1032497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032527 : Nat.Prime 1032527 := by norm_num
theorem hc11032527 : (K28Cubic.c1 : ZMod 1032527) ≠ 0 := by decide
theorem hpExp1032527 : ¬ 1032527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032541 : Nat.Prime 1032541 := by norm_num
theorem hc11032541 : (K28Cubic.c1 : ZMod 1032541) ≠ 0 := by decide
theorem hpExp1032541 : ¬ 1032541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032571 : Nat.Prime 1032571 := by norm_num
theorem hc11032571 : (K28Cubic.c1 : ZMod 1032571) ≠ 0 := by decide
theorem hpExp1032571 : ¬ 1032571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032583 : Nat.Prime 1032583 := by norm_num
theorem hc11032583 : (K28Cubic.c1 : ZMod 1032583) ≠ 0 := by decide
theorem hpExp1032583 : ¬ 1032583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032607 : Nat.Prime 1032607 := by norm_num
theorem hc11032607 : (K28Cubic.c1 : ZMod 1032607) ≠ 0 := by decide
theorem hpExp1032607 : ¬ 1032607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032617 : Nat.Prime 1032617 := by norm_num
theorem hc11032617 : (K28Cubic.c1 : ZMod 1032617) ≠ 0 := by decide
theorem hpExp1032617 : ¬ 1032617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032643 : Nat.Prime 1032643 := by norm_num
theorem hc11032643 : (K28Cubic.c1 : ZMod 1032643) ≠ 0 := by decide
theorem hpExp1032643 : ¬ 1032643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032679 : Nat.Prime 1032679 := by norm_num
theorem hc11032679 : (K28Cubic.c1 : ZMod 1032679) ≠ 0 := by decide
theorem hpExp1032679 : ¬ 1032679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032697 : Nat.Prime 1032697 := by norm_num
theorem hc11032697 : (K28Cubic.c1 : ZMod 1032697) ≠ 0 := by decide
theorem hpExp1032697 : ¬ 1032697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032701 : Nat.Prime 1032701 := by norm_num
theorem hc11032701 : (K28Cubic.c1 : ZMod 1032701) ≠ 0 := by decide
theorem hpExp1032701 : ¬ 1032701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032721 : Nat.Prime 1032721 := by norm_num
theorem hc11032721 : (K28Cubic.c1 : ZMod 1032721) ≠ 0 := by decide
theorem hpExp1032721 : ¬ 1032721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032727 : Nat.Prime 1032727 := by norm_num
theorem hc11032727 : (K28Cubic.c1 : ZMod 1032727) ≠ 0 := by decide
theorem hpExp1032727 : ¬ 1032727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032739 : Nat.Prime 1032739 := by norm_num
theorem hc11032739 : (K28Cubic.c1 : ZMod 1032739) ≠ 0 := by decide
theorem hpExp1032739 : ¬ 1032739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032799 : Nat.Prime 1032799 := by norm_num
theorem hc11032799 : (K28Cubic.c1 : ZMod 1032799) ≠ 0 := by decide
theorem hpExp1032799 : ¬ 1032799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032833 : Nat.Prime 1032833 := by norm_num
theorem hc11032833 : (K28Cubic.c1 : ZMod 1032833) ≠ 0 := by decide
theorem hpExp1032833 : ¬ 1032833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032839 : Nat.Prime 1032839 := by norm_num
theorem hc11032839 : (K28Cubic.c1 : ZMod 1032839) ≠ 0 := by decide
theorem hpExp1032839 : ¬ 1032839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032841 : Nat.Prime 1032841 := by norm_num
theorem hc11032841 : (K28Cubic.c1 : ZMod 1032841) ≠ 0 := by decide
theorem hpExp1032841 : ¬ 1032841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032847 : Nat.Prime 1032847 := by norm_num
theorem hc11032847 : (K28Cubic.c1 : ZMod 1032847) ≠ 0 := by decide
theorem hpExp1032847 : ¬ 1032847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032853 : Nat.Prime 1032853 := by norm_num
theorem hc11032853 : (K28Cubic.c1 : ZMod 1032853) ≠ 0 := by decide
theorem hpExp1032853 : ¬ 1032853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032881 : Nat.Prime 1032881 := by norm_num
theorem hc11032881 : (K28Cubic.c1 : ZMod 1032881) ≠ 0 := by decide
theorem hpExp1032881 : ¬ 1032881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032887 : Nat.Prime 1032887 := by norm_num
theorem hc11032887 : (K28Cubic.c1 : ZMod 1032887) ≠ 0 := by decide
theorem hpExp1032887 : ¬ 1032887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032901 : Nat.Prime 1032901 := by norm_num
theorem hc11032901 : (K28Cubic.c1 : ZMod 1032901) ≠ 0 := by decide
theorem hpExp1032901 : ¬ 1032901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032943 : Nat.Prime 1032943 := by norm_num
theorem hc11032943 : (K28Cubic.c1 : ZMod 1032943) ≠ 0 := by decide
theorem hpExp1032943 : ¬ 1032943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032949 : Nat.Prime 1032949 := by norm_num
theorem hc11032949 : (K28Cubic.c1 : ZMod 1032949) ≠ 0 := by decide
theorem hpExp1032949 : ¬ 1032949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1032961 : Nat.Prime 1032961 := by norm_num
theorem hc11032961 : (K28Cubic.c1 : ZMod 1032961) ≠ 0 := by decide
theorem hpExp1032961 : ¬ 1032961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1032961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033007 : Nat.Prime 1033007 := by norm_num
theorem hc11033007 : (K28Cubic.c1 : ZMod 1033007) ≠ 0 := by decide
theorem hpExp1033007 : ¬ 1033007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033027 : Nat.Prime 1033027 := by norm_num
theorem hc11033027 : (K28Cubic.c1 : ZMod 1033027) ≠ 0 := by decide
theorem hpExp1033027 : ¬ 1033027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033057 : Nat.Prime 1033057 := by norm_num
theorem hc11033057 : (K28Cubic.c1 : ZMod 1033057) ≠ 0 := by decide
theorem hpExp1033057 : ¬ 1033057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033063 : Nat.Prime 1033063 := by norm_num
theorem hc11033063 : (K28Cubic.c1 : ZMod 1033063) ≠ 0 := by decide
theorem hpExp1033063 : ¬ 1033063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033069 : Nat.Prime 1033069 := by norm_num
theorem hc11033069 : (K28Cubic.c1 : ZMod 1033069) ≠ 0 := by decide
theorem hpExp1033069 : ¬ 1033069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033099 : Nat.Prime 1033099 := by norm_num
theorem hc11033099 : (K28Cubic.c1 : ZMod 1033099) ≠ 0 := by decide
theorem hpExp1033099 : ¬ 1033099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033171 : Nat.Prime 1033171 := by norm_num
theorem hc11033171 : (K28Cubic.c1 : ZMod 1033171) ≠ 0 := by decide
theorem hpExp1033171 : ¬ 1033171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033181 : Nat.Prime 1033181 := by norm_num
theorem hc11033181 : (K28Cubic.c1 : ZMod 1033181) ≠ 0 := by decide
theorem hpExp1033181 : ¬ 1033181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033189 : Nat.Prime 1033189 := by norm_num
theorem hc11033189 : (K28Cubic.c1 : ZMod 1033189) ≠ 0 := by decide
theorem hpExp1033189 : ¬ 1033189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033271 : Nat.Prime 1033271 := by norm_num
theorem hc11033271 : (K28Cubic.c1 : ZMod 1033271) ≠ 0 := by decide
theorem hpExp1033271 : ¬ 1033271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033273 : Nat.Prime 1033273 := by norm_num
theorem hc11033273 : (K28Cubic.c1 : ZMod 1033273) ≠ 0 := by decide
theorem hpExp1033273 : ¬ 1033273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033297 : Nat.Prime 1033297 := by norm_num
theorem hc11033297 : (K28Cubic.c1 : ZMod 1033297) ≠ 0 := by decide
theorem hpExp1033297 : ¬ 1033297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033303 : Nat.Prime 1033303 := by norm_num
theorem hc11033303 : (K28Cubic.c1 : ZMod 1033303) ≠ 0 := by decide
theorem hpExp1033303 : ¬ 1033303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033309 : Nat.Prime 1033309 := by norm_num
theorem hc11033309 : (K28Cubic.c1 : ZMod 1033309) ≠ 0 := by decide
theorem hpExp1033309 : ¬ 1033309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033313 : Nat.Prime 1033313 := by norm_num
theorem hc11033313 : (K28Cubic.c1 : ZMod 1033313) ≠ 0 := by decide
theorem hpExp1033313 : ¬ 1033313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033343 : Nat.Prime 1033343 := by norm_num
theorem hc11033343 : (K28Cubic.c1 : ZMod 1033343) ≠ 0 := by decide
theorem hpExp1033343 : ¬ 1033343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033349 : Nat.Prime 1033349 := by norm_num
theorem hc11033349 : (K28Cubic.c1 : ZMod 1033349) ≠ 0 := by decide
theorem hpExp1033349 : ¬ 1033349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033363 : Nat.Prime 1033363 := by norm_num
theorem hc11033363 : (K28Cubic.c1 : ZMod 1033363) ≠ 0 := by decide
theorem hpExp1033363 : ¬ 1033363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033369 : Nat.Prime 1033369 := by norm_num
theorem hc11033369 : (K28Cubic.c1 : ZMod 1033369) ≠ 0 := by decide
theorem hpExp1033369 : ¬ 1033369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033381 : Nat.Prime 1033381 := by norm_num
theorem hc11033381 : (K28Cubic.c1 : ZMod 1033381) ≠ 0 := by decide
theorem hpExp1033381 : ¬ 1033381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033421 : Nat.Prime 1033421 := by norm_num
theorem hc11033421 : (K28Cubic.c1 : ZMod 1033421) ≠ 0 := by decide
theorem hpExp1033421 : ¬ 1033421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033423 : Nat.Prime 1033423 := by norm_num
theorem hc11033423 : (K28Cubic.c1 : ZMod 1033423) ≠ 0 := by decide
theorem hpExp1033423 : ¬ 1033423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033427 : Nat.Prime 1033427 := by norm_num
theorem hc11033427 : (K28Cubic.c1 : ZMod 1033427) ≠ 0 := by decide
theorem hpExp1033427 : ¬ 1033427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033441 : Nat.Prime 1033441 := by norm_num
theorem hc11033441 : (K28Cubic.c1 : ZMod 1033441) ≠ 0 := by decide
theorem hpExp1033441 : ¬ 1033441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033457 : Nat.Prime 1033457 := by norm_num
theorem hc11033457 : (K28Cubic.c1 : ZMod 1033457) ≠ 0 := by decide
theorem hpExp1033457 : ¬ 1033457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033463 : Nat.Prime 1033463 := by norm_num
theorem hc11033463 : (K28Cubic.c1 : ZMod 1033463) ≠ 0 := by decide
theorem hpExp1033463 : ¬ 1033463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033469 : Nat.Prime 1033469 := by norm_num
theorem hc11033469 : (K28Cubic.c1 : ZMod 1033469) ≠ 0 := by decide
theorem hpExp1033469 : ¬ 1033469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033489 : Nat.Prime 1033489 := by norm_num
theorem hc11033489 : (K28Cubic.c1 : ZMod 1033489) ≠ 0 := by decide
theorem hpExp1033489 : ¬ 1033489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033493 : Nat.Prime 1033493 := by norm_num
theorem hc11033493 : (K28Cubic.c1 : ZMod 1033493) ≠ 0 := by decide
theorem hpExp1033493 : ¬ 1033493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033507 : Nat.Prime 1033507 := by norm_num
theorem hc11033507 : (K28Cubic.c1 : ZMod 1033507) ≠ 0 := by decide
theorem hpExp1033507 : ¬ 1033507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033537 : Nat.Prime 1033537 := by norm_num
theorem hc11033537 : (K28Cubic.c1 : ZMod 1033537) ≠ 0 := by decide
theorem hpExp1033537 : ¬ 1033537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033541 : Nat.Prime 1033541 := by norm_num
theorem hc11033541 : (K28Cubic.c1 : ZMod 1033541) ≠ 0 := by decide
theorem hpExp1033541 : ¬ 1033541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033559 : Nat.Prime 1033559 := by norm_num
theorem hc11033559 : (K28Cubic.c1 : ZMod 1033559) ≠ 0 := by decide
theorem hpExp1033559 : ¬ 1033559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033567 : Nat.Prime 1033567 := by norm_num
theorem hc11033567 : (K28Cubic.c1 : ZMod 1033567) ≠ 0 := by decide
theorem hpExp1033567 : ¬ 1033567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033687 : Nat.Prime 1033687 := by norm_num
theorem hc11033687 : (K28Cubic.c1 : ZMod 1033687) ≠ 0 := by decide
theorem hpExp1033687 : ¬ 1033687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033693 : Nat.Prime 1033693 := by norm_num
theorem hc11033693 : (K28Cubic.c1 : ZMod 1033693) ≠ 0 := by decide
theorem hpExp1033693 : ¬ 1033693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033741 : Nat.Prime 1033741 := by norm_num
theorem hc11033741 : (K28Cubic.c1 : ZMod 1033741) ≠ 0 := by decide
theorem hpExp1033741 : ¬ 1033741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033751 : Nat.Prime 1033751 := by norm_num
theorem hc11033751 : (K28Cubic.c1 : ZMod 1033751) ≠ 0 := by decide
theorem hpExp1033751 : ¬ 1033751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033759 : Nat.Prime 1033759 := by norm_num
theorem hc11033759 : (K28Cubic.c1 : ZMod 1033759) ≠ 0 := by decide
theorem hpExp1033759 : ¬ 1033759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033777 : Nat.Prime 1033777 := by norm_num
theorem hc11033777 : (K28Cubic.c1 : ZMod 1033777) ≠ 0 := by decide
theorem hpExp1033777 : ¬ 1033777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033783 : Nat.Prime 1033783 := by norm_num
theorem hc11033783 : (K28Cubic.c1 : ZMod 1033783) ≠ 0 := by decide
theorem hpExp1033783 : ¬ 1033783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033793 : Nat.Prime 1033793 := by norm_num
theorem hc11033793 : (K28Cubic.c1 : ZMod 1033793) ≠ 0 := by decide
theorem hpExp1033793 : ¬ 1033793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033801 : Nat.Prime 1033801 := by norm_num
theorem hc11033801 : (K28Cubic.c1 : ZMod 1033801) ≠ 0 := by decide
theorem hpExp1033801 : ¬ 1033801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033807 : Nat.Prime 1033807 := by norm_num
theorem hc11033807 : (K28Cubic.c1 : ZMod 1033807) ≠ 0 := by decide
theorem hpExp1033807 : ¬ 1033807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033829 : Nat.Prime 1033829 := by norm_num
theorem hc11033829 : (K28Cubic.c1 : ZMod 1033829) ≠ 0 := by decide
theorem hpExp1033829 : ¬ 1033829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033841 : Nat.Prime 1033841 := by norm_num
theorem hc11033841 : (K28Cubic.c1 : ZMod 1033841) ≠ 0 := by decide
theorem hpExp1033841 : ¬ 1033841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block80640

/-- Raw-root certificates 80640 through 80895; original columns are stored explicitly. -/
def cert80640 : Fin 256 → RootCert := ![
  { original := ⟨80657, by norm_num⟩, p := 1030349, hp := Block80640.hp1030349, r := 693138, t := 974770, hrt := by decide, hc1 := Block80640.hc11030349, hpExp := Block80640.hpExp1030349, ht := by decide },
  { original := ⟨80658, by norm_num⟩, p := 1030349, hp := Block80640.hp1030349, r := 919157, t := 669559, hrt := by decide, hc1 := Block80640.hc11030349, hpExp := Block80640.hpExp1030349, ht := by decide },
  { original := ⟨80659, by norm_num⟩, p := 1030349, hp := Block80640.hp1030349, r := 924380, t := 416369, hrt := by decide, hc1 := Block80640.hc11030349, hpExp := Block80640.hpExp1030349, ht := by decide },
  { original := ⟨80660, by norm_num⟩, p := 1030357, hp := Block80640.hp1030357, r := 529427, t := 510986, hrt := by decide, hc1 := Block80640.hc11030357, hpExp := Block80640.hpExp1030357, ht := by decide },
  { original := ⟨80661, by norm_num⟩, p := 1030361, hp := Block80640.hp1030361, r := 295555, t := 457942, hrt := by decide, hc1 := Block80640.hc11030361, hpExp := Block80640.hpExp1030361, ht := by decide },
  { original := ⟨80662, by norm_num⟩, p := 1030369, hp := Block80640.hp1030369, r := 50958, t := 902213, hrt := by decide, hc1 := Block80640.hc11030369, hpExp := Block80640.hpExp1030369, ht := by decide },
  { original := ⟨80663, by norm_num⟩, p := 1030411, hp := Block80640.hp1030411, r := 168936, t := 594075, hrt := by decide, hc1 := Block80640.hc11030411, hpExp := Block80640.hpExp1030411, ht := by decide },
  { original := ⟨80664, by norm_num⟩, p := 1030417, hp := Block80640.hp1030417, r := 767814, t := 1001559, hrt := by decide, hc1 := Block80640.hc11030417, hpExp := Block80640.hpExp1030417, ht := by decide },
  { original := ⟨80665, by norm_num⟩, p := 1030441, hp := Block80640.hp1030441, r := 275077, t := 359214, hrt := by decide, hc1 := Block80640.hc11030441, hpExp := Block80640.hpExp1030441, ht := by decide },
  { original := ⟨80666, by norm_num⟩, p := 1030441, hp := Block80640.hp1030441, r := 340862, t := 714873, hrt := by decide, hc1 := Block80640.hc11030441, hpExp := Block80640.hpExp1030441, ht := by decide },
  { original := ⟨80667, by norm_num⟩, p := 1030441, hp := Block80640.hp1030441, r := 471100, t := 986795, hrt := by decide, hc1 := Block80640.hc11030441, hpExp := Block80640.hpExp1030441, ht := by decide },
  { original := ⟨80668, by norm_num⟩, p := 1030451, hp := Block80640.hp1030451, r := 413500, t := 105968, hrt := by decide, hc1 := Block80640.hc11030451, hpExp := Block80640.hpExp1030451, ht := by decide },
  { original := ⟨80669, by norm_num⟩, p := 1030529, hp := Block80640.hp1030529, r := 441550, t := 573571, hrt := by decide, hc1 := Block80640.hc11030529, hpExp := Block80640.hpExp1030529, ht := by decide },
  { original := ⟨80670, by norm_num⟩, p := 1030571, hp := Block80640.hp1030571, r := 298289, t := 862, hrt := by decide, hc1 := Block80640.hc11030571, hpExp := Block80640.hpExp1030571, ht := by decide },
  { original := ⟨80671, by norm_num⟩, p := 1030571, hp := Block80640.hp1030571, r := 345158, t := 88164, hrt := by decide, hc1 := Block80640.hc11030571, hpExp := Block80640.hpExp1030571, ht := by decide },
  { original := ⟨80672, by norm_num⟩, p := 1030571, hp := Block80640.hp1030571, r := 685435, t := 941545, hrt := by decide, hc1 := Block80640.hc11030571, hpExp := Block80640.hpExp1030571, ht := by decide },
  { original := ⟨80673, by norm_num⟩, p := 1030637, hp := Block80640.hp1030637, r := 586674, t := 45131, hrt := by decide, hc1 := Block80640.hc11030637, hpExp := Block80640.hpExp1030637, ht := by decide },
  { original := ⟨80674, by norm_num⟩, p := 1030639, hp := Block80640.hp1030639, r := 865673, t := 279215, hrt := by decide, hc1 := Block80640.hc11030639, hpExp := Block80640.hpExp1030639, ht := by decide },
  { original := ⟨80675, by norm_num⟩, p := 1030643, hp := Block80640.hp1030643, r := 216588, t := 39081, hrt := by decide, hc1 := Block80640.hc11030643, hpExp := Block80640.hpExp1030643, ht := by decide },
  { original := ⟨80676, by norm_num⟩, p := 1030681, hp := Block80640.hp1030681, r := 785402, t := 545052, hrt := by decide, hc1 := Block80640.hc11030681, hpExp := Block80640.hpExp1030681, ht := by decide },
  { original := ⟨80677, by norm_num⟩, p := 1030703, hp := Block80640.hp1030703, r := 612451, t := 726856, hrt := by decide, hc1 := Block80640.hc11030703, hpExp := Block80640.hpExp1030703, ht := by decide },
  { original := ⟨80678, by norm_num⟩, p := 1030723, hp := Block80640.hp1030723, r := 46260, t := 490908, hrt := by decide, hc1 := Block80640.hc11030723, hpExp := Block80640.hpExp1030723, ht := by decide },
  { original := ⟨80679, by norm_num⟩, p := 1030739, hp := Block80640.hp1030739, r := 650620, t := 50752, hrt := by decide, hc1 := Block80640.hc11030739, hpExp := Block80640.hpExp1030739, ht := by decide },
  { original := ⟨80680, by norm_num⟩, p := 1030739, hp := Block80640.hp1030739, r := 771716, t := 603100, hrt := by decide, hc1 := Block80640.hc11030739, hpExp := Block80640.hpExp1030739, ht := by decide },
  { original := ⟨80681, by norm_num⟩, p := 1030739, hp := Block80640.hp1030739, r := 858556, t := 376887, hrt := by decide, hc1 := Block80640.hc11030739, hpExp := Block80640.hpExp1030739, ht := by decide },
  { original := ⟨80682, by norm_num⟩, p := 1030741, hp := Block80640.hp1030741, r := 463644, t := 36176, hrt := by decide, hc1 := Block80640.hc11030741, hpExp := Block80640.hpExp1030741, ht := by decide },
  { original := ⟨80683, by norm_num⟩, p := 1030751, hp := Block80640.hp1030751, r := 167074, t := 313968, hrt := by decide, hc1 := Block80640.hc11030751, hpExp := Block80640.hpExp1030751, ht := by decide },
  { original := ⟨80684, by norm_num⟩, p := 1030759, hp := Block80640.hp1030759, r := 523963, t := 120350, hrt := by decide, hc1 := Block80640.hc11030759, hpExp := Block80640.hpExp1030759, ht := by decide },
  { original := ⟨80685, by norm_num⟩, p := 1030763, hp := Block80640.hp1030763, r := 641887, t := 680471, hrt := by decide, hc1 := Block80640.hc11030763, hpExp := Block80640.hpExp1030763, ht := by decide },
  { original := ⟨80686, by norm_num⟩, p := 1030787, hp := Block80640.hp1030787, r := 216776, t := 399472, hrt := by decide, hc1 := Block80640.hc11030787, hpExp := Block80640.hpExp1030787, ht := by decide },
  { original := ⟨80687, by norm_num⟩, p := 1030793, hp := Block80640.hp1030793, r := 803369, t := 866459, hrt := by decide, hc1 := Block80640.hc11030793, hpExp := Block80640.hpExp1030793, ht := by decide },
  { original := ⟨80688, by norm_num⟩, p := 1030811, hp := Block80640.hp1030811, r := 720145, t := 978227, hrt := by decide, hc1 := Block80640.hc11030811, hpExp := Block80640.hpExp1030811, ht := by decide },
  { original := ⟨80689, by norm_num⟩, p := 1030867, hp := Block80640.hp1030867, r := 863334, t := 89920, hrt := by decide, hc1 := Block80640.hc11030867, hpExp := Block80640.hpExp1030867, ht := by decide },
  { original := ⟨80690, by norm_num⟩, p := 1030889, hp := Block80640.hp1030889, r := 667079, t := 999040, hrt := by decide, hc1 := Block80640.hc11030889, hpExp := Block80640.hpExp1030889, ht := by decide },
  { original := ⟨80691, by norm_num⟩, p := 1030889, hp := Block80640.hp1030889, r := 898926, t := 808882, hrt := by decide, hc1 := Block80640.hc11030889, hpExp := Block80640.hpExp1030889, ht := by decide },
  { original := ⟨80692, by norm_num⟩, p := 1030889, hp := Block80640.hp1030889, r := 913419, t := 253856, hrt := by decide, hc1 := Block80640.hc11030889, hpExp := Block80640.hpExp1030889, ht := by decide },
  { original := ⟨80693, by norm_num⟩, p := 1030933, hp := Block80640.hp1030933, r := 819730, t := 356078, hrt := by decide, hc1 := Block80640.hc11030933, hpExp := Block80640.hpExp1030933, ht := by decide },
  { original := ⟨80694, by norm_num⟩, p := 1030949, hp := Block80640.hp1030949, r := 825042, t := 266961, hrt := by decide, hc1 := Block80640.hc11030949, hpExp := Block80640.hpExp1030949, ht := by decide },
  { original := ⟨80695, by norm_num⟩, p := 1030951, hp := Block80640.hp1030951, r := 160809, t := 26397, hrt := by decide, hc1 := Block80640.hc11030951, hpExp := Block80640.hpExp1030951, ht := by decide },
  { original := ⟨80696, by norm_num⟩, p := 1030951, hp := Block80640.hp1030951, r := 612105, t := 540708, hrt := by decide, hc1 := Block80640.hc11030951, hpExp := Block80640.hpExp1030951, ht := by decide },
  { original := ⟨80697, by norm_num⟩, p := 1030951, hp := Block80640.hp1030951, r := 732182, t := 463846, hrt := by decide, hc1 := Block80640.hc11030951, hpExp := Block80640.hpExp1030951, ht := by decide },
  { original := ⟨80698, by norm_num⟩, p := 1030957, hp := Block80640.hp1030957, r := 582869, t := 555014, hrt := by decide, hc1 := Block80640.hc11030957, hpExp := Block80640.hpExp1030957, ht := by decide },
  { original := ⟨80699, by norm_num⟩, p := 1030987, hp := Block80640.hp1030987, r := 30978, t := 477245, hrt := by decide, hc1 := Block80640.hc11030987, hpExp := Block80640.hpExp1030987, ht := by decide },
  { original := ⟨80700, by norm_num⟩, p := 1031003, hp := Block80640.hp1031003, r := 541258, t := 571727, hrt := by decide, hc1 := Block80640.hc11031003, hpExp := Block80640.hpExp1031003, ht := by decide },
  { original := ⟨80701, by norm_num⟩, p := 1031003, hp := Block80640.hp1031003, r := 583579, t := 242132, hrt := by decide, hc1 := Block80640.hc11031003, hpExp := Block80640.hpExp1031003, ht := by decide },
  { original := ⟨80702, by norm_num⟩, p := 1031003, hp := Block80640.hp1031003, r := 954163, t := 217144, hrt := by decide, hc1 := Block80640.hc11031003, hpExp := Block80640.hpExp1031003, ht := by decide },
  { original := ⟨80703, by norm_num⟩, p := 1031053, hp := Block80640.hp1031053, r := 16412, t := 230038, hrt := by decide, hc1 := Block80640.hc11031053, hpExp := Block80640.hpExp1031053, ht := by decide },
  { original := ⟨80704, by norm_num⟩, p := 1031057, hp := Block80640.hp1031057, r := 402765, t := 145723, hrt := by decide, hc1 := Block80640.hc11031057, hpExp := Block80640.hpExp1031057, ht := by decide },
  { original := ⟨80705, by norm_num⟩, p := 1031057, hp := Block80640.hp1031057, r := 676464, t := 802283, hrt := by decide, hc1 := Block80640.hc11031057, hpExp := Block80640.hpExp1031057, ht := by decide },
  { original := ⟨80706, by norm_num⟩, p := 1031057, hp := Block80640.hp1031057, r := 902507, t := 83051, hrt := by decide, hc1 := Block80640.hc11031057, hpExp := Block80640.hpExp1031057, ht := by decide },
  { original := ⟨80707, by norm_num⟩, p := 1031081, hp := Block80640.hp1031081, r := 902158, t := 295549, hrt := by decide, hc1 := Block80640.hc11031081, hpExp := Block80640.hpExp1031081, ht := by decide },
  { original := ⟨80708, by norm_num⟩, p := 1031117, hp := Block80640.hp1031117, r := 275863, t := 499697, hrt := by decide, hc1 := Block80640.hc11031117, hpExp := Block80640.hpExp1031117, ht := by decide },
  { original := ⟨80709, by norm_num⟩, p := 1031119, hp := Block80640.hp1031119, r := 313954, t := 843607, hrt := by decide, hc1 := Block80640.hc11031119, hpExp := Block80640.hpExp1031119, ht := by decide },
  { original := ⟨80710, by norm_num⟩, p := 1031119, hp := Block80640.hp1031119, r := 460211, t := 55411, hrt := by decide, hc1 := Block80640.hc11031119, hpExp := Block80640.hpExp1031119, ht := by decide },
  { original := ⟨80711, by norm_num⟩, p := 1031119, hp := Block80640.hp1031119, r := 902111, t := 132101, hrt := by decide, hc1 := Block80640.hc11031119, hpExp := Block80640.hpExp1031119, ht := by decide },
  { original := ⟨80712, by norm_num⟩, p := 1031161, hp := Block80640.hp1031161, r := 457420, t := 667407, hrt := by decide, hc1 := Block80640.hc11031161, hpExp := Block80640.hpExp1031161, ht := by decide },
  { original := ⟨80713, by norm_num⟩, p := 1031161, hp := Block80640.hp1031161, r := 876410, t := 167952, hrt := by decide, hc1 := Block80640.hc11031161, hpExp := Block80640.hpExp1031161, ht := by decide },
  { original := ⟨80714, by norm_num⟩, p := 1031161, hp := Block80640.hp1031161, r := 964895, t := 195802, hrt := by decide, hc1 := Block80640.hc11031161, hpExp := Block80640.hpExp1031161, ht := by decide },
  { original := ⟨80715, by norm_num⟩, p := 1031231, hp := Block80640.hp1031231, r := 313787, t := 384516, hrt := by decide, hc1 := Block80640.hc11031231, hpExp := Block80640.hpExp1031231, ht := by decide },
  { original := ⟨80716, by norm_num⟩, p := 1031231, hp := Block80640.hp1031231, r := 884600, t := 579686, hrt := by decide, hc1 := Block80640.hc11031231, hpExp := Block80640.hpExp1031231, ht := by decide },
  { original := ⟨80717, by norm_num⟩, p := 1031231, hp := Block80640.hp1031231, r := 992981, t := 67029, hrt := by decide, hc1 := Block80640.hc11031231, hpExp := Block80640.hpExp1031231, ht := by decide },
  { original := ⟨80718, by norm_num⟩, p := 1031281, hp := Block80640.hp1031281, r := 670485, t := 517643, hrt := by decide, hc1 := Block80640.hc11031281, hpExp := Block80640.hpExp1031281, ht := by decide },
  { original := ⟨80719, by norm_num⟩, p := 1031291, hp := Block80640.hp1031291, r := 321266, t := 874725, hrt := by decide, hc1 := Block80640.hc11031291, hpExp := Block80640.hpExp1031291, ht := by decide },
  { original := ⟨80720, by norm_num⟩, p := 1031299, hp := Block80640.hp1031299, r := 535870, t := 425672, hrt := by decide, hc1 := Block80640.hc11031299, hpExp := Block80640.hpExp1031299, ht := by decide },
  { original := ⟨80721, by norm_num⟩, p := 1031309, hp := Block80640.hp1031309, r := 784865, t := 892885, hrt := by decide, hc1 := Block80640.hc11031309, hpExp := Block80640.hpExp1031309, ht := by decide },
  { original := ⟨80722, by norm_num⟩, p := 1031357, hp := Block80640.hp1031357, r := 443787, t := 138848, hrt := by decide, hc1 := Block80640.hc11031357, hpExp := Block80640.hpExp1031357, ht := by decide },
  { original := ⟨80723, by norm_num⟩, p := 1031399, hp := Block80640.hp1031399, r := 146972, t := 92402, hrt := by decide, hc1 := Block80640.hc11031399, hpExp := Block80640.hpExp1031399, ht := by decide },
  { original := ⟨80724, by norm_num⟩, p := 1031399, hp := Block80640.hp1031399, r := 315597, t := 115891, hrt := by decide, hc1 := Block80640.hc11031399, hpExp := Block80640.hpExp1031399, ht := by decide },
  { original := ⟨80725, by norm_num⟩, p := 1031399, hp := Block80640.hp1031399, r := 439408, t := 823106, hrt := by decide, hc1 := Block80640.hc11031399, hpExp := Block80640.hpExp1031399, ht := by decide },
  { original := ⟨80726, by norm_num⟩, p := 1031411, hp := Block80640.hp1031411, r := 515432, t := 105279, hrt := by decide, hc1 := Block80640.hc11031411, hpExp := Block80640.hpExp1031411, ht := by decide },
  { original := ⟨80727, by norm_num⟩, p := 1031413, hp := Block80640.hp1031413, r := 692185, t := 279861, hrt := by decide, hc1 := Block80640.hc11031413, hpExp := Block80640.hpExp1031413, ht := by decide },
  { original := ⟨80728, by norm_num⟩, p := 1031431, hp := Block80640.hp1031431, r := 80387, t := 709523, hrt := by decide, hc1 := Block80640.hc11031431, hpExp := Block80640.hpExp1031431, ht := by decide },
  { original := ⟨80729, by norm_num⟩, p := 1031479, hp := Block80640.hp1031479, r := 290843, t := 824748, hrt := by decide, hc1 := Block80640.hc11031479, hpExp := Block80640.hpExp1031479, ht := by decide },
  { original := ⟨80730, by norm_num⟩, p := 1031483, hp := Block80640.hp1031483, r := 808469, t := 907501, hrt := by decide, hc1 := Block80640.hc11031483, hpExp := Block80640.hpExp1031483, ht := by decide },
  { original := ⟨80731, by norm_num⟩, p := 1031521, hp := Block80640.hp1031521, r := 825277, t := 144631, hrt := by decide, hc1 := Block80640.hc11031521, hpExp := Block80640.hpExp1031521, ht := by decide },
  { original := ⟨80732, by norm_num⟩, p := 1031531, hp := Block80640.hp1031531, r := 69511, t := 940086, hrt := by decide, hc1 := Block80640.hc11031531, hpExp := Block80640.hpExp1031531, ht := by decide },
  { original := ⟨80733, by norm_num⟩, p := 1031531, hp := Block80640.hp1031531, r := 279407, t := 694529, hrt := by decide, hc1 := Block80640.hc11031531, hpExp := Block80640.hpExp1031531, ht := by decide },
  { original := ⟨80734, by norm_num⟩, p := 1031531, hp := Block80640.hp1031531, r := 985690, t := 428447, hrt := by decide, hc1 := Block80640.hc11031531, hpExp := Block80640.hpExp1031531, ht := by decide },
  { original := ⟨80735, by norm_num⟩, p := 1031533, hp := Block80640.hp1031533, r := 736576, t := 368316, hrt := by decide, hc1 := Block80640.hc11031533, hpExp := Block80640.hpExp1031533, ht := by decide },
  { original := ⟨80736, by norm_num⟩, p := 1031549, hp := Block80640.hp1031549, r := 112678, t := 237933, hrt := by decide, hc1 := Block80640.hc11031549, hpExp := Block80640.hpExp1031549, ht := by decide },
  { original := ⟨80737, by norm_num⟩, p := 1031609, hp := Block80640.hp1031609, r := 682406, t := 564609, hrt := by decide, hc1 := Block80640.hc11031609, hpExp := Block80640.hpExp1031609, ht := by decide },
  { original := ⟨80738, by norm_num⟩, p := 1031623, hp := Block80640.hp1031623, r := 62613, t := 640623, hrt := by decide, hc1 := Block80640.hc11031623, hpExp := Block80640.hpExp1031623, ht := by decide },
  { original := ⟨80739, by norm_num⟩, p := 1031629, hp := Block80640.hp1031629, r := 1019649, t := 218935, hrt := by decide, hc1 := Block80640.hc11031629, hpExp := Block80640.hpExp1031629, ht := by decide },
  { original := ⟨80740, by norm_num⟩, p := 1031633, hp := Block80640.hp1031633, r := 802340, t := 542211, hrt := by decide, hc1 := Block80640.hc11031633, hpExp := Block80640.hpExp1031633, ht := by decide },
  { original := ⟨80741, by norm_num⟩, p := 1031669, hp := Block80640.hp1031669, r := 135126, t := 210078, hrt := by decide, hc1 := Block80640.hc11031669, hpExp := Block80640.hpExp1031669, ht := by decide },
  { original := ⟨80742, by norm_num⟩, p := 1031677, hp := Block80640.hp1031677, r := 440816, t := 75053, hrt := by decide, hc1 := Block80640.hc11031677, hpExp := Block80640.hpExp1031677, ht := by decide },
  { original := ⟨80743, by norm_num⟩, p := 1031707, hp := Block80640.hp1031707, r := 533482, t := 685468, hrt := by decide, hc1 := Block80640.hc11031707, hpExp := Block80640.hpExp1031707, ht := by decide },
  { original := ⟨80744, by norm_num⟩, p := 1031717, hp := Block80640.hp1031717, r := 289969, t := 765981, hrt := by decide, hc1 := Block80640.hc11031717, hpExp := Block80640.hpExp1031717, ht := by decide },
  { original := ⟨80745, by norm_num⟩, p := 1031729, hp := Block80640.hp1031729, r := 12623, t := 248527, hrt := by decide, hc1 := Block80640.hc11031729, hpExp := Block80640.hpExp1031729, ht := by decide },
  { original := ⟨80746, by norm_num⟩, p := 1031753, hp := Block80640.hp1031753, r := 419812, t := 627570, hrt := by decide, hc1 := Block80640.hc11031753, hpExp := Block80640.hpExp1031753, ht := by decide },
  { original := ⟨80747, by norm_num⟩, p := 1031759, hp := Block80640.hp1031759, r := 971029, t := 513493, hrt := by decide, hc1 := Block80640.hc11031759, hpExp := Block80640.hpExp1031759, ht := by decide },
  { original := ⟨80748, by norm_num⟩, p := 1031813, hp := Block80640.hp1031813, r := 155667, t := 537909, hrt := by decide, hc1 := Block80640.hc11031813, hpExp := Block80640.hpExp1031813, ht := by decide },
  { original := ⟨80749, by norm_num⟩, p := 1031813, hp := Block80640.hp1031813, r := 484213, t := 369821, hrt := by decide, hc1 := Block80640.hc11031813, hpExp := Block80640.hpExp1031813, ht := by decide },
  { original := ⟨80750, by norm_num⟩, p := 1031813, hp := Block80640.hp1031813, r := 750938, t := 124083, hrt := by decide, hc1 := Block80640.hc11031813, hpExp := Block80640.hpExp1031813, ht := by decide },
  { original := ⟨80751, by norm_num⟩, p := 1031831, hp := Block80640.hp1031831, r := 852886, t := 467361, hrt := by decide, hc1 := Block80640.hc11031831, hpExp := Block80640.hpExp1031831, ht := by decide },
  { original := ⟨80752, by norm_num⟩, p := 1031837, hp := Block80640.hp1031837, r := 467404, t := 312555, hrt := by decide, hc1 := Block80640.hc11031837, hpExp := Block80640.hpExp1031837, ht := by decide },
  { original := ⟨80753, by norm_num⟩, p := 1031869, hp := Block80640.hp1031869, r := 37259, t := 813108, hrt := by decide, hc1 := Block80640.hc11031869, hpExp := Block80640.hpExp1031869, ht := by decide },
  { original := ⟨80754, by norm_num⟩, p := 1031869, hp := Block80640.hp1031869, r := 194381, t := 907532, hrt := by decide, hc1 := Block80640.hc11031869, hpExp := Block80640.hpExp1031869, ht := by decide },
  { original := ⟨80755, by norm_num⟩, p := 1031869, hp := Block80640.hp1031869, r := 232520, t := 343098, hrt := by decide, hc1 := Block80640.hc11031869, hpExp := Block80640.hpExp1031869, ht := by decide },
  { original := ⟨80756, by norm_num⟩, p := 1031981, hp := Block80640.hp1031981, r := 115429, t := 107526, hrt := by decide, hc1 := Block80640.hc11031981, hpExp := Block80640.hpExp1031981, ht := by decide },
  { original := ⟨80757, by norm_num⟩, p := 1031999, hp := Block80640.hp1031999, r := 304843, t := 467955, hrt := by decide, hc1 := Block80640.hc11031999, hpExp := Block80640.hpExp1031999, ht := by decide },
  { original := ⟨80758, by norm_num⟩, p := 1031999, hp := Block80640.hp1031999, r := 586565, t := 58361, hrt := by decide, hc1 := Block80640.hc11031999, hpExp := Block80640.hpExp1031999, ht := by decide },
  { original := ⟨80759, by norm_num⟩, p := 1031999, hp := Block80640.hp1031999, r := 740372, t := 505683, hrt := by decide, hc1 := Block80640.hc11031999, hpExp := Block80640.hpExp1031999, ht := by decide },
  { original := ⟨80760, by norm_num⟩, p := 1032007, hp := Block80640.hp1032007, r := 625775, t := 78758, hrt := by decide, hc1 := Block80640.hc11032007, hpExp := Block80640.hpExp1032007, ht := by decide },
  { original := ⟨80761, by norm_num⟩, p := 1032047, hp := Block80640.hp1032047, r := 416958, t := 955423, hrt := by decide, hc1 := Block80640.hc11032047, hpExp := Block80640.hpExp1032047, ht := by decide },
  { original := ⟨80762, by norm_num⟩, p := 1032049, hp := Block80640.hp1032049, r := 79752, t := 433412, hrt := by decide, hc1 := Block80640.hc11032049, hpExp := Block80640.hpExp1032049, ht := by decide },
  { original := ⟨80763, by norm_num⟩, p := 1032049, hp := Block80640.hp1032049, r := 191850, t := 856817, hrt := by decide, hc1 := Block80640.hc11032049, hpExp := Block80640.hpExp1032049, ht := by decide },
  { original := ⟨80764, by norm_num⟩, p := 1032049, hp := Block80640.hp1032049, r := 497138, t := 773869, hrt := by decide, hc1 := Block80640.hc11032049, hpExp := Block80640.hpExp1032049, ht := by decide },
  { original := ⟨80765, by norm_num⟩, p := 1032067, hp := Block80640.hp1032067, r := 433843, t := 969678, hrt := by decide, hc1 := Block80640.hc11032067, hpExp := Block80640.hpExp1032067, ht := by decide },
  { original := ⟨80766, by norm_num⟩, p := 1032107, hp := Block80640.hp1032107, r := 108405, t := 700234, hrt := by decide, hc1 := Block80640.hc11032107, hpExp := Block80640.hpExp1032107, ht := by decide },
  { original := ⟨80767, by norm_num⟩, p := 1032131, hp := Block80640.hp1032131, r := 386815, t := 790306, hrt := by decide, hc1 := Block80640.hc11032131, hpExp := Block80640.hpExp1032131, ht := by decide },
  { original := ⟨80768, by norm_num⟩, p := 1032131, hp := Block80640.hp1032131, r := 403530, t := 826691, hrt := by decide, hc1 := Block80640.hc11032131, hpExp := Block80640.hpExp1032131, ht := by decide },
  { original := ⟨80769, by norm_num⟩, p := 1032131, hp := Block80640.hp1032131, r := 928895, t := 447265, hrt := by decide, hc1 := Block80640.hc11032131, hpExp := Block80640.hpExp1032131, ht := by decide },
  { original := ⟨80770, by norm_num⟩, p := 1032191, hp := Block80640.hp1032191, r := 949978, t := 742562, hrt := by decide, hc1 := Block80640.hc11032191, hpExp := Block80640.hpExp1032191, ht := by decide },
  { original := ⟨80771, by norm_num⟩, p := 1032221, hp := Block80640.hp1032221, r := 49532, t := 683427, hrt := by decide, hc1 := Block80640.hc11032221, hpExp := Block80640.hpExp1032221, ht := by decide },
  { original := ⟨80772, by norm_num⟩, p := 1032221, hp := Block80640.hp1032221, r := 314057, t := 520177, hrt := by decide, hc1 := Block80640.hc11032221, hpExp := Block80640.hpExp1032221, ht := by decide },
  { original := ⟨80773, by norm_num⟩, p := 1032221, hp := Block80640.hp1032221, r := 770729, t := 860838, hrt := by decide, hc1 := Block80640.hc11032221, hpExp := Block80640.hpExp1032221, ht := by decide },
  { original := ⟨80774, by norm_num⟩, p := 1032259, hp := Block80640.hp1032259, r := 336021, t := 706094, hrt := by decide, hc1 := Block80640.hc11032259, hpExp := Block80640.hpExp1032259, ht := by decide },
  { original := ⟨80775, by norm_num⟩, p := 1032299, hp := Block80640.hp1032299, r := 36648, t := 153972, hrt := by decide, hc1 := Block80640.hc11032299, hpExp := Block80640.hpExp1032299, ht := by decide },
  { original := ⟨80776, by norm_num⟩, p := 1032307, hp := Block80640.hp1032307, r := 40365, t := 30677, hrt := by decide, hc1 := Block80640.hc11032307, hpExp := Block80640.hpExp1032307, ht := by decide },
  { original := ⟨80777, by norm_num⟩, p := 1032329, hp := Block80640.hp1032329, r := 100584, t := 700084, hrt := by decide, hc1 := Block80640.hc11032329, hpExp := Block80640.hpExp1032329, ht := by decide },
  { original := ⟨80778, by norm_num⟩, p := 1032349, hp := Block80640.hp1032349, r := 455346, t := 410121, hrt := by decide, hc1 := Block80640.hc11032349, hpExp := Block80640.hpExp1032349, ht := by decide },
  { original := ⟨80779, by norm_num⟩, p := 1032349, hp := Block80640.hp1032349, r := 928981, t := 806607, hrt := by decide, hc1 := Block80640.hc11032349, hpExp := Block80640.hpExp1032349, ht := by decide },
  { original := ⟨80780, by norm_num⟩, p := 1032349, hp := Block80640.hp1032349, r := 1003766, t := 847970, hrt := by decide, hc1 := Block80640.hc11032349, hpExp := Block80640.hpExp1032349, ht := by decide },
  { original := ⟨80781, by norm_num⟩, p := 1032377, hp := Block80640.hp1032377, r := 167299, t := 108712, hrt := by decide, hc1 := Block80640.hc11032377, hpExp := Block80640.hpExp1032377, ht := by decide },
  { original := ⟨80782, by norm_num⟩, p := 1032391, hp := Block80640.hp1032391, r := 513095, t := 740340, hrt := by decide, hc1 := Block80640.hc11032391, hpExp := Block80640.hpExp1032391, ht := by decide },
  { original := ⟨80783, by norm_num⟩, p := 1032391, hp := Block80640.hp1032391, r := 542428, t := 202075, hrt := by decide, hc1 := Block80640.hc11032391, hpExp := Block80640.hpExp1032391, ht := by decide },
  { original := ⟨80784, by norm_num⟩, p := 1032391, hp := Block80640.hp1032391, r := 581724, t := 89976, hrt := by decide, hc1 := Block80640.hc11032391, hpExp := Block80640.hpExp1032391, ht := by decide },
  { original := ⟨80785, by norm_num⟩, p := 1032397, hp := Block80640.hp1032397, r := 98047, t := 142467, hrt := by decide, hc1 := Block80640.hc11032397, hpExp := Block80640.hpExp1032397, ht := by decide },
  { original := ⟨80786, by norm_num⟩, p := 1032397, hp := Block80640.hp1032397, r := 217084, t := 267886, hrt := by decide, hc1 := Block80640.hc11032397, hpExp := Block80640.hpExp1032397, ht := by decide },
  { original := ⟨80787, by norm_num⟩, p := 1032397, hp := Block80640.hp1032397, r := 387848, t := 622044, hrt := by decide, hc1 := Block80640.hc11032397, hpExp := Block80640.hpExp1032397, ht := by decide },
  { original := ⟨80788, by norm_num⟩, p := 1032407, hp := Block80640.hp1032407, r := 888396, t := 134298, hrt := by decide, hc1 := Block80640.hc11032407, hpExp := Block80640.hpExp1032407, ht := by decide },
  { original := ⟨80789, by norm_num⟩, p := 1032419, hp := Block80640.hp1032419, r := 148820, t := 371095, hrt := by decide, hc1 := Block80640.hc11032419, hpExp := Block80640.hpExp1032419, ht := by decide },
  { original := ⟨80790, by norm_num⟩, p := 1032457, hp := Block80640.hp1032457, r := 755428, t := 807635, hrt := by decide, hc1 := Block80640.hc11032457, hpExp := Block80640.hpExp1032457, ht := by decide },
  { original := ⟨80791, by norm_num⟩, p := 1032463, hp := Block80640.hp1032463, r := 795981, t := 393086, hrt := by decide, hc1 := Block80640.hc11032463, hpExp := Block80640.hpExp1032463, ht := by decide },
  { original := ⟨80792, by norm_num⟩, p := 1032491, hp := Block80640.hp1032491, r := 629007, t := 905258, hrt := by decide, hc1 := Block80640.hc11032491, hpExp := Block80640.hpExp1032491, ht := by decide },
  { original := ⟨80793, by norm_num⟩, p := 1032497, hp := Block80640.hp1032497, r := 859273, t := 914849, hrt := by decide, hc1 := Block80640.hc11032497, hpExp := Block80640.hpExp1032497, ht := by decide },
  { original := ⟨80794, by norm_num⟩, p := 1032527, hp := Block80640.hp1032527, r := 128397, t := 283337, hrt := by decide, hc1 := Block80640.hc11032527, hpExp := Block80640.hpExp1032527, ht := by decide },
  { original := ⟨80795, by norm_num⟩, p := 1032541, hp := Block80640.hp1032541, r := 919406, t := 307336, hrt := by decide, hc1 := Block80640.hc11032541, hpExp := Block80640.hpExp1032541, ht := by decide },
  { original := ⟨80796, by norm_num⟩, p := 1032571, hp := Block80640.hp1032571, r := 171755, t := 293329, hrt := by decide, hc1 := Block80640.hc11032571, hpExp := Block80640.hpExp1032571, ht := by decide },
  { original := ⟨80797, by norm_num⟩, p := 1032583, hp := Block80640.hp1032583, r := 131564, t := 138372, hrt := by decide, hc1 := Block80640.hc11032583, hpExp := Block80640.hpExp1032583, ht := by decide },
  { original := ⟨80798, by norm_num⟩, p := 1032583, hp := Block80640.hp1032583, r := 525450, t := 139001, hrt := by decide, hc1 := Block80640.hc11032583, hpExp := Block80640.hpExp1032583, ht := by decide },
  { original := ⟨80799, by norm_num⟩, p := 1032583, hp := Block80640.hp1032583, r := 693271, t := 755210, hrt := by decide, hc1 := Block80640.hc11032583, hpExp := Block80640.hpExp1032583, ht := by decide },
  { original := ⟨80800, by norm_num⟩, p := 1032607, hp := Block80640.hp1032607, r := 624013, t := 594167, hrt := by decide, hc1 := Block80640.hc11032607, hpExp := Block80640.hpExp1032607, ht := by decide },
  { original := ⟨80801, by norm_num⟩, p := 1032607, hp := Block80640.hp1032607, r := 957162, t := 580224, hrt := by decide, hc1 := Block80640.hc11032607, hpExp := Block80640.hpExp1032607, ht := by decide },
  { original := ⟨80802, by norm_num⟩, p := 1032607, hp := Block80640.hp1032607, r := 993358, t := 890823, hrt := by decide, hc1 := Block80640.hc11032607, hpExp := Block80640.hpExp1032607, ht := by decide },
  { original := ⟨80803, by norm_num⟩, p := 1032617, hp := Block80640.hp1032617, r := 201384, t := 1019996, hrt := by decide, hc1 := Block80640.hc11032617, hpExp := Block80640.hpExp1032617, ht := by decide },
  { original := ⟨80804, by norm_num⟩, p := 1032617, hp := Block80640.hp1032617, r := 358204, t := 425655, hrt := by decide, hc1 := Block80640.hc11032617, hpExp := Block80640.hpExp1032617, ht := by decide },
  { original := ⟨80805, by norm_num⟩, p := 1032617, hp := Block80640.hp1032617, r := 375590, t := 619583, hrt := by decide, hc1 := Block80640.hc11032617, hpExp := Block80640.hpExp1032617, ht := by decide },
  { original := ⟨80806, by norm_num⟩, p := 1032643, hp := Block80640.hp1032643, r := 783169, t := 199746, hrt := by decide, hc1 := Block80640.hc11032643, hpExp := Block80640.hpExp1032643, ht := by decide },
  { original := ⟨80807, by norm_num⟩, p := 1032679, hp := Block80640.hp1032679, r := 637134, t := 490649, hrt := by decide, hc1 := Block80640.hc11032679, hpExp := Block80640.hpExp1032679, ht := by decide },
  { original := ⟨80808, by norm_num⟩, p := 1032697, hp := Block80640.hp1032697, r := 794516, t := 94827, hrt := by decide, hc1 := Block80640.hc11032697, hpExp := Block80640.hpExp1032697, ht := by decide },
  { original := ⟨80809, by norm_num⟩, p := 1032701, hp := Block80640.hp1032701, r := 77150, t := 636701, hrt := by decide, hc1 := Block80640.hc11032701, hpExp := Block80640.hpExp1032701, ht := by decide },
  { original := ⟨80810, by norm_num⟩, p := 1032721, hp := Block80640.hp1032721, r := 609292, t := 255389, hrt := by decide, hc1 := Block80640.hc11032721, hpExp := Block80640.hpExp1032721, ht := by decide },
  { original := ⟨80811, by norm_num⟩, p := 1032727, hp := Block80640.hp1032727, r := 470302, t := 407021, hrt := by decide, hc1 := Block80640.hc11032727, hpExp := Block80640.hpExp1032727, ht := by decide },
  { original := ⟨80812, by norm_num⟩, p := 1032739, hp := Block80640.hp1032739, r := 180688, t := 981840, hrt := by decide, hc1 := Block80640.hc11032739, hpExp := Block80640.hpExp1032739, ht := by decide },
  { original := ⟨80813, by norm_num⟩, p := 1032799, hp := Block80640.hp1032799, r := 112550, t := 919638, hrt := by decide, hc1 := Block80640.hc11032799, hpExp := Block80640.hpExp1032799, ht := by decide },
  { original := ⟨80814, by norm_num⟩, p := 1032799, hp := Block80640.hp1032799, r := 264829, t := 272113, hrt := by decide, hc1 := Block80640.hc11032799, hpExp := Block80640.hpExp1032799, ht := by decide },
  { original := ⟨80815, by norm_num⟩, p := 1032799, hp := Block80640.hp1032799, r := 708744, t := 873847, hrt := by decide, hc1 := Block80640.hc11032799, hpExp := Block80640.hpExp1032799, ht := by decide },
  { original := ⟨80816, by norm_num⟩, p := 1032833, hp := Block80640.hp1032833, r := 650411, t := 807039, hrt := by decide, hc1 := Block80640.hc11032833, hpExp := Block80640.hpExp1032833, ht := by decide },
  { original := ⟨80817, by norm_num⟩, p := 1032839, hp := Block80640.hp1032839, r := 956553, t := 216616, hrt := by decide, hc1 := Block80640.hc11032839, hpExp := Block80640.hpExp1032839, ht := by decide },
  { original := ⟨80818, by norm_num⟩, p := 1032841, hp := Block80640.hp1032841, r := 626074, t := 709804, hrt := by decide, hc1 := Block80640.hc11032841, hpExp := Block80640.hpExp1032841, ht := by decide },
  { original := ⟨80819, by norm_num⟩, p := 1032847, hp := Block80640.hp1032847, r := 542622, t := 585890, hrt := by decide, hc1 := Block80640.hc11032847, hpExp := Block80640.hpExp1032847, ht := by decide },
  { original := ⟨80820, by norm_num⟩, p := 1032853, hp := Block80640.hp1032853, r := 882477, t := 50606, hrt := by decide, hc1 := Block80640.hc11032853, hpExp := Block80640.hpExp1032853, ht := by decide },
  { original := ⟨80821, by norm_num⟩, p := 1032881, hp := Block80640.hp1032881, r := 176380, t := 844941, hrt := by decide, hc1 := Block80640.hc11032881, hpExp := Block80640.hpExp1032881, ht := by decide },
  { original := ⟨80822, by norm_num⟩, p := 1032881, hp := Block80640.hp1032881, r := 562522, t := 401226, hrt := by decide, hc1 := Block80640.hc11032881, hpExp := Block80640.hpExp1032881, ht := by decide },
  { original := ⟨80823, by norm_num⟩, p := 1032881, hp := Block80640.hp1032881, r := 622407, t := 819595, hrt := by decide, hc1 := Block80640.hc11032881, hpExp := Block80640.hpExp1032881, ht := by decide },
  { original := ⟨80824, by norm_num⟩, p := 1032887, hp := Block80640.hp1032887, r := 301431, t := 323080, hrt := by decide, hc1 := Block80640.hc11032887, hpExp := Block80640.hpExp1032887, ht := by decide },
  { original := ⟨80825, by norm_num⟩, p := 1032901, hp := Block80640.hp1032901, r := 285381, t := 824704, hrt := by decide, hc1 := Block80640.hc11032901, hpExp := Block80640.hpExp1032901, ht := by decide },
  { original := ⟨80826, by norm_num⟩, p := 1032901, hp := Block80640.hp1032901, r := 538407, t := 46794, hrt := by decide, hc1 := Block80640.hc11032901, hpExp := Block80640.hpExp1032901, ht := by decide },
  { original := ⟨80827, by norm_num⟩, p := 1032901, hp := Block80640.hp1032901, r := 937260, t := 161403, hrt := by decide, hc1 := Block80640.hc11032901, hpExp := Block80640.hpExp1032901, ht := by decide },
  { original := ⟨80828, by norm_num⟩, p := 1032943, hp := Block80640.hp1032943, r := 871186, t := 975556, hrt := by decide, hc1 := Block80640.hc11032943, hpExp := Block80640.hpExp1032943, ht := by decide },
  { original := ⟨80829, by norm_num⟩, p := 1032949, hp := Block80640.hp1032949, r := 771172, t := 1028344, hrt := by decide, hc1 := Block80640.hc11032949, hpExp := Block80640.hpExp1032949, ht := by decide },
  { original := ⟨80830, by norm_num⟩, p := 1032961, hp := Block80640.hp1032961, r := 751608, t := 384444, hrt := by decide, hc1 := Block80640.hc11032961, hpExp := Block80640.hpExp1032961, ht := by decide },
  { original := ⟨80831, by norm_num⟩, p := 1032961, hp := Block80640.hp1032961, r := 950587, t := 853410, hrt := by decide, hc1 := Block80640.hc11032961, hpExp := Block80640.hpExp1032961, ht := by decide },
  { original := ⟨80832, by norm_num⟩, p := 1032961, hp := Block80640.hp1032961, r := 1005896, t := 828068, hrt := by decide, hc1 := Block80640.hc11032961, hpExp := Block80640.hpExp1032961, ht := by decide },
  { original := ⟨80833, by norm_num⟩, p := 1033007, hp := Block80640.hp1033007, r := 20982, t := 456615, hrt := by decide, hc1 := Block80640.hc11033007, hpExp := Block80640.hpExp1033007, ht := by decide },
  { original := ⟨80834, by norm_num⟩, p := 1033007, hp := Block80640.hp1033007, r := 258644, t := 360059, hrt := by decide, hc1 := Block80640.hc11033007, hpExp := Block80640.hpExp1033007, ht := by decide },
  { original := ⟨80835, by norm_num⟩, p := 1033007, hp := Block80640.hp1033007, r := 834554, t := 216333, hrt := by decide, hc1 := Block80640.hc11033007, hpExp := Block80640.hpExp1033007, ht := by decide },
  { original := ⟨80836, by norm_num⟩, p := 1033027, hp := Block80640.hp1033027, r := 770127, t := 13879, hrt := by decide, hc1 := Block80640.hc11033027, hpExp := Block80640.hpExp1033027, ht := by decide },
  { original := ⟨80837, by norm_num⟩, p := 1033057, hp := Block80640.hp1033057, r := 352313, t := 626378, hrt := by decide, hc1 := Block80640.hc11033057, hpExp := Block80640.hpExp1033057, ht := by decide },
  { original := ⟨80838, by norm_num⟩, p := 1033057, hp := Block80640.hp1033057, r := 810044, t := 188098, hrt := by decide, hc1 := Block80640.hc11033057, hpExp := Block80640.hpExp1033057, ht := by decide },
  { original := ⟨80839, by norm_num⟩, p := 1033057, hp := Block80640.hp1033057, r := 879112, t := 218581, hrt := by decide, hc1 := Block80640.hc11033057, hpExp := Block80640.hpExp1033057, ht := by decide },
  { original := ⟨80840, by norm_num⟩, p := 1033063, hp := Block80640.hp1033063, r := 62191, t := 713998, hrt := by decide, hc1 := Block80640.hc11033063, hpExp := Block80640.hpExp1033063, ht := by decide },
  { original := ⟨80841, by norm_num⟩, p := 1033069, hp := Block80640.hp1033069, r := 848277, t := 510152, hrt := by decide, hc1 := Block80640.hc11033069, hpExp := Block80640.hpExp1033069, ht := by decide },
  { original := ⟨80842, by norm_num⟩, p := 1033099, hp := Block80640.hp1033099, r := 342779, t := 784404, hrt := by decide, hc1 := Block80640.hc11033099, hpExp := Block80640.hpExp1033099, ht := by decide },
  { original := ⟨80843, by norm_num⟩, p := 1033171, hp := Block80640.hp1033171, r := 505973, t := 445010, hrt := by decide, hc1 := Block80640.hc11033171, hpExp := Block80640.hpExp1033171, ht := by decide },
  { original := ⟨80844, by norm_num⟩, p := 1033181, hp := Block80640.hp1033181, r := 79360, t := 445646, hrt := by decide, hc1 := Block80640.hc11033181, hpExp := Block80640.hpExp1033181, ht := by decide },
  { original := ⟨80845, by norm_num⟩, p := 1033189, hp := Block80640.hp1033189, r := 411816, t := 214640, hrt := by decide, hc1 := Block80640.hc11033189, hpExp := Block80640.hpExp1033189, ht := by decide },
  { original := ⟨80846, by norm_num⟩, p := 1033271, hp := Block80640.hp1033271, r := 885042, t := 122059, hrt := by decide, hc1 := Block80640.hc11033271, hpExp := Block80640.hpExp1033271, ht := by decide },
  { original := ⟨80847, by norm_num⟩, p := 1033273, hp := Block80640.hp1033273, r := 57265, t := 74975, hrt := by decide, hc1 := Block80640.hc11033273, hpExp := Block80640.hpExp1033273, ht := by decide },
  { original := ⟨80848, by norm_num⟩, p := 1033297, hp := Block80640.hp1033297, r := 185787, t := 335821, hrt := by decide, hc1 := Block80640.hc11033297, hpExp := Block80640.hpExp1033297, ht := by decide },
  { original := ⟨80849, by norm_num⟩, p := 1033297, hp := Block80640.hp1033297, r := 341394, t := 751418, hrt := by decide, hc1 := Block80640.hc11033297, hpExp := Block80640.hpExp1033297, ht := by decide },
  { original := ⟨80850, by norm_num⟩, p := 1033297, hp := Block80640.hp1033297, r := 665621, t := 979355, hrt := by decide, hc1 := Block80640.hc11033297, hpExp := Block80640.hpExp1033297, ht := by decide },
  { original := ⟨80851, by norm_num⟩, p := 1033303, hp := Block80640.hp1033303, r := 607743, t := 311947, hrt := by decide, hc1 := Block80640.hc11033303, hpExp := Block80640.hpExp1033303, ht := by decide },
  { original := ⟨80852, by norm_num⟩, p := 1033309, hp := Block80640.hp1033309, r := 259441, t := 280584, hrt := by decide, hc1 := Block80640.hc11033309, hpExp := Block80640.hpExp1033309, ht := by decide },
  { original := ⟨80853, by norm_num⟩, p := 1033309, hp := Block80640.hp1033309, r := 537021, t := 1019786, hrt := by decide, hc1 := Block80640.hc11033309, hpExp := Block80640.hpExp1033309, ht := by decide },
  { original := ⟨80854, by norm_num⟩, p := 1033309, hp := Block80640.hp1033309, r := 575473, t := 766248, hrt := by decide, hc1 := Block80640.hc11033309, hpExp := Block80640.hpExp1033309, ht := by decide },
  { original := ⟨80855, by norm_num⟩, p := 1033313, hp := Block80640.hp1033313, r := 1022683, t := 231828, hrt := by decide, hc1 := Block80640.hc11033313, hpExp := Block80640.hpExp1033313, ht := by decide },
  { original := ⟨80856, by norm_num⟩, p := 1033343, hp := Block80640.hp1033343, r := 525688, t := 430020, hrt := by decide, hc1 := Block80640.hc11033343, hpExp := Block80640.hpExp1033343, ht := by decide },
  { original := ⟨80857, by norm_num⟩, p := 1033349, hp := Block80640.hp1033349, r := 17716, t := 100429, hrt := by decide, hc1 := Block80640.hc11033349, hpExp := Block80640.hpExp1033349, ht := by decide },
  { original := ⟨80858, by norm_num⟩, p := 1033349, hp := Block80640.hp1033349, r := 606484, t := 467, hrt := by decide, hc1 := Block80640.hc11033349, hpExp := Block80640.hpExp1033349, ht := by decide },
  { original := ⟨80859, by norm_num⟩, p := 1033349, hp := Block80640.hp1033349, r := 897020, t := 932453, hrt := by decide, hc1 := Block80640.hc11033349, hpExp := Block80640.hpExp1033349, ht := by decide },
  { original := ⟨80860, by norm_num⟩, p := 1033363, hp := Block80640.hp1033363, r := 1015320, t := 753168, hrt := by decide, hc1 := Block80640.hc11033363, hpExp := Block80640.hpExp1033363, ht := by decide },
  { original := ⟨80861, by norm_num⟩, p := 1033369, hp := Block80640.hp1033369, r := 836363, t := 333557, hrt := by decide, hc1 := Block80640.hc11033369, hpExp := Block80640.hpExp1033369, ht := by decide },
  { original := ⟨80862, by norm_num⟩, p := 1033381, hp := Block80640.hp1033381, r := 257985, t := 852156, hrt := by decide, hc1 := Block80640.hc11033381, hpExp := Block80640.hpExp1033381, ht := by decide },
  { original := ⟨80863, by norm_num⟩, p := 1033381, hp := Block80640.hp1033381, r := 700586, t := 206641, hrt := by decide, hc1 := Block80640.hc11033381, hpExp := Block80640.hpExp1033381, ht := by decide },
  { original := ⟨80864, by norm_num⟩, p := 1033381, hp := Block80640.hp1033381, r := 941346, t := 1007965, hrt := by decide, hc1 := Block80640.hc11033381, hpExp := Block80640.hpExp1033381, ht := by decide },
  { original := ⟨80865, by norm_num⟩, p := 1033421, hp := Block80640.hp1033421, r := 331765, t := 1002021, hrt := by decide, hc1 := Block80640.hc11033421, hpExp := Block80640.hpExp1033421, ht := by decide },
  { original := ⟨80866, by norm_num⟩, p := 1033421, hp := Block80640.hp1033421, r := 759133, t := 270523, hrt := by decide, hc1 := Block80640.hc11033421, hpExp := Block80640.hpExp1033421, ht := by decide },
  { original := ⟨80867, by norm_num⟩, p := 1033421, hp := Block80640.hp1033421, r := 831277, t := 794298, hrt := by decide, hc1 := Block80640.hc11033421, hpExp := Block80640.hpExp1033421, ht := by decide },
  { original := ⟨80868, by norm_num⟩, p := 1033423, hp := Block80640.hp1033423, r := 406108, t := 93233, hrt := by decide, hc1 := Block80640.hc11033423, hpExp := Block80640.hpExp1033423, ht := by decide },
  { original := ⟨80869, by norm_num⟩, p := 1033427, hp := Block80640.hp1033427, r := 128206, t := 438214, hrt := by decide, hc1 := Block80640.hc11033427, hpExp := Block80640.hpExp1033427, ht := by decide },
  { original := ⟨80870, by norm_num⟩, p := 1033427, hp := Block80640.hp1033427, r := 804513, t := 748025, hrt := by decide, hc1 := Block80640.hc11033427, hpExp := Block80640.hpExp1033427, ht := by decide },
  { original := ⟨80871, by norm_num⟩, p := 1033427, hp := Block80640.hp1033427, r := 821415, t := 880615, hrt := by decide, hc1 := Block80640.hc11033427, hpExp := Block80640.hpExp1033427, ht := by decide },
  { original := ⟨80872, by norm_num⟩, p := 1033441, hp := Block80640.hp1033441, r := 354720, t := 63364, hrt := by decide, hc1 := Block80640.hc11033441, hpExp := Block80640.hpExp1033441, ht := by decide },
  { original := ⟨80873, by norm_num⟩, p := 1033441, hp := Block80640.hp1033441, r := 496164, t := 860464, hrt := by decide, hc1 := Block80640.hc11033441, hpExp := Block80640.hpExp1033441, ht := by decide },
  { original := ⟨80874, by norm_num⟩, p := 1033441, hp := Block80640.hp1033441, r := 533007, t := 109613, hrt := by decide, hc1 := Block80640.hc11033441, hpExp := Block80640.hpExp1033441, ht := by decide },
  { original := ⟨80875, by norm_num⟩, p := 1033457, hp := Block80640.hp1033457, r := 965131, t := 714679, hrt := by decide, hc1 := Block80640.hc11033457, hpExp := Block80640.hpExp1033457, ht := by decide },
  { original := ⟨80876, by norm_num⟩, p := 1033463, hp := Block80640.hp1033463, r := 515255, t := 735313, hrt := by decide, hc1 := Block80640.hc11033463, hpExp := Block80640.hpExp1033463, ht := by decide },
  { original := ⟨80877, by norm_num⟩, p := 1033469, hp := Block80640.hp1033469, r := 12635, t := 259468, hrt := by decide, hc1 := Block80640.hc11033469, hpExp := Block80640.hpExp1033469, ht := by decide },
  { original := ⟨80878, by norm_num⟩, p := 1033469, hp := Block80640.hp1033469, r := 722121, t := 512299, hrt := by decide, hc1 := Block80640.hc11033469, hpExp := Block80640.hpExp1033469, ht := by decide },
  { original := ⟨80879, by norm_num⟩, p := 1033469, hp := Block80640.hp1033469, r := 983305, t := 261702, hrt := by decide, hc1 := Block80640.hc11033469, hpExp := Block80640.hpExp1033469, ht := by decide },
  { original := ⟨80880, by norm_num⟩, p := 1033489, hp := Block80640.hp1033489, r := 18112, t := 633107, hrt := by decide, hc1 := Block80640.hc11033489, hpExp := Block80640.hpExp1033489, ht := by decide },
  { original := ⟨80881, by norm_num⟩, p := 1033489, hp := Block80640.hp1033489, r := 157646, t := 820949, hrt := by decide, hc1 := Block80640.hc11033489, hpExp := Block80640.hpExp1033489, ht := by decide },
  { original := ⟨80882, by norm_num⟩, p := 1033489, hp := Block80640.hp1033489, r := 207943, t := 612922, hrt := by decide, hc1 := Block80640.hc11033489, hpExp := Block80640.hpExp1033489, ht := by decide },
  { original := ⟨80883, by norm_num⟩, p := 1033493, hp := Block80640.hp1033493, r := 180295, t := 925690, hrt := by decide, hc1 := Block80640.hc11033493, hpExp := Block80640.hpExp1033493, ht := by decide },
  { original := ⟨80884, by norm_num⟩, p := 1033507, hp := Block80640.hp1033507, r := 34672, t := 391694, hrt := by decide, hc1 := Block80640.hc11033507, hpExp := Block80640.hpExp1033507, ht := by decide },
  { original := ⟨80885, by norm_num⟩, p := 1033537, hp := Block80640.hp1033537, r := 146287, t := 540665, hrt := by decide, hc1 := Block80640.hc11033537, hpExp := Block80640.hpExp1033537, ht := by decide },
  { original := ⟨80886, by norm_num⟩, p := 1033537, hp := Block80640.hp1033537, r := 672888, t := 624969, hrt := by decide, hc1 := Block80640.hc11033537, hpExp := Block80640.hpExp1033537, ht := by decide },
  { original := ⟨80887, by norm_num⟩, p := 1033537, hp := Block80640.hp1033537, r := 736475, t := 901440, hrt := by decide, hc1 := Block80640.hc11033537, hpExp := Block80640.hpExp1033537, ht := by decide },
  { original := ⟨80888, by norm_num⟩, p := 1033541, hp := Block80640.hp1033541, r := 292731, t := 959070, hrt := by decide, hc1 := Block80640.hc11033541, hpExp := Block80640.hpExp1033541, ht := by decide },
  { original := ⟨80889, by norm_num⟩, p := 1033559, hp := Block80640.hp1033559, r := 891377, t := 549097, hrt := by decide, hc1 := Block80640.hc11033559, hpExp := Block80640.hpExp1033559, ht := by decide },
  { original := ⟨80890, by norm_num⟩, p := 1033567, hp := Block80640.hp1033567, r := 146578, t := 969755, hrt := by decide, hc1 := Block80640.hc11033567, hpExp := Block80640.hpExp1033567, ht := by decide },
  { original := ⟨80891, by norm_num⟩, p := 1033567, hp := Block80640.hp1033567, r := 329290, t := 407781, hrt := by decide, hc1 := Block80640.hc11033567, hpExp := Block80640.hpExp1033567, ht := by decide },
  { original := ⟨80892, by norm_num⟩, p := 1033567, hp := Block80640.hp1033567, r := 709044, t := 689598, hrt := by decide, hc1 := Block80640.hc11033567, hpExp := Block80640.hpExp1033567, ht := by decide },
  { original := ⟨80893, by norm_num⟩, p := 1033687, hp := Block80640.hp1033687, r := 583083, t := 687412, hrt := by decide, hc1 := Block80640.hc11033687, hpExp := Block80640.hpExp1033687, ht := by decide },
  { original := ⟨80894, by norm_num⟩, p := 1033693, hp := Block80640.hp1033693, r := 183247, t := 732136, hrt := by decide, hc1 := Block80640.hc11033693, hpExp := Block80640.hpExp1033693, ht := by decide },
  { original := ⟨80895, by norm_num⟩, p := 1033741, hp := Block80640.hp1033741, r := 215656, t := 347669, hrt := by decide, hc1 := Block80640.hc11033741, hpExp := Block80640.hpExp1033741, ht := by decide },
  { original := ⟨80896, by norm_num⟩, p := 1033741, hp := Block80640.hp1033741, r := 372967, t := 653658, hrt := by decide, hc1 := Block80640.hc11033741, hpExp := Block80640.hpExp1033741, ht := by decide },
  { original := ⟨80897, by norm_num⟩, p := 1033741, hp := Block80640.hp1033741, r := 513920, t := 32414, hrt := by decide, hc1 := Block80640.hc11033741, hpExp := Block80640.hpExp1033741, ht := by decide },
  { original := ⟨80898, by norm_num⟩, p := 1033751, hp := Block80640.hp1033751, r := 131219, t := 721685, hrt := by decide, hc1 := Block80640.hc11033751, hpExp := Block80640.hpExp1033751, ht := by decide },
  { original := ⟨80899, by norm_num⟩, p := 1033759, hp := Block80640.hp1033759, r := 116391, t := 748992, hrt := by decide, hc1 := Block80640.hc11033759, hpExp := Block80640.hpExp1033759, ht := by decide },
  { original := ⟨80900, by norm_num⟩, p := 1033759, hp := Block80640.hp1033759, r := 370903, t := 230208, hrt := by decide, hc1 := Block80640.hc11033759, hpExp := Block80640.hpExp1033759, ht := by decide },
  { original := ⟨80901, by norm_num⟩, p := 1033759, hp := Block80640.hp1033759, r := 576284, t := 54559, hrt := by decide, hc1 := Block80640.hc11033759, hpExp := Block80640.hpExp1033759, ht := by decide },
  { original := ⟨80902, by norm_num⟩, p := 1033777, hp := Block80640.hp1033777, r := 429497, t := 436243, hrt := by decide, hc1 := Block80640.hc11033777, hpExp := Block80640.hpExp1033777, ht := by decide },
  { original := ⟨80903, by norm_num⟩, p := 1033777, hp := Block80640.hp1033777, r := 460816, t := 819308, hrt := by decide, hc1 := Block80640.hc11033777, hpExp := Block80640.hpExp1033777, ht := by decide },
  { original := ⟨80904, by norm_num⟩, p := 1033777, hp := Block80640.hp1033777, r := 762473, t := 812003, hrt := by decide, hc1 := Block80640.hc11033777, hpExp := Block80640.hpExp1033777, ht := by decide },
  { original := ⟨80905, by norm_num⟩, p := 1033783, hp := Block80640.hp1033783, r := 160443, t := 598149, hrt := by decide, hc1 := Block80640.hc11033783, hpExp := Block80640.hpExp1033783, ht := by decide },
  { original := ⟨80906, by norm_num⟩, p := 1033793, hp := Block80640.hp1033793, r := 812157, t := 856697, hrt := by decide, hc1 := Block80640.hc11033793, hpExp := Block80640.hpExp1033793, ht := by decide },
  { original := ⟨80907, by norm_num⟩, p := 1033801, hp := Block80640.hp1033801, r := 210630, t := 855877, hrt := by decide, hc1 := Block80640.hc11033801, hpExp := Block80640.hpExp1033801, ht := by decide },
  { original := ⟨80908, by norm_num⟩, p := 1033807, hp := Block80640.hp1033807, r := 920931, t := 722165, hrt := by decide, hc1 := Block80640.hc11033807, hpExp := Block80640.hpExp1033807, ht := by decide },
  { original := ⟨80909, by norm_num⟩, p := 1033829, hp := Block80640.hp1033829, r := 43894, t := 1029966, hrt := by decide, hc1 := Block80640.hc11033829, hpExp := Block80640.hpExp1033829, ht := by decide },
  { original := ⟨80910, by norm_num⟩, p := 1033829, hp := Block80640.hp1033829, r := 91594, t := 927759, hrt := by decide, hc1 := Block80640.hc11033829, hpExp := Block80640.hpExp1033829, ht := by decide },
  { original := ⟨80911, by norm_num⟩, p := 1033829, hp := Block80640.hp1033829, r := 618748, t := 109933, hrt := by decide, hc1 := Block80640.hc11033829, hpExp := Block80640.hpExp1033829, ht := by decide },
  { original := ⟨80912, by norm_num⟩, p := 1033841, hp := Block80640.hp1033841, r := 270134, t := 433810, hrt := by decide, hc1 := Block80640.hc11033841, hpExp := Block80640.hpExp1033841, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime80640 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert80640 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert80640_original : CertSeq 80640 cert80640 := by intro i; fin_cases i <;> rfl

theorem cert80640_rawRoot (i : Fin 256) : rawEval (cert80640 i).p (cert80640 i).r = 0 := by
  exact cert_rawRoot (cert80640 i)

@[simp] theorem prime80640_absNorm (i : Fin 256) :
    (prime80640 i).asIdeal.absNorm = (cert80640 i).p := by
  simp [prime80640]

@[simp] theorem prime80640_inertiaDeg (i : Fin 256) :
    (prime80640 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime80640]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert80640_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert80640_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime80640_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime80640_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
