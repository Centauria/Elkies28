import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block60160
theorem hp752489 : Nat.Prime 752489 := by norm_num
theorem hc1752489 : (K28Cubic.c1 : ZMod 752489) ≠ 0 := by decide
theorem hpExp752489 : ¬ 752489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752513 : Nat.Prime 752513 := by norm_num
theorem hc1752513 : (K28Cubic.c1 : ZMod 752513) ≠ 0 := by decide
theorem hpExp752513 : ¬ 752513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752519 : Nat.Prime 752519 := by norm_num
theorem hc1752519 : (K28Cubic.c1 : ZMod 752519) ≠ 0 := by decide
theorem hpExp752519 : ¬ 752519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752527 : Nat.Prime 752527 := by norm_num
theorem hc1752527 : (K28Cubic.c1 : ZMod 752527) ≠ 0 := by decide
theorem hpExp752527 : ¬ 752527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752581 : Nat.Prime 752581 := by norm_num
theorem hc1752581 : (K28Cubic.c1 : ZMod 752581) ≠ 0 := by decide
theorem hpExp752581 : ¬ 752581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752593 : Nat.Prime 752593 := by norm_num
theorem hc1752593 : (K28Cubic.c1 : ZMod 752593) ≠ 0 := by decide
theorem hpExp752593 : ¬ 752593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752627 : Nat.Prime 752627 := by norm_num
theorem hc1752627 : (K28Cubic.c1 : ZMod 752627) ≠ 0 := by decide
theorem hpExp752627 : ¬ 752627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752639 : Nat.Prime 752639 := by norm_num
theorem hc1752639 : (K28Cubic.c1 : ZMod 752639) ≠ 0 := by decide
theorem hpExp752639 : ¬ 752639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752651 : Nat.Prime 752651 := by norm_num
theorem hc1752651 : (K28Cubic.c1 : ZMod 752651) ≠ 0 := by decide
theorem hpExp752651 : ¬ 752651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752681 : Nat.Prime 752681 := by norm_num
theorem hc1752681 : (K28Cubic.c1 : ZMod 752681) ≠ 0 := by decide
theorem hpExp752681 : ¬ 752681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752699 : Nat.Prime 752699 := by norm_num
theorem hc1752699 : (K28Cubic.c1 : ZMod 752699) ≠ 0 := by decide
theorem hpExp752699 : ¬ 752699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752701 : Nat.Prime 752701 := by norm_num
theorem hc1752701 : (K28Cubic.c1 : ZMod 752701) ≠ 0 := by decide
theorem hpExp752701 : ¬ 752701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752707 : Nat.Prime 752707 := by norm_num
theorem hc1752707 : (K28Cubic.c1 : ZMod 752707) ≠ 0 := by decide
theorem hpExp752707 : ¬ 752707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752747 : Nat.Prime 752747 := by norm_num
theorem hc1752747 : (K28Cubic.c1 : ZMod 752747) ≠ 0 := by decide
theorem hpExp752747 : ¬ 752747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752789 : Nat.Prime 752789 := by norm_num
theorem hc1752789 : (K28Cubic.c1 : ZMod 752789) ≠ 0 := by decide
theorem hpExp752789 : ¬ 752789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752803 : Nat.Prime 752803 := by norm_num
theorem hc1752803 : (K28Cubic.c1 : ZMod 752803) ≠ 0 := by decide
theorem hpExp752803 : ¬ 752803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752809 : Nat.Prime 752809 := by norm_num
theorem hc1752809 : (K28Cubic.c1 : ZMod 752809) ≠ 0 := by decide
theorem hpExp752809 : ¬ 752809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752819 : Nat.Prime 752819 := by norm_num
theorem hc1752819 : (K28Cubic.c1 : ZMod 752819) ≠ 0 := by decide
theorem hpExp752819 : ¬ 752819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752821 : Nat.Prime 752821 := by norm_num
theorem hc1752821 : (K28Cubic.c1 : ZMod 752821) ≠ 0 := by decide
theorem hpExp752821 : ¬ 752821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752831 : Nat.Prime 752831 := by norm_num
theorem hc1752831 : (K28Cubic.c1 : ZMod 752831) ≠ 0 := by decide
theorem hpExp752831 : ¬ 752831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752833 : Nat.Prime 752833 := by norm_num
theorem hc1752833 : (K28Cubic.c1 : ZMod 752833) ≠ 0 := by decide
theorem hpExp752833 : ¬ 752833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752861 : Nat.Prime 752861 := by norm_num
theorem hc1752861 : (K28Cubic.c1 : ZMod 752861) ≠ 0 := by decide
theorem hpExp752861 : ¬ 752861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752867 : Nat.Prime 752867 := by norm_num
theorem hc1752867 : (K28Cubic.c1 : ZMod 752867) ≠ 0 := by decide
theorem hpExp752867 : ¬ 752867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752911 : Nat.Prime 752911 := by norm_num
theorem hc1752911 : (K28Cubic.c1 : ZMod 752911) ≠ 0 := by decide
theorem hpExp752911 : ¬ 752911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752929 : Nat.Prime 752929 := by norm_num
theorem hc1752929 : (K28Cubic.c1 : ZMod 752929) ≠ 0 := by decide
theorem hpExp752929 : ¬ 752929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752977 : Nat.Prime 752977 := by norm_num
theorem hc1752977 : (K28Cubic.c1 : ZMod 752977) ≠ 0 := by decide
theorem hpExp752977 : ¬ 752977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp752993 : Nat.Prime 752993 := by norm_num
theorem hc1752993 : (K28Cubic.c1 : ZMod 752993) ≠ 0 := by decide
theorem hpExp752993 : ¬ 752993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 752993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753001 : Nat.Prime 753001 := by norm_num
theorem hc1753001 : (K28Cubic.c1 : ZMod 753001) ≠ 0 := by decide
theorem hpExp753001 : ¬ 753001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753007 : Nat.Prime 753007 := by norm_num
theorem hc1753007 : (K28Cubic.c1 : ZMod 753007) ≠ 0 := by decide
theorem hpExp753007 : ¬ 753007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753019 : Nat.Prime 753019 := by norm_num
theorem hc1753019 : (K28Cubic.c1 : ZMod 753019) ≠ 0 := by decide
theorem hpExp753019 : ¬ 753019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753023 : Nat.Prime 753023 := by norm_num
theorem hc1753023 : (K28Cubic.c1 : ZMod 753023) ≠ 0 := by decide
theorem hpExp753023 : ¬ 753023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753031 : Nat.Prime 753031 := by norm_num
theorem hc1753031 : (K28Cubic.c1 : ZMod 753031) ≠ 0 := by decide
theorem hpExp753031 : ¬ 753031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753079 : Nat.Prime 753079 := by norm_num
theorem hc1753079 : (K28Cubic.c1 : ZMod 753079) ≠ 0 := by decide
theorem hpExp753079 : ¬ 753079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753091 : Nat.Prime 753091 := by norm_num
theorem hc1753091 : (K28Cubic.c1 : ZMod 753091) ≠ 0 := by decide
theorem hpExp753091 : ¬ 753091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753127 : Nat.Prime 753127 := by norm_num
theorem hc1753127 : (K28Cubic.c1 : ZMod 753127) ≠ 0 := by decide
theorem hpExp753127 : ¬ 753127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753139 : Nat.Prime 753139 := by norm_num
theorem hc1753139 : (K28Cubic.c1 : ZMod 753139) ≠ 0 := by decide
theorem hpExp753139 : ¬ 753139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753161 : Nat.Prime 753161 := by norm_num
theorem hc1753161 : (K28Cubic.c1 : ZMod 753161) ≠ 0 := by decide
theorem hpExp753161 : ¬ 753161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753197 : Nat.Prime 753197 := by norm_num
theorem hc1753197 : (K28Cubic.c1 : ZMod 753197) ≠ 0 := by decide
theorem hpExp753197 : ¬ 753197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753229 : Nat.Prime 753229 := by norm_num
theorem hc1753229 : (K28Cubic.c1 : ZMod 753229) ≠ 0 := by decide
theorem hpExp753229 : ¬ 753229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753257 : Nat.Prime 753257 := by norm_num
theorem hc1753257 : (K28Cubic.c1 : ZMod 753257) ≠ 0 := by decide
theorem hpExp753257 : ¬ 753257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753329 : Nat.Prime 753329 := by norm_num
theorem hc1753329 : (K28Cubic.c1 : ZMod 753329) ≠ 0 := by decide
theorem hpExp753329 : ¬ 753329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753341 : Nat.Prime 753341 := by norm_num
theorem hc1753341 : (K28Cubic.c1 : ZMod 753341) ≠ 0 := by decide
theorem hpExp753341 : ¬ 753341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753353 : Nat.Prime 753353 := by norm_num
theorem hc1753353 : (K28Cubic.c1 : ZMod 753353) ≠ 0 := by decide
theorem hpExp753353 : ¬ 753353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753367 : Nat.Prime 753367 := by norm_num
theorem hc1753367 : (K28Cubic.c1 : ZMod 753367) ≠ 0 := by decide
theorem hpExp753367 : ¬ 753367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753373 : Nat.Prime 753373 := by norm_num
theorem hc1753373 : (K28Cubic.c1 : ZMod 753373) ≠ 0 := by decide
theorem hpExp753373 : ¬ 753373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753409 : Nat.Prime 753409 := by norm_num
theorem hc1753409 : (K28Cubic.c1 : ZMod 753409) ≠ 0 := by decide
theorem hpExp753409 : ¬ 753409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753421 : Nat.Prime 753421 := by norm_num
theorem hc1753421 : (K28Cubic.c1 : ZMod 753421) ≠ 0 := by decide
theorem hpExp753421 : ¬ 753421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753437 : Nat.Prime 753437 := by norm_num
theorem hc1753437 : (K28Cubic.c1 : ZMod 753437) ≠ 0 := by decide
theorem hpExp753437 : ¬ 753437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753461 : Nat.Prime 753461 := by norm_num
theorem hc1753461 : (K28Cubic.c1 : ZMod 753461) ≠ 0 := by decide
theorem hpExp753461 : ¬ 753461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753463 : Nat.Prime 753463 := by norm_num
theorem hc1753463 : (K28Cubic.c1 : ZMod 753463) ≠ 0 := by decide
theorem hpExp753463 : ¬ 753463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753497 : Nat.Prime 753497 := by norm_num
theorem hc1753497 : (K28Cubic.c1 : ZMod 753497) ≠ 0 := by decide
theorem hpExp753497 : ¬ 753497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753499 : Nat.Prime 753499 := by norm_num
theorem hc1753499 : (K28Cubic.c1 : ZMod 753499) ≠ 0 := by decide
theorem hpExp753499 : ¬ 753499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753527 : Nat.Prime 753527 := by norm_num
theorem hc1753527 : (K28Cubic.c1 : ZMod 753527) ≠ 0 := by decide
theorem hpExp753527 : ¬ 753527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753569 : Nat.Prime 753569 := by norm_num
theorem hc1753569 : (K28Cubic.c1 : ZMod 753569) ≠ 0 := by decide
theorem hpExp753569 : ¬ 753569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753583 : Nat.Prime 753583 := by norm_num
theorem hc1753583 : (K28Cubic.c1 : ZMod 753583) ≠ 0 := by decide
theorem hpExp753583 : ¬ 753583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753589 : Nat.Prime 753589 := by norm_num
theorem hc1753589 : (K28Cubic.c1 : ZMod 753589) ≠ 0 := by decide
theorem hpExp753589 : ¬ 753589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753611 : Nat.Prime 753611 := by norm_num
theorem hc1753611 : (K28Cubic.c1 : ZMod 753611) ≠ 0 := by decide
theorem hpExp753611 : ¬ 753611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753617 : Nat.Prime 753617 := by norm_num
theorem hc1753617 : (K28Cubic.c1 : ZMod 753617) ≠ 0 := by decide
theorem hpExp753617 : ¬ 753617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753659 : Nat.Prime 753659 := by norm_num
theorem hc1753659 : (K28Cubic.c1 : ZMod 753659) ≠ 0 := by decide
theorem hpExp753659 : ¬ 753659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753677 : Nat.Prime 753677 := by norm_num
theorem hc1753677 : (K28Cubic.c1 : ZMod 753677) ≠ 0 := by decide
theorem hpExp753677 : ¬ 753677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753679 : Nat.Prime 753679 := by norm_num
theorem hc1753679 : (K28Cubic.c1 : ZMod 753679) ≠ 0 := by decide
theorem hpExp753679 : ¬ 753679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753689 : Nat.Prime 753689 := by norm_num
theorem hc1753689 : (K28Cubic.c1 : ZMod 753689) ≠ 0 := by decide
theorem hpExp753689 : ¬ 753689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753691 : Nat.Prime 753691 := by norm_num
theorem hc1753691 : (K28Cubic.c1 : ZMod 753691) ≠ 0 := by decide
theorem hpExp753691 : ¬ 753691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753707 : Nat.Prime 753707 := by norm_num
theorem hc1753707 : (K28Cubic.c1 : ZMod 753707) ≠ 0 := by decide
theorem hpExp753707 : ¬ 753707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753719 : Nat.Prime 753719 := by norm_num
theorem hc1753719 : (K28Cubic.c1 : ZMod 753719) ≠ 0 := by decide
theorem hpExp753719 : ¬ 753719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753721 : Nat.Prime 753721 := by norm_num
theorem hc1753721 : (K28Cubic.c1 : ZMod 753721) ≠ 0 := by decide
theorem hpExp753721 : ¬ 753721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753737 : Nat.Prime 753737 := by norm_num
theorem hc1753737 : (K28Cubic.c1 : ZMod 753737) ≠ 0 := by decide
theorem hpExp753737 : ¬ 753737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753751 : Nat.Prime 753751 := by norm_num
theorem hc1753751 : (K28Cubic.c1 : ZMod 753751) ≠ 0 := by decide
theorem hpExp753751 : ¬ 753751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753799 : Nat.Prime 753799 := by norm_num
theorem hc1753799 : (K28Cubic.c1 : ZMod 753799) ≠ 0 := by decide
theorem hpExp753799 : ¬ 753799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753803 : Nat.Prime 753803 := by norm_num
theorem hc1753803 : (K28Cubic.c1 : ZMod 753803) ≠ 0 := by decide
theorem hpExp753803 : ¬ 753803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753811 : Nat.Prime 753811 := by norm_num
theorem hc1753811 : (K28Cubic.c1 : ZMod 753811) ≠ 0 := by decide
theorem hpExp753811 : ¬ 753811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753839 : Nat.Prime 753839 := by norm_num
theorem hc1753839 : (K28Cubic.c1 : ZMod 753839) ≠ 0 := by decide
theorem hpExp753839 : ¬ 753839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753847 : Nat.Prime 753847 := by norm_num
theorem hc1753847 : (K28Cubic.c1 : ZMod 753847) ≠ 0 := by decide
theorem hpExp753847 : ¬ 753847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753859 : Nat.Prime 753859 := by norm_num
theorem hc1753859 : (K28Cubic.c1 : ZMod 753859) ≠ 0 := by decide
theorem hpExp753859 : ¬ 753859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753931 : Nat.Prime 753931 := by norm_num
theorem hc1753931 : (K28Cubic.c1 : ZMod 753931) ≠ 0 := by decide
theorem hpExp753931 : ¬ 753931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753937 : Nat.Prime 753937 := by norm_num
theorem hc1753937 : (K28Cubic.c1 : ZMod 753937) ≠ 0 := by decide
theorem hpExp753937 : ¬ 753937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753941 : Nat.Prime 753941 := by norm_num
theorem hc1753941 : (K28Cubic.c1 : ZMod 753941) ≠ 0 := by decide
theorem hpExp753941 : ¬ 753941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753947 : Nat.Prime 753947 := by norm_num
theorem hc1753947 : (K28Cubic.c1 : ZMod 753947) ≠ 0 := by decide
theorem hpExp753947 : ¬ 753947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp753959 : Nat.Prime 753959 := by norm_num
theorem hc1753959 : (K28Cubic.c1 : ZMod 753959) ≠ 0 := by decide
theorem hpExp753959 : ¬ 753959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 753959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754037 : Nat.Prime 754037 := by norm_num
theorem hc1754037 : (K28Cubic.c1 : ZMod 754037) ≠ 0 := by decide
theorem hpExp754037 : ¬ 754037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754057 : Nat.Prime 754057 := by norm_num
theorem hc1754057 : (K28Cubic.c1 : ZMod 754057) ≠ 0 := by decide
theorem hpExp754057 : ¬ 754057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754073 : Nat.Prime 754073 := by norm_num
theorem hc1754073 : (K28Cubic.c1 : ZMod 754073) ≠ 0 := by decide
theorem hpExp754073 : ¬ 754073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754081 : Nat.Prime 754081 := by norm_num
theorem hc1754081 : (K28Cubic.c1 : ZMod 754081) ≠ 0 := by decide
theorem hpExp754081 : ¬ 754081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754093 : Nat.Prime 754093 := by norm_num
theorem hc1754093 : (K28Cubic.c1 : ZMod 754093) ≠ 0 := by decide
theorem hpExp754093 : ¬ 754093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754099 : Nat.Prime 754099 := by norm_num
theorem hc1754099 : (K28Cubic.c1 : ZMod 754099) ≠ 0 := by decide
theorem hpExp754099 : ¬ 754099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754111 : Nat.Prime 754111 := by norm_num
theorem hc1754111 : (K28Cubic.c1 : ZMod 754111) ≠ 0 := by decide
theorem hpExp754111 : ¬ 754111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754121 : Nat.Prime 754121 := by norm_num
theorem hc1754121 : (K28Cubic.c1 : ZMod 754121) ≠ 0 := by decide
theorem hpExp754121 : ¬ 754121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754123 : Nat.Prime 754123 := by norm_num
theorem hc1754123 : (K28Cubic.c1 : ZMod 754123) ≠ 0 := by decide
theorem hpExp754123 : ¬ 754123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754133 : Nat.Prime 754133 := by norm_num
theorem hc1754133 : (K28Cubic.c1 : ZMod 754133) ≠ 0 := by decide
theorem hpExp754133 : ¬ 754133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754181 : Nat.Prime 754181 := by norm_num
theorem hc1754181 : (K28Cubic.c1 : ZMod 754181) ≠ 0 := by decide
theorem hpExp754181 : ¬ 754181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754211 : Nat.Prime 754211 := by norm_num
theorem hc1754211 : (K28Cubic.c1 : ZMod 754211) ≠ 0 := by decide
theorem hpExp754211 : ¬ 754211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754223 : Nat.Prime 754223 := by norm_num
theorem hc1754223 : (K28Cubic.c1 : ZMod 754223) ≠ 0 := by decide
theorem hpExp754223 : ¬ 754223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754241 : Nat.Prime 754241 := by norm_num
theorem hc1754241 : (K28Cubic.c1 : ZMod 754241) ≠ 0 := by decide
theorem hpExp754241 : ¬ 754241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754267 : Nat.Prime 754267 := by norm_num
theorem hc1754267 : (K28Cubic.c1 : ZMod 754267) ≠ 0 := by decide
theorem hpExp754267 : ¬ 754267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754289 : Nat.Prime 754289 := by norm_num
theorem hc1754289 : (K28Cubic.c1 : ZMod 754289) ≠ 0 := by decide
theorem hpExp754289 : ¬ 754289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754297 : Nat.Prime 754297 := by norm_num
theorem hc1754297 : (K28Cubic.c1 : ZMod 754297) ≠ 0 := by decide
theorem hpExp754297 : ¬ 754297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754301 : Nat.Prime 754301 := by norm_num
theorem hc1754301 : (K28Cubic.c1 : ZMod 754301) ≠ 0 := by decide
theorem hpExp754301 : ¬ 754301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754333 : Nat.Prime 754333 := by norm_num
theorem hc1754333 : (K28Cubic.c1 : ZMod 754333) ≠ 0 := by decide
theorem hpExp754333 : ¬ 754333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754337 : Nat.Prime 754337 := by norm_num
theorem hc1754337 : (K28Cubic.c1 : ZMod 754337) ≠ 0 := by decide
theorem hpExp754337 : ¬ 754337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754343 : Nat.Prime 754343 := by norm_num
theorem hc1754343 : (K28Cubic.c1 : ZMod 754343) ≠ 0 := by decide
theorem hpExp754343 : ¬ 754343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754373 : Nat.Prime 754373 := by norm_num
theorem hc1754373 : (K28Cubic.c1 : ZMod 754373) ≠ 0 := by decide
theorem hpExp754373 : ¬ 754373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754379 : Nat.Prime 754379 := by norm_num
theorem hc1754379 : (K28Cubic.c1 : ZMod 754379) ≠ 0 := by decide
theorem hpExp754379 : ¬ 754379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754381 : Nat.Prime 754381 := by norm_num
theorem hc1754381 : (K28Cubic.c1 : ZMod 754381) ≠ 0 := by decide
theorem hpExp754381 : ¬ 754381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754399 : Nat.Prime 754399 := by norm_num
theorem hc1754399 : (K28Cubic.c1 : ZMod 754399) ≠ 0 := by decide
theorem hpExp754399 : ¬ 754399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754417 : Nat.Prime 754417 := by norm_num
theorem hc1754417 : (K28Cubic.c1 : ZMod 754417) ≠ 0 := by decide
theorem hpExp754417 : ¬ 754417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754421 : Nat.Prime 754421 := by norm_num
theorem hc1754421 : (K28Cubic.c1 : ZMod 754421) ≠ 0 := by decide
theorem hpExp754421 : ¬ 754421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754463 : Nat.Prime 754463 := by norm_num
theorem hc1754463 : (K28Cubic.c1 : ZMod 754463) ≠ 0 := by decide
theorem hpExp754463 : ¬ 754463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754483 : Nat.Prime 754483 := by norm_num
theorem hc1754483 : (K28Cubic.c1 : ZMod 754483) ≠ 0 := by decide
theorem hpExp754483 : ¬ 754483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754513 : Nat.Prime 754513 := by norm_num
theorem hc1754513 : (K28Cubic.c1 : ZMod 754513) ≠ 0 := by decide
theorem hpExp754513 : ¬ 754513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754577 : Nat.Prime 754577 := by norm_num
theorem hc1754577 : (K28Cubic.c1 : ZMod 754577) ≠ 0 := by decide
theorem hpExp754577 : ¬ 754577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754583 : Nat.Prime 754583 := by norm_num
theorem hc1754583 : (K28Cubic.c1 : ZMod 754583) ≠ 0 := by decide
theorem hpExp754583 : ¬ 754583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754597 : Nat.Prime 754597 := by norm_num
theorem hc1754597 : (K28Cubic.c1 : ZMod 754597) ≠ 0 := by decide
theorem hpExp754597 : ¬ 754597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754627 : Nat.Prime 754627 := by norm_num
theorem hc1754627 : (K28Cubic.c1 : ZMod 754627) ≠ 0 := by decide
theorem hpExp754627 : ¬ 754627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754651 : Nat.Prime 754651 := by norm_num
theorem hc1754651 : (K28Cubic.c1 : ZMod 754651) ≠ 0 := by decide
theorem hpExp754651 : ¬ 754651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754703 : Nat.Prime 754703 := by norm_num
theorem hc1754703 : (K28Cubic.c1 : ZMod 754703) ≠ 0 := by decide
theorem hpExp754703 : ¬ 754703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754717 : Nat.Prime 754717 := by norm_num
theorem hc1754717 : (K28Cubic.c1 : ZMod 754717) ≠ 0 := by decide
theorem hpExp754717 : ¬ 754717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754739 : Nat.Prime 754739 := by norm_num
theorem hc1754739 : (K28Cubic.c1 : ZMod 754739) ≠ 0 := by decide
theorem hpExp754739 : ¬ 754739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754751 : Nat.Prime 754751 := by norm_num
theorem hc1754751 : (K28Cubic.c1 : ZMod 754751) ≠ 0 := by decide
theorem hpExp754751 : ¬ 754751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754781 : Nat.Prime 754781 := by norm_num
theorem hc1754781 : (K28Cubic.c1 : ZMod 754781) ≠ 0 := by decide
theorem hpExp754781 : ¬ 754781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754877 : Nat.Prime 754877 := by norm_num
theorem hc1754877 : (K28Cubic.c1 : ZMod 754877) ≠ 0 := by decide
theorem hpExp754877 : ¬ 754877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754891 : Nat.Prime 754891 := by norm_num
theorem hc1754891 : (K28Cubic.c1 : ZMod 754891) ≠ 0 := by decide
theorem hpExp754891 : ¬ 754891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754903 : Nat.Prime 754903 := by norm_num
theorem hc1754903 : (K28Cubic.c1 : ZMod 754903) ≠ 0 := by decide
theorem hpExp754903 : ¬ 754903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754907 : Nat.Prime 754907 := by norm_num
theorem hc1754907 : (K28Cubic.c1 : ZMod 754907) ≠ 0 := by decide
theorem hpExp754907 : ¬ 754907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754921 : Nat.Prime 754921 := by norm_num
theorem hc1754921 : (K28Cubic.c1 : ZMod 754921) ≠ 0 := by decide
theorem hpExp754921 : ¬ 754921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754931 : Nat.Prime 754931 := by norm_num
theorem hc1754931 : (K28Cubic.c1 : ZMod 754931) ≠ 0 := by decide
theorem hpExp754931 : ¬ 754931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754937 : Nat.Prime 754937 := by norm_num
theorem hc1754937 : (K28Cubic.c1 : ZMod 754937) ≠ 0 := by decide
theorem hpExp754937 : ¬ 754937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754939 : Nat.Prime 754939 := by norm_num
theorem hc1754939 : (K28Cubic.c1 : ZMod 754939) ≠ 0 := by decide
theorem hpExp754939 : ¬ 754939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754967 : Nat.Prime 754967 := by norm_num
theorem hc1754967 : (K28Cubic.c1 : ZMod 754967) ≠ 0 := by decide
theorem hpExp754967 : ¬ 754967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754973 : Nat.Prime 754973 := by norm_num
theorem hc1754973 : (K28Cubic.c1 : ZMod 754973) ≠ 0 := by decide
theorem hpExp754973 : ¬ 754973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754979 : Nat.Prime 754979 := by norm_num
theorem hc1754979 : (K28Cubic.c1 : ZMod 754979) ≠ 0 := by decide
theorem hpExp754979 : ¬ 754979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp754991 : Nat.Prime 754991 := by norm_num
theorem hc1754991 : (K28Cubic.c1 : ZMod 754991) ≠ 0 := by decide
theorem hpExp754991 : ¬ 754991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 754991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755009 : Nat.Prime 755009 := by norm_num
theorem hc1755009 : (K28Cubic.c1 : ZMod 755009) ≠ 0 := by decide
theorem hpExp755009 : ¬ 755009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755033 : Nat.Prime 755033 := by norm_num
theorem hc1755033 : (K28Cubic.c1 : ZMod 755033) ≠ 0 := by decide
theorem hpExp755033 : ¬ 755033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755057 : Nat.Prime 755057 := by norm_num
theorem hc1755057 : (K28Cubic.c1 : ZMod 755057) ≠ 0 := by decide
theorem hpExp755057 : ¬ 755057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755077 : Nat.Prime 755077 := by norm_num
theorem hc1755077 : (K28Cubic.c1 : ZMod 755077) ≠ 0 := by decide
theorem hpExp755077 : ¬ 755077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755081 : Nat.Prime 755081 := by norm_num
theorem hc1755081 : (K28Cubic.c1 : ZMod 755081) ≠ 0 := by decide
theorem hpExp755081 : ¬ 755081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755087 : Nat.Prime 755087 := by norm_num
theorem hc1755087 : (K28Cubic.c1 : ZMod 755087) ≠ 0 := by decide
theorem hpExp755087 : ¬ 755087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755171 : Nat.Prime 755171 := by norm_num
theorem hc1755171 : (K28Cubic.c1 : ZMod 755171) ≠ 0 := by decide
theorem hpExp755171 : ¬ 755171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755203 : Nat.Prime 755203 := by norm_num
theorem hc1755203 : (K28Cubic.c1 : ZMod 755203) ≠ 0 := by decide
theorem hpExp755203 : ¬ 755203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755239 : Nat.Prime 755239 := by norm_num
theorem hc1755239 : (K28Cubic.c1 : ZMod 755239) ≠ 0 := by decide
theorem hpExp755239 : ¬ 755239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755257 : Nat.Prime 755257 := by norm_num
theorem hc1755257 : (K28Cubic.c1 : ZMod 755257) ≠ 0 := by decide
theorem hpExp755257 : ¬ 755257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755267 : Nat.Prime 755267 := by norm_num
theorem hc1755267 : (K28Cubic.c1 : ZMod 755267) ≠ 0 := by decide
theorem hpExp755267 : ¬ 755267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755273 : Nat.Prime 755273 := by norm_num
theorem hc1755273 : (K28Cubic.c1 : ZMod 755273) ≠ 0 := by decide
theorem hpExp755273 : ¬ 755273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755309 : Nat.Prime 755309 := by norm_num
theorem hc1755309 : (K28Cubic.c1 : ZMod 755309) ≠ 0 := by decide
theorem hpExp755309 : ¬ 755309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755311 : Nat.Prime 755311 := by norm_num
theorem hc1755311 : (K28Cubic.c1 : ZMod 755311) ≠ 0 := by decide
theorem hpExp755311 : ¬ 755311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755317 : Nat.Prime 755317 := by norm_num
theorem hc1755317 : (K28Cubic.c1 : ZMod 755317) ≠ 0 := by decide
theorem hpExp755317 : ¬ 755317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755329 : Nat.Prime 755329 := by norm_num
theorem hc1755329 : (K28Cubic.c1 : ZMod 755329) ≠ 0 := by decide
theorem hpExp755329 : ¬ 755329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755333 : Nat.Prime 755333 := by norm_num
theorem hc1755333 : (K28Cubic.c1 : ZMod 755333) ≠ 0 := by decide
theorem hpExp755333 : ¬ 755333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755387 : Nat.Prime 755387 := by norm_num
theorem hc1755387 : (K28Cubic.c1 : ZMod 755387) ≠ 0 := by decide
theorem hpExp755387 : ¬ 755387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755393 : Nat.Prime 755393 := by norm_num
theorem hc1755393 : (K28Cubic.c1 : ZMod 755393) ≠ 0 := by decide
theorem hpExp755393 : ¬ 755393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755399 : Nat.Prime 755399 := by norm_num
theorem hc1755399 : (K28Cubic.c1 : ZMod 755399) ≠ 0 := by decide
theorem hpExp755399 : ¬ 755399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755401 : Nat.Prime 755401 := by norm_num
theorem hc1755401 : (K28Cubic.c1 : ZMod 755401) ≠ 0 := by decide
theorem hpExp755401 : ¬ 755401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755413 : Nat.Prime 755413 := by norm_num
theorem hc1755413 : (K28Cubic.c1 : ZMod 755413) ≠ 0 := by decide
theorem hpExp755413 : ¬ 755413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755437 : Nat.Prime 755437 := by norm_num
theorem hc1755437 : (K28Cubic.c1 : ZMod 755437) ≠ 0 := by decide
theorem hpExp755437 : ¬ 755437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755441 : Nat.Prime 755441 := by norm_num
theorem hc1755441 : (K28Cubic.c1 : ZMod 755441) ≠ 0 := by decide
theorem hpExp755441 : ¬ 755441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755473 : Nat.Prime 755473 := by norm_num
theorem hc1755473 : (K28Cubic.c1 : ZMod 755473) ≠ 0 := by decide
theorem hpExp755473 : ¬ 755473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755539 : Nat.Prime 755539 := by norm_num
theorem hc1755539 : (K28Cubic.c1 : ZMod 755539) ≠ 0 := by decide
theorem hpExp755539 : ¬ 755539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755551 : Nat.Prime 755551 := by norm_num
theorem hc1755551 : (K28Cubic.c1 : ZMod 755551) ≠ 0 := by decide
theorem hpExp755551 : ¬ 755551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755561 : Nat.Prime 755561 := by norm_num
theorem hc1755561 : (K28Cubic.c1 : ZMod 755561) ≠ 0 := by decide
theorem hpExp755561 : ¬ 755561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755593 : Nat.Prime 755593 := by norm_num
theorem hc1755593 : (K28Cubic.c1 : ZMod 755593) ≠ 0 := by decide
theorem hpExp755593 : ¬ 755593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755717 : Nat.Prime 755717 := by norm_num
theorem hc1755717 : (K28Cubic.c1 : ZMod 755717) ≠ 0 := by decide
theorem hpExp755717 : ¬ 755717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755737 : Nat.Prime 755737 := by norm_num
theorem hc1755737 : (K28Cubic.c1 : ZMod 755737) ≠ 0 := by decide
theorem hpExp755737 : ¬ 755737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755759 : Nat.Prime 755759 := by norm_num
theorem hc1755759 : (K28Cubic.c1 : ZMod 755759) ≠ 0 := by decide
theorem hpExp755759 : ¬ 755759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755767 : Nat.Prime 755767 := by norm_num
theorem hc1755767 : (K28Cubic.c1 : ZMod 755767) ≠ 0 := by decide
theorem hpExp755767 : ¬ 755767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755771 : Nat.Prime 755771 := by norm_num
theorem hc1755771 : (K28Cubic.c1 : ZMod 755771) ≠ 0 := by decide
theorem hpExp755771 : ¬ 755771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755789 : Nat.Prime 755789 := by norm_num
theorem hc1755789 : (K28Cubic.c1 : ZMod 755789) ≠ 0 := by decide
theorem hpExp755789 : ¬ 755789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755813 : Nat.Prime 755813 := by norm_num
theorem hc1755813 : (K28Cubic.c1 : ZMod 755813) ≠ 0 := by decide
theorem hpExp755813 : ¬ 755813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755869 : Nat.Prime 755869 := by norm_num
theorem hc1755869 : (K28Cubic.c1 : ZMod 755869) ≠ 0 := by decide
theorem hpExp755869 : ¬ 755869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755879 : Nat.Prime 755879 := by norm_num
theorem hc1755879 : (K28Cubic.c1 : ZMod 755879) ≠ 0 := by decide
theorem hpExp755879 : ¬ 755879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755899 : Nat.Prime 755899 := by norm_num
theorem hc1755899 : (K28Cubic.c1 : ZMod 755899) ≠ 0 := by decide
theorem hpExp755899 : ¬ 755899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block60160

/-- Raw-root certificates 60160 through 60415; original columns are stored explicitly. -/
def cert60160 : Fin 256 → RootCert := ![
  { original := ⟨60177, by norm_num⟩, p := 752489, hp := Block60160.hp752489, r := 73591, t := 714371, hrt := by decide, hc1 := Block60160.hc1752489, hpExp := Block60160.hpExp752489, ht := by decide },
  { original := ⟨60178, by norm_num⟩, p := 752513, hp := Block60160.hp752513, r := 673074, t := 182768, hrt := by decide, hc1 := Block60160.hc1752513, hpExp := Block60160.hpExp752513, ht := by decide },
  { original := ⟨60179, by norm_num⟩, p := 752519, hp := Block60160.hp752519, r := 147599, t := 16271, hrt := by decide, hc1 := Block60160.hc1752519, hpExp := Block60160.hpExp752519, ht := by decide },
  { original := ⟨60180, by norm_num⟩, p := 752527, hp := Block60160.hp752527, r := 431892, t := 178746, hrt := by decide, hc1 := Block60160.hc1752527, hpExp := Block60160.hpExp752527, ht := by decide },
  { original := ⟨60181, by norm_num⟩, p := 752581, hp := Block60160.hp752581, r := 559951, t := 135280, hrt := by decide, hc1 := Block60160.hc1752581, hpExp := Block60160.hpExp752581, ht := by decide },
  { original := ⟨60182, by norm_num⟩, p := 752593, hp := Block60160.hp752593, r := 525306, t := 628182, hrt := by decide, hc1 := Block60160.hc1752593, hpExp := Block60160.hpExp752593, ht := by decide },
  { original := ⟨60183, by norm_num⟩, p := 752627, hp := Block60160.hp752627, r := 689697, t := 648212, hrt := by decide, hc1 := Block60160.hc1752627, hpExp := Block60160.hpExp752627, ht := by decide },
  { original := ⟨60184, by norm_num⟩, p := 752639, hp := Block60160.hp752639, r := 48084, t := 464631, hrt := by decide, hc1 := Block60160.hc1752639, hpExp := Block60160.hpExp752639, ht := by decide },
  { original := ⟨60185, by norm_num⟩, p := 752639, hp := Block60160.hp752639, r := 273783, t := 191061, hrt := by decide, hc1 := Block60160.hc1752639, hpExp := Block60160.hpExp752639, ht := by decide },
  { original := ⟨60186, by norm_num⟩, p := 752639, hp := Block60160.hp752639, r := 581223, t := 96947, hrt := by decide, hc1 := Block60160.hc1752639, hpExp := Block60160.hpExp752639, ht := by decide },
  { original := ⟨60187, by norm_num⟩, p := 752651, hp := Block60160.hp752651, r := 171604, t := 502004, hrt := by decide, hc1 := Block60160.hc1752651, hpExp := Block60160.hpExp752651, ht := by decide },
  { original := ⟨60188, by norm_num⟩, p := 752651, hp := Block60160.hp752651, r := 436123, t := 444332, hrt := by decide, hc1 := Block60160.hc1752651, hpExp := Block60160.hpExp752651, ht := by decide },
  { original := ⟨60189, by norm_num⟩, p := 752651, hp := Block60160.hp752651, r := 620004, t := 558966, hrt := by decide, hc1 := Block60160.hc1752651, hpExp := Block60160.hpExp752651, ht := by decide },
  { original := ⟨60190, by norm_num⟩, p := 752681, hp := Block60160.hp752681, r := 123489, t := 115910, hrt := by decide, hc1 := Block60160.hc1752681, hpExp := Block60160.hpExp752681, ht := by decide },
  { original := ⟨60191, by norm_num⟩, p := 752699, hp := Block60160.hp752699, r := 641425, t := 435126, hrt := by decide, hc1 := Block60160.hc1752699, hpExp := Block60160.hpExp752699, ht := by decide },
  { original := ⟨60192, by norm_num⟩, p := 752701, hp := Block60160.hp752701, r := 18519, t := 724583, hrt := by decide, hc1 := Block60160.hc1752701, hpExp := Block60160.hpExp752701, ht := by decide },
  { original := ⟨60193, by norm_num⟩, p := 752701, hp := Block60160.hp752701, r := 439275, t := 743160, hrt := by decide, hc1 := Block60160.hc1752701, hpExp := Block60160.hpExp752701, ht := by decide },
  { original := ⟨60194, by norm_num⟩, p := 752701, hp := Block60160.hp752701, r := 542051, t := 37659, hrt := by decide, hc1 := Block60160.hc1752701, hpExp := Block60160.hpExp752701, ht := by decide },
  { original := ⟨60195, by norm_num⟩, p := 752707, hp := Block60160.hp752707, r := 184022, t := 613912, hrt := by decide, hc1 := Block60160.hc1752707, hpExp := Block60160.hpExp752707, ht := by decide },
  { original := ⟨60196, by norm_num⟩, p := 752707, hp := Block60160.hp752707, r := 355091, t := 543447, hrt := by decide, hc1 := Block60160.hc1752707, hpExp := Block60160.hpExp752707, ht := by decide },
  { original := ⟨60197, by norm_num⟩, p := 752707, hp := Block60160.hp752707, r := 508998, t := 348055, hrt := by decide, hc1 := Block60160.hc1752707, hpExp := Block60160.hpExp752707, ht := by decide },
  { original := ⟨60198, by norm_num⟩, p := 752747, hp := Block60160.hp752747, r := 320773, t := 259995, hrt := by decide, hc1 := Block60160.hc1752747, hpExp := Block60160.hpExp752747, ht := by decide },
  { original := ⟨60199, by norm_num⟩, p := 752789, hp := Block60160.hp752789, r := 734134, t := 254311, hrt := by decide, hc1 := Block60160.hc1752789, hpExp := Block60160.hpExp752789, ht := by decide },
  { original := ⟨60200, by norm_num⟩, p := 752803, hp := Block60160.hp752803, r := 272874, t := 574588, hrt := by decide, hc1 := Block60160.hc1752803, hpExp := Block60160.hpExp752803, ht := by decide },
  { original := ⟨60201, by norm_num⟩, p := 752809, hp := Block60160.hp752809, r := 492883, t := 700597, hrt := by decide, hc1 := Block60160.hc1752809, hpExp := Block60160.hpExp752809, ht := by decide },
  { original := ⟨60202, by norm_num⟩, p := 752809, hp := Block60160.hp752809, r := 575570, t := 62914, hrt := by decide, hc1 := Block60160.hc1752809, hpExp := Block60160.hpExp752809, ht := by decide },
  { original := ⟨60203, by norm_num⟩, p := 752809, hp := Block60160.hp752809, r := 729133, t := 742107, hrt := by decide, hc1 := Block60160.hc1752809, hpExp := Block60160.hpExp752809, ht := by decide },
  { original := ⟨60204, by norm_num⟩, p := 752819, hp := Block60160.hp752819, r := 170523, t := 102808, hrt := by decide, hc1 := Block60160.hc1752819, hpExp := Block60160.hpExp752819, ht := by decide },
  { original := ⟨60205, by norm_num⟩, p := 752821, hp := Block60160.hp752821, r := 54799, t := 46349, hrt := by decide, hc1 := Block60160.hc1752821, hpExp := Block60160.hpExp752821, ht := by decide },
  { original := ⟨60206, by norm_num⟩, p := 752821, hp := Block60160.hp752821, r := 494276, t := 420353, hrt := by decide, hc1 := Block60160.hc1752821, hpExp := Block60160.hpExp752821, ht := by decide },
  { original := ⟨60207, by norm_num⟩, p := 752821, hp := Block60160.hp752821, r := 733984, t := 286119, hrt := by decide, hc1 := Block60160.hc1752821, hpExp := Block60160.hpExp752821, ht := by decide },
  { original := ⟨60208, by norm_num⟩, p := 752831, hp := Block60160.hp752831, r := 308180, t := 289303, hrt := by decide, hc1 := Block60160.hc1752831, hpExp := Block60160.hpExp752831, ht := by decide },
  { original := ⟨60209, by norm_num⟩, p := 752833, hp := Block60160.hp752833, r := 127613, t := 350884, hrt := by decide, hc1 := Block60160.hc1752833, hpExp := Block60160.hpExp752833, ht := by decide },
  { original := ⟨60210, by norm_num⟩, p := 752861, hp := Block60160.hp752861, r := 390522, t := 495968, hrt := by decide, hc1 := Block60160.hc1752861, hpExp := Block60160.hpExp752861, ht := by decide },
  { original := ⟨60211, by norm_num⟩, p := 752867, hp := Block60160.hp752867, r := 612368, t := 250235, hrt := by decide, hc1 := Block60160.hc1752867, hpExp := Block60160.hpExp752867, ht := by decide },
  { original := ⟨60212, by norm_num⟩, p := 752911, hp := Block60160.hp752911, r := 90368, t := 97434, hrt := by decide, hc1 := Block60160.hc1752911, hpExp := Block60160.hpExp752911, ht := by decide },
  { original := ⟨60213, by norm_num⟩, p := 752929, hp := Block60160.hp752929, r := 358938, t := 406496, hrt := by decide, hc1 := Block60160.hc1752929, hpExp := Block60160.hpExp752929, ht := by decide },
  { original := ⟨60214, by norm_num⟩, p := 752977, hp := Block60160.hp752977, r := 82, t := 266757, hrt := by decide, hc1 := Block60160.hc1752977, hpExp := Block60160.hpExp752977, ht := by decide },
  { original := ⟨60215, by norm_num⟩, p := 752977, hp := Block60160.hp752977, r := 152348, t := 141365, hrt := by decide, hc1 := Block60160.hc1752977, hpExp := Block60160.hpExp752977, ht := by decide },
  { original := ⟨60216, by norm_num⟩, p := 752977, hp := Block60160.hp752977, r := 606364, t := 344855, hrt := by decide, hc1 := Block60160.hc1752977, hpExp := Block60160.hpExp752977, ht := by decide },
  { original := ⟨60217, by norm_num⟩, p := 752993, hp := Block60160.hp752993, r := 306402, t := 151225, hrt := by decide, hc1 := Block60160.hc1752993, hpExp := Block60160.hpExp752993, ht := by decide },
  { original := ⟨60218, by norm_num⟩, p := 753001, hp := Block60160.hp753001, r := 320673, t := 666181, hrt := by decide, hc1 := Block60160.hc1753001, hpExp := Block60160.hpExp753001, ht := by decide },
  { original := ⟨60219, by norm_num⟩, p := 753007, hp := Block60160.hp753007, r := 400782, t := 109011, hrt := by decide, hc1 := Block60160.hc1753007, hpExp := Block60160.hpExp753007, ht := by decide },
  { original := ⟨60220, by norm_num⟩, p := 753019, hp := Block60160.hp753019, r := 662995, t := 78455, hrt := by decide, hc1 := Block60160.hc1753019, hpExp := Block60160.hpExp753019, ht := by decide },
  { original := ⟨60221, by norm_num⟩, p := 753023, hp := Block60160.hp753023, r := 700864, t := 138359, hrt := by decide, hc1 := Block60160.hc1753023, hpExp := Block60160.hpExp753023, ht := by decide },
  { original := ⟨60222, by norm_num⟩, p := 753031, hp := Block60160.hp753031, r := 703711, t := 741813, hrt := by decide, hc1 := Block60160.hc1753031, hpExp := Block60160.hpExp753031, ht := by decide },
  { original := ⟨60223, by norm_num⟩, p := 753079, hp := Block60160.hp753079, r := 697827, t := 520611, hrt := by decide, hc1 := Block60160.hc1753079, hpExp := Block60160.hpExp753079, ht := by decide },
  { original := ⟨60224, by norm_num⟩, p := 753091, hp := Block60160.hp753091, r := 153721, t := 112968, hrt := by decide, hc1 := Block60160.hc1753091, hpExp := Block60160.hpExp753091, ht := by decide },
  { original := ⟨60225, by norm_num⟩, p := 753127, hp := Block60160.hp753127, r := 732999, t := 187947, hrt := by decide, hc1 := Block60160.hc1753127, hpExp := Block60160.hpExp753127, ht := by decide },
  { original := ⟨60226, by norm_num⟩, p := 753139, hp := Block60160.hp753139, r := 581086, t := 597010, hrt := by decide, hc1 := Block60160.hc1753139, hpExp := Block60160.hpExp753139, ht := by decide },
  { original := ⟨60227, by norm_num⟩, p := 753161, hp := Block60160.hp753161, r := 85094, t := 137461, hrt := by decide, hc1 := Block60160.hc1753161, hpExp := Block60160.hpExp753161, ht := by decide },
  { original := ⟨60228, by norm_num⟩, p := 753161, hp := Block60160.hp753161, r := 177100, t := 599353, hrt := by decide, hc1 := Block60160.hc1753161, hpExp := Block60160.hpExp753161, ht := by decide },
  { original := ⟨60229, by norm_num⟩, p := 753161, hp := Block60160.hp753161, r := 377827, t := 16347, hrt := by decide, hc1 := Block60160.hc1753161, hpExp := Block60160.hpExp753161, ht := by decide },
  { original := ⟨60230, by norm_num⟩, p := 753197, hp := Block60160.hp753197, r := 561759, t := 649203, hrt := by decide, hc1 := Block60160.hc1753197, hpExp := Block60160.hpExp753197, ht := by decide },
  { original := ⟨60231, by norm_num⟩, p := 753229, hp := Block60160.hp753229, r := 735277, t := 202847, hrt := by decide, hc1 := Block60160.hc1753229, hpExp := Block60160.hpExp753229, ht := by decide },
  { original := ⟨60232, by norm_num⟩, p := 753257, hp := Block60160.hp753257, r := 323053, t := 674354, hrt := by decide, hc1 := Block60160.hc1753257, hpExp := Block60160.hpExp753257, ht := by decide },
  { original := ⟨60233, by norm_num⟩, p := 753257, hp := Block60160.hp753257, r := 420879, t := 572722, hrt := by decide, hc1 := Block60160.hc1753257, hpExp := Block60160.hpExp753257, ht := by decide },
  { original := ⟨60234, by norm_num⟩, p := 753257, hp := Block60160.hp753257, r := 662130, t := 259438, hrt := by decide, hc1 := Block60160.hc1753257, hpExp := Block60160.hpExp753257, ht := by decide },
  { original := ⟨60235, by norm_num⟩, p := 753329, hp := Block60160.hp753329, r := 747640, t := 639202, hrt := by decide, hc1 := Block60160.hc1753329, hpExp := Block60160.hpExp753329, ht := by decide },
  { original := ⟨60236, by norm_num⟩, p := 753341, hp := Block60160.hp753341, r := 606265, t := 293999, hrt := by decide, hc1 := Block60160.hc1753341, hpExp := Block60160.hpExp753341, ht := by decide },
  { original := ⟨60237, by norm_num⟩, p := 753353, hp := Block60160.hp753353, r := 232161, t := 474976, hrt := by decide, hc1 := Block60160.hc1753353, hpExp := Block60160.hpExp753353, ht := by decide },
  { original := ⟨60238, by norm_num⟩, p := 753353, hp := Block60160.hp753353, r := 712494, t := 176808, hrt := by decide, hc1 := Block60160.hc1753353, hpExp := Block60160.hpExp753353, ht := by decide },
  { original := ⟨60239, by norm_num⟩, p := 753353, hp := Block60160.hp753353, r := 713325, t := 101569, hrt := by decide, hc1 := Block60160.hc1753353, hpExp := Block60160.hpExp753353, ht := by decide },
  { original := ⟨60240, by norm_num⟩, p := 753367, hp := Block60160.hp753367, r := 496380, t := 151705, hrt := by decide, hc1 := Block60160.hc1753367, hpExp := Block60160.hpExp753367, ht := by decide },
  { original := ⟨60241, by norm_num⟩, p := 753367, hp := Block60160.hp753367, r := 535066, t := 653852, hrt := by decide, hc1 := Block60160.hc1753367, hpExp := Block60160.hpExp753367, ht := by decide },
  { original := ⟨60242, by norm_num⟩, p := 753367, hp := Block60160.hp753367, r := 618553, t := 701177, hrt := by decide, hc1 := Block60160.hc1753367, hpExp := Block60160.hpExp753367, ht := by decide },
  { original := ⟨60243, by norm_num⟩, p := 753373, hp := Block60160.hp753373, r := 446853, t := 549930, hrt := by decide, hc1 := Block60160.hc1753373, hpExp := Block60160.hpExp753373, ht := by decide },
  { original := ⟨60244, by norm_num⟩, p := 753409, hp := Block60160.hp753409, r := 233510, t := 292382, hrt := by decide, hc1 := Block60160.hc1753409, hpExp := Block60160.hpExp753409, ht := by decide },
  { original := ⟨60245, by norm_num⟩, p := 753421, hp := Block60160.hp753421, r := 586919, t := 621649, hrt := by decide, hc1 := Block60160.hc1753421, hpExp := Block60160.hpExp753421, ht := by decide },
  { original := ⟨60246, by norm_num⟩, p := 753437, hp := Block60160.hp753437, r := 204795, t := 277702, hrt := by decide, hc1 := Block60160.hc1753437, hpExp := Block60160.hpExp753437, ht := by decide },
  { original := ⟨60247, by norm_num⟩, p := 753437, hp := Block60160.hp753437, r := 305107, t := 723678, hrt := by decide, hc1 := Block60160.hc1753437, hpExp := Block60160.hpExp753437, ht := by decide },
  { original := ⟨60248, by norm_num⟩, p := 753437, hp := Block60160.hp753437, r := 523337, t := 505494, hrt := by decide, hc1 := Block60160.hc1753437, hpExp := Block60160.hpExp753437, ht := by decide },
  { original := ⟨60249, by norm_num⟩, p := 753461, hp := Block60160.hp753461, r := 9967, t := 154546, hrt := by decide, hc1 := Block60160.hc1753461, hpExp := Block60160.hpExp753461, ht := by decide },
  { original := ⟨60250, by norm_num⟩, p := 753461, hp := Block60160.hp753461, r := 233609, t := 100649, hrt := by decide, hc1 := Block60160.hc1753461, hpExp := Block60160.hpExp753461, ht := by decide },
  { original := ⟨60251, by norm_num⟩, p := 753461, hp := Block60160.hp753461, r := 317871, t := 498266, hrt := by decide, hc1 := Block60160.hc1753461, hpExp := Block60160.hpExp753461, ht := by decide },
  { original := ⟨60252, by norm_num⟩, p := 753463, hp := Block60160.hp753463, r := 541551, t := 385076, hrt := by decide, hc1 := Block60160.hc1753463, hpExp := Block60160.hpExp753463, ht := by decide },
  { original := ⟨60253, by norm_num⟩, p := 753497, hp := Block60160.hp753497, r := 301183, t := 33892, hrt := by decide, hc1 := Block60160.hc1753497, hpExp := Block60160.hpExp753497, ht := by decide },
  { original := ⟨60254, by norm_num⟩, p := 753497, hp := Block60160.hp753497, r := 349020, t := 680936, hrt := by decide, hc1 := Block60160.hc1753497, hpExp := Block60160.hpExp753497, ht := by decide },
  { original := ⟨60255, by norm_num⟩, p := 753497, hp := Block60160.hp753497, r := 511135, t := 38669, hrt := by decide, hc1 := Block60160.hc1753497, hpExp := Block60160.hpExp753497, ht := by decide },
  { original := ⟨60256, by norm_num⟩, p := 753499, hp := Block60160.hp753499, r := 576672, t := 689762, hrt := by decide, hc1 := Block60160.hc1753499, hpExp := Block60160.hpExp753499, ht := by decide },
  { original := ⟨60257, by norm_num⟩, p := 753527, hp := Block60160.hp753527, r := 356958, t := 356298, hrt := by decide, hc1 := Block60160.hc1753527, hpExp := Block60160.hpExp753527, ht := by decide },
  { original := ⟨60258, by norm_num⟩, p := 753569, hp := Block60160.hp753569, r := 153773, t := 11937, hrt := by decide, hc1 := Block60160.hc1753569, hpExp := Block60160.hpExp753569, ht := by decide },
  { original := ⟨60259, by norm_num⟩, p := 753569, hp := Block60160.hp753569, r := 194510, t := 546800, hrt := by decide, hc1 := Block60160.hc1753569, hpExp := Block60160.hpExp753569, ht := by decide },
  { original := ⟨60260, by norm_num⟩, p := 753569, hp := Block60160.hp753569, r := 296847, t := 194832, hrt := by decide, hc1 := Block60160.hc1753569, hpExp := Block60160.hpExp753569, ht := by decide },
  { original := ⟨60261, by norm_num⟩, p := 753583, hp := Block60160.hp753583, r := 112451, t := 536107, hrt := by decide, hc1 := Block60160.hc1753583, hpExp := Block60160.hpExp753583, ht := by decide },
  { original := ⟨60262, by norm_num⟩, p := 753589, hp := Block60160.hp753589, r := 691123, t := 417538, hrt := by decide, hc1 := Block60160.hc1753589, hpExp := Block60160.hpExp753589, ht := by decide },
  { original := ⟨60263, by norm_num⟩, p := 753611, hp := Block60160.hp753611, r := 727087, t := 81104, hrt := by decide, hc1 := Block60160.hc1753611, hpExp := Block60160.hpExp753611, ht := by decide },
  { original := ⟨60264, by norm_num⟩, p := 753617, hp := Block60160.hp753617, r := 95524, t := 10001, hrt := by decide, hc1 := Block60160.hc1753617, hpExp := Block60160.hpExp753617, ht := by decide },
  { original := ⟨60265, by norm_num⟩, p := 753617, hp := Block60160.hp753617, r := 264046, t := 23152, hrt := by decide, hc1 := Block60160.hc1753617, hpExp := Block60160.hpExp753617, ht := by decide },
  { original := ⟨60266, by norm_num⟩, p := 753617, hp := Block60160.hp753617, r := 492361, t := 720464, hrt := by decide, hc1 := Block60160.hc1753617, hpExp := Block60160.hpExp753617, ht := by decide },
  { original := ⟨60267, by norm_num⟩, p := 753659, hp := Block60160.hp753659, r := 274605, t := 496267, hrt := by decide, hc1 := Block60160.hc1753659, hpExp := Block60160.hpExp753659, ht := by decide },
  { original := ⟨60268, by norm_num⟩, p := 753677, hp := Block60160.hp753677, r := 399675, t := 290369, hrt := by decide, hc1 := Block60160.hc1753677, hpExp := Block60160.hpExp753677, ht := by decide },
  { original := ⟨60269, by norm_num⟩, p := 753679, hp := Block60160.hp753679, r := 312373, t := 210318, hrt := by decide, hc1 := Block60160.hc1753679, hpExp := Block60160.hpExp753679, ht := by decide },
  { original := ⟨60270, by norm_num⟩, p := 753689, hp := Block60160.hp753689, r := 276108, t := 638108, hrt := by decide, hc1 := Block60160.hc1753689, hpExp := Block60160.hpExp753689, ht := by decide },
  { original := ⟨60271, by norm_num⟩, p := 753689, hp := Block60160.hp753689, r := 469728, t := 7046, hrt := by decide, hc1 := Block60160.hc1753689, hpExp := Block60160.hpExp753689, ht := by decide },
  { original := ⟨60272, by norm_num⟩, p := 753689, hp := Block60160.hp753689, r := 498991, t := 108535, hrt := by decide, hc1 := Block60160.hc1753689, hpExp := Block60160.hpExp753689, ht := by decide },
  { original := ⟨60273, by norm_num⟩, p := 753691, hp := Block60160.hp753691, r := 77694, t := 415796, hrt := by decide, hc1 := Block60160.hc1753691, hpExp := Block60160.hpExp753691, ht := by decide },
  { original := ⟨60274, by norm_num⟩, p := 753707, hp := Block60160.hp753707, r := 202229, t := 479071, hrt := by decide, hc1 := Block60160.hc1753707, hpExp := Block60160.hpExp753707, ht := by decide },
  { original := ⟨60275, by norm_num⟩, p := 753707, hp := Block60160.hp753707, r := 520198, t := 359680, hrt := by decide, hc1 := Block60160.hc1753707, hpExp := Block60160.hpExp753707, ht := by decide },
  { original := ⟨60276, by norm_num⟩, p := 753707, hp := Block60160.hp753707, r := 562692, t := 668663, hrt := by decide, hc1 := Block60160.hc1753707, hpExp := Block60160.hpExp753707, ht := by decide },
  { original := ⟨60277, by norm_num⟩, p := 753719, hp := Block60160.hp753719, r := 268755, t := 453741, hrt := by decide, hc1 := Block60160.hc1753719, hpExp := Block60160.hpExp753719, ht := by decide },
  { original := ⟨60278, by norm_num⟩, p := 753719, hp := Block60160.hp753719, r := 356234, t := 693337, hrt := by decide, hc1 := Block60160.hc1753719, hpExp := Block60160.hpExp753719, ht := by decide },
  { original := ⟨60279, by norm_num⟩, p := 753719, hp := Block60160.hp753719, r := 429124, t := 360360, hrt := by decide, hc1 := Block60160.hc1753719, hpExp := Block60160.hpExp753719, ht := by decide },
  { original := ⟨60280, by norm_num⟩, p := 753721, hp := Block60160.hp753721, r := 585039, t := 367114, hrt := by decide, hc1 := Block60160.hc1753721, hpExp := Block60160.hpExp753721, ht := by decide },
  { original := ⟨60281, by norm_num⟩, p := 753737, hp := Block60160.hp753737, r := 453395, t := 431507, hrt := by decide, hc1 := Block60160.hc1753737, hpExp := Block60160.hpExp753737, ht := by decide },
  { original := ⟨60282, by norm_num⟩, p := 753751, hp := Block60160.hp753751, r := 11835, t := 174993, hrt := by decide, hc1 := Block60160.hc1753751, hpExp := Block60160.hpExp753751, ht := by decide },
  { original := ⟨60283, by norm_num⟩, p := 753751, hp := Block60160.hp753751, r := 673838, t := 444166, hrt := by decide, hc1 := Block60160.hc1753751, hpExp := Block60160.hpExp753751, ht := by decide },
  { original := ⟨60284, by norm_num⟩, p := 753751, hp := Block60160.hp753751, r := 750629, t := 134592, hrt := by decide, hc1 := Block60160.hc1753751, hpExp := Block60160.hpExp753751, ht := by decide },
  { original := ⟨60285, by norm_num⟩, p := 753799, hp := Block60160.hp753799, r := 623164, t := 51946, hrt := by decide, hc1 := Block60160.hc1753799, hpExp := Block60160.hpExp753799, ht := by decide },
  { original := ⟨60286, by norm_num⟩, p := 753803, hp := Block60160.hp753803, r := 63515, t := 347132, hrt := by decide, hc1 := Block60160.hc1753803, hpExp := Block60160.hpExp753803, ht := by decide },
  { original := ⟨60287, by norm_num⟩, p := 753803, hp := Block60160.hp753803, r := 615894, t := 122421, hrt := by decide, hc1 := Block60160.hc1753803, hpExp := Block60160.hpExp753803, ht := by decide },
  { original := ⟨60288, by norm_num⟩, p := 753803, hp := Block60160.hp753803, r := 628656, t := 284250, hrt := by decide, hc1 := Block60160.hc1753803, hpExp := Block60160.hpExp753803, ht := by decide },
  { original := ⟨60289, by norm_num⟩, p := 753811, hp := Block60160.hp753811, r := 74089, t := 129758, hrt := by decide, hc1 := Block60160.hc1753811, hpExp := Block60160.hpExp753811, ht := by decide },
  { original := ⟨60290, by norm_num⟩, p := 753839, hp := Block60160.hp753839, r := 104482, t := 627434, hrt := by decide, hc1 := Block60160.hc1753839, hpExp := Block60160.hpExp753839, ht := by decide },
  { original := ⟨60291, by norm_num⟩, p := 753847, hp := Block60160.hp753847, r := 588275, t := 319130, hrt := by decide, hc1 := Block60160.hc1753847, hpExp := Block60160.hpExp753847, ht := by decide },
  { original := ⟨60292, by norm_num⟩, p := 753859, hp := Block60160.hp753859, r := 298779, t := 728744, hrt := by decide, hc1 := Block60160.hc1753859, hpExp := Block60160.hpExp753859, ht := by decide },
  { original := ⟨60293, by norm_num⟩, p := 753931, hp := Block60160.hp753931, r := 414199, t := 70620, hrt := by decide, hc1 := Block60160.hc1753931, hpExp := Block60160.hpExp753931, ht := by decide },
  { original := ⟨60294, by norm_num⟩, p := 753937, hp := Block60160.hp753937, r := 479774, t := 360236, hrt := by decide, hc1 := Block60160.hc1753937, hpExp := Block60160.hpExp753937, ht := by decide },
  { original := ⟨60295, by norm_num⟩, p := 753941, hp := Block60160.hp753941, r := 48380, t := 357338, hrt := by decide, hc1 := Block60160.hc1753941, hpExp := Block60160.hpExp753941, ht := by decide },
  { original := ⟨60296, by norm_num⟩, p := 753941, hp := Block60160.hp753941, r := 66349, t := 369333, hrt := by decide, hc1 := Block60160.hc1753941, hpExp := Block60160.hpExp753941, ht := by decide },
  { original := ⟨60297, by norm_num⟩, p := 753941, hp := Block60160.hp753941, r := 309877, t := 27270, hrt := by decide, hc1 := Block60160.hc1753941, hpExp := Block60160.hpExp753941, ht := by decide },
  { original := ⟨60298, by norm_num⟩, p := 753947, hp := Block60160.hp753947, r := 424126, t := 294070, hrt := by decide, hc1 := Block60160.hc1753947, hpExp := Block60160.hpExp753947, ht := by decide },
  { original := ⟨60299, by norm_num⟩, p := 753959, hp := Block60160.hp753959, r := 365539, t := 327276, hrt := by decide, hc1 := Block60160.hc1753959, hpExp := Block60160.hpExp753959, ht := by decide },
  { original := ⟨60300, by norm_num⟩, p := 753959, hp := Block60160.hp753959, r := 490372, t := 277244, hrt := by decide, hc1 := Block60160.hc1753959, hpExp := Block60160.hpExp753959, ht := by decide },
  { original := ⟨60301, by norm_num⟩, p := 753959, hp := Block60160.hp753959, r := 606071, t := 149439, hrt := by decide, hc1 := Block60160.hc1753959, hpExp := Block60160.hpExp753959, ht := by decide },
  { original := ⟨60302, by norm_num⟩, p := 754037, hp := Block60160.hp754037, r := 334923, t := 115244, hrt := by decide, hc1 := Block60160.hc1754037, hpExp := Block60160.hpExp754037, ht := by decide },
  { original := ⟨60303, by norm_num⟩, p := 754057, hp := Block60160.hp754057, r := 702275, t := 123965, hrt := by decide, hc1 := Block60160.hc1754057, hpExp := Block60160.hpExp754057, ht := by decide },
  { original := ⟨60304, by norm_num⟩, p := 754073, hp := Block60160.hp754073, r := 209958, t := 488856, hrt := by decide, hc1 := Block60160.hc1754073, hpExp := Block60160.hpExp754073, ht := by decide },
  { original := ⟨60305, by norm_num⟩, p := 754073, hp := Block60160.hp754073, r := 527118, t := 36452, hrt := by decide, hc1 := Block60160.hc1754073, hpExp := Block60160.hpExp754073, ht := by decide },
  { original := ⟨60306, by norm_num⟩, p := 754073, hp := Block60160.hp754073, r := 535762, t := 228765, hrt := by decide, hc1 := Block60160.hc1754073, hpExp := Block60160.hpExp754073, ht := by decide },
  { original := ⟨60307, by norm_num⟩, p := 754081, hp := Block60160.hp754081, r := 254199, t := 348767, hrt := by decide, hc1 := Block60160.hc1754081, hpExp := Block60160.hpExp754081, ht := by decide },
  { original := ⟨60308, by norm_num⟩, p := 754093, hp := Block60160.hp754093, r := 442658, t := 222387, hrt := by decide, hc1 := Block60160.hc1754093, hpExp := Block60160.hpExp754093, ht := by decide },
  { original := ⟨60309, by norm_num⟩, p := 754099, hp := Block60160.hp754099, r := 251437, t := 399899, hrt := by decide, hc1 := Block60160.hc1754099, hpExp := Block60160.hpExp754099, ht := by decide },
  { original := ⟨60310, by norm_num⟩, p := 754111, hp := Block60160.hp754111, r := 54064, t := 685876, hrt := by decide, hc1 := Block60160.hc1754111, hpExp := Block60160.hpExp754111, ht := by decide },
  { original := ⟨60311, by norm_num⟩, p := 754111, hp := Block60160.hp754111, r := 607105, t := 692065, hrt := by decide, hc1 := Block60160.hc1754111, hpExp := Block60160.hpExp754111, ht := by decide },
  { original := ⟨60312, by norm_num⟩, p := 754111, hp := Block60160.hp754111, r := 748752, t := 130281, hrt := by decide, hc1 := Block60160.hc1754111, hpExp := Block60160.hpExp754111, ht := by decide },
  { original := ⟨60313, by norm_num⟩, p := 754121, hp := Block60160.hp754121, r := 41503, t := 102534, hrt := by decide, hc1 := Block60160.hc1754121, hpExp := Block60160.hpExp754121, ht := by decide },
  { original := ⟨60314, by norm_num⟩, p := 754123, hp := Block60160.hp754123, r := 467908, t := 434250, hrt := by decide, hc1 := Block60160.hc1754123, hpExp := Block60160.hpExp754123, ht := by decide },
  { original := ⟨60315, by norm_num⟩, p := 754133, hp := Block60160.hp754133, r := 120287, t := 540959, hrt := by decide, hc1 := Block60160.hc1754133, hpExp := Block60160.hpExp754133, ht := by decide },
  { original := ⟨60316, by norm_num⟩, p := 754181, hp := Block60160.hp754181, r := 185665, t := 199572, hrt := by decide, hc1 := Block60160.hc1754181, hpExp := Block60160.hpExp754181, ht := by decide },
  { original := ⟨60317, by norm_num⟩, p := 754211, hp := Block60160.hp754211, r := 451863, t := 215527, hrt := by decide, hc1 := Block60160.hc1754211, hpExp := Block60160.hpExp754211, ht := by decide },
  { original := ⟨60318, by norm_num⟩, p := 754223, hp := Block60160.hp754223, r := 250148, t := 384206, hrt := by decide, hc1 := Block60160.hc1754223, hpExp := Block60160.hpExp754223, ht := by decide },
  { original := ⟨60319, by norm_num⟩, p := 754241, hp := Block60160.hp754241, r := 729146, t := 122813, hrt := by decide, hc1 := Block60160.hc1754241, hpExp := Block60160.hpExp754241, ht := by decide },
  { original := ⟨60320, by norm_num⟩, p := 754267, hp := Block60160.hp754267, r := 200068, t := 563802, hrt := by decide, hc1 := Block60160.hc1754267, hpExp := Block60160.hpExp754267, ht := by decide },
  { original := ⟨60321, by norm_num⟩, p := 754289, hp := Block60160.hp754289, r := 296361, t := 626730, hrt := by decide, hc1 := Block60160.hc1754289, hpExp := Block60160.hpExp754289, ht := by decide },
  { original := ⟨60322, by norm_num⟩, p := 754289, hp := Block60160.hp754289, r := 359942, t := 306896, hrt := by decide, hc1 := Block60160.hc1754289, hpExp := Block60160.hpExp754289, ht := by decide },
  { original := ⟨60323, by norm_num⟩, p := 754289, hp := Block60160.hp754289, r := 560906, t := 574952, hrt := by decide, hc1 := Block60160.hc1754289, hpExp := Block60160.hpExp754289, ht := by decide },
  { original := ⟨60324, by norm_num⟩, p := 754297, hp := Block60160.hp754297, r := 65371, t := 550053, hrt := by decide, hc1 := Block60160.hc1754297, hpExp := Block60160.hpExp754297, ht := by decide },
  { original := ⟨60325, by norm_num⟩, p := 754301, hp := Block60160.hp754301, r := 687121, t := 467451, hrt := by decide, hc1 := Block60160.hc1754301, hpExp := Block60160.hpExp754301, ht := by decide },
  { original := ⟨60326, by norm_num⟩, p := 754333, hp := Block60160.hp754333, r := 420109, t := 202769, hrt := by decide, hc1 := Block60160.hc1754333, hpExp := Block60160.hpExp754333, ht := by decide },
  { original := ⟨60327, by norm_num⟩, p := 754337, hp := Block60160.hp754337, r := 99784, t := 268092, hrt := by decide, hc1 := Block60160.hc1754337, hpExp := Block60160.hpExp754337, ht := by decide },
  { original := ⟨60328, by norm_num⟩, p := 754343, hp := Block60160.hp754343, r := 356683, t := 338642, hrt := by decide, hc1 := Block60160.hc1754343, hpExp := Block60160.hpExp754343, ht := by decide },
  { original := ⟨60329, by norm_num⟩, p := 754373, hp := Block60160.hp754373, r := 688100, t := 323171, hrt := by decide, hc1 := Block60160.hc1754373, hpExp := Block60160.hpExp754373, ht := by decide },
  { original := ⟨60330, by norm_num⟩, p := 754379, hp := Block60160.hp754379, r := 728856, t := 176942, hrt := by decide, hc1 := Block60160.hc1754379, hpExp := Block60160.hpExp754379, ht := by decide },
  { original := ⟨60331, by norm_num⟩, p := 754381, hp := Block60160.hp754381, r := 594942, t := 457876, hrt := by decide, hc1 := Block60160.hc1754381, hpExp := Block60160.hpExp754381, ht := by decide },
  { original := ⟨60332, by norm_num⟩, p := 754399, hp := Block60160.hp754399, r := 130740, t := 410741, hrt := by decide, hc1 := Block60160.hc1754399, hpExp := Block60160.hpExp754399, ht := by decide },
  { original := ⟨60333, by norm_num⟩, p := 754399, hp := Block60160.hp754399, r := 489119, t := 88008, hrt := by decide, hc1 := Block60160.hc1754399, hpExp := Block60160.hpExp754399, ht := by decide },
  { original := ⟨60334, by norm_num⟩, p := 754399, hp := Block60160.hp754399, r := 645538, t := 255650, hrt := by decide, hc1 := Block60160.hc1754399, hpExp := Block60160.hpExp754399, ht := by decide },
  { original := ⟨60335, by norm_num⟩, p := 754417, hp := Block60160.hp754417, r := 710940, t := 212201, hrt := by decide, hc1 := Block60160.hc1754417, hpExp := Block60160.hpExp754417, ht := by decide },
  { original := ⟨60336, by norm_num⟩, p := 754421, hp := Block60160.hp754421, r := 746640, t := 634564, hrt := by decide, hc1 := Block60160.hc1754421, hpExp := Block60160.hpExp754421, ht := by decide },
  { original := ⟨60337, by norm_num⟩, p := 754463, hp := Block60160.hp754463, r := 146146, t := 382784, hrt := by decide, hc1 := Block60160.hc1754463, hpExp := Block60160.hpExp754463, ht := by decide },
  { original := ⟨60338, by norm_num⟩, p := 754483, hp := Block60160.hp754483, r := 389613, t := 316509, hrt := by decide, hc1 := Block60160.hc1754483, hpExp := Block60160.hpExp754483, ht := by decide },
  { original := ⟨60339, by norm_num⟩, p := 754513, hp := Block60160.hp754513, r := 103809, t := 440494, hrt := by decide, hc1 := Block60160.hc1754513, hpExp := Block60160.hpExp754513, ht := by decide },
  { original := ⟨60340, by norm_num⟩, p := 754513, hp := Block60160.hp754513, r := 364537, t := 286972, hrt := by decide, hc1 := Block60160.hc1754513, hpExp := Block60160.hpExp754513, ht := by decide },
  { original := ⟨60341, by norm_num⟩, p := 754513, hp := Block60160.hp754513, r := 556078, t := 27047, hrt := by decide, hc1 := Block60160.hc1754513, hpExp := Block60160.hpExp754513, ht := by decide },
  { original := ⟨60342, by norm_num⟩, p := 754577, hp := Block60160.hp754577, r := 58652, t := 675498, hrt := by decide, hc1 := Block60160.hc1754577, hpExp := Block60160.hpExp754577, ht := by decide },
  { original := ⟨60343, by norm_num⟩, p := 754577, hp := Block60160.hp754577, r := 345954, t := 643993, hrt := by decide, hc1 := Block60160.hc1754577, hpExp := Block60160.hpExp754577, ht := by decide },
  { original := ⟨60344, by norm_num⟩, p := 754577, hp := Block60160.hp754577, r := 552034, t := 189663, hrt := by decide, hc1 := Block60160.hc1754577, hpExp := Block60160.hpExp754577, ht := by decide },
  { original := ⟨60345, by norm_num⟩, p := 754583, hp := Block60160.hp754583, r := 713424, t := 68058, hrt := by decide, hc1 := Block60160.hc1754583, hpExp := Block60160.hpExp754583, ht := by decide },
  { original := ⟨60346, by norm_num⟩, p := 754597, hp := Block60160.hp754597, r := 277135, t := 25232, hrt := by decide, hc1 := Block60160.hc1754597, hpExp := Block60160.hpExp754597, ht := by decide },
  { original := ⟨60347, by norm_num⟩, p := 754627, hp := Block60160.hp754627, r := 236398, t := 639998, hrt := by decide, hc1 := Block60160.hc1754627, hpExp := Block60160.hpExp754627, ht := by decide },
  { original := ⟨60348, by norm_num⟩, p := 754627, hp := Block60160.hp754627, r := 396877, t := 710503, hrt := by decide, hc1 := Block60160.hc1754627, hpExp := Block60160.hpExp754627, ht := by decide },
  { original := ⟨60349, by norm_num⟩, p := 754627, hp := Block60160.hp754627, r := 472279, t := 158753, hrt := by decide, hc1 := Block60160.hc1754627, hpExp := Block60160.hpExp754627, ht := by decide },
  { original := ⟨60350, by norm_num⟩, p := 754651, hp := Block60160.hp754651, r := 133315, t := 576636, hrt := by decide, hc1 := Block60160.hc1754651, hpExp := Block60160.hpExp754651, ht := by decide },
  { original := ⟨60351, by norm_num⟩, p := 754703, hp := Block60160.hp754703, r := 182279, t := 484780, hrt := by decide, hc1 := Block60160.hc1754703, hpExp := Block60160.hpExp754703, ht := by decide },
  { original := ⟨60352, by norm_num⟩, p := 754717, hp := Block60160.hp754717, r := 303413, t := 541119, hrt := by decide, hc1 := Block60160.hc1754717, hpExp := Block60160.hpExp754717, ht := by decide },
  { original := ⟨60353, by norm_num⟩, p := 754739, hp := Block60160.hp754739, r := 132436, t := 326712, hrt := by decide, hc1 := Block60160.hc1754739, hpExp := Block60160.hpExp754739, ht := by decide },
  { original := ⟨60354, by norm_num⟩, p := 754751, hp := Block60160.hp754751, r := 314138, t := 339706, hrt := by decide, hc1 := Block60160.hc1754751, hpExp := Block60160.hpExp754751, ht := by decide },
  { original := ⟨60355, by norm_num⟩, p := 754781, hp := Block60160.hp754781, r := 100226, t := 219045, hrt := by decide, hc1 := Block60160.hc1754781, hpExp := Block60160.hpExp754781, ht := by decide },
  { original := ⟨60356, by norm_num⟩, p := 754781, hp := Block60160.hp754781, r := 527008, t := 541955, hrt := by decide, hc1 := Block60160.hc1754781, hpExp := Block60160.hpExp754781, ht := by decide },
  { original := ⟨60357, by norm_num⟩, p := 754781, hp := Block60160.hp754781, r := 694110, t := 748562, hrt := by decide, hc1 := Block60160.hc1754781, hpExp := Block60160.hpExp754781, ht := by decide },
  { original := ⟨60358, by norm_num⟩, p := 754877, hp := Block60160.hp754877, r := 127978, t := 363942, hrt := by decide, hc1 := Block60160.hc1754877, hpExp := Block60160.hpExp754877, ht := by decide },
  { original := ⟨60359, by norm_num⟩, p := 754877, hp := Block60160.hp754877, r := 528321, t := 638958, hrt := by decide, hc1 := Block60160.hc1754877, hpExp := Block60160.hpExp754877, ht := by decide },
  { original := ⟨60360, by norm_num⟩, p := 754877, hp := Block60160.hp754877, r := 717528, t := 506854, hrt := by decide, hc1 := Block60160.hc1754877, hpExp := Block60160.hpExp754877, ht := by decide },
  { original := ⟨60361, by norm_num⟩, p := 754891, hp := Block60160.hp754891, r := 370761, t := 359421, hrt := by decide, hc1 := Block60160.hc1754891, hpExp := Block60160.hpExp754891, ht := by decide },
  { original := ⟨60362, by norm_num⟩, p := 754903, hp := Block60160.hp754903, r := 164471, t := 516617, hrt := by decide, hc1 := Block60160.hc1754903, hpExp := Block60160.hpExp754903, ht := by decide },
  { original := ⟨60363, by norm_num⟩, p := 754907, hp := Block60160.hp754907, r := 423868, t := 92916, hrt := by decide, hc1 := Block60160.hc1754907, hpExp := Block60160.hpExp754907, ht := by decide },
  { original := ⟨60364, by norm_num⟩, p := 754907, hp := Block60160.hp754907, r := 636303, t := 77469, hrt := by decide, hc1 := Block60160.hc1754907, hpExp := Block60160.hpExp754907, ht := by decide },
  { original := ⟨60365, by norm_num⟩, p := 754907, hp := Block60160.hp754907, r := 751564, t := 584522, hrt := by decide, hc1 := Block60160.hc1754907, hpExp := Block60160.hpExp754907, ht := by decide },
  { original := ⟨60366, by norm_num⟩, p := 754921, hp := Block60160.hp754921, r := 474062, t := 662642, hrt := by decide, hc1 := Block60160.hc1754921, hpExp := Block60160.hpExp754921, ht := by decide },
  { original := ⟨60367, by norm_num⟩, p := 754931, hp := Block60160.hp754931, r := 451118, t := 230085, hrt := by decide, hc1 := Block60160.hc1754931, hpExp := Block60160.hpExp754931, ht := by decide },
  { original := ⟨60368, by norm_num⟩, p := 754937, hp := Block60160.hp754937, r := 556436, t := 149498, hrt := by decide, hc1 := Block60160.hc1754937, hpExp := Block60160.hpExp754937, ht := by decide },
  { original := ⟨60369, by norm_num⟩, p := 754939, hp := Block60160.hp754939, r := 284245, t := 672140, hrt := by decide, hc1 := Block60160.hc1754939, hpExp := Block60160.hpExp754939, ht := by decide },
  { original := ⟨60370, by norm_num⟩, p := 754939, hp := Block60160.hp754939, r := 557928, t := 701403, hrt := by decide, hc1 := Block60160.hc1754939, hpExp := Block60160.hpExp754939, ht := by decide },
  { original := ⟨60371, by norm_num⟩, p := 754939, hp := Block60160.hp754939, r := 632967, t := 136335, hrt := by decide, hc1 := Block60160.hc1754939, hpExp := Block60160.hpExp754939, ht := by decide },
  { original := ⟨60372, by norm_num⟩, p := 754967, hp := Block60160.hp754967, r := 751251, t := 261163, hrt := by decide, hc1 := Block60160.hc1754967, hpExp := Block60160.hpExp754967, ht := by decide },
  { original := ⟨60373, by norm_num⟩, p := 754973, hp := Block60160.hp754973, r := 74992, t := 532594, hrt := by decide, hc1 := Block60160.hc1754973, hpExp := Block60160.hpExp754973, ht := by decide },
  { original := ⟨60374, by norm_num⟩, p := 754979, hp := Block60160.hp754979, r := 417140, t := 61543, hrt := by decide, hc1 := Block60160.hc1754979, hpExp := Block60160.hpExp754979, ht := by decide },
  { original := ⟨60375, by norm_num⟩, p := 754991, hp := Block60160.hp754991, r := 171912, t := 320892, hrt := by decide, hc1 := Block60160.hc1754991, hpExp := Block60160.hpExp754991, ht := by decide },
  { original := ⟨60376, by norm_num⟩, p := 755009, hp := Block60160.hp755009, r := 137422, t := 30761, hrt := by decide, hc1 := Block60160.hc1755009, hpExp := Block60160.hpExp755009, ht := by decide },
  { original := ⟨60377, by norm_num⟩, p := 755009, hp := Block60160.hp755009, r := 141465, t := 599633, hrt := by decide, hc1 := Block60160.hc1755009, hpExp := Block60160.hpExp755009, ht := by decide },
  { original := ⟨60378, by norm_num⟩, p := 755009, hp := Block60160.hp755009, r := 394311, t := 124615, hrt := by decide, hc1 := Block60160.hc1755009, hpExp := Block60160.hpExp755009, ht := by decide },
  { original := ⟨60379, by norm_num⟩, p := 755033, hp := Block60160.hp755033, r := 429523, t := 164154, hrt := by decide, hc1 := Block60160.hc1755033, hpExp := Block60160.hpExp755033, ht := by decide },
  { original := ⟨60380, by norm_num⟩, p := 755057, hp := Block60160.hp755057, r := 426418, t := 675445, hrt := by decide, hc1 := Block60160.hc1755057, hpExp := Block60160.hpExp755057, ht := by decide },
  { original := ⟨60381, by norm_num⟩, p := 755077, hp := Block60160.hp755077, r := 666784, t := 326862, hrt := by decide, hc1 := Block60160.hc1755077, hpExp := Block60160.hpExp755077, ht := by decide },
  { original := ⟨60382, by norm_num⟩, p := 755081, hp := Block60160.hp755081, r := 166715, t := 650189, hrt := by decide, hc1 := Block60160.hc1755081, hpExp := Block60160.hpExp755081, ht := by decide },
  { original := ⟨60383, by norm_num⟩, p := 755087, hp := Block60160.hp755087, r := 296706, t := 136604, hrt := by decide, hc1 := Block60160.hc1755087, hpExp := Block60160.hpExp755087, ht := by decide },
  { original := ⟨60384, by norm_num⟩, p := 755087, hp := Block60160.hp755087, r := 335436, t := 132082, hrt := by decide, hc1 := Block60160.hc1755087, hpExp := Block60160.hpExp755087, ht := by decide },
  { original := ⟨60385, by norm_num⟩, p := 755087, hp := Block60160.hp755087, r := 699827, t := 486401, hrt := by decide, hc1 := Block60160.hc1755087, hpExp := Block60160.hpExp755087, ht := by decide },
  { original := ⟨60386, by norm_num⟩, p := 755171, hp := Block60160.hp755171, r := 5453, t := 333991, hrt := by decide, hc1 := Block60160.hc1755171, hpExp := Block60160.hpExp755171, ht := by decide },
  { original := ⟨60387, by norm_num⟩, p := 755203, hp := Block60160.hp755203, r := 406994, t := 249587, hrt := by decide, hc1 := Block60160.hc1755203, hpExp := Block60160.hpExp755203, ht := by decide },
  { original := ⟨60388, by norm_num⟩, p := 755239, hp := Block60160.hp755239, r := 592464, t := 729663, hrt := by decide, hc1 := Block60160.hc1755239, hpExp := Block60160.hpExp755239, ht := by decide },
  { original := ⟨60389, by norm_num⟩, p := 755257, hp := Block60160.hp755257, r := 433618, t := 677117, hrt := by decide, hc1 := Block60160.hc1755257, hpExp := Block60160.hpExp755257, ht := by decide },
  { original := ⟨60390, by norm_num⟩, p := 755267, hp := Block60160.hp755267, r := 576119, t := 197354, hrt := by decide, hc1 := Block60160.hc1755267, hpExp := Block60160.hpExp755267, ht := by decide },
  { original := ⟨60391, by norm_num⟩, p := 755273, hp := Block60160.hp755273, r := 657713, t := 44668, hrt := by decide, hc1 := Block60160.hc1755273, hpExp := Block60160.hpExp755273, ht := by decide },
  { original := ⟨60392, by norm_num⟩, p := 755309, hp := Block60160.hp755309, r := 32046, t := 414678, hrt := by decide, hc1 := Block60160.hc1755309, hpExp := Block60160.hpExp755309, ht := by decide },
  { original := ⟨60393, by norm_num⟩, p := 755311, hp := Block60160.hp755311, r := 501320, t := 299295, hrt := by decide, hc1 := Block60160.hc1755311, hpExp := Block60160.hpExp755311, ht := by decide },
  { original := ⟨60394, by norm_num⟩, p := 755317, hp := Block60160.hp755317, r := 548212, t := 623145, hrt := by decide, hc1 := Block60160.hc1755317, hpExp := Block60160.hpExp755317, ht := by decide },
  { original := ⟨60395, by norm_num⟩, p := 755329, hp := Block60160.hp755329, r := 337944, t := 712596, hrt := by decide, hc1 := Block60160.hc1755329, hpExp := Block60160.hpExp755329, ht := by decide },
  { original := ⟨60396, by norm_num⟩, p := 755333, hp := Block60160.hp755333, r := 544359, t := 431802, hrt := by decide, hc1 := Block60160.hc1755333, hpExp := Block60160.hpExp755333, ht := by decide },
  { original := ⟨60397, by norm_num⟩, p := 755333, hp := Block60160.hp755333, r := 625146, t := 563020, hrt := by decide, hc1 := Block60160.hc1755333, hpExp := Block60160.hpExp755333, ht := by decide },
  { original := ⟨60398, by norm_num⟩, p := 755333, hp := Block60160.hp755333, r := 683839, t := 515844, hrt := by decide, hc1 := Block60160.hc1755333, hpExp := Block60160.hpExp755333, ht := by decide },
  { original := ⟨60399, by norm_num⟩, p := 755387, hp := Block60160.hp755387, r := 529526, t := 66560, hrt := by decide, hc1 := Block60160.hc1755387, hpExp := Block60160.hpExp755387, ht := by decide },
  { original := ⟨60400, by norm_num⟩, p := 755393, hp := Block60160.hp755393, r := 492859, t := 21394, hrt := by decide, hc1 := Block60160.hc1755393, hpExp := Block60160.hpExp755393, ht := by decide },
  { original := ⟨60401, by norm_num⟩, p := 755399, hp := Block60160.hp755399, r := 304121, t := 405380, hrt := by decide, hc1 := Block60160.hc1755399, hpExp := Block60160.hpExp755399, ht := by decide },
  { original := ⟨60402, by norm_num⟩, p := 755399, hp := Block60160.hp755399, r := 337885, t := 597711, hrt := by decide, hc1 := Block60160.hc1755399, hpExp := Block60160.hpExp755399, ht := by decide },
  { original := ⟨60403, by norm_num⟩, p := 755399, hp := Block60160.hp755399, r := 339751, t := 507707, hrt := by decide, hc1 := Block60160.hc1755399, hpExp := Block60160.hpExp755399, ht := by decide },
  { original := ⟨60404, by norm_num⟩, p := 755401, hp := Block60160.hp755401, r := 51884, t := 562521, hrt := by decide, hc1 := Block60160.hc1755401, hpExp := Block60160.hpExp755401, ht := by decide },
  { original := ⟨60405, by norm_num⟩, p := 755413, hp := Block60160.hp755413, r := 30002, t := 269818, hrt := by decide, hc1 := Block60160.hc1755413, hpExp := Block60160.hpExp755413, ht := by decide },
  { original := ⟨60406, by norm_num⟩, p := 755437, hp := Block60160.hp755437, r := 353470, t := 220805, hrt := by decide, hc1 := Block60160.hc1755437, hpExp := Block60160.hpExp755437, ht := by decide },
  { original := ⟨60407, by norm_num⟩, p := 755437, hp := Block60160.hp755437, r := 428291, t := 356675, hrt := by decide, hc1 := Block60160.hc1755437, hpExp := Block60160.hpExp755437, ht := by decide },
  { original := ⟨60408, by norm_num⟩, p := 755437, hp := Block60160.hp755437, r := 591161, t := 177957, hrt := by decide, hc1 := Block60160.hc1755437, hpExp := Block60160.hpExp755437, ht := by decide },
  { original := ⟨60409, by norm_num⟩, p := 755441, hp := Block60160.hp755441, r := 692638, t := 679964, hrt := by decide, hc1 := Block60160.hc1755441, hpExp := Block60160.hpExp755441, ht := by decide },
  { original := ⟨60410, by norm_num⟩, p := 755473, hp := Block60160.hp755473, r := 254570, t := 449401, hrt := by decide, hc1 := Block60160.hc1755473, hpExp := Block60160.hpExp755473, ht := by decide },
  { original := ⟨60411, by norm_num⟩, p := 755473, hp := Block60160.hp755473, r := 321527, t := 143122, hrt := by decide, hc1 := Block60160.hc1755473, hpExp := Block60160.hpExp755473, ht := by decide },
  { original := ⟨60412, by norm_num⟩, p := 755473, hp := Block60160.hp755473, r := 581293, t := 162950, hrt := by decide, hc1 := Block60160.hc1755473, hpExp := Block60160.hpExp755473, ht := by decide },
  { original := ⟨60413, by norm_num⟩, p := 755539, hp := Block60160.hp755539, r := 214931, t := 286224, hrt := by decide, hc1 := Block60160.hc1755539, hpExp := Block60160.hpExp755539, ht := by decide },
  { original := ⟨60414, by norm_num⟩, p := 755551, hp := Block60160.hp755551, r := 171636, t := 582788, hrt := by decide, hc1 := Block60160.hc1755551, hpExp := Block60160.hpExp755551, ht := by decide },
  { original := ⟨60415, by norm_num⟩, p := 755551, hp := Block60160.hp755551, r := 220893, t := 103305, hrt := by decide, hc1 := Block60160.hc1755551, hpExp := Block60160.hpExp755551, ht := by decide },
  { original := ⟨60416, by norm_num⟩, p := 755551, hp := Block60160.hp755551, r := 554738, t := 69458, hrt := by decide, hc1 := Block60160.hc1755551, hpExp := Block60160.hpExp755551, ht := by decide },
  { original := ⟨60417, by norm_num⟩, p := 755561, hp := Block60160.hp755561, r := 166539, t := 174001, hrt := by decide, hc1 := Block60160.hc1755561, hpExp := Block60160.hpExp755561, ht := by decide },
  { original := ⟨60418, by norm_num⟩, p := 755561, hp := Block60160.hp755561, r := 224018, t := 633220, hrt := by decide, hc1 := Block60160.hc1755561, hpExp := Block60160.hpExp755561, ht := by decide },
  { original := ⟨60419, by norm_num⟩, p := 755561, hp := Block60160.hp755561, r := 504390, t := 703901, hrt := by decide, hc1 := Block60160.hc1755561, hpExp := Block60160.hpExp755561, ht := by decide },
  { original := ⟨60420, by norm_num⟩, p := 755593, hp := Block60160.hp755593, r := 107885, t := 265188, hrt := by decide, hc1 := Block60160.hc1755593, hpExp := Block60160.hpExp755593, ht := by decide },
  { original := ⟨60421, by norm_num⟩, p := 755717, hp := Block60160.hp755717, r := 566640, t := 664423, hrt := by decide, hc1 := Block60160.hc1755717, hpExp := Block60160.hpExp755717, ht := by decide },
  { original := ⟨60422, by norm_num⟩, p := 755737, hp := Block60160.hp755737, r := 452546, t := 24051, hrt := by decide, hc1 := Block60160.hc1755737, hpExp := Block60160.hpExp755737, ht := by decide },
  { original := ⟨60423, by norm_num⟩, p := 755759, hp := Block60160.hp755759, r := 333605, t := 750736, hrt := by decide, hc1 := Block60160.hc1755759, hpExp := Block60160.hpExp755759, ht := by decide },
  { original := ⟨60424, by norm_num⟩, p := 755767, hp := Block60160.hp755767, r := 466113, t := 254080, hrt := by decide, hc1 := Block60160.hc1755767, hpExp := Block60160.hpExp755767, ht := by decide },
  { original := ⟨60425, by norm_num⟩, p := 755771, hp := Block60160.hp755771, r := 330087, t := 141447, hrt := by decide, hc1 := Block60160.hc1755771, hpExp := Block60160.hpExp755771, ht := by decide },
  { original := ⟨60426, by norm_num⟩, p := 755789, hp := Block60160.hp755789, r := 684878, t := 232848, hrt := by decide, hc1 := Block60160.hc1755789, hpExp := Block60160.hpExp755789, ht := by decide },
  { original := ⟨60427, by norm_num⟩, p := 755813, hp := Block60160.hp755813, r := 655363, t := 6346, hrt := by decide, hc1 := Block60160.hc1755813, hpExp := Block60160.hpExp755813, ht := by decide },
  { original := ⟨60428, by norm_num⟩, p := 755869, hp := Block60160.hp755869, r := 90016, t := 186219, hrt := by decide, hc1 := Block60160.hc1755869, hpExp := Block60160.hpExp755869, ht := by decide },
  { original := ⟨60429, by norm_num⟩, p := 755879, hp := Block60160.hp755879, r := 249727, t := 436089, hrt := by decide, hc1 := Block60160.hc1755879, hpExp := Block60160.hpExp755879, ht := by decide },
  { original := ⟨60430, by norm_num⟩, p := 755879, hp := Block60160.hp755879, r := 316917, t := 508762, hrt := by decide, hc1 := Block60160.hc1755879, hpExp := Block60160.hpExp755879, ht := by decide },
  { original := ⟨60431, by norm_num⟩, p := 755879, hp := Block60160.hp755879, r := 341292, t := 566907, hrt := by decide, hc1 := Block60160.hc1755879, hpExp := Block60160.hpExp755879, ht := by decide },
  { original := ⟨60432, by norm_num⟩, p := 755899, hp := Block60160.hp755899, r := 129790, t := 711894, hrt := by decide, hc1 := Block60160.hc1755899, hpExp := Block60160.hpExp755899, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime60160 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert60160 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert60160_original : CertSeq 60160 cert60160 := by intro i; fin_cases i <;> rfl

theorem cert60160_rawRoot (i : Fin 256) : rawEval (cert60160 i).p (cert60160 i).r = 0 := by
  exact cert_rawRoot (cert60160 i)

@[simp] theorem prime60160_absNorm (i : Fin 256) :
    (prime60160 i).asIdeal.absNorm = (cert60160 i).p := by
  simp [prime60160]

@[simp] theorem prime60160_inertiaDeg (i : Fin 256) :
    (prime60160 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime60160]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert60160_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert60160_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime60160_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime60160_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
