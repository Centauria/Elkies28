import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block58624
theorem hp730973 : Nat.Prime 730973 := by norm_num
theorem hc1730973 : (K28Cubic.c1 : ZMod 730973) ≠ 0 := by decide
theorem hpExp730973 : ¬ 730973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp730993 : Nat.Prime 730993 := by norm_num
theorem hc1730993 : (K28Cubic.c1 : ZMod 730993) ≠ 0 := by decide
theorem hpExp730993 : ¬ 730993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 730993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731033 : Nat.Prime 731033 := by norm_num
theorem hc1731033 : (K28Cubic.c1 : ZMod 731033) ≠ 0 := by decide
theorem hpExp731033 : ¬ 731033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731041 : Nat.Prime 731041 := by norm_num
theorem hc1731041 : (K28Cubic.c1 : ZMod 731041) ≠ 0 := by decide
theorem hpExp731041 : ¬ 731041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731047 : Nat.Prime 731047 := by norm_num
theorem hc1731047 : (K28Cubic.c1 : ZMod 731047) ≠ 0 := by decide
theorem hpExp731047 : ¬ 731047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731053 : Nat.Prime 731053 := by norm_num
theorem hc1731053 : (K28Cubic.c1 : ZMod 731053) ≠ 0 := by decide
theorem hpExp731053 : ¬ 731053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731057 : Nat.Prime 731057 := by norm_num
theorem hc1731057 : (K28Cubic.c1 : ZMod 731057) ≠ 0 := by decide
theorem hpExp731057 : ¬ 731057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731117 : Nat.Prime 731117 := by norm_num
theorem hc1731117 : (K28Cubic.c1 : ZMod 731117) ≠ 0 := by decide
theorem hpExp731117 : ¬ 731117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731141 : Nat.Prime 731141 := by norm_num
theorem hc1731141 : (K28Cubic.c1 : ZMod 731141) ≠ 0 := by decide
theorem hpExp731141 : ¬ 731141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731189 : Nat.Prime 731189 := by norm_num
theorem hc1731189 : (K28Cubic.c1 : ZMod 731189) ≠ 0 := by decide
theorem hpExp731189 : ¬ 731189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731209 : Nat.Prime 731209 := by norm_num
theorem hc1731209 : (K28Cubic.c1 : ZMod 731209) ≠ 0 := by decide
theorem hpExp731209 : ¬ 731209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731219 : Nat.Prime 731219 := by norm_num
theorem hc1731219 : (K28Cubic.c1 : ZMod 731219) ≠ 0 := by decide
theorem hpExp731219 : ¬ 731219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731243 : Nat.Prime 731243 := by norm_num
theorem hc1731243 : (K28Cubic.c1 : ZMod 731243) ≠ 0 := by decide
theorem hpExp731243 : ¬ 731243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731249 : Nat.Prime 731249 := by norm_num
theorem hc1731249 : (K28Cubic.c1 : ZMod 731249) ≠ 0 := by decide
theorem hpExp731249 : ¬ 731249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731257 : Nat.Prime 731257 := by norm_num
theorem hc1731257 : (K28Cubic.c1 : ZMod 731257) ≠ 0 := by decide
theorem hpExp731257 : ¬ 731257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731267 : Nat.Prime 731267 := by norm_num
theorem hc1731267 : (K28Cubic.c1 : ZMod 731267) ≠ 0 := by decide
theorem hpExp731267 : ¬ 731267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731287 : Nat.Prime 731287 := by norm_num
theorem hc1731287 : (K28Cubic.c1 : ZMod 731287) ≠ 0 := by decide
theorem hpExp731287 : ¬ 731287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731299 : Nat.Prime 731299 := by norm_num
theorem hc1731299 : (K28Cubic.c1 : ZMod 731299) ≠ 0 := by decide
theorem hpExp731299 : ¬ 731299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731327 : Nat.Prime 731327 := by norm_num
theorem hc1731327 : (K28Cubic.c1 : ZMod 731327) ≠ 0 := by decide
theorem hpExp731327 : ¬ 731327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731359 : Nat.Prime 731359 := by norm_num
theorem hc1731359 : (K28Cubic.c1 : ZMod 731359) ≠ 0 := by decide
theorem hpExp731359 : ¬ 731359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731363 : Nat.Prime 731363 := by norm_num
theorem hc1731363 : (K28Cubic.c1 : ZMod 731363) ≠ 0 := by decide
theorem hpExp731363 : ¬ 731363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731389 : Nat.Prime 731389 := by norm_num
theorem hc1731389 : (K28Cubic.c1 : ZMod 731389) ≠ 0 := by decide
theorem hpExp731389 : ¬ 731389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731413 : Nat.Prime 731413 := by norm_num
theorem hc1731413 : (K28Cubic.c1 : ZMod 731413) ≠ 0 := by decide
theorem hpExp731413 : ¬ 731413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731447 : Nat.Prime 731447 := by norm_num
theorem hc1731447 : (K28Cubic.c1 : ZMod 731447) ≠ 0 := by decide
theorem hpExp731447 : ¬ 731447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731483 : Nat.Prime 731483 := by norm_num
theorem hc1731483 : (K28Cubic.c1 : ZMod 731483) ≠ 0 := by decide
theorem hpExp731483 : ¬ 731483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731501 : Nat.Prime 731501 := by norm_num
theorem hc1731501 : (K28Cubic.c1 : ZMod 731501) ≠ 0 := by decide
theorem hpExp731501 : ¬ 731501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731503 : Nat.Prime 731503 := by norm_num
theorem hc1731503 : (K28Cubic.c1 : ZMod 731503) ≠ 0 := by decide
theorem hpExp731503 : ¬ 731503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731509 : Nat.Prime 731509 := by norm_num
theorem hc1731509 : (K28Cubic.c1 : ZMod 731509) ≠ 0 := by decide
theorem hpExp731509 : ¬ 731509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731531 : Nat.Prime 731531 := by norm_num
theorem hc1731531 : (K28Cubic.c1 : ZMod 731531) ≠ 0 := by decide
theorem hpExp731531 : ¬ 731531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731587 : Nat.Prime 731587 := by norm_num
theorem hc1731587 : (K28Cubic.c1 : ZMod 731587) ≠ 0 := by decide
theorem hpExp731587 : ¬ 731587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731593 : Nat.Prime 731593 := by norm_num
theorem hc1731593 : (K28Cubic.c1 : ZMod 731593) ≠ 0 := by decide
theorem hpExp731593 : ¬ 731593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731603 : Nat.Prime 731603 := by norm_num
theorem hc1731603 : (K28Cubic.c1 : ZMod 731603) ≠ 0 := by decide
theorem hpExp731603 : ¬ 731603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731611 : Nat.Prime 731611 := by norm_num
theorem hc1731611 : (K28Cubic.c1 : ZMod 731611) ≠ 0 := by decide
theorem hpExp731611 : ¬ 731611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731651 : Nat.Prime 731651 := by norm_num
theorem hc1731651 : (K28Cubic.c1 : ZMod 731651) ≠ 0 := by decide
theorem hpExp731651 : ¬ 731651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731681 : Nat.Prime 731681 := by norm_num
theorem hc1731681 : (K28Cubic.c1 : ZMod 731681) ≠ 0 := by decide
theorem hpExp731681 : ¬ 731681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731683 : Nat.Prime 731683 := by norm_num
theorem hc1731683 : (K28Cubic.c1 : ZMod 731683) ≠ 0 := by decide
theorem hpExp731683 : ¬ 731683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731713 : Nat.Prime 731713 := by norm_num
theorem hc1731713 : (K28Cubic.c1 : ZMod 731713) ≠ 0 := by decide
theorem hpExp731713 : ¬ 731713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731719 : Nat.Prime 731719 := by norm_num
theorem hc1731719 : (K28Cubic.c1 : ZMod 731719) ≠ 0 := by decide
theorem hpExp731719 : ¬ 731719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731729 : Nat.Prime 731729 := by norm_num
theorem hc1731729 : (K28Cubic.c1 : ZMod 731729) ≠ 0 := by decide
theorem hpExp731729 : ¬ 731729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731737 : Nat.Prime 731737 := by norm_num
theorem hc1731737 : (K28Cubic.c1 : ZMod 731737) ≠ 0 := by decide
theorem hpExp731737 : ¬ 731737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731761 : Nat.Prime 731761 := by norm_num
theorem hc1731761 : (K28Cubic.c1 : ZMod 731761) ≠ 0 := by decide
theorem hpExp731761 : ¬ 731761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731803 : Nat.Prime 731803 := by norm_num
theorem hc1731803 : (K28Cubic.c1 : ZMod 731803) ≠ 0 := by decide
theorem hpExp731803 : ¬ 731803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731807 : Nat.Prime 731807 := by norm_num
theorem hc1731807 : (K28Cubic.c1 : ZMod 731807) ≠ 0 := by decide
theorem hpExp731807 : ¬ 731807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731821 : Nat.Prime 731821 := by norm_num
theorem hc1731821 : (K28Cubic.c1 : ZMod 731821) ≠ 0 := by decide
theorem hpExp731821 : ¬ 731821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731827 : Nat.Prime 731827 := by norm_num
theorem hc1731827 : (K28Cubic.c1 : ZMod 731827) ≠ 0 := by decide
theorem hpExp731827 : ¬ 731827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731839 : Nat.Prime 731839 := by norm_num
theorem hc1731839 : (K28Cubic.c1 : ZMod 731839) ≠ 0 := by decide
theorem hpExp731839 : ¬ 731839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731851 : Nat.Prime 731851 := by norm_num
theorem hc1731851 : (K28Cubic.c1 : ZMod 731851) ≠ 0 := by decide
theorem hpExp731851 : ¬ 731851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731893 : Nat.Prime 731893 := by norm_num
theorem hc1731893 : (K28Cubic.c1 : ZMod 731893) ≠ 0 := by decide
theorem hpExp731893 : ¬ 731893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731909 : Nat.Prime 731909 := by norm_num
theorem hc1731909 : (K28Cubic.c1 : ZMod 731909) ≠ 0 := by decide
theorem hpExp731909 : ¬ 731909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731911 : Nat.Prime 731911 := by norm_num
theorem hc1731911 : (K28Cubic.c1 : ZMod 731911) ≠ 0 := by decide
theorem hpExp731911 : ¬ 731911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731923 : Nat.Prime 731923 := by norm_num
theorem hc1731923 : (K28Cubic.c1 : ZMod 731923) ≠ 0 := by decide
theorem hpExp731923 : ¬ 731923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731933 : Nat.Prime 731933 := by norm_num
theorem hc1731933 : (K28Cubic.c1 : ZMod 731933) ≠ 0 := by decide
theorem hpExp731933 : ¬ 731933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp731999 : Nat.Prime 731999 := by norm_num
theorem hc1731999 : (K28Cubic.c1 : ZMod 731999) ≠ 0 := by decide
theorem hpExp731999 : ¬ 731999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 731999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732023 : Nat.Prime 732023 := by norm_num
theorem hc1732023 : (K28Cubic.c1 : ZMod 732023) ≠ 0 := by decide
theorem hpExp732023 : ¬ 732023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732029 : Nat.Prime 732029 := by norm_num
theorem hc1732029 : (K28Cubic.c1 : ZMod 732029) ≠ 0 := by decide
theorem hpExp732029 : ¬ 732029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732041 : Nat.Prime 732041 := by norm_num
theorem hc1732041 : (K28Cubic.c1 : ZMod 732041) ≠ 0 := by decide
theorem hpExp732041 : ¬ 732041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732079 : Nat.Prime 732079 := by norm_num
theorem hc1732079 : (K28Cubic.c1 : ZMod 732079) ≠ 0 := by decide
theorem hpExp732079 : ¬ 732079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732097 : Nat.Prime 732097 := by norm_num
theorem hc1732097 : (K28Cubic.c1 : ZMod 732097) ≠ 0 := by decide
theorem hpExp732097 : ¬ 732097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732133 : Nat.Prime 732133 := by norm_num
theorem hc1732133 : (K28Cubic.c1 : ZMod 732133) ≠ 0 := by decide
theorem hpExp732133 : ¬ 732133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732169 : Nat.Prime 732169 := by norm_num
theorem hc1732169 : (K28Cubic.c1 : ZMod 732169) ≠ 0 := by decide
theorem hpExp732169 : ¬ 732169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732181 : Nat.Prime 732181 := by norm_num
theorem hc1732181 : (K28Cubic.c1 : ZMod 732181) ≠ 0 := by decide
theorem hpExp732181 : ¬ 732181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732187 : Nat.Prime 732187 := by norm_num
theorem hc1732187 : (K28Cubic.c1 : ZMod 732187) ≠ 0 := by decide
theorem hpExp732187 : ¬ 732187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732191 : Nat.Prime 732191 := by norm_num
theorem hc1732191 : (K28Cubic.c1 : ZMod 732191) ≠ 0 := by decide
theorem hpExp732191 : ¬ 732191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732197 : Nat.Prime 732197 := by norm_num
theorem hc1732197 : (K28Cubic.c1 : ZMod 732197) ≠ 0 := by decide
theorem hpExp732197 : ¬ 732197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732211 : Nat.Prime 732211 := by norm_num
theorem hc1732211 : (K28Cubic.c1 : ZMod 732211) ≠ 0 := by decide
theorem hpExp732211 : ¬ 732211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732217 : Nat.Prime 732217 := by norm_num
theorem hc1732217 : (K28Cubic.c1 : ZMod 732217) ≠ 0 := by decide
theorem hpExp732217 : ¬ 732217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732229 : Nat.Prime 732229 := by norm_num
theorem hc1732229 : (K28Cubic.c1 : ZMod 732229) ≠ 0 := by decide
theorem hpExp732229 : ¬ 732229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732239 : Nat.Prime 732239 := by norm_num
theorem hc1732239 : (K28Cubic.c1 : ZMod 732239) ≠ 0 := by decide
theorem hpExp732239 : ¬ 732239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732283 : Nat.Prime 732283 := by norm_num
theorem hc1732283 : (K28Cubic.c1 : ZMod 732283) ≠ 0 := by decide
theorem hpExp732283 : ¬ 732283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732287 : Nat.Prime 732287 := by norm_num
theorem hc1732287 : (K28Cubic.c1 : ZMod 732287) ≠ 0 := by decide
theorem hpExp732287 : ¬ 732287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732293 : Nat.Prime 732293 := by norm_num
theorem hc1732293 : (K28Cubic.c1 : ZMod 732293) ≠ 0 := by decide
theorem hpExp732293 : ¬ 732293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732299 : Nat.Prime 732299 := by norm_num
theorem hc1732299 : (K28Cubic.c1 : ZMod 732299) ≠ 0 := by decide
theorem hpExp732299 : ¬ 732299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732311 : Nat.Prime 732311 := by norm_num
theorem hc1732311 : (K28Cubic.c1 : ZMod 732311) ≠ 0 := by decide
theorem hpExp732311 : ¬ 732311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732331 : Nat.Prime 732331 := by norm_num
theorem hc1732331 : (K28Cubic.c1 : ZMod 732331) ≠ 0 := by decide
theorem hpExp732331 : ¬ 732331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732373 : Nat.Prime 732373 := by norm_num
theorem hc1732373 : (K28Cubic.c1 : ZMod 732373) ≠ 0 := by decide
theorem hpExp732373 : ¬ 732373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732439 : Nat.Prime 732439 := by norm_num
theorem hc1732439 : (K28Cubic.c1 : ZMod 732439) ≠ 0 := by decide
theorem hpExp732439 : ¬ 732439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732449 : Nat.Prime 732449 := by norm_num
theorem hc1732449 : (K28Cubic.c1 : ZMod 732449) ≠ 0 := by decide
theorem hpExp732449 : ¬ 732449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732461 : Nat.Prime 732461 := by norm_num
theorem hc1732461 : (K28Cubic.c1 : ZMod 732461) ≠ 0 := by decide
theorem hpExp732461 : ¬ 732461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732491 : Nat.Prime 732491 := by norm_num
theorem hc1732491 : (K28Cubic.c1 : ZMod 732491) ≠ 0 := by decide
theorem hpExp732491 : ¬ 732491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732509 : Nat.Prime 732509 := by norm_num
theorem hc1732509 : (K28Cubic.c1 : ZMod 732509) ≠ 0 := by decide
theorem hpExp732509 : ¬ 732509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732533 : Nat.Prime 732533 := by norm_num
theorem hc1732533 : (K28Cubic.c1 : ZMod 732533) ≠ 0 := by decide
theorem hpExp732533 : ¬ 732533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732541 : Nat.Prime 732541 := by norm_num
theorem hc1732541 : (K28Cubic.c1 : ZMod 732541) ≠ 0 := by decide
theorem hpExp732541 : ¬ 732541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732601 : Nat.Prime 732601 := by norm_num
theorem hc1732601 : (K28Cubic.c1 : ZMod 732601) ≠ 0 := by decide
theorem hpExp732601 : ¬ 732601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732617 : Nat.Prime 732617 := by norm_num
theorem hc1732617 : (K28Cubic.c1 : ZMod 732617) ≠ 0 := by decide
theorem hpExp732617 : ¬ 732617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732631 : Nat.Prime 732631 := by norm_num
theorem hc1732631 : (K28Cubic.c1 : ZMod 732631) ≠ 0 := by decide
theorem hpExp732631 : ¬ 732631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732653 : Nat.Prime 732653 := by norm_num
theorem hc1732653 : (K28Cubic.c1 : ZMod 732653) ≠ 0 := by decide
theorem hpExp732653 : ¬ 732653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732673 : Nat.Prime 732673 := by norm_num
theorem hc1732673 : (K28Cubic.c1 : ZMod 732673) ≠ 0 := by decide
theorem hpExp732673 : ¬ 732673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732689 : Nat.Prime 732689 := by norm_num
theorem hc1732689 : (K28Cubic.c1 : ZMod 732689) ≠ 0 := by decide
theorem hpExp732689 : ¬ 732689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732703 : Nat.Prime 732703 := by norm_num
theorem hc1732703 : (K28Cubic.c1 : ZMod 732703) ≠ 0 := by decide
theorem hpExp732703 : ¬ 732703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732731 : Nat.Prime 732731 := by norm_num
theorem hc1732731 : (K28Cubic.c1 : ZMod 732731) ≠ 0 := by decide
theorem hpExp732731 : ¬ 732731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732749 : Nat.Prime 732749 := by norm_num
theorem hc1732749 : (K28Cubic.c1 : ZMod 732749) ≠ 0 := by decide
theorem hpExp732749 : ¬ 732749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732761 : Nat.Prime 732761 := by norm_num
theorem hc1732761 : (K28Cubic.c1 : ZMod 732761) ≠ 0 := by decide
theorem hpExp732761 : ¬ 732761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732769 : Nat.Prime 732769 := by norm_num
theorem hc1732769 : (K28Cubic.c1 : ZMod 732769) ≠ 0 := by decide
theorem hpExp732769 : ¬ 732769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732829 : Nat.Prime 732829 := by norm_num
theorem hc1732829 : (K28Cubic.c1 : ZMod 732829) ≠ 0 := by decide
theorem hpExp732829 : ¬ 732829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732833 : Nat.Prime 732833 := by norm_num
theorem hc1732833 : (K28Cubic.c1 : ZMod 732833) ≠ 0 := by decide
theorem hpExp732833 : ¬ 732833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732863 : Nat.Prime 732863 := by norm_num
theorem hc1732863 : (K28Cubic.c1 : ZMod 732863) ≠ 0 := by decide
theorem hpExp732863 : ¬ 732863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732877 : Nat.Prime 732877 := by norm_num
theorem hc1732877 : (K28Cubic.c1 : ZMod 732877) ≠ 0 := by decide
theorem hpExp732877 : ¬ 732877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732911 : Nat.Prime 732911 := by norm_num
theorem hc1732911 : (K28Cubic.c1 : ZMod 732911) ≠ 0 := by decide
theorem hpExp732911 : ¬ 732911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732923 : Nat.Prime 732923 := by norm_num
theorem hc1732923 : (K28Cubic.c1 : ZMod 732923) ≠ 0 := by decide
theorem hpExp732923 : ¬ 732923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732943 : Nat.Prime 732943 := by norm_num
theorem hc1732943 : (K28Cubic.c1 : ZMod 732943) ≠ 0 := by decide
theorem hpExp732943 : ¬ 732943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732967 : Nat.Prime 732967 := by norm_num
theorem hc1732967 : (K28Cubic.c1 : ZMod 732967) ≠ 0 := by decide
theorem hpExp732967 : ¬ 732967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp732971 : Nat.Prime 732971 := by norm_num
theorem hc1732971 : (K28Cubic.c1 : ZMod 732971) ≠ 0 := by decide
theorem hpExp732971 : ¬ 732971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 732971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733003 : Nat.Prime 733003 := by norm_num
theorem hc1733003 : (K28Cubic.c1 : ZMod 733003) ≠ 0 := by decide
theorem hpExp733003 : ¬ 733003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733009 : Nat.Prime 733009 := by norm_num
theorem hc1733009 : (K28Cubic.c1 : ZMod 733009) ≠ 0 := by decide
theorem hpExp733009 : ¬ 733009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733097 : Nat.Prime 733097 := by norm_num
theorem hc1733097 : (K28Cubic.c1 : ZMod 733097) ≠ 0 := by decide
theorem hpExp733097 : ¬ 733097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733111 : Nat.Prime 733111 := by norm_num
theorem hc1733111 : (K28Cubic.c1 : ZMod 733111) ≠ 0 := by decide
theorem hpExp733111 : ¬ 733111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733123 : Nat.Prime 733123 := by norm_num
theorem hc1733123 : (K28Cubic.c1 : ZMod 733123) ≠ 0 := by decide
theorem hpExp733123 : ¬ 733123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733127 : Nat.Prime 733127 := by norm_num
theorem hc1733127 : (K28Cubic.c1 : ZMod 733127) ≠ 0 := by decide
theorem hpExp733127 : ¬ 733127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733133 : Nat.Prime 733133 := by norm_num
theorem hc1733133 : (K28Cubic.c1 : ZMod 733133) ≠ 0 := by decide
theorem hpExp733133 : ¬ 733133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733141 : Nat.Prime 733141 := by norm_num
theorem hc1733141 : (K28Cubic.c1 : ZMod 733141) ≠ 0 := by decide
theorem hpExp733141 : ¬ 733141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733147 : Nat.Prime 733147 := by norm_num
theorem hc1733147 : (K28Cubic.c1 : ZMod 733147) ≠ 0 := by decide
theorem hpExp733147 : ¬ 733147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733157 : Nat.Prime 733157 := by norm_num
theorem hc1733157 : (K28Cubic.c1 : ZMod 733157) ≠ 0 := by decide
theorem hpExp733157 : ¬ 733157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733169 : Nat.Prime 733169 := by norm_num
theorem hc1733169 : (K28Cubic.c1 : ZMod 733169) ≠ 0 := by decide
theorem hpExp733169 : ¬ 733169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733177 : Nat.Prime 733177 := by norm_num
theorem hc1733177 : (K28Cubic.c1 : ZMod 733177) ≠ 0 := by decide
theorem hpExp733177 : ¬ 733177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733189 : Nat.Prime 733189 := by norm_num
theorem hc1733189 : (K28Cubic.c1 : ZMod 733189) ≠ 0 := by decide
theorem hpExp733189 : ¬ 733189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733277 : Nat.Prime 733277 := by norm_num
theorem hc1733277 : (K28Cubic.c1 : ZMod 733277) ≠ 0 := by decide
theorem hpExp733277 : ¬ 733277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733283 : Nat.Prime 733283 := by norm_num
theorem hc1733283 : (K28Cubic.c1 : ZMod 733283) ≠ 0 := by decide
theorem hpExp733283 : ¬ 733283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733301 : Nat.Prime 733301 := by norm_num
theorem hc1733301 : (K28Cubic.c1 : ZMod 733301) ≠ 0 := by decide
theorem hpExp733301 : ¬ 733301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733307 : Nat.Prime 733307 := by norm_num
theorem hc1733307 : (K28Cubic.c1 : ZMod 733307) ≠ 0 := by decide
theorem hpExp733307 : ¬ 733307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733321 : Nat.Prime 733321 := by norm_num
theorem hc1733321 : (K28Cubic.c1 : ZMod 733321) ≠ 0 := by decide
theorem hpExp733321 : ¬ 733321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733331 : Nat.Prime 733331 := by norm_num
theorem hc1733331 : (K28Cubic.c1 : ZMod 733331) ≠ 0 := by decide
theorem hpExp733331 : ¬ 733331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733339 : Nat.Prime 733339 := by norm_num
theorem hc1733339 : (K28Cubic.c1 : ZMod 733339) ≠ 0 := by decide
theorem hpExp733339 : ¬ 733339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733373 : Nat.Prime 733373 := by norm_num
theorem hc1733373 : (K28Cubic.c1 : ZMod 733373) ≠ 0 := by decide
theorem hpExp733373 : ¬ 733373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733387 : Nat.Prime 733387 := by norm_num
theorem hc1733387 : (K28Cubic.c1 : ZMod 733387) ≠ 0 := by decide
theorem hpExp733387 : ¬ 733387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733393 : Nat.Prime 733393 := by norm_num
theorem hc1733393 : (K28Cubic.c1 : ZMod 733393) ≠ 0 := by decide
theorem hpExp733393 : ¬ 733393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733399 : Nat.Prime 733399 := by norm_num
theorem hc1733399 : (K28Cubic.c1 : ZMod 733399) ≠ 0 := by decide
theorem hpExp733399 : ¬ 733399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733409 : Nat.Prime 733409 := by norm_num
theorem hc1733409 : (K28Cubic.c1 : ZMod 733409) ≠ 0 := by decide
theorem hpExp733409 : ¬ 733409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733459 : Nat.Prime 733459 := by norm_num
theorem hc1733459 : (K28Cubic.c1 : ZMod 733459) ≠ 0 := by decide
theorem hpExp733459 : ¬ 733459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733511 : Nat.Prime 733511 := by norm_num
theorem hc1733511 : (K28Cubic.c1 : ZMod 733511) ≠ 0 := by decide
theorem hpExp733511 : ¬ 733511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733517 : Nat.Prime 733517 := by norm_num
theorem hc1733517 : (K28Cubic.c1 : ZMod 733517) ≠ 0 := by decide
theorem hpExp733517 : ¬ 733517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733519 : Nat.Prime 733519 := by norm_num
theorem hc1733519 : (K28Cubic.c1 : ZMod 733519) ≠ 0 := by decide
theorem hpExp733519 : ¬ 733519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733561 : Nat.Prime 733561 := by norm_num
theorem hc1733561 : (K28Cubic.c1 : ZMod 733561) ≠ 0 := by decide
theorem hpExp733561 : ¬ 733561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733591 : Nat.Prime 733591 := by norm_num
theorem hc1733591 : (K28Cubic.c1 : ZMod 733591) ≠ 0 := by decide
theorem hpExp733591 : ¬ 733591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733619 : Nat.Prime 733619 := by norm_num
theorem hc1733619 : (K28Cubic.c1 : ZMod 733619) ≠ 0 := by decide
theorem hpExp733619 : ¬ 733619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733639 : Nat.Prime 733639 := by norm_num
theorem hc1733639 : (K28Cubic.c1 : ZMod 733639) ≠ 0 := by decide
theorem hpExp733639 : ¬ 733639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733651 : Nat.Prime 733651 := by norm_num
theorem hc1733651 : (K28Cubic.c1 : ZMod 733651) ≠ 0 := by decide
theorem hpExp733651 : ¬ 733651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733687 : Nat.Prime 733687 := by norm_num
theorem hc1733687 : (K28Cubic.c1 : ZMod 733687) ≠ 0 := by decide
theorem hpExp733687 : ¬ 733687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733697 : Nat.Prime 733697 := by norm_num
theorem hc1733697 : (K28Cubic.c1 : ZMod 733697) ≠ 0 := by decide
theorem hpExp733697 : ¬ 733697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733741 : Nat.Prime 733741 := by norm_num
theorem hc1733741 : (K28Cubic.c1 : ZMod 733741) ≠ 0 := by decide
theorem hpExp733741 : ¬ 733741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733751 : Nat.Prime 733751 := by norm_num
theorem hc1733751 : (K28Cubic.c1 : ZMod 733751) ≠ 0 := by decide
theorem hpExp733751 : ¬ 733751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733753 : Nat.Prime 733753 := by norm_num
theorem hc1733753 : (K28Cubic.c1 : ZMod 733753) ≠ 0 := by decide
theorem hpExp733753 : ¬ 733753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733757 : Nat.Prime 733757 := by norm_num
theorem hc1733757 : (K28Cubic.c1 : ZMod 733757) ≠ 0 := by decide
theorem hpExp733757 : ¬ 733757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733793 : Nat.Prime 733793 := by norm_num
theorem hc1733793 : (K28Cubic.c1 : ZMod 733793) ≠ 0 := by decide
theorem hpExp733793 : ¬ 733793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733807 : Nat.Prime 733807 := by norm_num
theorem hc1733807 : (K28Cubic.c1 : ZMod 733807) ≠ 0 := by decide
theorem hpExp733807 : ¬ 733807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733813 : Nat.Prime 733813 := by norm_num
theorem hc1733813 : (K28Cubic.c1 : ZMod 733813) ≠ 0 := by decide
theorem hpExp733813 : ¬ 733813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733823 : Nat.Prime 733823 := by norm_num
theorem hc1733823 : (K28Cubic.c1 : ZMod 733823) ≠ 0 := by decide
theorem hpExp733823 : ¬ 733823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733841 : Nat.Prime 733841 := by norm_num
theorem hc1733841 : (K28Cubic.c1 : ZMod 733841) ≠ 0 := by decide
theorem hpExp733841 : ¬ 733841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733849 : Nat.Prime 733849 := by norm_num
theorem hc1733849 : (K28Cubic.c1 : ZMod 733849) ≠ 0 := by decide
theorem hpExp733849 : ¬ 733849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733871 : Nat.Prime 733871 := by norm_num
theorem hc1733871 : (K28Cubic.c1 : ZMod 733871) ≠ 0 := by decide
theorem hpExp733871 : ¬ 733871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733879 : Nat.Prime 733879 := by norm_num
theorem hc1733879 : (K28Cubic.c1 : ZMod 733879) ≠ 0 := by decide
theorem hpExp733879 : ¬ 733879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733937 : Nat.Prime 733937 := by norm_num
theorem hc1733937 : (K28Cubic.c1 : ZMod 733937) ≠ 0 := by decide
theorem hpExp733937 : ¬ 733937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733949 : Nat.Prime 733949 := by norm_num
theorem hc1733949 : (K28Cubic.c1 : ZMod 733949) ≠ 0 := by decide
theorem hpExp733949 : ¬ 733949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733963 : Nat.Prime 733963 := by norm_num
theorem hc1733963 : (K28Cubic.c1 : ZMod 733963) ≠ 0 := by decide
theorem hpExp733963 : ¬ 733963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp733981 : Nat.Prime 733981 := by norm_num
theorem hc1733981 : (K28Cubic.c1 : ZMod 733981) ≠ 0 := by decide
theorem hpExp733981 : ¬ 733981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734003 : Nat.Prime 734003 := by norm_num
theorem hc1734003 : (K28Cubic.c1 : ZMod 734003) ≠ 0 := by decide
theorem hpExp734003 : ¬ 734003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734017 : Nat.Prime 734017 := by norm_num
theorem hc1734017 : (K28Cubic.c1 : ZMod 734017) ≠ 0 := by decide
theorem hpExp734017 : ¬ 734017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734021 : Nat.Prime 734021 := by norm_num
theorem hc1734021 : (K28Cubic.c1 : ZMod 734021) ≠ 0 := by decide
theorem hpExp734021 : ¬ 734021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734047 : Nat.Prime 734047 := by norm_num
theorem hc1734047 : (K28Cubic.c1 : ZMod 734047) ≠ 0 := by decide
theorem hpExp734047 : ¬ 734047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734057 : Nat.Prime 734057 := by norm_num
theorem hc1734057 : (K28Cubic.c1 : ZMod 734057) ≠ 0 := by decide
theorem hpExp734057 : ¬ 734057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734087 : Nat.Prime 734087 := by norm_num
theorem hc1734087 : (K28Cubic.c1 : ZMod 734087) ≠ 0 := by decide
theorem hpExp734087 : ¬ 734087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734113 : Nat.Prime 734113 := by norm_num
theorem hc1734113 : (K28Cubic.c1 : ZMod 734113) ≠ 0 := by decide
theorem hpExp734113 : ¬ 734113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734131 : Nat.Prime 734131 := by norm_num
theorem hc1734131 : (K28Cubic.c1 : ZMod 734131) ≠ 0 := by decide
theorem hpExp734131 : ¬ 734131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734143 : Nat.Prime 734143 := by norm_num
theorem hc1734143 : (K28Cubic.c1 : ZMod 734143) ≠ 0 := by decide
theorem hpExp734143 : ¬ 734143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734177 : Nat.Prime 734177 := by norm_num
theorem hc1734177 : (K28Cubic.c1 : ZMod 734177) ≠ 0 := by decide
theorem hpExp734177 : ¬ 734177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734189 : Nat.Prime 734189 := by norm_num
theorem hc1734189 : (K28Cubic.c1 : ZMod 734189) ≠ 0 := by decide
theorem hpExp734189 : ¬ 734189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734197 : Nat.Prime 734197 := by norm_num
theorem hc1734197 : (K28Cubic.c1 : ZMod 734197) ≠ 0 := by decide
theorem hpExp734197 : ¬ 734197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block58624

/-- Raw-root certificates 58624 through 58879; original columns are stored explicitly. -/
def cert58624 : Fin 256 → RootCert := ![
  { original := ⟨58641, by norm_num⟩, p := 730973, hp := Block58624.hp730973, r := 597059, t := 245342, hrt := by decide, hc1 := Block58624.hc1730973, hpExp := Block58624.hpExp730973, ht := by decide },
  { original := ⟨58642, by norm_num⟩, p := 730993, hp := Block58624.hp730993, r := 639897, t := 613733, hrt := by decide, hc1 := Block58624.hc1730993, hpExp := Block58624.hpExp730993, ht := by decide },
  { original := ⟨58643, by norm_num⟩, p := 731033, hp := Block58624.hp731033, r := 299974, t := 245456, hrt := by decide, hc1 := Block58624.hc1731033, hpExp := Block58624.hpExp731033, ht := by decide },
  { original := ⟨58644, by norm_num⟩, p := 731033, hp := Block58624.hp731033, r := 569249, t := 411894, hrt := by decide, hc1 := Block58624.hc1731033, hpExp := Block58624.hpExp731033, ht := by decide },
  { original := ⟨58645, by norm_num⟩, p := 731033, hp := Block58624.hp731033, r := 616217, t := 73683, hrt := by decide, hc1 := Block58624.hc1731033, hpExp := Block58624.hpExp731033, ht := by decide },
  { original := ⟨58646, by norm_num⟩, p := 731041, hp := Block58624.hp731041, r := 411986, t := 153121, hrt := by decide, hc1 := Block58624.hc1731041, hpExp := Block58624.hpExp731041, ht := by decide },
  { original := ⟨58647, by norm_num⟩, p := 731041, hp := Block58624.hp731041, r := 428204, t := 667035, hrt := by decide, hc1 := Block58624.hc1731041, hpExp := Block58624.hpExp731041, ht := by decide },
  { original := ⟨58648, by norm_num⟩, p := 731041, hp := Block58624.hp731041, r := 475694, t := 641926, hrt := by decide, hc1 := Block58624.hc1731041, hpExp := Block58624.hpExp731041, ht := by decide },
  { original := ⟨58649, by norm_num⟩, p := 731047, hp := Block58624.hp731047, r := 22516, t := 368916, hrt := by decide, hc1 := Block58624.hc1731047, hpExp := Block58624.hpExp731047, ht := by decide },
  { original := ⟨58650, by norm_num⟩, p := 731047, hp := Block58624.hp731047, r := 221824, t := 374687, hrt := by decide, hc1 := Block58624.hc1731047, hpExp := Block58624.hpExp731047, ht := by decide },
  { original := ⟨58651, by norm_num⟩, p := 731047, hp := Block58624.hp731047, r := 694773, t := 718491, hrt := by decide, hc1 := Block58624.hc1731047, hpExp := Block58624.hpExp731047, ht := by decide },
  { original := ⟨58652, by norm_num⟩, p := 731053, hp := Block58624.hp731053, r := 55712, t := 33576, hrt := by decide, hc1 := Block58624.hc1731053, hpExp := Block58624.hpExp731053, ht := by decide },
  { original := ⟨58653, by norm_num⟩, p := 731057, hp := Block58624.hp731057, r := 61725, t := 545865, hrt := by decide, hc1 := Block58624.hc1731057, hpExp := Block58624.hpExp731057, ht := by decide },
  { original := ⟨58654, by norm_num⟩, p := 731057, hp := Block58624.hp731057, r := 83135, t := 676256, hrt := by decide, hc1 := Block58624.hc1731057, hpExp := Block58624.hpExp731057, ht := by decide },
  { original := ⟨58655, by norm_num⟩, p := 731057, hp := Block58624.hp731057, r := 453227, t := 239993, hrt := by decide, hc1 := Block58624.hc1731057, hpExp := Block58624.hpExp731057, ht := by decide },
  { original := ⟨58656, by norm_num⟩, p := 731117, hp := Block58624.hp731117, r := 270681, t := 567324, hrt := by decide, hc1 := Block58624.hc1731117, hpExp := Block58624.hpExp731117, ht := by decide },
  { original := ⟨58657, by norm_num⟩, p := 731117, hp := Block58624.hp731117, r := 293494, t := 406339, hrt := by decide, hc1 := Block58624.hc1731117, hpExp := Block58624.hpExp731117, ht := by decide },
  { original := ⟨58658, by norm_num⟩, p := 731117, hp := Block58624.hp731117, r := 629599, t := 488571, hrt := by decide, hc1 := Block58624.hc1731117, hpExp := Block58624.hpExp731117, ht := by decide },
  { original := ⟨58659, by norm_num⟩, p := 731141, hp := Block58624.hp731141, r := 195161, t := 121556, hrt := by decide, hc1 := Block58624.hc1731141, hpExp := Block58624.hpExp731141, ht := by decide },
  { original := ⟨58660, by norm_num⟩, p := 731189, hp := Block58624.hp731189, r := 518998, t := 707037, hrt := by decide, hc1 := Block58624.hc1731189, hpExp := Block58624.hpExp731189, ht := by decide },
  { original := ⟨58661, by norm_num⟩, p := 731209, hp := Block58624.hp731209, r := 119848, t := 188385, hrt := by decide, hc1 := Block58624.hc1731209, hpExp := Block58624.hpExp731209, ht := by decide },
  { original := ⟨58662, by norm_num⟩, p := 731219, hp := Block58624.hp731219, r := 218250, t := 558931, hrt := by decide, hc1 := Block58624.hc1731219, hpExp := Block58624.hpExp731219, ht := by decide },
  { original := ⟨58663, by norm_num⟩, p := 731219, hp := Block58624.hp731219, r := 482009, t := 422722, hrt := by decide, hc1 := Block58624.hc1731219, hpExp := Block58624.hpExp731219, ht := by decide },
  { original := ⟨58664, by norm_num⟩, p := 731219, hp := Block58624.hp731219, r := 494410, t := 480785, hrt := by decide, hc1 := Block58624.hc1731219, hpExp := Block58624.hpExp731219, ht := by decide },
  { original := ⟨58665, by norm_num⟩, p := 731243, hp := Block58624.hp731243, r := 673478, t := 449541, hrt := by decide, hc1 := Block58624.hc1731243, hpExp := Block58624.hpExp731243, ht := by decide },
  { original := ⟨58666, by norm_num⟩, p := 731249, hp := Block58624.hp731249, r := 620911, t := 482498, hrt := by decide, hc1 := Block58624.hc1731249, hpExp := Block58624.hpExp731249, ht := by decide },
  { original := ⟨58667, by norm_num⟩, p := 731257, hp := Block58624.hp731257, r := 23630, t := 507544, hrt := by decide, hc1 := Block58624.hc1731257, hpExp := Block58624.hpExp731257, ht := by decide },
  { original := ⟨58668, by norm_num⟩, p := 731257, hp := Block58624.hp731257, r := 103737, t := 43650, hrt := by decide, hc1 := Block58624.hc1731257, hpExp := Block58624.hpExp731257, ht := by decide },
  { original := ⟨58669, by norm_num⟩, p := 731257, hp := Block58624.hp731257, r := 312463, t := 180063, hrt := by decide, hc1 := Block58624.hc1731257, hpExp := Block58624.hpExp731257, ht := by decide },
  { original := ⟨58670, by norm_num⟩, p := 731267, hp := Block58624.hp731267, r := 24757, t := 220913, hrt := by decide, hc1 := Block58624.hc1731267, hpExp := Block58624.hpExp731267, ht := by decide },
  { original := ⟨58671, by norm_num⟩, p := 731287, hp := Block58624.hp731287, r := 199298, t := 614839, hrt := by decide, hc1 := Block58624.hc1731287, hpExp := Block58624.hpExp731287, ht := by decide },
  { original := ⟨58672, by norm_num⟩, p := 731299, hp := Block58624.hp731299, r := 568191, t := 450005, hrt := by decide, hc1 := Block58624.hc1731299, hpExp := Block58624.hpExp731299, ht := by decide },
  { original := ⟨58673, by norm_num⟩, p := 731327, hp := Block58624.hp731327, r := 598833, t := 169572, hrt := by decide, hc1 := Block58624.hc1731327, hpExp := Block58624.hpExp731327, ht := by decide },
  { original := ⟨58674, by norm_num⟩, p := 731359, hp := Block58624.hp731359, r := 119043, t := 220484, hrt := by decide, hc1 := Block58624.hc1731359, hpExp := Block58624.hpExp731359, ht := by decide },
  { original := ⟨58675, by norm_num⟩, p := 731363, hp := Block58624.hp731363, r := 488277, t := 154231, hrt := by decide, hc1 := Block58624.hc1731363, hpExp := Block58624.hpExp731363, ht := by decide },
  { original := ⟨58676, by norm_num⟩, p := 731389, hp := Block58624.hp731389, r := 107655, t := 383809, hrt := by decide, hc1 := Block58624.hc1731389, hpExp := Block58624.hpExp731389, ht := by decide },
  { original := ⟨58677, by norm_num⟩, p := 731389, hp := Block58624.hp731389, r := 367903, t := 702140, hrt := by decide, hc1 := Block58624.hc1731389, hpExp := Block58624.hpExp731389, ht := by decide },
  { original := ⟨58678, by norm_num⟩, p := 731389, hp := Block58624.hp731389, r := 476761, t := 376829, hrt := by decide, hc1 := Block58624.hc1731389, hpExp := Block58624.hpExp731389, ht := by decide },
  { original := ⟨58679, by norm_num⟩, p := 731413, hp := Block58624.hp731413, r := 1912, t := 513361, hrt := by decide, hc1 := Block58624.hc1731413, hpExp := Block58624.hpExp731413, ht := by decide },
  { original := ⟨58680, by norm_num⟩, p := 731413, hp := Block58624.hp731413, r := 424731, t := 326639, hrt := by decide, hc1 := Block58624.hc1731413, hpExp := Block58624.hpExp731413, ht := by decide },
  { original := ⟨58681, by norm_num⟩, p := 731413, hp := Block58624.hp731413, r := 656976, t := 622826, hrt := by decide, hc1 := Block58624.hc1731413, hpExp := Block58624.hpExp731413, ht := by decide },
  { original := ⟨58682, by norm_num⟩, p := 731447, hp := Block58624.hp731447, r := 540978, t := 61378, hrt := by decide, hc1 := Block58624.hc1731447, hpExp := Block58624.hpExp731447, ht := by decide },
  { original := ⟨58683, by norm_num⟩, p := 731483, hp := Block58624.hp731483, r := 675503, t := 638225, hrt := by decide, hc1 := Block58624.hc1731483, hpExp := Block58624.hpExp731483, ht := by decide },
  { original := ⟨58684, by norm_num⟩, p := 731501, hp := Block58624.hp731501, r := 30961, t := 622552, hrt := by decide, hc1 := Block58624.hc1731501, hpExp := Block58624.hpExp731501, ht := by decide },
  { original := ⟨58685, by norm_num⟩, p := 731503, hp := Block58624.hp731503, r := 457529, t := 698407, hrt := by decide, hc1 := Block58624.hc1731503, hpExp := Block58624.hpExp731503, ht := by decide },
  { original := ⟨58686, by norm_num⟩, p := 731509, hp := Block58624.hp731509, r := 19247, t := 36531, hrt := by decide, hc1 := Block58624.hc1731509, hpExp := Block58624.hpExp731509, ht := by decide },
  { original := ⟨58687, by norm_num⟩, p := 731509, hp := Block58624.hp731509, r := 311466, t := 79235, hrt := by decide, hc1 := Block58624.hc1731509, hpExp := Block58624.hpExp731509, ht := by decide },
  { original := ⟨58688, by norm_num⟩, p := 731509, hp := Block58624.hp731509, r := 618656, t := 615743, hrt := by decide, hc1 := Block58624.hc1731509, hpExp := Block58624.hpExp731509, ht := by decide },
  { original := ⟨58689, by norm_num⟩, p := 731531, hp := Block58624.hp731531, r := 621203, t := 622692, hrt := by decide, hc1 := Block58624.hc1731531, hpExp := Block58624.hpExp731531, ht := by decide },
  { original := ⟨58690, by norm_num⟩, p := 731587, hp := Block58624.hp731587, r := 689680, t := 285889, hrt := by decide, hc1 := Block58624.hc1731587, hpExp := Block58624.hpExp731587, ht := by decide },
  { original := ⟨58691, by norm_num⟩, p := 731593, hp := Block58624.hp731593, r := 54911, t := 294038, hrt := by decide, hc1 := Block58624.hc1731593, hpExp := Block58624.hpExp731593, ht := by decide },
  { original := ⟨58692, by norm_num⟩, p := 731603, hp := Block58624.hp731603, r := 270712, t := 287530, hrt := by decide, hc1 := Block58624.hc1731603, hpExp := Block58624.hpExp731603, ht := by decide },
  { original := ⟨58693, by norm_num⟩, p := 731611, hp := Block58624.hp731611, r := 311209, t := 296829, hrt := by decide, hc1 := Block58624.hc1731611, hpExp := Block58624.hpExp731611, ht := by decide },
  { original := ⟨58694, by norm_num⟩, p := 731651, hp := Block58624.hp731651, r := 398020, t := 451572, hrt := by decide, hc1 := Block58624.hc1731651, hpExp := Block58624.hpExp731651, ht := by decide },
  { original := ⟨58695, by norm_num⟩, p := 731681, hp := Block58624.hp731681, r := 1396, t := 435429, hrt := by decide, hc1 := Block58624.hc1731681, hpExp := Block58624.hpExp731681, ht := by decide },
  { original := ⟨58696, by norm_num⟩, p := 731683, hp := Block58624.hp731683, r := 70340, t := 473585, hrt := by decide, hc1 := Block58624.hc1731683, hpExp := Block58624.hpExp731683, ht := by decide },
  { original := ⟨58697, by norm_num⟩, p := 731683, hp := Block58624.hp731683, r := 371416, t := 148626, hrt := by decide, hc1 := Block58624.hc1731683, hpExp := Block58624.hpExp731683, ht := by decide },
  { original := ⟨58698, by norm_num⟩, p := 731683, hp := Block58624.hp731683, r := 484155, t := 109472, hrt := by decide, hc1 := Block58624.hc1731683, hpExp := Block58624.hpExp731683, ht := by decide },
  { original := ⟨58699, by norm_num⟩, p := 731713, hp := Block58624.hp731713, r := 375597, t := 685522, hrt := by decide, hc1 := Block58624.hc1731713, hpExp := Block58624.hpExp731713, ht := by decide },
  { original := ⟨58700, by norm_num⟩, p := 731719, hp := Block58624.hp731719, r := 32318, t := 545933, hrt := by decide, hc1 := Block58624.hc1731719, hpExp := Block58624.hpExp731719, ht := by decide },
  { original := ⟨58701, by norm_num⟩, p := 731729, hp := Block58624.hp731729, r := 206232, t := 523734, hrt := by decide, hc1 := Block58624.hc1731729, hpExp := Block58624.hpExp731729, ht := by decide },
  { original := ⟨58702, by norm_num⟩, p := 731737, hp := Block58624.hp731737, r := 424246, t := 136907, hrt := by decide, hc1 := Block58624.hc1731737, hpExp := Block58624.hpExp731737, ht := by decide },
  { original := ⟨58703, by norm_num⟩, p := 731761, hp := Block58624.hp731761, r := 475599, t := 693122, hrt := by decide, hc1 := Block58624.hc1731761, hpExp := Block58624.hpExp731761, ht := by decide },
  { original := ⟨58704, by norm_num⟩, p := 731803, hp := Block58624.hp731803, r := 120928, t := 329843, hrt := by decide, hc1 := Block58624.hc1731803, hpExp := Block58624.hpExp731803, ht := by decide },
  { original := ⟨58705, by norm_num⟩, p := 731807, hp := Block58624.hp731807, r := 213042, t := 563253, hrt := by decide, hc1 := Block58624.hc1731807, hpExp := Block58624.hpExp731807, ht := by decide },
  { original := ⟨58706, by norm_num⟩, p := 731807, hp := Block58624.hp731807, r := 354782, t := 615560, hrt := by decide, hc1 := Block58624.hc1731807, hpExp := Block58624.hpExp731807, ht := by decide },
  { original := ⟨58707, by norm_num⟩, p := 731807, hp := Block58624.hp731807, r := 386750, t := 284801, hrt := by decide, hc1 := Block58624.hc1731807, hpExp := Block58624.hpExp731807, ht := by decide },
  { original := ⟨58708, by norm_num⟩, p := 731821, hp := Block58624.hp731821, r := 7026, t := 190591, hrt := by decide, hc1 := Block58624.hc1731821, hpExp := Block58624.hpExp731821, ht := by decide },
  { original := ⟨58709, by norm_num⟩, p := 731827, hp := Block58624.hp731827, r := 461112, t := 623890, hrt := by decide, hc1 := Block58624.hc1731827, hpExp := Block58624.hpExp731827, ht := by decide },
  { original := ⟨58710, by norm_num⟩, p := 731839, hp := Block58624.hp731839, r := 623353, t := 31212, hrt := by decide, hc1 := Block58624.hc1731839, hpExp := Block58624.hpExp731839, ht := by decide },
  { original := ⟨58711, by norm_num⟩, p := 731851, hp := Block58624.hp731851, r := 722802, t := 121686, hrt := by decide, hc1 := Block58624.hc1731851, hpExp := Block58624.hpExp731851, ht := by decide },
  { original := ⟨58712, by norm_num⟩, p := 731893, hp := Block58624.hp731893, r := 331472, t := 470478, hrt := by decide, hc1 := Block58624.hc1731893, hpExp := Block58624.hpExp731893, ht := by decide },
  { original := ⟨58713, by norm_num⟩, p := 731893, hp := Block58624.hp731893, r := 369795, t := 106959, hrt := by decide, hc1 := Block58624.hc1731893, hpExp := Block58624.hpExp731893, ht := by decide },
  { original := ⟨58714, by norm_num⟩, p := 731893, hp := Block58624.hp731893, r := 381859, t := 154456, hrt := by decide, hc1 := Block58624.hc1731893, hpExp := Block58624.hpExp731893, ht := by decide },
  { original := ⟨58715, by norm_num⟩, p := 731909, hp := Block58624.hp731909, r := 343970, t := 143267, hrt := by decide, hc1 := Block58624.hc1731909, hpExp := Block58624.hpExp731909, ht := by decide },
  { original := ⟨58716, by norm_num⟩, p := 731909, hp := Block58624.hp731909, r := 492294, t := 281996, hrt := by decide, hc1 := Block58624.hc1731909, hpExp := Block58624.hpExp731909, ht := by decide },
  { original := ⟨58717, by norm_num⟩, p := 731909, hp := Block58624.hp731909, r := 566949, t := 306646, hrt := by decide, hc1 := Block58624.hc1731909, hpExp := Block58624.hpExp731909, ht := by decide },
  { original := ⟨58718, by norm_num⟩, p := 731911, hp := Block58624.hp731911, r := 259388, t := 281569, hrt := by decide, hc1 := Block58624.hc1731911, hpExp := Block58624.hpExp731911, ht := by decide },
  { original := ⟨58719, by norm_num⟩, p := 731911, hp := Block58624.hp731911, r := 650468, t := 114144, hrt := by decide, hc1 := Block58624.hc1731911, hpExp := Block58624.hpExp731911, ht := by decide },
  { original := ⟨58720, by norm_num⟩, p := 731911, hp := Block58624.hp731911, r := 730776, t := 336198, hrt := by decide, hc1 := Block58624.hc1731911, hpExp := Block58624.hpExp731911, ht := by decide },
  { original := ⟨58721, by norm_num⟩, p := 731923, hp := Block58624.hp731923, r := 319961, t := 566715, hrt := by decide, hc1 := Block58624.hc1731923, hpExp := Block58624.hpExp731923, ht := by decide },
  { original := ⟨58722, by norm_num⟩, p := 731933, hp := Block58624.hp731933, r := 350493, t := 210967, hrt := by decide, hc1 := Block58624.hc1731933, hpExp := Block58624.hpExp731933, ht := by decide },
  { original := ⟨58723, by norm_num⟩, p := 731999, hp := Block58624.hp731999, r := 137627, t := 639680, hrt := by decide, hc1 := Block58624.hc1731999, hpExp := Block58624.hpExp731999, ht := by decide },
  { original := ⟨58724, by norm_num⟩, p := 732023, hp := Block58624.hp732023, r := 306886, t := 494991, hrt := by decide, hc1 := Block58624.hc1732023, hpExp := Block58624.hpExp732023, ht := by decide },
  { original := ⟨58725, by norm_num⟩, p := 732023, hp := Block58624.hp732023, r := 688903, t := 653950, hrt := by decide, hc1 := Block58624.hc1732023, hpExp := Block58624.hpExp732023, ht := by decide },
  { original := ⟨58726, by norm_num⟩, p := 732023, hp := Block58624.hp732023, r := 726065, t := 315105, hrt := by decide, hc1 := Block58624.hc1732023, hpExp := Block58624.hpExp732023, ht := by decide },
  { original := ⟨58727, by norm_num⟩, p := 732029, hp := Block58624.hp732029, r := 375563, t := 51397, hrt := by decide, hc1 := Block58624.hc1732029, hpExp := Block58624.hpExp732029, ht := by decide },
  { original := ⟨58728, by norm_num⟩, p := 732041, hp := Block58624.hp732041, r := 420460, t := 502650, hrt := by decide, hc1 := Block58624.hc1732041, hpExp := Block58624.hpExp732041, ht := by decide },
  { original := ⟨58729, by norm_num⟩, p := 732079, hp := Block58624.hp732079, r := 3673, t := 313673, hrt := by decide, hc1 := Block58624.hc1732079, hpExp := Block58624.hpExp732079, ht := by decide },
  { original := ⟨58730, by norm_num⟩, p := 732079, hp := Block58624.hp732079, r := 25018, t := 687703, hrt := by decide, hc1 := Block58624.hc1732079, hpExp := Block58624.hpExp732079, ht := by decide },
  { original := ⟨58731, by norm_num⟩, p := 732079, hp := Block58624.hp732079, r := 651007, t := 462782, hrt := by decide, hc1 := Block58624.hc1732079, hpExp := Block58624.hpExp732079, ht := by decide },
  { original := ⟨58732, by norm_num⟩, p := 732097, hp := Block58624.hp732097, r := 593900, t := 83735, hrt := by decide, hc1 := Block58624.hc1732097, hpExp := Block58624.hpExp732097, ht := by decide },
  { original := ⟨58733, by norm_num⟩, p := 732133, hp := Block58624.hp732133, r := 54510, t := 642759, hrt := by decide, hc1 := Block58624.hc1732133, hpExp := Block58624.hpExp732133, ht := by decide },
  { original := ⟨58734, by norm_num⟩, p := 732169, hp := Block58624.hp732169, r := 31368, t := 68873, hrt := by decide, hc1 := Block58624.hc1732169, hpExp := Block58624.hpExp732169, ht := by decide },
  { original := ⟨58735, by norm_num⟩, p := 732181, hp := Block58624.hp732181, r := 150340, t := 292392, hrt := by decide, hc1 := Block58624.hc1732181, hpExp := Block58624.hpExp732181, ht := by decide },
  { original := ⟨58736, by norm_num⟩, p := 732187, hp := Block58624.hp732187, r := 370753, t := 169422, hrt := by decide, hc1 := Block58624.hc1732187, hpExp := Block58624.hpExp732187, ht := by decide },
  { original := ⟨58737, by norm_num⟩, p := 732191, hp := Block58624.hp732191, r := 124045, t := 67949, hrt := by decide, hc1 := Block58624.hc1732191, hpExp := Block58624.hpExp732191, ht := by decide },
  { original := ⟨58738, by norm_num⟩, p := 732191, hp := Block58624.hp732191, r := 571037, t := 454970, hrt := by decide, hc1 := Block58624.hc1732191, hpExp := Block58624.hpExp732191, ht := by decide },
  { original := ⟨58739, by norm_num⟩, p := 732191, hp := Block58624.hp732191, r := 647506, t := 209272, hrt := by decide, hc1 := Block58624.hc1732191, hpExp := Block58624.hpExp732191, ht := by decide },
  { original := ⟨58740, by norm_num⟩, p := 732197, hp := Block58624.hp732197, r := 647106, t := 670094, hrt := by decide, hc1 := Block58624.hc1732197, hpExp := Block58624.hpExp732197, ht := by decide },
  { original := ⟨58741, by norm_num⟩, p := 732211, hp := Block58624.hp732211, r := 500373, t := 375373, hrt := by decide, hc1 := Block58624.hc1732211, hpExp := Block58624.hpExp732211, ht := by decide },
  { original := ⟨58742, by norm_num⟩, p := 732217, hp := Block58624.hp732217, r := 523517, t := 564908, hrt := by decide, hc1 := Block58624.hc1732217, hpExp := Block58624.hpExp732217, ht := by decide },
  { original := ⟨58743, by norm_num⟩, p := 732217, hp := Block58624.hp732217, r := 529970, t := 453166, hrt := by decide, hc1 := Block58624.hc1732217, hpExp := Block58624.hpExp732217, ht := by decide },
  { original := ⟨58744, by norm_num⟩, p := 732217, hp := Block58624.hp732217, r := 576075, t := 446360, hrt := by decide, hc1 := Block58624.hc1732217, hpExp := Block58624.hpExp732217, ht := by decide },
  { original := ⟨58745, by norm_num⟩, p := 732229, hp := Block58624.hp732229, r := 289515, t := 106535, hrt := by decide, hc1 := Block58624.hc1732229, hpExp := Block58624.hpExp732229, ht := by decide },
  { original := ⟨58746, by norm_num⟩, p := 732239, hp := Block58624.hp732239, r := 129246, t := 179754, hrt := by decide, hc1 := Block58624.hc1732239, hpExp := Block58624.hpExp732239, ht := by decide },
  { original := ⟨58747, by norm_num⟩, p := 732283, hp := Block58624.hp732283, r := 172737, t := 493884, hrt := by decide, hc1 := Block58624.hc1732283, hpExp := Block58624.hpExp732283, ht := by decide },
  { original := ⟨58748, by norm_num⟩, p := 732283, hp := Block58624.hp732283, r := 530902, t := 148008, hrt := by decide, hc1 := Block58624.hc1732283, hpExp := Block58624.hpExp732283, ht := by decide },
  { original := ⟨58749, by norm_num⟩, p := 732283, hp := Block58624.hp732283, r := 558404, t := 90391, hrt := by decide, hc1 := Block58624.hc1732283, hpExp := Block58624.hpExp732283, ht := by decide },
  { original := ⟨58750, by norm_num⟩, p := 732287, hp := Block58624.hp732287, r := 188374, t := 689796, hrt := by decide, hc1 := Block58624.hc1732287, hpExp := Block58624.hpExp732287, ht := by decide },
  { original := ⟨58751, by norm_num⟩, p := 732293, hp := Block58624.hp732293, r := 176737, t := 172315, hrt := by decide, hc1 := Block58624.hc1732293, hpExp := Block58624.hpExp732293, ht := by decide },
  { original := ⟨58752, by norm_num⟩, p := 732299, hp := Block58624.hp732299, r := 255249, t := 39508, hrt := by decide, hc1 := Block58624.hc1732299, hpExp := Block58624.hpExp732299, ht := by decide },
  { original := ⟨58753, by norm_num⟩, p := 732311, hp := Block58624.hp732311, r := 322513, t := 165175, hrt := by decide, hc1 := Block58624.hc1732311, hpExp := Block58624.hpExp732311, ht := by decide },
  { original := ⟨58754, by norm_num⟩, p := 732331, hp := Block58624.hp732331, r := 179997, t := 27492, hrt := by decide, hc1 := Block58624.hc1732331, hpExp := Block58624.hpExp732331, ht := by decide },
  { original := ⟨58755, by norm_num⟩, p := 732373, hp := Block58624.hp732373, r := 6930, t := 150516, hrt := by decide, hc1 := Block58624.hc1732373, hpExp := Block58624.hpExp732373, ht := by decide },
  { original := ⟨58756, by norm_num⟩, p := 732373, hp := Block58624.hp732373, r := 330808, t := 256850, hrt := by decide, hc1 := Block58624.hc1732373, hpExp := Block58624.hpExp732373, ht := by decide },
  { original := ⟨58757, by norm_num⟩, p := 732373, hp := Block58624.hp732373, r := 553240, t := 325007, hrt := by decide, hc1 := Block58624.hc1732373, hpExp := Block58624.hpExp732373, ht := by decide },
  { original := ⟨58758, by norm_num⟩, p := 732439, hp := Block58624.hp732439, r := 402964, t := 113010, hrt := by decide, hc1 := Block58624.hc1732439, hpExp := Block58624.hpExp732439, ht := by decide },
  { original := ⟨58759, by norm_num⟩, p := 732449, hp := Block58624.hp732449, r := 624670, t := 689038, hrt := by decide, hc1 := Block58624.hc1732449, hpExp := Block58624.hpExp732449, ht := by decide },
  { original := ⟨58760, by norm_num⟩, p := 732461, hp := Block58624.hp732461, r := 89904, t := 113257, hrt := by decide, hc1 := Block58624.hc1732461, hpExp := Block58624.hpExp732461, ht := by decide },
  { original := ⟨58761, by norm_num⟩, p := 732491, hp := Block58624.hp732491, r := 505170, t := 149844, hrt := by decide, hc1 := Block58624.hc1732491, hpExp := Block58624.hpExp732491, ht := by decide },
  { original := ⟨58762, by norm_num⟩, p := 732509, hp := Block58624.hp732509, r := 605485, t := 145977, hrt := by decide, hc1 := Block58624.hc1732509, hpExp := Block58624.hpExp732509, ht := by decide },
  { original := ⟨58763, by norm_num⟩, p := 732533, hp := Block58624.hp732533, r := 372860, t := 4568, hrt := by decide, hc1 := Block58624.hc1732533, hpExp := Block58624.hpExp732533, ht := by decide },
  { original := ⟨58764, by norm_num⟩, p := 732541, hp := Block58624.hp732541, r := 41673, t := 429868, hrt := by decide, hc1 := Block58624.hc1732541, hpExp := Block58624.hpExp732541, ht := by decide },
  { original := ⟨58765, by norm_num⟩, p := 732601, hp := Block58624.hp732601, r := 51996, t := 521295, hrt := by decide, hc1 := Block58624.hc1732601, hpExp := Block58624.hpExp732601, ht := by decide },
  { original := ⟨58766, by norm_num⟩, p := 732601, hp := Block58624.hp732601, r := 552799, t := 710859, hrt := by decide, hc1 := Block58624.hc1732601, hpExp := Block58624.hpExp732601, ht := by decide },
  { original := ⟨58767, by norm_num⟩, p := 732601, hp := Block58624.hp732601, r := 728376, t := 233048, hrt := by decide, hc1 := Block58624.hc1732601, hpExp := Block58624.hpExp732601, ht := by decide },
  { original := ⟨58768, by norm_num⟩, p := 732617, hp := Block58624.hp732617, r := 265212, t := 288516, hrt := by decide, hc1 := Block58624.hc1732617, hpExp := Block58624.hpExp732617, ht := by decide },
  { original := ⟨58769, by norm_num⟩, p := 732631, hp := Block58624.hp732631, r := 475150, t := 46447, hrt := by decide, hc1 := Block58624.hc1732631, hpExp := Block58624.hpExp732631, ht := by decide },
  { original := ⟨58770, by norm_num⟩, p := 732631, hp := Block58624.hp732631, r := 654230, t := 444228, hrt := by decide, hc1 := Block58624.hc1732631, hpExp := Block58624.hpExp732631, ht := by decide },
  { original := ⟨58771, by norm_num⟩, p := 732631, hp := Block58624.hp732631, r := 731644, t := 241956, hrt := by decide, hc1 := Block58624.hc1732631, hpExp := Block58624.hpExp732631, ht := by decide },
  { original := ⟨58772, by norm_num⟩, p := 732653, hp := Block58624.hp732653, r := 120530, t := 410278, hrt := by decide, hc1 := Block58624.hc1732653, hpExp := Block58624.hpExp732653, ht := by decide },
  { original := ⟨58773, by norm_num⟩, p := 732653, hp := Block58624.hp732653, r := 348768, t := 398979, hrt := by decide, hc1 := Block58624.hc1732653, hpExp := Block58624.hpExp732653, ht := by decide },
  { original := ⟨58774, by norm_num⟩, p := 732653, hp := Block58624.hp732653, r := 545621, t := 656049, hrt := by decide, hc1 := Block58624.hc1732653, hpExp := Block58624.hpExp732653, ht := by decide },
  { original := ⟨58775, by norm_num⟩, p := 732673, hp := Block58624.hp732673, r := 13376, t := 566501, hrt := by decide, hc1 := Block58624.hc1732673, hpExp := Block58624.hpExp732673, ht := by decide },
  { original := ⟨58776, by norm_num⟩, p := 732673, hp := Block58624.hp732673, r := 422807, t := 269446, hrt := by decide, hc1 := Block58624.hc1732673, hpExp := Block58624.hpExp732673, ht := by decide },
  { original := ⟨58777, by norm_num⟩, p := 732673, hp := Block58624.hp732673, r := 579076, t := 629399, hrt := by decide, hc1 := Block58624.hc1732673, hpExp := Block58624.hpExp732673, ht := by decide },
  { original := ⟨58778, by norm_num⟩, p := 732689, hp := Block58624.hp732689, r := 643434, t := 600143, hrt := by decide, hc1 := Block58624.hc1732689, hpExp := Block58624.hpExp732689, ht := by decide },
  { original := ⟨58779, by norm_num⟩, p := 732703, hp := Block58624.hp732703, r := 437610, t := 726341, hrt := by decide, hc1 := Block58624.hc1732703, hpExp := Block58624.hpExp732703, ht := by decide },
  { original := ⟨58780, by norm_num⟩, p := 732703, hp := Block58624.hp732703, r := 529860, t := 455834, hrt := by decide, hc1 := Block58624.hc1732703, hpExp := Block58624.hpExp732703, ht := by decide },
  { original := ⟨58781, by norm_num⟩, p := 732703, hp := Block58624.hp732703, r := 675531, t := 283231, hrt := by decide, hc1 := Block58624.hc1732703, hpExp := Block58624.hpExp732703, ht := by decide },
  { original := ⟨58782, by norm_num⟩, p := 732731, hp := Block58624.hp732731, r := 535198, t := 414494, hrt := by decide, hc1 := Block58624.hc1732731, hpExp := Block58624.hpExp732731, ht := by decide },
  { original := ⟨58783, by norm_num⟩, p := 732749, hp := Block58624.hp732749, r := 311668, t := 315989, hrt := by decide, hc1 := Block58624.hc1732749, hpExp := Block58624.hpExp732749, ht := by decide },
  { original := ⟨58784, by norm_num⟩, p := 732749, hp := Block58624.hp732749, r := 347740, t := 339850, hrt := by decide, hc1 := Block58624.hc1732749, hpExp := Block58624.hpExp732749, ht := by decide },
  { original := ⟨58785, by norm_num⟩, p := 732749, hp := Block58624.hp732749, r := 559384, t := 76910, hrt := by decide, hc1 := Block58624.hc1732749, hpExp := Block58624.hpExp732749, ht := by decide },
  { original := ⟨58786, by norm_num⟩, p := 732761, hp := Block58624.hp732761, r := 173230, t := 355573, hrt := by decide, hc1 := Block58624.hc1732761, hpExp := Block58624.hpExp732761, ht := by decide },
  { original := ⟨58787, by norm_num⟩, p := 732769, hp := Block58624.hp732769, r := 560467, t := 139663, hrt := by decide, hc1 := Block58624.hc1732769, hpExp := Block58624.hpExp732769, ht := by decide },
  { original := ⟨58788, by norm_num⟩, p := 732829, hp := Block58624.hp732829, r := 698260, t := 148148, hrt := by decide, hc1 := Block58624.hc1732829, hpExp := Block58624.hpExp732829, ht := by decide },
  { original := ⟨58789, by norm_num⟩, p := 732833, hp := Block58624.hp732833, r := 192232, t := 633388, hrt := by decide, hc1 := Block58624.hc1732833, hpExp := Block58624.hpExp732833, ht := by decide },
  { original := ⟨58790, by norm_num⟩, p := 732833, hp := Block58624.hp732833, r := 230374, t := 123817, hrt := by decide, hc1 := Block58624.hc1732833, hpExp := Block58624.hpExp732833, ht := by decide },
  { original := ⟨58791, by norm_num⟩, p := 732833, hp := Block58624.hp732833, r := 662406, t := 708461, hrt := by decide, hc1 := Block58624.hc1732833, hpExp := Block58624.hpExp732833, ht := by decide },
  { original := ⟨58792, by norm_num⟩, p := 732863, hp := Block58624.hp732863, r := 261142, t := 246294, hrt := by decide, hc1 := Block58624.hc1732863, hpExp := Block58624.hpExp732863, ht := by decide },
  { original := ⟨58793, by norm_num⟩, p := 732863, hp := Block58624.hp732863, r := 490173, t := 40632, hrt := by decide, hc1 := Block58624.hc1732863, hpExp := Block58624.hpExp732863, ht := by decide },
  { original := ⟨58794, by norm_num⟩, p := 732863, hp := Block58624.hp732863, r := 635821, t := 445937, hrt := by decide, hc1 := Block58624.hc1732863, hpExp := Block58624.hpExp732863, ht := by decide },
  { original := ⟨58795, by norm_num⟩, p := 732877, hp := Block58624.hp732877, r := 538619, t := 412863, hrt := by decide, hc1 := Block58624.hc1732877, hpExp := Block58624.hpExp732877, ht := by decide },
  { original := ⟨58796, by norm_num⟩, p := 732911, hp := Block58624.hp732911, r := 30100, t := 442820, hrt := by decide, hc1 := Block58624.hc1732911, hpExp := Block58624.hpExp732911, ht := by decide },
  { original := ⟨58797, by norm_num⟩, p := 732911, hp := Block58624.hp732911, r := 276703, t := 192380, hrt := by decide, hc1 := Block58624.hc1732911, hpExp := Block58624.hpExp732911, ht := by decide },
  { original := ⟨58798, by norm_num⟩, p := 732911, hp := Block58624.hp732911, r := 521113, t := 97711, hrt := by decide, hc1 := Block58624.hc1732911, hpExp := Block58624.hpExp732911, ht := by decide },
  { original := ⟨58799, by norm_num⟩, p := 732923, hp := Block58624.hp732923, r := 403004, t := 621398, hrt := by decide, hc1 := Block58624.hc1732923, hpExp := Block58624.hpExp732923, ht := by decide },
  { original := ⟨58800, by norm_num⟩, p := 732923, hp := Block58624.hp732923, r := 434123, t := 696665, hrt := by decide, hc1 := Block58624.hc1732923, hpExp := Block58624.hpExp732923, ht := by decide },
  { original := ⟨58801, by norm_num⟩, p := 732923, hp := Block58624.hp732923, r := 681110, t := 147783, hrt := by decide, hc1 := Block58624.hc1732923, hpExp := Block58624.hpExp732923, ht := by decide },
  { original := ⟨58802, by norm_num⟩, p := 732943, hp := Block58624.hp732943, r := 553957, t := 149381, hrt := by decide, hc1 := Block58624.hc1732943, hpExp := Block58624.hpExp732943, ht := by decide },
  { original := ⟨58803, by norm_num⟩, p := 732967, hp := Block58624.hp732967, r := 619611, t := 153579, hrt := by decide, hc1 := Block58624.hc1732967, hpExp := Block58624.hpExp732967, ht := by decide },
  { original := ⟨58804, by norm_num⟩, p := 732971, hp := Block58624.hp732971, r := 61601, t := 359397, hrt := by decide, hc1 := Block58624.hc1732971, hpExp := Block58624.hpExp732971, ht := by decide },
  { original := ⟨58805, by norm_num⟩, p := 733003, hp := Block58624.hp733003, r := 199474, t := 396488, hrt := by decide, hc1 := Block58624.hc1733003, hpExp := Block58624.hpExp733003, ht := by decide },
  { original := ⟨58806, by norm_num⟩, p := 733009, hp := Block58624.hp733009, r := 363175, t := 9632, hrt := by decide, hc1 := Block58624.hc1733009, hpExp := Block58624.hpExp733009, ht := by decide },
  { original := ⟨58807, by norm_num⟩, p := 733097, hp := Block58624.hp733097, r := 136122, t := 457351, hrt := by decide, hc1 := Block58624.hc1733097, hpExp := Block58624.hpExp733097, ht := by decide },
  { original := ⟨58808, by norm_num⟩, p := 733097, hp := Block58624.hp733097, r := 166101, t := 557297, hrt := by decide, hc1 := Block58624.hc1733097, hpExp := Block58624.hpExp733097, ht := by decide },
  { original := ⟨58809, by norm_num⟩, p := 733097, hp := Block58624.hp733097, r := 337419, t := 451546, hrt := by decide, hc1 := Block58624.hc1733097, hpExp := Block58624.hpExp733097, ht := by decide },
  { original := ⟨58810, by norm_num⟩, p := 733111, hp := Block58624.hp733111, r := 649780, t := 150894, hrt := by decide, hc1 := Block58624.hc1733111, hpExp := Block58624.hpExp733111, ht := by decide },
  { original := ⟨58811, by norm_num⟩, p := 733123, hp := Block58624.hp733123, r := 363455, t := 124027, hrt := by decide, hc1 := Block58624.hc1733123, hpExp := Block58624.hpExp733123, ht := by decide },
  { original := ⟨58812, by norm_num⟩, p := 733127, hp := Block58624.hp733127, r := 498646, t := 386507, hrt := by decide, hc1 := Block58624.hc1733127, hpExp := Block58624.hpExp733127, ht := by decide },
  { original := ⟨58813, by norm_num⟩, p := 733133, hp := Block58624.hp733133, r := 370864, t := 13275, hrt := by decide, hc1 := Block58624.hc1733133, hpExp := Block58624.hpExp733133, ht := by decide },
  { original := ⟨58814, by norm_num⟩, p := 733141, hp := Block58624.hp733141, r := 201364, t := 606928, hrt := by decide, hc1 := Block58624.hc1733141, hpExp := Block58624.hpExp733141, ht := by decide },
  { original := ⟨58815, by norm_num⟩, p := 733141, hp := Block58624.hp733141, r := 298708, t := 368194, hrt := by decide, hc1 := Block58624.hc1733141, hpExp := Block58624.hpExp733141, ht := by decide },
  { original := ⟨58816, by norm_num⟩, p := 733141, hp := Block58624.hp733141, r := 573156, t := 491160, hrt := by decide, hc1 := Block58624.hc1733141, hpExp := Block58624.hpExp733141, ht := by decide },
  { original := ⟨58817, by norm_num⟩, p := 733147, hp := Block58624.hp733147, r := 92809, t := 555772, hrt := by decide, hc1 := Block58624.hc1733147, hpExp := Block58624.hpExp733147, ht := by decide },
  { original := ⟨58818, by norm_num⟩, p := 733157, hp := Block58624.hp733157, r := 103588, t := 179319, hrt := by decide, hc1 := Block58624.hc1733157, hpExp := Block58624.hpExp733157, ht := by decide },
  { original := ⟨58819, by norm_num⟩, p := 733169, hp := Block58624.hp733169, r := 66490, t := 361239, hrt := by decide, hc1 := Block58624.hc1733169, hpExp := Block58624.hpExp733169, ht := by decide },
  { original := ⟨58820, by norm_num⟩, p := 733169, hp := Block58624.hp733169, r := 169259, t := 518426, hrt := by decide, hc1 := Block58624.hc1733169, hpExp := Block58624.hpExp733169, ht := by decide },
  { original := ⟨58821, by norm_num⟩, p := 733169, hp := Block58624.hp733169, r := 417033, t := 586673, hrt := by decide, hc1 := Block58624.hc1733169, hpExp := Block58624.hpExp733169, ht := by decide },
  { original := ⟨58822, by norm_num⟩, p := 733177, hp := Block58624.hp733177, r := 263607, t := 427348, hrt := by decide, hc1 := Block58624.hc1733177, hpExp := Block58624.hpExp733177, ht := by decide },
  { original := ⟨58823, by norm_num⟩, p := 733189, hp := Block58624.hp733189, r := 343695, t := 552614, hrt := by decide, hc1 := Block58624.hc1733189, hpExp := Block58624.hpExp733189, ht := by decide },
  { original := ⟨58824, by norm_num⟩, p := 733277, hp := Block58624.hp733277, r := 55013, t := 523853, hrt := by decide, hc1 := Block58624.hc1733277, hpExp := Block58624.hpExp733277, ht := by decide },
  { original := ⟨58825, by norm_num⟩, p := 733283, hp := Block58624.hp733283, r := 180595, t := 193113, hrt := by decide, hc1 := Block58624.hc1733283, hpExp := Block58624.hpExp733283, ht := by decide },
  { original := ⟨58826, by norm_num⟩, p := 733301, hp := Block58624.hp733301, r := 336280, t := 317802, hrt := by decide, hc1 := Block58624.hc1733301, hpExp := Block58624.hpExp733301, ht := by decide },
  { original := ⟨58827, by norm_num⟩, p := 733307, hp := Block58624.hp733307, r := 208882, t := 727585, hrt := by decide, hc1 := Block58624.hc1733307, hpExp := Block58624.hpExp733307, ht := by decide },
  { original := ⟨58828, by norm_num⟩, p := 733321, hp := Block58624.hp733321, r := 187088, t := 480183, hrt := by decide, hc1 := Block58624.hc1733321, hpExp := Block58624.hpExp733321, ht := by decide },
  { original := ⟨58829, by norm_num⟩, p := 733331, hp := Block58624.hp733331, r := 653455, t := 118405, hrt := by decide, hc1 := Block58624.hc1733331, hpExp := Block58624.hpExp733331, ht := by decide },
  { original := ⟨58830, by norm_num⟩, p := 733339, hp := Block58624.hp733339, r := 67196, t := 715574, hrt := by decide, hc1 := Block58624.hc1733339, hpExp := Block58624.hpExp733339, ht := by decide },
  { original := ⟨58831, by norm_num⟩, p := 733339, hp := Block58624.hp733339, r := 700904, t := 298870, hrt := by decide, hc1 := Block58624.hc1733339, hpExp := Block58624.hpExp733339, ht := by decide },
  { original := ⟨58832, by norm_num⟩, p := 733339, hp := Block58624.hp733339, r := 730920, t := 452234, hrt := by decide, hc1 := Block58624.hc1733339, hpExp := Block58624.hpExp733339, ht := by decide },
  { original := ⟨58833, by norm_num⟩, p := 733373, hp := Block58624.hp733373, r := 635193, t := 19959, hrt := by decide, hc1 := Block58624.hc1733373, hpExp := Block58624.hpExp733373, ht := by decide },
  { original := ⟨58834, by norm_num⟩, p := 733387, hp := Block58624.hp733387, r := 670945, t := 324839, hrt := by decide, hc1 := Block58624.hc1733387, hpExp := Block58624.hpExp733387, ht := by decide },
  { original := ⟨58835, by norm_num⟩, p := 733393, hp := Block58624.hp733393, r := 281308, t := 727718, hrt := by decide, hc1 := Block58624.hc1733393, hpExp := Block58624.hpExp733393, ht := by decide },
  { original := ⟨58836, by norm_num⟩, p := 733399, hp := Block58624.hp733399, r := 321478, t := 216978, hrt := by decide, hc1 := Block58624.hc1733399, hpExp := Block58624.hpExp733399, ht := by decide },
  { original := ⟨58837, by norm_num⟩, p := 733409, hp := Block58624.hp733409, r := 96542, t := 401145, hrt := by decide, hc1 := Block58624.hc1733409, hpExp := Block58624.hpExp733409, ht := by decide },
  { original := ⟨58838, by norm_num⟩, p := 733409, hp := Block58624.hp733409, r := 568604, t := 446305, hrt := by decide, hc1 := Block58624.hc1733409, hpExp := Block58624.hpExp733409, ht := by decide },
  { original := ⟨58839, by norm_num⟩, p := 733409, hp := Block58624.hp733409, r := 668624, t := 619368, hrt := by decide, hc1 := Block58624.hc1733409, hpExp := Block58624.hpExp733409, ht := by decide },
  { original := ⟨58840, by norm_num⟩, p := 733459, hp := Block58624.hp733459, r := 347198, t := 65274, hrt := by decide, hc1 := Block58624.hc1733459, hpExp := Block58624.hpExp733459, ht := by decide },
  { original := ⟨58841, by norm_num⟩, p := 733511, hp := Block58624.hp733511, r := 271573, t := 75412, hrt := by decide, hc1 := Block58624.hc1733511, hpExp := Block58624.hpExp733511, ht := by decide },
  { original := ⟨58842, by norm_num⟩, p := 733517, hp := Block58624.hp733517, r := 528610, t := 53373, hrt := by decide, hc1 := Block58624.hc1733517, hpExp := Block58624.hpExp733517, ht := by decide },
  { original := ⟨58843, by norm_num⟩, p := 733519, hp := Block58624.hp733519, r := 204452, t := 650998, hrt := by decide, hc1 := Block58624.hc1733519, hpExp := Block58624.hpExp733519, ht := by decide },
  { original := ⟨58844, by norm_num⟩, p := 733519, hp := Block58624.hp733519, r := 350094, t := 37804, hrt := by decide, hc1 := Block58624.hc1733519, hpExp := Block58624.hpExp733519, ht := by decide },
  { original := ⟨58845, by norm_num⟩, p := 733519, hp := Block58624.hp733519, r := 429884, t := 44717, hrt := by decide, hc1 := Block58624.hc1733519, hpExp := Block58624.hpExp733519, ht := by decide },
  { original := ⟨58846, by norm_num⟩, p := 733561, hp := Block58624.hp733561, r := 7135, t := 544906, hrt := by decide, hc1 := Block58624.hc1733561, hpExp := Block58624.hpExp733561, ht := by decide },
  { original := ⟨58847, by norm_num⟩, p := 733561, hp := Block58624.hp733561, r := 666629, t := 173978, hrt := by decide, hc1 := Block58624.hc1733561, hpExp := Block58624.hpExp733561, ht := by decide },
  { original := ⟨58848, by norm_num⟩, p := 733561, hp := Block58624.hp733561, r := 717040, t := 14677, hrt := by decide, hc1 := Block58624.hc1733561, hpExp := Block58624.hpExp733561, ht := by decide },
  { original := ⟨58849, by norm_num⟩, p := 733591, hp := Block58624.hp733591, r := 293986, t := 445558, hrt := by decide, hc1 := Block58624.hc1733591, hpExp := Block58624.hpExp733591, ht := by decide },
  { original := ⟨58850, by norm_num⟩, p := 733619, hp := Block58624.hp733619, r := 222343, t := 264974, hrt := by decide, hc1 := Block58624.hc1733619, hpExp := Block58624.hpExp733619, ht := by decide },
  { original := ⟨58851, by norm_num⟩, p := 733619, hp := Block58624.hp733619, r := 451808, t := 448568, hrt := by decide, hc1 := Block58624.hc1733619, hpExp := Block58624.hpExp733619, ht := by decide },
  { original := ⟨58852, by norm_num⟩, p := 733619, hp := Block58624.hp733619, r := 467134, t := 20077, hrt := by decide, hc1 := Block58624.hc1733619, hpExp := Block58624.hpExp733619, ht := by decide },
  { original := ⟨58853, by norm_num⟩, p := 733639, hp := Block58624.hp733639, r := 8251, t := 212176, hrt := by decide, hc1 := Block58624.hc1733639, hpExp := Block58624.hpExp733639, ht := by decide },
  { original := ⟨58854, by norm_num⟩, p := 733651, hp := Block58624.hp733651, r := 239643, t := 284715, hrt := by decide, hc1 := Block58624.hc1733651, hpExp := Block58624.hpExp733651, ht := by decide },
  { original := ⟨58855, by norm_num⟩, p := 733651, hp := Block58624.hp733651, r := 360042, t := 231068, hrt := by decide, hc1 := Block58624.hc1733651, hpExp := Block58624.hpExp733651, ht := by decide },
  { original := ⟨58856, by norm_num⟩, p := 733651, hp := Block58624.hp733651, r := 470147, t := 217868, hrt := by decide, hc1 := Block58624.hc1733651, hpExp := Block58624.hpExp733651, ht := by decide },
  { original := ⟨58857, by norm_num⟩, p := 733687, hp := Block58624.hp733687, r := 576556, t := 574725, hrt := by decide, hc1 := Block58624.hc1733687, hpExp := Block58624.hpExp733687, ht := by decide },
  { original := ⟨58858, by norm_num⟩, p := 733697, hp := Block58624.hp733697, r := 290043, t := 339207, hrt := by decide, hc1 := Block58624.hc1733697, hpExp := Block58624.hpExp733697, ht := by decide },
  { original := ⟨58859, by norm_num⟩, p := 733741, hp := Block58624.hp733741, r := 111622, t := 625005, hrt := by decide, hc1 := Block58624.hc1733741, hpExp := Block58624.hpExp733741, ht := by decide },
  { original := ⟨58860, by norm_num⟩, p := 733751, hp := Block58624.hp733751, r := 710664, t := 103077, hrt := by decide, hc1 := Block58624.hc1733751, hpExp := Block58624.hpExp733751, ht := by decide },
  { original := ⟨58861, by norm_num⟩, p := 733753, hp := Block58624.hp733753, r := 608892, t := 538843, hrt := by decide, hc1 := Block58624.hc1733753, hpExp := Block58624.hpExp733753, ht := by decide },
  { original := ⟨58862, by norm_num⟩, p := 733757, hp := Block58624.hp733757, r := 301489, t := 75954, hrt := by decide, hc1 := Block58624.hc1733757, hpExp := Block58624.hpExp733757, ht := by decide },
  { original := ⟨58863, by norm_num⟩, p := 733793, hp := Block58624.hp733793, r := 351106, t := 242154, hrt := by decide, hc1 := Block58624.hc1733793, hpExp := Block58624.hpExp733793, ht := by decide },
  { original := ⟨58864, by norm_num⟩, p := 733807, hp := Block58624.hp733807, r := 117162, t := 146426, hrt := by decide, hc1 := Block58624.hc1733807, hpExp := Block58624.hpExp733807, ht := by decide },
  { original := ⟨58865, by norm_num⟩, p := 733813, hp := Block58624.hp733813, r := 54673, t := 243562, hrt := by decide, hc1 := Block58624.hc1733813, hpExp := Block58624.hpExp733813, ht := by decide },
  { original := ⟨58866, by norm_num⟩, p := 733823, hp := Block58624.hp733823, r := 1348, t := 243761, hrt := by decide, hc1 := Block58624.hc1733823, hpExp := Block58624.hpExp733823, ht := by decide },
  { original := ⟨58867, by norm_num⟩, p := 733823, hp := Block58624.hp733823, r := 351947, t := 465371, hrt := by decide, hc1 := Block58624.hc1733823, hpExp := Block58624.hpExp733823, ht := by decide },
  { original := ⟨58868, by norm_num⟩, p := 733823, hp := Block58624.hp733823, r := 501904, t := 24691, hrt := by decide, hc1 := Block58624.hc1733823, hpExp := Block58624.hpExp733823, ht := by decide },
  { original := ⟨58869, by norm_num⟩, p := 733841, hp := Block58624.hp733841, r := 224281, t := 564670, hrt := by decide, hc1 := Block58624.hc1733841, hpExp := Block58624.hpExp733841, ht := by decide },
  { original := ⟨58870, by norm_num⟩, p := 733841, hp := Block58624.hp733841, r := 535473, t := 498465, hrt := by decide, hc1 := Block58624.hc1733841, hpExp := Block58624.hpExp733841, ht := by decide },
  { original := ⟨58871, by norm_num⟩, p := 733841, hp := Block58624.hp733841, r := 613682, t := 404547, hrt := by decide, hc1 := Block58624.hc1733841, hpExp := Block58624.hpExp733841, ht := by decide },
  { original := ⟨58872, by norm_num⟩, p := 733849, hp := Block58624.hp733849, r := 154469, t := 552375, hrt := by decide, hc1 := Block58624.hc1733849, hpExp := Block58624.hpExp733849, ht := by decide },
  { original := ⟨58873, by norm_num⟩, p := 733871, hp := Block58624.hp733871, r := 119553, t := 491579, hrt := by decide, hc1 := Block58624.hc1733871, hpExp := Block58624.hpExp733871, ht := by decide },
  { original := ⟨58874, by norm_num⟩, p := 733879, hp := Block58624.hp733879, r := 414273, t := 86569, hrt := by decide, hc1 := Block58624.hc1733879, hpExp := Block58624.hpExp733879, ht := by decide },
  { original := ⟨58875, by norm_num⟩, p := 733937, hp := Block58624.hp733937, r := 546051, t := 162688, hrt := by decide, hc1 := Block58624.hc1733937, hpExp := Block58624.hpExp733937, ht := by decide },
  { original := ⟨58876, by norm_num⟩, p := 733949, hp := Block58624.hp733949, r := 687356, t := 317367, hrt := by decide, hc1 := Block58624.hc1733949, hpExp := Block58624.hpExp733949, ht := by decide },
  { original := ⟨58877, by norm_num⟩, p := 733963, hp := Block58624.hp733963, r := 235052, t := 610687, hrt := by decide, hc1 := Block58624.hc1733963, hpExp := Block58624.hpExp733963, ht := by decide },
  { original := ⟨58878, by norm_num⟩, p := 733981, hp := Block58624.hp733981, r := 682010, t := 527117, hrt := by decide, hc1 := Block58624.hc1733981, hpExp := Block58624.hpExp733981, ht := by decide },
  { original := ⟨58879, by norm_num⟩, p := 734003, hp := Block58624.hp734003, r := 188362, t := 332862, hrt := by decide, hc1 := Block58624.hc1734003, hpExp := Block58624.hpExp734003, ht := by decide },
  { original := ⟨58880, by norm_num⟩, p := 734003, hp := Block58624.hp734003, r := 332007, t := 675091, hrt := by decide, hc1 := Block58624.hc1734003, hpExp := Block58624.hpExp734003, ht := by decide },
  { original := ⟨58881, by norm_num⟩, p := 734003, hp := Block58624.hp734003, r := 341729, t := 460053, hrt := by decide, hc1 := Block58624.hc1734003, hpExp := Block58624.hpExp734003, ht := by decide },
  { original := ⟨58882, by norm_num⟩, p := 734017, hp := Block58624.hp734017, r := 140297, t := 413826, hrt := by decide, hc1 := Block58624.hc1734017, hpExp := Block58624.hpExp734017, ht := by decide },
  { original := ⟨58883, by norm_num⟩, p := 734021, hp := Block58624.hp734021, r := 710505, t := 688260, hrt := by decide, hc1 := Block58624.hc1734021, hpExp := Block58624.hpExp734021, ht := by decide },
  { original := ⟨58884, by norm_num⟩, p := 734047, hp := Block58624.hp734047, r := 230600, t := 57599, hrt := by decide, hc1 := Block58624.hc1734047, hpExp := Block58624.hpExp734047, ht := by decide },
  { original := ⟨58885, by norm_num⟩, p := 734057, hp := Block58624.hp734057, r := 113465, t := 702720, hrt := by decide, hc1 := Block58624.hc1734057, hpExp := Block58624.hpExp734057, ht := by decide },
  { original := ⟨58886, by norm_num⟩, p := 734057, hp := Block58624.hp734057, r := 417158, t := 502444, hrt := by decide, hc1 := Block58624.hc1734057, hpExp := Block58624.hpExp734057, ht := by decide },
  { original := ⟨58887, by norm_num⟩, p := 734057, hp := Block58624.hp734057, r := 661750, t := 262950, hrt := by decide, hc1 := Block58624.hc1734057, hpExp := Block58624.hpExp734057, ht := by decide },
  { original := ⟨58888, by norm_num⟩, p := 734087, hp := Block58624.hp734087, r := 528580, t := 322459, hrt := by decide, hc1 := Block58624.hc1734087, hpExp := Block58624.hpExp734087, ht := by decide },
  { original := ⟨58889, by norm_num⟩, p := 734113, hp := Block58624.hp734113, r := 655324, t := 238247, hrt := by decide, hc1 := Block58624.hc1734113, hpExp := Block58624.hpExp734113, ht := by decide },
  { original := ⟨58890, by norm_num⟩, p := 734131, hp := Block58624.hp734131, r := 85372, t := 569432, hrt := by decide, hc1 := Block58624.hc1734131, hpExp := Block58624.hpExp734131, ht := by decide },
  { original := ⟨58891, by norm_num⟩, p := 734143, hp := Block58624.hp734143, r := 722040, t := 699811, hrt := by decide, hc1 := Block58624.hc1734143, hpExp := Block58624.hpExp734143, ht := by decide },
  { original := ⟨58892, by norm_num⟩, p := 734177, hp := Block58624.hp734177, r := 4742, t := 304728, hrt := by decide, hc1 := Block58624.hc1734177, hpExp := Block58624.hpExp734177, ht := by decide },
  { original := ⟨58893, by norm_num⟩, p := 734177, hp := Block58624.hp734177, r := 364672, t := 1015, hrt := by decide, hc1 := Block58624.hc1734177, hpExp := Block58624.hpExp734177, ht := by decide },
  { original := ⟨58894, by norm_num⟩, p := 734177, hp := Block58624.hp734177, r := 371617, t := 428434, hrt := by decide, hc1 := Block58624.hc1734177, hpExp := Block58624.hpExp734177, ht := by decide },
  { original := ⟨58895, by norm_num⟩, p := 734189, hp := Block58624.hp734189, r := 414259, t := 545571, hrt := by decide, hc1 := Block58624.hc1734189, hpExp := Block58624.hpExp734189, ht := by decide },
  { original := ⟨58896, by norm_num⟩, p := 734197, hp := Block58624.hp734197, r := 549292, t := 358438, hrt := by decide, hc1 := Block58624.hc1734197, hpExp := Block58624.hpExp734197, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime58624 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert58624 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert58624_original : CertSeq 58624 cert58624 := by intro i; fin_cases i <;> rfl

theorem cert58624_rawRoot (i : Fin 256) : rawEval (cert58624 i).p (cert58624 i).r = 0 := by
  exact cert_rawRoot (cert58624 i)

@[simp] theorem prime58624_absNorm (i : Fin 256) :
    (prime58624 i).asIdeal.absNorm = (cert58624 i).p := by
  simp [prime58624]

@[simp] theorem prime58624_inertiaDeg (i : Fin 256) :
    (prime58624 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime58624]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert58624_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert58624_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime58624_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime58624_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
