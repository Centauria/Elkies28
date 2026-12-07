import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block47616
theorem hp580939 : Nat.Prime 580939 := by norm_num
theorem hc1580939 : (K28Cubic.c1 : ZMod 580939) ≠ 0 := by decide
theorem hpExp580939 : ¬ 580939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp580969 : Nat.Prime 580969 := by norm_num
theorem hc1580969 : (K28Cubic.c1 : ZMod 580969) ≠ 0 := by decide
theorem hpExp580969 : ¬ 580969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 580969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581029 : Nat.Prime 581029 := by norm_num
theorem hc1581029 : (K28Cubic.c1 : ZMod 581029) ≠ 0 := by decide
theorem hpExp581029 : ¬ 581029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581041 : Nat.Prime 581041 := by norm_num
theorem hc1581041 : (K28Cubic.c1 : ZMod 581041) ≠ 0 := by decide
theorem hpExp581041 : ¬ 581041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581047 : Nat.Prime 581047 := by norm_num
theorem hc1581047 : (K28Cubic.c1 : ZMod 581047) ≠ 0 := by decide
theorem hpExp581047 : ¬ 581047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581069 : Nat.Prime 581069 := by norm_num
theorem hc1581069 : (K28Cubic.c1 : ZMod 581069) ≠ 0 := by decide
theorem hpExp581069 : ¬ 581069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581071 : Nat.Prime 581071 := by norm_num
theorem hc1581071 : (K28Cubic.c1 : ZMod 581071) ≠ 0 := by decide
theorem hpExp581071 : ¬ 581071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581089 : Nat.Prime 581089 := by norm_num
theorem hc1581089 : (K28Cubic.c1 : ZMod 581089) ≠ 0 := by decide
theorem hpExp581089 : ¬ 581089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581099 : Nat.Prime 581099 := by norm_num
theorem hc1581099 : (K28Cubic.c1 : ZMod 581099) ≠ 0 := by decide
theorem hpExp581099 : ¬ 581099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581137 : Nat.Prime 581137 := by norm_num
theorem hc1581137 : (K28Cubic.c1 : ZMod 581137) ≠ 0 := by decide
theorem hpExp581137 : ¬ 581137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581143 : Nat.Prime 581143 := by norm_num
theorem hc1581143 : (K28Cubic.c1 : ZMod 581143) ≠ 0 := by decide
theorem hpExp581143 : ¬ 581143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581149 : Nat.Prime 581149 := by norm_num
theorem hc1581149 : (K28Cubic.c1 : ZMod 581149) ≠ 0 := by decide
theorem hpExp581149 : ¬ 581149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581173 : Nat.Prime 581173 := by norm_num
theorem hc1581173 : (K28Cubic.c1 : ZMod 581173) ≠ 0 := by decide
theorem hpExp581173 : ¬ 581173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581177 : Nat.Prime 581177 := by norm_num
theorem hc1581177 : (K28Cubic.c1 : ZMod 581177) ≠ 0 := by decide
theorem hpExp581177 : ¬ 581177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581183 : Nat.Prime 581183 := by norm_num
theorem hc1581183 : (K28Cubic.c1 : ZMod 581183) ≠ 0 := by decide
theorem hpExp581183 : ¬ 581183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581197 : Nat.Prime 581197 := by norm_num
theorem hc1581197 : (K28Cubic.c1 : ZMod 581197) ≠ 0 := by decide
theorem hpExp581197 : ¬ 581197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581201 : Nat.Prime 581201 := by norm_num
theorem hc1581201 : (K28Cubic.c1 : ZMod 581201) ≠ 0 := by decide
theorem hpExp581201 : ¬ 581201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581237 : Nat.Prime 581237 := by norm_num
theorem hc1581237 : (K28Cubic.c1 : ZMod 581237) ≠ 0 := by decide
theorem hpExp581237 : ¬ 581237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581239 : Nat.Prime 581239 := by norm_num
theorem hc1581239 : (K28Cubic.c1 : ZMod 581239) ≠ 0 := by decide
theorem hpExp581239 : ¬ 581239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581261 : Nat.Prime 581261 := by norm_num
theorem hc1581261 : (K28Cubic.c1 : ZMod 581261) ≠ 0 := by decide
theorem hpExp581261 : ¬ 581261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581293 : Nat.Prime 581293 := by norm_num
theorem hc1581293 : (K28Cubic.c1 : ZMod 581293) ≠ 0 := by decide
theorem hpExp581293 : ¬ 581293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581311 : Nat.Prime 581311 := by norm_num
theorem hc1581311 : (K28Cubic.c1 : ZMod 581311) ≠ 0 := by decide
theorem hpExp581311 : ¬ 581311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581323 : Nat.Prime 581323 := by norm_num
theorem hc1581323 : (K28Cubic.c1 : ZMod 581323) ≠ 0 := by decide
theorem hpExp581323 : ¬ 581323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581333 : Nat.Prime 581333 := by norm_num
theorem hc1581333 : (K28Cubic.c1 : ZMod 581333) ≠ 0 := by decide
theorem hpExp581333 : ¬ 581333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581341 : Nat.Prime 581341 := by norm_num
theorem hc1581341 : (K28Cubic.c1 : ZMod 581341) ≠ 0 := by decide
theorem hpExp581341 : ¬ 581341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581369 : Nat.Prime 581369 := by norm_num
theorem hc1581369 : (K28Cubic.c1 : ZMod 581369) ≠ 0 := by decide
theorem hpExp581369 : ¬ 581369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581377 : Nat.Prime 581377 := by norm_num
theorem hc1581377 : (K28Cubic.c1 : ZMod 581377) ≠ 0 := by decide
theorem hpExp581377 : ¬ 581377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581411 : Nat.Prime 581411 := by norm_num
theorem hc1581411 : (K28Cubic.c1 : ZMod 581411) ≠ 0 := by decide
theorem hpExp581411 : ¬ 581411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581429 : Nat.Prime 581429 := by norm_num
theorem hc1581429 : (K28Cubic.c1 : ZMod 581429) ≠ 0 := by decide
theorem hpExp581429 : ¬ 581429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581443 : Nat.Prime 581443 := by norm_num
theorem hc1581443 : (K28Cubic.c1 : ZMod 581443) ≠ 0 := by decide
theorem hpExp581443 : ¬ 581443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581473 : Nat.Prime 581473 := by norm_num
theorem hc1581473 : (K28Cubic.c1 : ZMod 581473) ≠ 0 := by decide
theorem hpExp581473 : ¬ 581473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581491 : Nat.Prime 581491 := by norm_num
theorem hc1581491 : (K28Cubic.c1 : ZMod 581491) ≠ 0 := by decide
theorem hpExp581491 : ¬ 581491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581521 : Nat.Prime 581521 := by norm_num
theorem hc1581521 : (K28Cubic.c1 : ZMod 581521) ≠ 0 := by decide
theorem hpExp581521 : ¬ 581521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581527 : Nat.Prime 581527 := by norm_num
theorem hc1581527 : (K28Cubic.c1 : ZMod 581527) ≠ 0 := by decide
theorem hpExp581527 : ¬ 581527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581549 : Nat.Prime 581549 := by norm_num
theorem hc1581549 : (K28Cubic.c1 : ZMod 581549) ≠ 0 := by decide
theorem hpExp581549 : ¬ 581549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581551 : Nat.Prime 581551 := by norm_num
theorem hc1581551 : (K28Cubic.c1 : ZMod 581551) ≠ 0 := by decide
theorem hpExp581551 : ¬ 581551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581557 : Nat.Prime 581557 := by norm_num
theorem hc1581557 : (K28Cubic.c1 : ZMod 581557) ≠ 0 := by decide
theorem hpExp581557 : ¬ 581557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581597 : Nat.Prime 581597 := by norm_num
theorem hc1581597 : (K28Cubic.c1 : ZMod 581597) ≠ 0 := by decide
theorem hpExp581597 : ¬ 581597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581599 : Nat.Prime 581599 := by norm_num
theorem hc1581599 : (K28Cubic.c1 : ZMod 581599) ≠ 0 := by decide
theorem hpExp581599 : ¬ 581599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581617 : Nat.Prime 581617 := by norm_num
theorem hc1581617 : (K28Cubic.c1 : ZMod 581617) ≠ 0 := by decide
theorem hpExp581617 : ¬ 581617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581639 : Nat.Prime 581639 := by norm_num
theorem hc1581639 : (K28Cubic.c1 : ZMod 581639) ≠ 0 := by decide
theorem hpExp581639 : ¬ 581639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581657 : Nat.Prime 581657 := by norm_num
theorem hc1581657 : (K28Cubic.c1 : ZMod 581657) ≠ 0 := by decide
theorem hpExp581657 : ¬ 581657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581663 : Nat.Prime 581663 := by norm_num
theorem hc1581663 : (K28Cubic.c1 : ZMod 581663) ≠ 0 := by decide
theorem hpExp581663 : ¬ 581663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581683 : Nat.Prime 581683 := by norm_num
theorem hc1581683 : (K28Cubic.c1 : ZMod 581683) ≠ 0 := by decide
theorem hpExp581683 : ¬ 581683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581699 : Nat.Prime 581699 := by norm_num
theorem hc1581699 : (K28Cubic.c1 : ZMod 581699) ≠ 0 := by decide
theorem hpExp581699 : ¬ 581699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581729 : Nat.Prime 581729 := by norm_num
theorem hc1581729 : (K28Cubic.c1 : ZMod 581729) ≠ 0 := by decide
theorem hpExp581729 : ¬ 581729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581753 : Nat.Prime 581753 := by norm_num
theorem hc1581753 : (K28Cubic.c1 : ZMod 581753) ≠ 0 := by decide
theorem hpExp581753 : ¬ 581753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581767 : Nat.Prime 581767 := by norm_num
theorem hc1581767 : (K28Cubic.c1 : ZMod 581767) ≠ 0 := by decide
theorem hpExp581767 : ¬ 581767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581773 : Nat.Prime 581773 := by norm_num
theorem hc1581773 : (K28Cubic.c1 : ZMod 581773) ≠ 0 := by decide
theorem hpExp581773 : ¬ 581773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581821 : Nat.Prime 581821 := by norm_num
theorem hc1581821 : (K28Cubic.c1 : ZMod 581821) ≠ 0 := by decide
theorem hpExp581821 : ¬ 581821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581863 : Nat.Prime 581863 := by norm_num
theorem hc1581863 : (K28Cubic.c1 : ZMod 581863) ≠ 0 := by decide
theorem hpExp581863 : ¬ 581863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581869 : Nat.Prime 581869 := by norm_num
theorem hc1581869 : (K28Cubic.c1 : ZMod 581869) ≠ 0 := by decide
theorem hpExp581869 : ¬ 581869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581873 : Nat.Prime 581873 := by norm_num
theorem hc1581873 : (K28Cubic.c1 : ZMod 581873) ≠ 0 := by decide
theorem hpExp581873 : ¬ 581873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581891 : Nat.Prime 581891 := by norm_num
theorem hc1581891 : (K28Cubic.c1 : ZMod 581891) ≠ 0 := by decide
theorem hpExp581891 : ¬ 581891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581909 : Nat.Prime 581909 := by norm_num
theorem hc1581909 : (K28Cubic.c1 : ZMod 581909) ≠ 0 := by decide
theorem hpExp581909 : ¬ 581909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581921 : Nat.Prime 581921 := by norm_num
theorem hc1581921 : (K28Cubic.c1 : ZMod 581921) ≠ 0 := by decide
theorem hpExp581921 : ¬ 581921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581941 : Nat.Prime 581941 := by norm_num
theorem hc1581941 : (K28Cubic.c1 : ZMod 581941) ≠ 0 := by decide
theorem hpExp581941 : ¬ 581941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581947 : Nat.Prime 581947 := by norm_num
theorem hc1581947 : (K28Cubic.c1 : ZMod 581947) ≠ 0 := by decide
theorem hpExp581947 : ¬ 581947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp581983 : Nat.Prime 581983 := by norm_num
theorem hc1581983 : (K28Cubic.c1 : ZMod 581983) ≠ 0 := by decide
theorem hpExp581983 : ¬ 581983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 581983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582013 : Nat.Prime 582013 := by norm_num
theorem hc1582013 : (K28Cubic.c1 : ZMod 582013) ≠ 0 := by decide
theorem hpExp582013 : ¬ 582013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582031 : Nat.Prime 582031 := by norm_num
theorem hc1582031 : (K28Cubic.c1 : ZMod 582031) ≠ 0 := by decide
theorem hpExp582031 : ¬ 582031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582067 : Nat.Prime 582067 := by norm_num
theorem hc1582067 : (K28Cubic.c1 : ZMod 582067) ≠ 0 := by decide
theorem hpExp582067 : ¬ 582067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582083 : Nat.Prime 582083 := by norm_num
theorem hc1582083 : (K28Cubic.c1 : ZMod 582083) ≠ 0 := by decide
theorem hpExp582083 : ¬ 582083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582119 : Nat.Prime 582119 := by norm_num
theorem hc1582119 : (K28Cubic.c1 : ZMod 582119) ≠ 0 := by decide
theorem hpExp582119 : ¬ 582119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582137 : Nat.Prime 582137 := by norm_num
theorem hc1582137 : (K28Cubic.c1 : ZMod 582137) ≠ 0 := by decide
theorem hpExp582137 : ¬ 582137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582139 : Nat.Prime 582139 := by norm_num
theorem hc1582139 : (K28Cubic.c1 : ZMod 582139) ≠ 0 := by decide
theorem hpExp582139 : ¬ 582139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582161 : Nat.Prime 582161 := by norm_num
theorem hc1582161 : (K28Cubic.c1 : ZMod 582161) ≠ 0 := by decide
theorem hpExp582161 : ¬ 582161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582167 : Nat.Prime 582167 := by norm_num
theorem hc1582167 : (K28Cubic.c1 : ZMod 582167) ≠ 0 := by decide
theorem hpExp582167 : ¬ 582167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582203 : Nat.Prime 582203 := by norm_num
theorem hc1582203 : (K28Cubic.c1 : ZMod 582203) ≠ 0 := by decide
theorem hpExp582203 : ¬ 582203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582221 : Nat.Prime 582221 := by norm_num
theorem hc1582221 : (K28Cubic.c1 : ZMod 582221) ≠ 0 := by decide
theorem hpExp582221 : ¬ 582221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582223 : Nat.Prime 582223 := by norm_num
theorem hc1582223 : (K28Cubic.c1 : ZMod 582223) ≠ 0 := by decide
theorem hpExp582223 : ¬ 582223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582227 : Nat.Prime 582227 := by norm_num
theorem hc1582227 : (K28Cubic.c1 : ZMod 582227) ≠ 0 := by decide
theorem hpExp582227 : ¬ 582227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582317 : Nat.Prime 582317 := by norm_num
theorem hc1582317 : (K28Cubic.c1 : ZMod 582317) ≠ 0 := by decide
theorem hpExp582317 : ¬ 582317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582319 : Nat.Prime 582319 := by norm_num
theorem hc1582319 : (K28Cubic.c1 : ZMod 582319) ≠ 0 := by decide
theorem hpExp582319 : ¬ 582319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582371 : Nat.Prime 582371 := by norm_num
theorem hc1582371 : (K28Cubic.c1 : ZMod 582371) ≠ 0 := by decide
theorem hpExp582371 : ¬ 582371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582433 : Nat.Prime 582433 := by norm_num
theorem hc1582433 : (K28Cubic.c1 : ZMod 582433) ≠ 0 := by decide
theorem hpExp582433 : ¬ 582433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582451 : Nat.Prime 582451 := by norm_num
theorem hc1582451 : (K28Cubic.c1 : ZMod 582451) ≠ 0 := by decide
theorem hpExp582451 : ¬ 582451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582469 : Nat.Prime 582469 := by norm_num
theorem hc1582469 : (K28Cubic.c1 : ZMod 582469) ≠ 0 := by decide
theorem hpExp582469 : ¬ 582469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582499 : Nat.Prime 582499 := by norm_num
theorem hc1582499 : (K28Cubic.c1 : ZMod 582499) ≠ 0 := by decide
theorem hpExp582499 : ¬ 582499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582509 : Nat.Prime 582509 := by norm_num
theorem hc1582509 : (K28Cubic.c1 : ZMod 582509) ≠ 0 := by decide
theorem hpExp582509 : ¬ 582509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582511 : Nat.Prime 582511 := by norm_num
theorem hc1582511 : (K28Cubic.c1 : ZMod 582511) ≠ 0 := by decide
theorem hpExp582511 : ¬ 582511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582541 : Nat.Prime 582541 := by norm_num
theorem hc1582541 : (K28Cubic.c1 : ZMod 582541) ≠ 0 := by decide
theorem hpExp582541 : ¬ 582541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582551 : Nat.Prime 582551 := by norm_num
theorem hc1582551 : (K28Cubic.c1 : ZMod 582551) ≠ 0 := by decide
theorem hpExp582551 : ¬ 582551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582563 : Nat.Prime 582563 := by norm_num
theorem hc1582563 : (K28Cubic.c1 : ZMod 582563) ≠ 0 := by decide
theorem hpExp582563 : ¬ 582563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582601 : Nat.Prime 582601 := by norm_num
theorem hc1582601 : (K28Cubic.c1 : ZMod 582601) ≠ 0 := by decide
theorem hpExp582601 : ¬ 582601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582623 : Nat.Prime 582623 := by norm_num
theorem hc1582623 : (K28Cubic.c1 : ZMod 582623) ≠ 0 := by decide
theorem hpExp582623 : ¬ 582623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582677 : Nat.Prime 582677 := by norm_num
theorem hc1582677 : (K28Cubic.c1 : ZMod 582677) ≠ 0 := by decide
theorem hpExp582677 : ¬ 582677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582689 : Nat.Prime 582689 := by norm_num
theorem hc1582689 : (K28Cubic.c1 : ZMod 582689) ≠ 0 := by decide
theorem hpExp582689 : ¬ 582689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582691 : Nat.Prime 582691 := by norm_num
theorem hc1582691 : (K28Cubic.c1 : ZMod 582691) ≠ 0 := by decide
theorem hpExp582691 : ¬ 582691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582721 : Nat.Prime 582721 := by norm_num
theorem hc1582721 : (K28Cubic.c1 : ZMod 582721) ≠ 0 := by decide
theorem hpExp582721 : ¬ 582721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582727 : Nat.Prime 582727 := by norm_num
theorem hc1582727 : (K28Cubic.c1 : ZMod 582727) ≠ 0 := by decide
theorem hpExp582727 : ¬ 582727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582731 : Nat.Prime 582731 := by norm_num
theorem hc1582731 : (K28Cubic.c1 : ZMod 582731) ≠ 0 := by decide
theorem hpExp582731 : ¬ 582731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582763 : Nat.Prime 582763 := by norm_num
theorem hc1582763 : (K28Cubic.c1 : ZMod 582763) ≠ 0 := by decide
theorem hpExp582763 : ¬ 582763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582773 : Nat.Prime 582773 := by norm_num
theorem hc1582773 : (K28Cubic.c1 : ZMod 582773) ≠ 0 := by decide
theorem hpExp582773 : ¬ 582773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582781 : Nat.Prime 582781 := by norm_num
theorem hc1582781 : (K28Cubic.c1 : ZMod 582781) ≠ 0 := by decide
theorem hpExp582781 : ¬ 582781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582851 : Nat.Prime 582851 := by norm_num
theorem hc1582851 : (K28Cubic.c1 : ZMod 582851) ≠ 0 := by decide
theorem hpExp582851 : ¬ 582851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582853 : Nat.Prime 582853 := by norm_num
theorem hc1582853 : (K28Cubic.c1 : ZMod 582853) ≠ 0 := by decide
theorem hpExp582853 : ¬ 582853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582887 : Nat.Prime 582887 := by norm_num
theorem hc1582887 : (K28Cubic.c1 : ZMod 582887) ≠ 0 := by decide
theorem hpExp582887 : ¬ 582887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582899 : Nat.Prime 582899 := by norm_num
theorem hc1582899 : (K28Cubic.c1 : ZMod 582899) ≠ 0 := by decide
theorem hpExp582899 : ¬ 582899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582937 : Nat.Prime 582937 := by norm_num
theorem hc1582937 : (K28Cubic.c1 : ZMod 582937) ≠ 0 := by decide
theorem hpExp582937 : ¬ 582937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582949 : Nat.Prime 582949 := by norm_num
theorem hc1582949 : (K28Cubic.c1 : ZMod 582949) ≠ 0 := by decide
theorem hpExp582949 : ¬ 582949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582961 : Nat.Prime 582961 := by norm_num
theorem hc1582961 : (K28Cubic.c1 : ZMod 582961) ≠ 0 := by decide
theorem hpExp582961 : ¬ 582961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp582983 : Nat.Prime 582983 := by norm_num
theorem hc1582983 : (K28Cubic.c1 : ZMod 582983) ≠ 0 := by decide
theorem hpExp582983 : ¬ 582983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 582983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583007 : Nat.Prime 583007 := by norm_num
theorem hc1583007 : (K28Cubic.c1 : ZMod 583007) ≠ 0 := by decide
theorem hpExp583007 : ¬ 583007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583013 : Nat.Prime 583013 := by norm_num
theorem hc1583013 : (K28Cubic.c1 : ZMod 583013) ≠ 0 := by decide
theorem hpExp583013 : ¬ 583013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583019 : Nat.Prime 583019 := by norm_num
theorem hc1583019 : (K28Cubic.c1 : ZMod 583019) ≠ 0 := by decide
theorem hpExp583019 : ¬ 583019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583031 : Nat.Prime 583031 := by norm_num
theorem hc1583031 : (K28Cubic.c1 : ZMod 583031) ≠ 0 := by decide
theorem hpExp583031 : ¬ 583031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583069 : Nat.Prime 583069 := by norm_num
theorem hc1583069 : (K28Cubic.c1 : ZMod 583069) ≠ 0 := by decide
theorem hpExp583069 : ¬ 583069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583087 : Nat.Prime 583087 := by norm_num
theorem hc1583087 : (K28Cubic.c1 : ZMod 583087) ≠ 0 := by decide
theorem hpExp583087 : ¬ 583087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583127 : Nat.Prime 583127 := by norm_num
theorem hc1583127 : (K28Cubic.c1 : ZMod 583127) ≠ 0 := by decide
theorem hpExp583127 : ¬ 583127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583153 : Nat.Prime 583153 := by norm_num
theorem hc1583153 : (K28Cubic.c1 : ZMod 583153) ≠ 0 := by decide
theorem hpExp583153 : ¬ 583153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583171 : Nat.Prime 583171 := by norm_num
theorem hc1583171 : (K28Cubic.c1 : ZMod 583171) ≠ 0 := by decide
theorem hpExp583171 : ¬ 583171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583181 : Nat.Prime 583181 := by norm_num
theorem hc1583181 : (K28Cubic.c1 : ZMod 583181) ≠ 0 := by decide
theorem hpExp583181 : ¬ 583181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583229 : Nat.Prime 583229 := by norm_num
theorem hc1583229 : (K28Cubic.c1 : ZMod 583229) ≠ 0 := by decide
theorem hpExp583229 : ¬ 583229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583237 : Nat.Prime 583237 := by norm_num
theorem hc1583237 : (K28Cubic.c1 : ZMod 583237) ≠ 0 := by decide
theorem hpExp583237 : ¬ 583237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583273 : Nat.Prime 583273 := by norm_num
theorem hc1583273 : (K28Cubic.c1 : ZMod 583273) ≠ 0 := by decide
theorem hpExp583273 : ¬ 583273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583291 : Nat.Prime 583291 := by norm_num
theorem hc1583291 : (K28Cubic.c1 : ZMod 583291) ≠ 0 := by decide
theorem hpExp583291 : ¬ 583291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583301 : Nat.Prime 583301 := by norm_num
theorem hc1583301 : (K28Cubic.c1 : ZMod 583301) ≠ 0 := by decide
theorem hpExp583301 : ¬ 583301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583337 : Nat.Prime 583337 := by norm_num
theorem hc1583337 : (K28Cubic.c1 : ZMod 583337) ≠ 0 := by decide
theorem hpExp583337 : ¬ 583337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583367 : Nat.Prime 583367 := by norm_num
theorem hc1583367 : (K28Cubic.c1 : ZMod 583367) ≠ 0 := by decide
theorem hpExp583367 : ¬ 583367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583391 : Nat.Prime 583391 := by norm_num
theorem hc1583391 : (K28Cubic.c1 : ZMod 583391) ≠ 0 := by decide
theorem hpExp583391 : ¬ 583391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583397 : Nat.Prime 583397 := by norm_num
theorem hc1583397 : (K28Cubic.c1 : ZMod 583397) ≠ 0 := by decide
theorem hpExp583397 : ¬ 583397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583403 : Nat.Prime 583403 := by norm_num
theorem hc1583403 : (K28Cubic.c1 : ZMod 583403) ≠ 0 := by decide
theorem hpExp583403 : ¬ 583403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583417 : Nat.Prime 583417 := by norm_num
theorem hc1583417 : (K28Cubic.c1 : ZMod 583417) ≠ 0 := by decide
theorem hpExp583417 : ¬ 583417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583421 : Nat.Prime 583421 := by norm_num
theorem hc1583421 : (K28Cubic.c1 : ZMod 583421) ≠ 0 := by decide
theorem hpExp583421 : ¬ 583421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583481 : Nat.Prime 583481 := by norm_num
theorem hc1583481 : (K28Cubic.c1 : ZMod 583481) ≠ 0 := by decide
theorem hpExp583481 : ¬ 583481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583493 : Nat.Prime 583493 := by norm_num
theorem hc1583493 : (K28Cubic.c1 : ZMod 583493) ≠ 0 := by decide
theorem hpExp583493 : ¬ 583493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583519 : Nat.Prime 583519 := by norm_num
theorem hc1583519 : (K28Cubic.c1 : ZMod 583519) ≠ 0 := by decide
theorem hpExp583519 : ¬ 583519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583523 : Nat.Prime 583523 := by norm_num
theorem hc1583523 : (K28Cubic.c1 : ZMod 583523) ≠ 0 := by decide
theorem hpExp583523 : ¬ 583523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583537 : Nat.Prime 583537 := by norm_num
theorem hc1583537 : (K28Cubic.c1 : ZMod 583537) ≠ 0 := by decide
theorem hpExp583537 : ¬ 583537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583543 : Nat.Prime 583543 := by norm_num
theorem hc1583543 : (K28Cubic.c1 : ZMod 583543) ≠ 0 := by decide
theorem hpExp583543 : ¬ 583543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583613 : Nat.Prime 583613 := by norm_num
theorem hc1583613 : (K28Cubic.c1 : ZMod 583613) ≠ 0 := by decide
theorem hpExp583613 : ¬ 583613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583621 : Nat.Prime 583621 := by norm_num
theorem hc1583621 : (K28Cubic.c1 : ZMod 583621) ≠ 0 := by decide
theorem hpExp583621 : ¬ 583621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583651 : Nat.Prime 583651 := by norm_num
theorem hc1583651 : (K28Cubic.c1 : ZMod 583651) ≠ 0 := by decide
theorem hpExp583651 : ¬ 583651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583657 : Nat.Prime 583657 := by norm_num
theorem hc1583657 : (K28Cubic.c1 : ZMod 583657) ≠ 0 := by decide
theorem hpExp583657 : ¬ 583657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583669 : Nat.Prime 583669 := by norm_num
theorem hc1583669 : (K28Cubic.c1 : ZMod 583669) ≠ 0 := by decide
theorem hpExp583669 : ¬ 583669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583673 : Nat.Prime 583673 := by norm_num
theorem hc1583673 : (K28Cubic.c1 : ZMod 583673) ≠ 0 := by decide
theorem hpExp583673 : ¬ 583673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583697 : Nat.Prime 583697 := by norm_num
theorem hc1583697 : (K28Cubic.c1 : ZMod 583697) ≠ 0 := by decide
theorem hpExp583697 : ¬ 583697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583727 : Nat.Prime 583727 := by norm_num
theorem hc1583727 : (K28Cubic.c1 : ZMod 583727) ≠ 0 := by decide
theorem hpExp583727 : ¬ 583727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583733 : Nat.Prime 583733 := by norm_num
theorem hc1583733 : (K28Cubic.c1 : ZMod 583733) ≠ 0 := by decide
theorem hpExp583733 : ¬ 583733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583777 : Nat.Prime 583777 := by norm_num
theorem hc1583777 : (K28Cubic.c1 : ZMod 583777) ≠ 0 := by decide
theorem hpExp583777 : ¬ 583777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583783 : Nat.Prime 583783 := by norm_num
theorem hc1583783 : (K28Cubic.c1 : ZMod 583783) ≠ 0 := by decide
theorem hpExp583783 : ¬ 583783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583789 : Nat.Prime 583789 := by norm_num
theorem hc1583789 : (K28Cubic.c1 : ZMod 583789) ≠ 0 := by decide
theorem hpExp583789 : ¬ 583789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583801 : Nat.Prime 583801 := by norm_num
theorem hc1583801 : (K28Cubic.c1 : ZMod 583801) ≠ 0 := by decide
theorem hpExp583801 : ¬ 583801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583853 : Nat.Prime 583853 := by norm_num
theorem hc1583853 : (K28Cubic.c1 : ZMod 583853) ≠ 0 := by decide
theorem hpExp583853 : ¬ 583853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583859 : Nat.Prime 583859 := by norm_num
theorem hc1583859 : (K28Cubic.c1 : ZMod 583859) ≠ 0 := by decide
theorem hpExp583859 : ¬ 583859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583873 : Nat.Prime 583873 := by norm_num
theorem hc1583873 : (K28Cubic.c1 : ZMod 583873) ≠ 0 := by decide
theorem hpExp583873 : ¬ 583873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583879 : Nat.Prime 583879 := by norm_num
theorem hc1583879 : (K28Cubic.c1 : ZMod 583879) ≠ 0 := by decide
theorem hpExp583879 : ¬ 583879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583903 : Nat.Prime 583903 := by norm_num
theorem hc1583903 : (K28Cubic.c1 : ZMod 583903) ≠ 0 := by decide
theorem hpExp583903 : ¬ 583903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583969 : Nat.Prime 583969 := by norm_num
theorem hc1583969 : (K28Cubic.c1 : ZMod 583969) ≠ 0 := by decide
theorem hpExp583969 : ¬ 583969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583981 : Nat.Prime 583981 := by norm_num
theorem hc1583981 : (K28Cubic.c1 : ZMod 583981) ≠ 0 := by decide
theorem hpExp583981 : ¬ 583981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583991 : Nat.Prime 583991 := by norm_num
theorem hc1583991 : (K28Cubic.c1 : ZMod 583991) ≠ 0 := by decide
theorem hpExp583991 : ¬ 583991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp583997 : Nat.Prime 583997 := by norm_num
theorem hc1583997 : (K28Cubic.c1 : ZMod 583997) ≠ 0 := by decide
theorem hpExp583997 : ¬ 583997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 583997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584027 : Nat.Prime 584027 := by norm_num
theorem hc1584027 : (K28Cubic.c1 : ZMod 584027) ≠ 0 := by decide
theorem hpExp584027 : ¬ 584027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584033 : Nat.Prime 584033 := by norm_num
theorem hc1584033 : (K28Cubic.c1 : ZMod 584033) ≠ 0 := by decide
theorem hpExp584033 : ¬ 584033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584053 : Nat.Prime 584053 := by norm_num
theorem hc1584053 : (K28Cubic.c1 : ZMod 584053) ≠ 0 := by decide
theorem hpExp584053 : ¬ 584053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584057 : Nat.Prime 584057 := by norm_num
theorem hc1584057 : (K28Cubic.c1 : ZMod 584057) ≠ 0 := by decide
theorem hpExp584057 : ¬ 584057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584099 : Nat.Prime 584099 := by norm_num
theorem hc1584099 : (K28Cubic.c1 : ZMod 584099) ≠ 0 := by decide
theorem hpExp584099 : ¬ 584099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584141 : Nat.Prime 584141 := by norm_num
theorem hc1584141 : (K28Cubic.c1 : ZMod 584141) ≠ 0 := by decide
theorem hpExp584141 : ¬ 584141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584167 : Nat.Prime 584167 := by norm_num
theorem hc1584167 : (K28Cubic.c1 : ZMod 584167) ≠ 0 := by decide
theorem hpExp584167 : ¬ 584167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584183 : Nat.Prime 584183 := by norm_num
theorem hc1584183 : (K28Cubic.c1 : ZMod 584183) ≠ 0 := by decide
theorem hpExp584183 : ¬ 584183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584203 : Nat.Prime 584203 := by norm_num
theorem hc1584203 : (K28Cubic.c1 : ZMod 584203) ≠ 0 := by decide
theorem hpExp584203 : ¬ 584203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584249 : Nat.Prime 584249 := by norm_num
theorem hc1584249 : (K28Cubic.c1 : ZMod 584249) ≠ 0 := by decide
theorem hpExp584249 : ¬ 584249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584261 : Nat.Prime 584261 := by norm_num
theorem hc1584261 : (K28Cubic.c1 : ZMod 584261) ≠ 0 := by decide
theorem hpExp584261 : ¬ 584261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584303 : Nat.Prime 584303 := by norm_num
theorem hc1584303 : (K28Cubic.c1 : ZMod 584303) ≠ 0 := by decide
theorem hpExp584303 : ¬ 584303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584347 : Nat.Prime 584347 := by norm_num
theorem hc1584347 : (K28Cubic.c1 : ZMod 584347) ≠ 0 := by decide
theorem hpExp584347 : ¬ 584347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584357 : Nat.Prime 584357 := by norm_num
theorem hc1584357 : (K28Cubic.c1 : ZMod 584357) ≠ 0 := by decide
theorem hpExp584357 : ¬ 584357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584359 : Nat.Prime 584359 := by norm_num
theorem hc1584359 : (K28Cubic.c1 : ZMod 584359) ≠ 0 := by decide
theorem hpExp584359 : ¬ 584359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584377 : Nat.Prime 584377 := by norm_num
theorem hc1584377 : (K28Cubic.c1 : ZMod 584377) ≠ 0 := by decide
theorem hpExp584377 : ¬ 584377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584387 : Nat.Prime 584387 := by norm_num
theorem hc1584387 : (K28Cubic.c1 : ZMod 584387) ≠ 0 := by decide
theorem hpExp584387 : ¬ 584387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584411 : Nat.Prime 584411 := by norm_num
theorem hc1584411 : (K28Cubic.c1 : ZMod 584411) ≠ 0 := by decide
theorem hpExp584411 : ¬ 584411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584417 : Nat.Prime 584417 := by norm_num
theorem hc1584417 : (K28Cubic.c1 : ZMod 584417) ≠ 0 := by decide
theorem hpExp584417 : ¬ 584417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584429 : Nat.Prime 584429 := by norm_num
theorem hc1584429 : (K28Cubic.c1 : ZMod 584429) ≠ 0 := by decide
theorem hpExp584429 : ¬ 584429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584447 : Nat.Prime 584447 := by norm_num
theorem hc1584447 : (K28Cubic.c1 : ZMod 584447) ≠ 0 := by decide
theorem hpExp584447 : ¬ 584447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584473 : Nat.Prime 584473 := by norm_num
theorem hc1584473 : (K28Cubic.c1 : ZMod 584473) ≠ 0 := by decide
theorem hpExp584473 : ¬ 584473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584509 : Nat.Prime 584509 := by norm_num
theorem hc1584509 : (K28Cubic.c1 : ZMod 584509) ≠ 0 := by decide
theorem hpExp584509 : ¬ 584509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block47616

/-- Raw-root certificates 47616 through 47871; original columns are stored explicitly. -/
def cert47616 : Fin 256 → RootCert := ![
  { original := ⟨47633, by norm_num⟩, p := 580939, hp := Block47616.hp580939, r := 349923, t := 558459, hrt := by decide, hc1 := Block47616.hc1580939, hpExp := Block47616.hpExp580939, ht := by decide },
  { original := ⟨47634, by norm_num⟩, p := 580969, hp := Block47616.hp580969, r := 9488, t := 44813, hrt := by decide, hc1 := Block47616.hc1580969, hpExp := Block47616.hpExp580969, ht := by decide },
  { original := ⟨47635, by norm_num⟩, p := 581029, hp := Block47616.hp581029, r := 207876, t := 470433, hrt := by decide, hc1 := Block47616.hc1581029, hpExp := Block47616.hpExp581029, ht := by decide },
  { original := ⟨47636, by norm_num⟩, p := 581041, hp := Block47616.hp581041, r := 562088, t := 500373, hrt := by decide, hc1 := Block47616.hc1581041, hpExp := Block47616.hpExp581041, ht := by decide },
  { original := ⟨47637, by norm_num⟩, p := 581047, hp := Block47616.hp581047, r := 230837, t := 391765, hrt := by decide, hc1 := Block47616.hc1581047, hpExp := Block47616.hpExp581047, ht := by decide },
  { original := ⟨47638, by norm_num⟩, p := 581069, hp := Block47616.hp581069, r := 42720, t := 350828, hrt := by decide, hc1 := Block47616.hc1581069, hpExp := Block47616.hpExp581069, ht := by decide },
  { original := ⟨47639, by norm_num⟩, p := 581069, hp := Block47616.hp581069, r := 174816, t := 579419, hrt := by decide, hc1 := Block47616.hc1581069, hpExp := Block47616.hpExp581069, ht := by decide },
  { original := ⟨47640, by norm_num⟩, p := 581069, hp := Block47616.hp581069, r := 398103, t := 231891, hrt := by decide, hc1 := Block47616.hc1581069, hpExp := Block47616.hpExp581069, ht := by decide },
  { original := ⟨47641, by norm_num⟩, p := 581071, hp := Block47616.hp581071, r := 38497, t := 398896, hrt := by decide, hc1 := Block47616.hc1581071, hpExp := Block47616.hpExp581071, ht := by decide },
  { original := ⟨47642, by norm_num⟩, p := 581071, hp := Block47616.hp581071, r := 237959, t := 64879, hrt := by decide, hc1 := Block47616.hc1581071, hpExp := Block47616.hpExp581071, ht := by decide },
  { original := ⟨47643, by norm_num⟩, p := 581071, hp := Block47616.hp581071, r := 534779, t := 117296, hrt := by decide, hc1 := Block47616.hc1581071, hpExp := Block47616.hpExp581071, ht := by decide },
  { original := ⟨47644, by norm_num⟩, p := 581089, hp := Block47616.hp581089, r := 295186, t := 129449, hrt := by decide, hc1 := Block47616.hc1581089, hpExp := Block47616.hpExp581089, ht := by decide },
  { original := ⟨47645, by norm_num⟩, p := 581099, hp := Block47616.hp581099, r := 60733, t := 287898, hrt := by decide, hc1 := Block47616.hc1581099, hpExp := Block47616.hpExp581099, ht := by decide },
  { original := ⟨47646, by norm_num⟩, p := 581137, hp := Block47616.hp581137, r := 310156, t := 90498, hrt := by decide, hc1 := Block47616.hc1581137, hpExp := Block47616.hpExp581137, ht := by decide },
  { original := ⟨47647, by norm_num⟩, p := 581143, hp := Block47616.hp581143, r := 229305, t := 438644, hrt := by decide, hc1 := Block47616.hc1581143, hpExp := Block47616.hpExp581143, ht := by decide },
  { original := ⟨47648, by norm_num⟩, p := 581143, hp := Block47616.hp581143, r := 398607, t := 170125, hrt := by decide, hc1 := Block47616.hc1581143, hpExp := Block47616.hpExp581143, ht := by decide },
  { original := ⟨47649, by norm_num⟩, p := 581143, hp := Block47616.hp581143, r := 421442, t := 553517, hrt := by decide, hc1 := Block47616.hc1581143, hpExp := Block47616.hpExp581143, ht := by decide },
  { original := ⟨47650, by norm_num⟩, p := 581149, hp := Block47616.hp581149, r := 411276, t := 449911, hrt := by decide, hc1 := Block47616.hc1581149, hpExp := Block47616.hpExp581149, ht := by decide },
  { original := ⟨47651, by norm_num⟩, p := 581173, hp := Block47616.hp581173, r := 117867, t := 140548, hrt := by decide, hc1 := Block47616.hc1581173, hpExp := Block47616.hpExp581173, ht := by decide },
  { original := ⟨47652, by norm_num⟩, p := 581177, hp := Block47616.hp581177, r := 176136, t := 38816, hrt := by decide, hc1 := Block47616.hc1581177, hpExp := Block47616.hpExp581177, ht := by decide },
  { original := ⟨47653, by norm_num⟩, p := 581183, hp := Block47616.hp581183, r := 373968, t := 74297, hrt := by decide, hc1 := Block47616.hc1581183, hpExp := Block47616.hpExp581183, ht := by decide },
  { original := ⟨47654, by norm_num⟩, p := 581197, hp := Block47616.hp581197, r := 413579, t := 288120, hrt := by decide, hc1 := Block47616.hc1581197, hpExp := Block47616.hpExp581197, ht := by decide },
  { original := ⟨47655, by norm_num⟩, p := 581197, hp := Block47616.hp581197, r := 433662, t := 171443, hrt := by decide, hc1 := Block47616.hc1581197, hpExp := Block47616.hpExp581197, ht := by decide },
  { original := ⟨47656, by norm_num⟩, p := 581197, hp := Block47616.hp581197, r := 488551, t := 121634, hrt := by decide, hc1 := Block47616.hc1581197, hpExp := Block47616.hpExp581197, ht := by decide },
  { original := ⟨47657, by norm_num⟩, p := 581201, hp := Block47616.hp581201, r := 444381, t := 562161, hrt := by decide, hc1 := Block47616.hc1581201, hpExp := Block47616.hpExp581201, ht := by decide },
  { original := ⟨47658, by norm_num⟩, p := 581237, hp := Block47616.hp581237, r := 137160, t := 245584, hrt := by decide, hc1 := Block47616.hc1581237, hpExp := Block47616.hpExp581237, ht := by decide },
  { original := ⟨47659, by norm_num⟩, p := 581237, hp := Block47616.hp581237, r := 153850, t := 499304, hrt := by decide, hc1 := Block47616.hc1581237, hpExp := Block47616.hpExp581237, ht := by decide },
  { original := ⟨47660, by norm_num⟩, p := 581237, hp := Block47616.hp581237, r := 256374, t := 417586, hrt := by decide, hc1 := Block47616.hc1581237, hpExp := Block47616.hpExp581237, ht := by decide },
  { original := ⟨47661, by norm_num⟩, p := 581239, hp := Block47616.hp581239, r := 190968, t := 109282, hrt := by decide, hc1 := Block47616.hc1581239, hpExp := Block47616.hpExp581239, ht := by decide },
  { original := ⟨47662, by norm_num⟩, p := 581261, hp := Block47616.hp581261, r := 451467, t := 248050, hrt := by decide, hc1 := Block47616.hc1581261, hpExp := Block47616.hpExp581261, ht := by decide },
  { original := ⟨47663, by norm_num⟩, p := 581293, hp := Block47616.hp581293, r := 148599, t := 466849, hrt := by decide, hc1 := Block47616.hc1581293, hpExp := Block47616.hpExp581293, ht := by decide },
  { original := ⟨47664, by norm_num⟩, p := 581311, hp := Block47616.hp581311, r := 580062, t := 531414, hrt := by decide, hc1 := Block47616.hc1581311, hpExp := Block47616.hpExp581311, ht := by decide },
  { original := ⟨47665, by norm_num⟩, p := 581323, hp := Block47616.hp581323, r := 409018, t := 485297, hrt := by decide, hc1 := Block47616.hc1581323, hpExp := Block47616.hpExp581323, ht := by decide },
  { original := ⟨47666, by norm_num⟩, p := 581333, hp := Block47616.hp581333, r := 42535, t := 391754, hrt := by decide, hc1 := Block47616.hc1581333, hpExp := Block47616.hpExp581333, ht := by decide },
  { original := ⟨47667, by norm_num⟩, p := 581341, hp := Block47616.hp581341, r := 249435, t := 355910, hrt := by decide, hc1 := Block47616.hc1581341, hpExp := Block47616.hpExp581341, ht := by decide },
  { original := ⟨47668, by norm_num⟩, p := 581369, hp := Block47616.hp581369, r := 328135, t := 161776, hrt := by decide, hc1 := Block47616.hc1581369, hpExp := Block47616.hpExp581369, ht := by decide },
  { original := ⟨47669, by norm_num⟩, p := 581377, hp := Block47616.hp581377, r := 207544, t := 151915, hrt := by decide, hc1 := Block47616.hc1581377, hpExp := Block47616.hpExp581377, ht := by decide },
  { original := ⟨47670, by norm_num⟩, p := 581411, hp := Block47616.hp581411, r := 9099, t := 286829, hrt := by decide, hc1 := Block47616.hc1581411, hpExp := Block47616.hpExp581411, ht := by decide },
  { original := ⟨47671, by norm_num⟩, p := 581411, hp := Block47616.hp581411, r := 17875, t := 424036, hrt := by decide, hc1 := Block47616.hc1581411, hpExp := Block47616.hpExp581411, ht := by decide },
  { original := ⟨47672, by norm_num⟩, p := 581411, hp := Block47616.hp581411, r := 240090, t := 451957, hrt := by decide, hc1 := Block47616.hc1581411, hpExp := Block47616.hpExp581411, ht := by decide },
  { original := ⟨47673, by norm_num⟩, p := 581429, hp := Block47616.hp581429, r := 199566, t := 265749, hrt := by decide, hc1 := Block47616.hc1581429, hpExp := Block47616.hpExp581429, ht := by decide },
  { original := ⟨47674, by norm_num⟩, p := 581443, hp := Block47616.hp581443, r := 23742, t := 512972, hrt := by decide, hc1 := Block47616.hc1581443, hpExp := Block47616.hpExp581443, ht := by decide },
  { original := ⟨47675, by norm_num⟩, p := 581443, hp := Block47616.hp581443, r := 179095, t := 117725, hrt := by decide, hc1 := Block47616.hc1581443, hpExp := Block47616.hpExp581443, ht := by decide },
  { original := ⟨47676, by norm_num⟩, p := 581443, hp := Block47616.hp581443, r := 395110, t := 532189, hrt := by decide, hc1 := Block47616.hc1581443, hpExp := Block47616.hpExp581443, ht := by decide },
  { original := ⟨47677, by norm_num⟩, p := 581473, hp := Block47616.hp581473, r := 266106, t := 553649, hrt := by decide, hc1 := Block47616.hc1581473, hpExp := Block47616.hpExp581473, ht := by decide },
  { original := ⟨47678, by norm_num⟩, p := 581491, hp := Block47616.hp581491, r := 364969, t := 480622, hrt := by decide, hc1 := Block47616.hc1581491, hpExp := Block47616.hpExp581491, ht := by decide },
  { original := ⟨47679, by norm_num⟩, p := 581521, hp := Block47616.hp581521, r := 206801, t := 408954, hrt := by decide, hc1 := Block47616.hc1581521, hpExp := Block47616.hpExp581521, ht := by decide },
  { original := ⟨47680, by norm_num⟩, p := 581527, hp := Block47616.hp581527, r := 78762, t := 238071, hrt := by decide, hc1 := Block47616.hc1581527, hpExp := Block47616.hpExp581527, ht := by decide },
  { original := ⟨47681, by norm_num⟩, p := 581549, hp := Block47616.hp581549, r := 91832, t := 97798, hrt := by decide, hc1 := Block47616.hc1581549, hpExp := Block47616.hpExp581549, ht := by decide },
  { original := ⟨47682, by norm_num⟩, p := 581551, hp := Block47616.hp581551, r := 449417, t := 56791, hrt := by decide, hc1 := Block47616.hc1581551, hpExp := Block47616.hpExp581551, ht := by decide },
  { original := ⟨47683, by norm_num⟩, p := 581557, hp := Block47616.hp581557, r := 447951, t := 27832, hrt := by decide, hc1 := Block47616.hc1581557, hpExp := Block47616.hpExp581557, ht := by decide },
  { original := ⟨47684, by norm_num⟩, p := 581597, hp := Block47616.hp581597, r := 33973, t := 209947, hrt := by decide, hc1 := Block47616.hc1581597, hpExp := Block47616.hpExp581597, ht := by decide },
  { original := ⟨47685, by norm_num⟩, p := 581599, hp := Block47616.hp581599, r := 94751, t := 561272, hrt := by decide, hc1 := Block47616.hc1581599, hpExp := Block47616.hpExp581599, ht := by decide },
  { original := ⟨47686, by norm_num⟩, p := 581617, hp := Block47616.hp581617, r := 398394, t := 321009, hrt := by decide, hc1 := Block47616.hc1581617, hpExp := Block47616.hpExp581617, ht := by decide },
  { original := ⟨47687, by norm_num⟩, p := 581639, hp := Block47616.hp581639, r := 474082, t := 249060, hrt := by decide, hc1 := Block47616.hc1581639, hpExp := Block47616.hpExp581639, ht := by decide },
  { original := ⟨47688, by norm_num⟩, p := 581657, hp := Block47616.hp581657, r := 192455, t := 482874, hrt := by decide, hc1 := Block47616.hc1581657, hpExp := Block47616.hpExp581657, ht := by decide },
  { original := ⟨47689, by norm_num⟩, p := 581663, hp := Block47616.hp581663, r := 275917, t := 37687, hrt := by decide, hc1 := Block47616.hc1581663, hpExp := Block47616.hpExp581663, ht := by decide },
  { original := ⟨47690, by norm_num⟩, p := 581683, hp := Block47616.hp581683, r := 274283, t := 530118, hrt := by decide, hc1 := Block47616.hc1581683, hpExp := Block47616.hpExp581683, ht := by decide },
  { original := ⟨47691, by norm_num⟩, p := 581699, hp := Block47616.hp581699, r := 512572, t := 421650, hrt := by decide, hc1 := Block47616.hc1581699, hpExp := Block47616.hpExp581699, ht := by decide },
  { original := ⟨47692, by norm_num⟩, p := 581729, hp := Block47616.hp581729, r := 309155, t := 274849, hrt := by decide, hc1 := Block47616.hc1581729, hpExp := Block47616.hpExp581729, ht := by decide },
  { original := ⟨47693, by norm_num⟩, p := 581753, hp := Block47616.hp581753, r := 177881, t := 62637, hrt := by decide, hc1 := Block47616.hc1581753, hpExp := Block47616.hpExp581753, ht := by decide },
  { original := ⟨47694, by norm_num⟩, p := 581753, hp := Block47616.hp581753, r := 257327, t := 119763, hrt := by decide, hc1 := Block47616.hc1581753, hpExp := Block47616.hpExp581753, ht := by decide },
  { original := ⟨47695, by norm_num⟩, p := 581753, hp := Block47616.hp581753, r := 471344, t := 399353, hrt := by decide, hc1 := Block47616.hc1581753, hpExp := Block47616.hpExp581753, ht := by decide },
  { original := ⟨47696, by norm_num⟩, p := 581767, hp := Block47616.hp581767, r := 406734, t := 476613, hrt := by decide, hc1 := Block47616.hc1581767, hpExp := Block47616.hpExp581767, ht := by decide },
  { original := ⟨47697, by norm_num⟩, p := 581767, hp := Block47616.hp581767, r := 433665, t := 22817, hrt := by decide, hc1 := Block47616.hc1581767, hpExp := Block47616.hpExp581767, ht := by decide },
  { original := ⟨47698, by norm_num⟩, p := 581767, hp := Block47616.hp581767, r := 435512, t := 82337, hrt := by decide, hc1 := Block47616.hc1581767, hpExp := Block47616.hpExp581767, ht := by decide },
  { original := ⟨47699, by norm_num⟩, p := 581773, hp := Block47616.hp581773, r := 573599, t := 186609, hrt := by decide, hc1 := Block47616.hc1581773, hpExp := Block47616.hpExp581773, ht := by decide },
  { original := ⟨47700, by norm_num⟩, p := 581821, hp := Block47616.hp581821, r := 183711, t := 84819, hrt := by decide, hc1 := Block47616.hc1581821, hpExp := Block47616.hpExp581821, ht := by decide },
  { original := ⟨47701, by norm_num⟩, p := 581863, hp := Block47616.hp581863, r := 266758, t := 331309, hrt := by decide, hc1 := Block47616.hc1581863, hpExp := Block47616.hpExp581863, ht := by decide },
  { original := ⟨47702, by norm_num⟩, p := 581869, hp := Block47616.hp581869, r := 312343, t := 82659, hrt := by decide, hc1 := Block47616.hc1581869, hpExp := Block47616.hpExp581869, ht := by decide },
  { original := ⟨47703, by norm_num⟩, p := 581873, hp := Block47616.hp581873, r := 578856, t := 361663, hrt := by decide, hc1 := Block47616.hc1581873, hpExp := Block47616.hpExp581873, ht := by decide },
  { original := ⟨47704, by norm_num⟩, p := 581891, hp := Block47616.hp581891, r := 96609, t := 345241, hrt := by decide, hc1 := Block47616.hc1581891, hpExp := Block47616.hpExp581891, ht := by decide },
  { original := ⟨47705, by norm_num⟩, p := 581891, hp := Block47616.hp581891, r := 109451, t := 325242, hrt := by decide, hc1 := Block47616.hc1581891, hpExp := Block47616.hpExp581891, ht := by decide },
  { original := ⟨47706, by norm_num⟩, p := 581891, hp := Block47616.hp581891, r := 555786, t := 493299, hrt := by decide, hc1 := Block47616.hc1581891, hpExp := Block47616.hpExp581891, ht := by decide },
  { original := ⟨47707, by norm_num⟩, p := 581909, hp := Block47616.hp581909, r := 341040, t := 449119, hrt := by decide, hc1 := Block47616.hc1581909, hpExp := Block47616.hpExp581909, ht := by decide },
  { original := ⟨47708, by norm_num⟩, p := 581909, hp := Block47616.hp581909, r := 427233, t := 212051, hrt := by decide, hc1 := Block47616.hc1581909, hpExp := Block47616.hpExp581909, ht := by decide },
  { original := ⟨47709, by norm_num⟩, p := 581909, hp := Block47616.hp581909, r := 504920, t := 502648, hrt := by decide, hc1 := Block47616.hc1581909, hpExp := Block47616.hpExp581909, ht := by decide },
  { original := ⟨47710, by norm_num⟩, p := 581921, hp := Block47616.hp581921, r := 519300, t := 318939, hrt := by decide, hc1 := Block47616.hc1581921, hpExp := Block47616.hpExp581921, ht := by decide },
  { original := ⟨47711, by norm_num⟩, p := 581941, hp := Block47616.hp581941, r := 120639, t := 533334, hrt := by decide, hc1 := Block47616.hc1581941, hpExp := Block47616.hpExp581941, ht := by decide },
  { original := ⟨47712, by norm_num⟩, p := 581947, hp := Block47616.hp581947, r := 176092, t := 299884, hrt := by decide, hc1 := Block47616.hc1581947, hpExp := Block47616.hpExp581947, ht := by decide },
  { original := ⟨47713, by norm_num⟩, p := 581983, hp := Block47616.hp581983, r := 73871, t := 298353, hrt := by decide, hc1 := Block47616.hc1581983, hpExp := Block47616.hpExp581983, ht := by decide },
  { original := ⟨47714, by norm_num⟩, p := 582013, hp := Block47616.hp582013, r := 77924, t := 523588, hrt := by decide, hc1 := Block47616.hc1582013, hpExp := Block47616.hpExp582013, ht := by decide },
  { original := ⟨47715, by norm_num⟩, p := 582031, hp := Block47616.hp582031, r := 402483, t := 14311, hrt := by decide, hc1 := Block47616.hc1582031, hpExp := Block47616.hpExp582031, ht := by decide },
  { original := ⟨47716, by norm_num⟩, p := 582031, hp := Block47616.hp582031, r := 428083, t := 398544, hrt := by decide, hc1 := Block47616.hc1582031, hpExp := Block47616.hpExp582031, ht := by decide },
  { original := ⟨47717, by norm_num⟩, p := 582031, hp := Block47616.hp582031, r := 555497, t := 169176, hrt := by decide, hc1 := Block47616.hc1582031, hpExp := Block47616.hpExp582031, ht := by decide },
  { original := ⟨47718, by norm_num⟩, p := 582067, hp := Block47616.hp582067, r := 465654, t := 37822, hrt := by decide, hc1 := Block47616.hc1582067, hpExp := Block47616.hpExp582067, ht := by decide },
  { original := ⟨47719, by norm_num⟩, p := 582083, hp := Block47616.hp582083, r := 1713, t := 411392, hrt := by decide, hc1 := Block47616.hc1582083, hpExp := Block47616.hpExp582083, ht := by decide },
  { original := ⟨47720, by norm_num⟩, p := 582119, hp := Block47616.hp582119, r := 315887, t := 345709, hrt := by decide, hc1 := Block47616.hc1582119, hpExp := Block47616.hpExp582119, ht := by decide },
  { original := ⟨47721, by norm_num⟩, p := 582119, hp := Block47616.hp582119, r := 336416, t := 462594, hrt := by decide, hc1 := Block47616.hc1582119, hpExp := Block47616.hpExp582119, ht := by decide },
  { original := ⟨47722, by norm_num⟩, p := 582119, hp := Block47616.hp582119, r := 357072, t := 355935, hrt := by decide, hc1 := Block47616.hc1582119, hpExp := Block47616.hpExp582119, ht := by decide },
  { original := ⟨47723, by norm_num⟩, p := 582137, hp := Block47616.hp582137, r := 101061, t := 468750, hrt := by decide, hc1 := Block47616.hc1582137, hpExp := Block47616.hpExp582137, ht := by decide },
  { original := ⟨47724, by norm_num⟩, p := 582137, hp := Block47616.hp582137, r := 228198, t := 309528, hrt := by decide, hc1 := Block47616.hc1582137, hpExp := Block47616.hpExp582137, ht := by decide },
  { original := ⟨47725, by norm_num⟩, p := 582137, hp := Block47616.hp582137, r := 475790, t := 385996, hrt := by decide, hc1 := Block47616.hc1582137, hpExp := Block47616.hpExp582137, ht := by decide },
  { original := ⟨47726, by norm_num⟩, p := 582139, hp := Block47616.hp582139, r := 261921, t := 366689, hrt := by decide, hc1 := Block47616.hc1582139, hpExp := Block47616.hpExp582139, ht := by decide },
  { original := ⟨47727, by norm_num⟩, p := 582139, hp := Block47616.hp582139, r := 503524, t := 137271, hrt := by decide, hc1 := Block47616.hc1582139, hpExp := Block47616.hpExp582139, ht := by decide },
  { original := ⟨47728, by norm_num⟩, p := 582139, hp := Block47616.hp582139, r := 523450, t := 78179, hrt := by decide, hc1 := Block47616.hc1582139, hpExp := Block47616.hpExp582139, ht := by decide },
  { original := ⟨47729, by norm_num⟩, p := 582161, hp := Block47616.hp582161, r := 248069, t := 159212, hrt := by decide, hc1 := Block47616.hc1582161, hpExp := Block47616.hpExp582161, ht := by decide },
  { original := ⟨47730, by norm_num⟩, p := 582161, hp := Block47616.hp582161, r := 342394, t := 267220, hrt := by decide, hc1 := Block47616.hc1582161, hpExp := Block47616.hpExp582161, ht := by decide },
  { original := ⟨47731, by norm_num⟩, p := 582161, hp := Block47616.hp582161, r := 402668, t := 155729, hrt := by decide, hc1 := Block47616.hc1582161, hpExp := Block47616.hpExp582161, ht := by decide },
  { original := ⟨47732, by norm_num⟩, p := 582167, hp := Block47616.hp582167, r := 62627, t := 311639, hrt := by decide, hc1 := Block47616.hc1582167, hpExp := Block47616.hpExp582167, ht := by decide },
  { original := ⟨47733, by norm_num⟩, p := 582203, hp := Block47616.hp582203, r := 488137, t := 147446, hrt := by decide, hc1 := Block47616.hc1582203, hpExp := Block47616.hpExp582203, ht := by decide },
  { original := ⟨47734, by norm_num⟩, p := 582221, hp := Block47616.hp582221, r := 112033, t := 18128, hrt := by decide, hc1 := Block47616.hc1582221, hpExp := Block47616.hpExp582221, ht := by decide },
  { original := ⟨47735, by norm_num⟩, p := 582221, hp := Block47616.hp582221, r := 404590, t := 411124, hrt := by decide, hc1 := Block47616.hc1582221, hpExp := Block47616.hpExp582221, ht := by decide },
  { original := ⟨47736, by norm_num⟩, p := 582221, hp := Block47616.hp582221, r := 477693, t := 152969, hrt := by decide, hc1 := Block47616.hc1582221, hpExp := Block47616.hpExp582221, ht := by decide },
  { original := ⟨47737, by norm_num⟩, p := 582223, hp := Block47616.hp582223, r := 171396, t := 113715, hrt := by decide, hc1 := Block47616.hc1582223, hpExp := Block47616.hpExp582223, ht := by decide },
  { original := ⟨47738, by norm_num⟩, p := 582223, hp := Block47616.hp582223, r := 222271, t := 84006, hrt := by decide, hc1 := Block47616.hc1582223, hpExp := Block47616.hpExp582223, ht := by decide },
  { original := ⟨47739, by norm_num⟩, p := 582223, hp := Block47616.hp582223, r := 267825, t := 384502, hrt := by decide, hc1 := Block47616.hc1582223, hpExp := Block47616.hpExp582223, ht := by decide },
  { original := ⟨47740, by norm_num⟩, p := 582227, hp := Block47616.hp582227, r := 28692, t := 443653, hrt := by decide, hc1 := Block47616.hc1582227, hpExp := Block47616.hpExp582227, ht := by decide },
  { original := ⟨47741, by norm_num⟩, p := 582227, hp := Block47616.hp582227, r := 201548, t := 71838, hrt := by decide, hc1 := Block47616.hc1582227, hpExp := Block47616.hpExp582227, ht := by decide },
  { original := ⟨47742, by norm_num⟩, p := 582227, hp := Block47616.hp582227, r := 253628, t := 66736, hrt := by decide, hc1 := Block47616.hc1582227, hpExp := Block47616.hpExp582227, ht := by decide },
  { original := ⟨47743, by norm_num⟩, p := 582317, hp := Block47616.hp582317, r := 234078, t := 356750, hrt := by decide, hc1 := Block47616.hc1582317, hpExp := Block47616.hpExp582317, ht := by decide },
  { original := ⟨47744, by norm_num⟩, p := 582319, hp := Block47616.hp582319, r := 358171, t := 510359, hrt := by decide, hc1 := Block47616.hc1582319, hpExp := Block47616.hpExp582319, ht := by decide },
  { original := ⟨47745, by norm_num⟩, p := 582371, hp := Block47616.hp582371, r := 145331, t := 247010, hrt := by decide, hc1 := Block47616.hc1582371, hpExp := Block47616.hpExp582371, ht := by decide },
  { original := ⟨47746, by norm_num⟩, p := 582433, hp := Block47616.hp582433, r := 51061, t := 351213, hrt := by decide, hc1 := Block47616.hc1582433, hpExp := Block47616.hpExp582433, ht := by decide },
  { original := ⟨47747, by norm_num⟩, p := 582433, hp := Block47616.hp582433, r := 473145, t := 118580, hrt := by decide, hc1 := Block47616.hc1582433, hpExp := Block47616.hpExp582433, ht := by decide },
  { original := ⟨47748, by norm_num⟩, p := 582433, hp := Block47616.hp582433, r := 490154, t := 112640, hrt := by decide, hc1 := Block47616.hc1582433, hpExp := Block47616.hpExp582433, ht := by decide },
  { original := ⟨47749, by norm_num⟩, p := 582451, hp := Block47616.hp582451, r := 297960, t := 571727, hrt := by decide, hc1 := Block47616.hc1582451, hpExp := Block47616.hpExp582451, ht := by decide },
  { original := ⟨47750, by norm_num⟩, p := 582469, hp := Block47616.hp582469, r := 305123, t := 356035, hrt := by decide, hc1 := Block47616.hc1582469, hpExp := Block47616.hpExp582469, ht := by decide },
  { original := ⟨47751, by norm_num⟩, p := 582499, hp := Block47616.hp582499, r := 162223, t := 334610, hrt := by decide, hc1 := Block47616.hc1582499, hpExp := Block47616.hpExp582499, ht := by decide },
  { original := ⟨47752, by norm_num⟩, p := 582509, hp := Block47616.hp582509, r := 538726, t := 187164, hrt := by decide, hc1 := Block47616.hc1582509, hpExp := Block47616.hpExp582509, ht := by decide },
  { original := ⟨47753, by norm_num⟩, p := 582511, hp := Block47616.hp582511, r := 139562, t := 133600, hrt := by decide, hc1 := Block47616.hc1582511, hpExp := Block47616.hpExp582511, ht := by decide },
  { original := ⟨47754, by norm_num⟩, p := 582541, hp := Block47616.hp582541, r := 201689, t := 456477, hrt := by decide, hc1 := Block47616.hc1582541, hpExp := Block47616.hpExp582541, ht := by decide },
  { original := ⟨47755, by norm_num⟩, p := 582551, hp := Block47616.hp582551, r := 102242, t := 399552, hrt := by decide, hc1 := Block47616.hc1582551, hpExp := Block47616.hpExp582551, ht := by decide },
  { original := ⟨47756, by norm_num⟩, p := 582551, hp := Block47616.hp582551, r := 268975, t := 555506, hrt := by decide, hc1 := Block47616.hc1582551, hpExp := Block47616.hpExp582551, ht := by decide },
  { original := ⟨47757, by norm_num⟩, p := 582551, hp := Block47616.hp582551, r := 559689, t := 210044, hrt := by decide, hc1 := Block47616.hc1582551, hpExp := Block47616.hpExp582551, ht := by decide },
  { original := ⟨47758, by norm_num⟩, p := 582563, hp := Block47616.hp582563, r := 181818, t := 368791, hrt := by decide, hc1 := Block47616.hc1582563, hpExp := Block47616.hpExp582563, ht := by decide },
  { original := ⟨47759, by norm_num⟩, p := 582601, hp := Block47616.hp582601, r := 232853, t := 430210, hrt := by decide, hc1 := Block47616.hc1582601, hpExp := Block47616.hpExp582601, ht := by decide },
  { original := ⟨47760, by norm_num⟩, p := 582623, hp := Block47616.hp582623, r := 417504, t := 4500, hrt := by decide, hc1 := Block47616.hc1582623, hpExp := Block47616.hpExp582623, ht := by decide },
  { original := ⟨47761, by norm_num⟩, p := 582677, hp := Block47616.hp582677, r := 312391, t := 320685, hrt := by decide, hc1 := Block47616.hc1582677, hpExp := Block47616.hpExp582677, ht := by decide },
  { original := ⟨47762, by norm_num⟩, p := 582689, hp := Block47616.hp582689, r := 247627, t := 20496, hrt := by decide, hc1 := Block47616.hc1582689, hpExp := Block47616.hpExp582689, ht := by decide },
  { original := ⟨47763, by norm_num⟩, p := 582691, hp := Block47616.hp582691, r := 458950, t := 320673, hrt := by decide, hc1 := Block47616.hc1582691, hpExp := Block47616.hpExp582691, ht := by decide },
  { original := ⟨47764, by norm_num⟩, p := 582721, hp := Block47616.hp582721, r := 116365, t := 284992, hrt := by decide, hc1 := Block47616.hc1582721, hpExp := Block47616.hpExp582721, ht := by decide },
  { original := ⟨47765, by norm_num⟩, p := 582721, hp := Block47616.hp582721, r := 450395, t := 501819, hrt := by decide, hc1 := Block47616.hc1582721, hpExp := Block47616.hpExp582721, ht := by decide },
  { original := ⟨47766, by norm_num⟩, p := 582721, hp := Block47616.hp582721, r := 479607, t := 378631, hrt := by decide, hc1 := Block47616.hc1582721, hpExp := Block47616.hpExp582721, ht := by decide },
  { original := ⟨47767, by norm_num⟩, p := 582727, hp := Block47616.hp582727, r := 137674, t := 77349, hrt := by decide, hc1 := Block47616.hc1582727, hpExp := Block47616.hpExp582727, ht := by decide },
  { original := ⟨47768, by norm_num⟩, p := 582727, hp := Block47616.hp582727, r := 177648, t := 497227, hrt := by decide, hc1 := Block47616.hc1582727, hpExp := Block47616.hpExp582727, ht := by decide },
  { original := ⟨47769, by norm_num⟩, p := 582727, hp := Block47616.hp582727, r := 286217, t := 8151, hrt := by decide, hc1 := Block47616.hc1582727, hpExp := Block47616.hpExp582727, ht := by decide },
  { original := ⟨47770, by norm_num⟩, p := 582731, hp := Block47616.hp582731, r := 254799, t := 365437, hrt := by decide, hc1 := Block47616.hc1582731, hpExp := Block47616.hpExp582731, ht := by decide },
  { original := ⟨47771, by norm_num⟩, p := 582731, hp := Block47616.hp582731, r := 320241, t := 216761, hrt := by decide, hc1 := Block47616.hc1582731, hpExp := Block47616.hpExp582731, ht := by decide },
  { original := ⟨47772, by norm_num⟩, p := 582731, hp := Block47616.hp582731, r := 368744, t := 533, hrt := by decide, hc1 := Block47616.hc1582731, hpExp := Block47616.hpExp582731, ht := by decide },
  { original := ⟨47773, by norm_num⟩, p := 582763, hp := Block47616.hp582763, r := 324361, t := 148340, hrt := by decide, hc1 := Block47616.hc1582763, hpExp := Block47616.hpExp582763, ht := by decide },
  { original := ⟨47774, by norm_num⟩, p := 582773, hp := Block47616.hp582773, r := 37219, t := 427013, hrt := by decide, hc1 := Block47616.hc1582773, hpExp := Block47616.hpExp582773, ht := by decide },
  { original := ⟨47775, by norm_num⟩, p := 582773, hp := Block47616.hp582773, r := 51630, t := 255969, hrt := by decide, hc1 := Block47616.hc1582773, hpExp := Block47616.hpExp582773, ht := by decide },
  { original := ⟨47776, by norm_num⟩, p := 582773, hp := Block47616.hp582773, r := 544310, t := 482564, hrt := by decide, hc1 := Block47616.hc1582773, hpExp := Block47616.hpExp582773, ht := by decide },
  { original := ⟨47777, by norm_num⟩, p := 582781, hp := Block47616.hp582781, r := 66289, t := 446094, hrt := by decide, hc1 := Block47616.hc1582781, hpExp := Block47616.hpExp582781, ht := by decide },
  { original := ⟨47778, by norm_num⟩, p := 582851, hp := Block47616.hp582851, r := 335050, t := 334275, hrt := by decide, hc1 := Block47616.hc1582851, hpExp := Block47616.hpExp582851, ht := by decide },
  { original := ⟨47779, by norm_num⟩, p := 582853, hp := Block47616.hp582853, r := 446928, t := 276866, hrt := by decide, hc1 := Block47616.hc1582853, hpExp := Block47616.hpExp582853, ht := by decide },
  { original := ⟨47780, by norm_num⟩, p := 582887, hp := Block47616.hp582887, r := 469331, t := 224924, hrt := by decide, hc1 := Block47616.hc1582887, hpExp := Block47616.hpExp582887, ht := by decide },
  { original := ⟨47781, by norm_num⟩, p := 582899, hp := Block47616.hp582899, r := 141568, t := 573695, hrt := by decide, hc1 := Block47616.hc1582899, hpExp := Block47616.hpExp582899, ht := by decide },
  { original := ⟨47782, by norm_num⟩, p := 582937, hp := Block47616.hp582937, r := 10716, t := 36273, hrt := by decide, hc1 := Block47616.hc1582937, hpExp := Block47616.hpExp582937, ht := by decide },
  { original := ⟨47783, by norm_num⟩, p := 582949, hp := Block47616.hp582949, r := 369793, t := 105335, hrt := by decide, hc1 := Block47616.hc1582949, hpExp := Block47616.hpExp582949, ht := by decide },
  { original := ⟨47784, by norm_num⟩, p := 582949, hp := Block47616.hp582949, r := 446129, t := 69828, hrt := by decide, hc1 := Block47616.hc1582949, hpExp := Block47616.hpExp582949, ht := by decide },
  { original := ⟨47785, by norm_num⟩, p := 582949, hp := Block47616.hp582949, r := 565718, t := 407786, hrt := by decide, hc1 := Block47616.hc1582949, hpExp := Block47616.hpExp582949, ht := by decide },
  { original := ⟨47786, by norm_num⟩, p := 582961, hp := Block47616.hp582961, r := 298251, t := 364723, hrt := by decide, hc1 := Block47616.hc1582961, hpExp := Block47616.hpExp582961, ht := by decide },
  { original := ⟨47787, by norm_num⟩, p := 582961, hp := Block47616.hp582961, r := 371463, t := 188097, hrt := by decide, hc1 := Block47616.hc1582961, hpExp := Block47616.hpExp582961, ht := by decide },
  { original := ⟨47788, by norm_num⟩, p := 582961, hp := Block47616.hp582961, r := 458799, t := 30141, hrt := by decide, hc1 := Block47616.hc1582961, hpExp := Block47616.hpExp582961, ht := by decide },
  { original := ⟨47789, by norm_num⟩, p := 582983, hp := Block47616.hp582983, r := 392983, t := 89520, hrt := by decide, hc1 := Block47616.hc1582983, hpExp := Block47616.hpExp582983, ht := by decide },
  { original := ⟨47790, by norm_num⟩, p := 582983, hp := Block47616.hp582983, r := 528741, t := 451696, hrt := by decide, hc1 := Block47616.hc1582983, hpExp := Block47616.hpExp582983, ht := by decide },
  { original := ⟨47791, by norm_num⟩, p := 582983, hp := Block47616.hp582983, r := 560752, t := 41767, hrt := by decide, hc1 := Block47616.hc1582983, hpExp := Block47616.hpExp582983, ht := by decide },
  { original := ⟨47792, by norm_num⟩, p := 583007, hp := Block47616.hp583007, r := 264878, t := 493404, hrt := by decide, hc1 := Block47616.hc1583007, hpExp := Block47616.hpExp583007, ht := by decide },
  { original := ⟨47793, by norm_num⟩, p := 583013, hp := Block47616.hp583013, r := 529537, t := 324524, hrt := by decide, hc1 := Block47616.hc1583013, hpExp := Block47616.hpExp583013, ht := by decide },
  { original := ⟨47794, by norm_num⟩, p := 583019, hp := Block47616.hp583019, r := 229737, t := 563989, hrt := by decide, hc1 := Block47616.hc1583019, hpExp := Block47616.hpExp583019, ht := by decide },
  { original := ⟨47795, by norm_num⟩, p := 583031, hp := Block47616.hp583031, r := 582523, t := 195623, hrt := by decide, hc1 := Block47616.hc1583031, hpExp := Block47616.hpExp583031, ht := by decide },
  { original := ⟨47796, by norm_num⟩, p := 583069, hp := Block47616.hp583069, r := 316605, t := 159133, hrt := by decide, hc1 := Block47616.hc1583069, hpExp := Block47616.hpExp583069, ht := by decide },
  { original := ⟨47797, by norm_num⟩, p := 583069, hp := Block47616.hp583069, r := 332940, t := 5497, hrt := by decide, hc1 := Block47616.hc1583069, hpExp := Block47616.hpExp583069, ht := by decide },
  { original := ⟨47798, by norm_num⟩, p := 583069, hp := Block47616.hp583069, r := 556068, t := 418439, hrt := by decide, hc1 := Block47616.hc1583069, hpExp := Block47616.hpExp583069, ht := by decide },
  { original := ⟨47799, by norm_num⟩, p := 583087, hp := Block47616.hp583087, r := 555631, t := 528362, hrt := by decide, hc1 := Block47616.hc1583087, hpExp := Block47616.hpExp583087, ht := by decide },
  { original := ⟨47800, by norm_num⟩, p := 583127, hp := Block47616.hp583127, r := 387237, t := 400245, hrt := by decide, hc1 := Block47616.hc1583127, hpExp := Block47616.hpExp583127, ht := by decide },
  { original := ⟨47801, by norm_num⟩, p := 583153, hp := Block47616.hp583153, r := 66194, t := 122845, hrt := by decide, hc1 := Block47616.hc1583153, hpExp := Block47616.hpExp583153, ht := by decide },
  { original := ⟨47802, by norm_num⟩, p := 583153, hp := Block47616.hp583153, r := 78741, t := 142428, hrt := by decide, hc1 := Block47616.hc1583153, hpExp := Block47616.hpExp583153, ht := by decide },
  { original := ⟨47803, by norm_num⟩, p := 583153, hp := Block47616.hp583153, r := 284421, t := 317880, hrt := by decide, hc1 := Block47616.hc1583153, hpExp := Block47616.hpExp583153, ht := by decide },
  { original := ⟨47804, by norm_num⟩, p := 583171, hp := Block47616.hp583171, r := 460693, t := 204775, hrt := by decide, hc1 := Block47616.hc1583171, hpExp := Block47616.hpExp583171, ht := by decide },
  { original := ⟨47805, by norm_num⟩, p := 583181, hp := Block47616.hp583181, r := 25125, t := 47856, hrt := by decide, hc1 := Block47616.hc1583181, hpExp := Block47616.hpExp583181, ht := by decide },
  { original := ⟨47806, by norm_num⟩, p := 583229, hp := Block47616.hp583229, r := 256142, t := 55971, hrt := by decide, hc1 := Block47616.hc1583229, hpExp := Block47616.hpExp583229, ht := by decide },
  { original := ⟨47807, by norm_num⟩, p := 583237, hp := Block47616.hp583237, r := 404873, t := 546375, hrt := by decide, hc1 := Block47616.hc1583237, hpExp := Block47616.hpExp583237, ht := by decide },
  { original := ⟨47808, by norm_num⟩, p := 583273, hp := Block47616.hp583273, r := 326114, t := 243143, hrt := by decide, hc1 := Block47616.hc1583273, hpExp := Block47616.hpExp583273, ht := by decide },
  { original := ⟨47809, by norm_num⟩, p := 583291, hp := Block47616.hp583291, r := 85719, t := 441920, hrt := by decide, hc1 := Block47616.hc1583291, hpExp := Block47616.hpExp583291, ht := by decide },
  { original := ⟨47810, by norm_num⟩, p := 583301, hp := Block47616.hp583301, r := 553103, t := 17640, hrt := by decide, hc1 := Block47616.hc1583301, hpExp := Block47616.hpExp583301, ht := by decide },
  { original := ⟨47811, by norm_num⟩, p := 583337, hp := Block47616.hp583337, r := 363267, t := 412915, hrt := by decide, hc1 := Block47616.hc1583337, hpExp := Block47616.hpExp583337, ht := by decide },
  { original := ⟨47812, by norm_num⟩, p := 583367, hp := Block47616.hp583367, r := 332661, t := 536823, hrt := by decide, hc1 := Block47616.hc1583367, hpExp := Block47616.hpExp583367, ht := by decide },
  { original := ⟨47813, by norm_num⟩, p := 583367, hp := Block47616.hp583367, r := 351018, t := 4521, hrt := by decide, hc1 := Block47616.hc1583367, hpExp := Block47616.hpExp583367, ht := by decide },
  { original := ⟨47814, by norm_num⟩, p := 583367, hp := Block47616.hp583367, r := 518415, t := 42023, hrt := by decide, hc1 := Block47616.hc1583367, hpExp := Block47616.hpExp583367, ht := by decide },
  { original := ⟨47815, by norm_num⟩, p := 583391, hp := Block47616.hp583391, r := 120443, t := 248906, hrt := by decide, hc1 := Block47616.hc1583391, hpExp := Block47616.hpExp583391, ht := by decide },
  { original := ⟨47816, by norm_num⟩, p := 583397, hp := Block47616.hp583397, r := 531564, t := 284712, hrt := by decide, hc1 := Block47616.hc1583397, hpExp := Block47616.hpExp583397, ht := by decide },
  { original := ⟨47817, by norm_num⟩, p := 583403, hp := Block47616.hp583403, r := 68136, t := 189399, hrt := by decide, hc1 := Block47616.hc1583403, hpExp := Block47616.hpExp583403, ht := by decide },
  { original := ⟨47818, by norm_num⟩, p := 583417, hp := Block47616.hp583417, r := 464670, t := 380939, hrt := by decide, hc1 := Block47616.hc1583417, hpExp := Block47616.hpExp583417, ht := by decide },
  { original := ⟨47819, by norm_num⟩, p := 583421, hp := Block47616.hp583421, r := 3866, t := 483289, hrt := by decide, hc1 := Block47616.hc1583421, hpExp := Block47616.hpExp583421, ht := by decide },
  { original := ⟨47820, by norm_num⟩, p := 583481, hp := Block47616.hp583481, r := 142233, t := 55783, hrt := by decide, hc1 := Block47616.hc1583481, hpExp := Block47616.hpExp583481, ht := by decide },
  { original := ⟨47821, by norm_num⟩, p := 583493, hp := Block47616.hp583493, r := 310919, t := 496478, hrt := by decide, hc1 := Block47616.hc1583493, hpExp := Block47616.hpExp583493, ht := by decide },
  { original := ⟨47822, by norm_num⟩, p := 583519, hp := Block47616.hp583519, r := 424101, t := 249065, hrt := by decide, hc1 := Block47616.hc1583519, hpExp := Block47616.hpExp583519, ht := by decide },
  { original := ⟨47823, by norm_num⟩, p := 583523, hp := Block47616.hp583523, r := 555840, t := 523782, hrt := by decide, hc1 := Block47616.hc1583523, hpExp := Block47616.hpExp583523, ht := by decide },
  { original := ⟨47824, by norm_num⟩, p := 583537, hp := Block47616.hp583537, r := 444531, t := 546268, hrt := by decide, hc1 := Block47616.hc1583537, hpExp := Block47616.hpExp583537, ht := by decide },
  { original := ⟨47825, by norm_num⟩, p := 583543, hp := Block47616.hp583543, r := 443001, t := 170108, hrt := by decide, hc1 := Block47616.hc1583543, hpExp := Block47616.hpExp583543, ht := by decide },
  { original := ⟨47826, by norm_num⟩, p := 583613, hp := Block47616.hp583613, r := 58435, t := 515600, hrt := by decide, hc1 := Block47616.hc1583613, hpExp := Block47616.hpExp583613, ht := by decide },
  { original := ⟨47827, by norm_num⟩, p := 583621, hp := Block47616.hp583621, r := 133225, t := 508742, hrt := by decide, hc1 := Block47616.hc1583621, hpExp := Block47616.hpExp583621, ht := by decide },
  { original := ⟨47828, by norm_num⟩, p := 583651, hp := Block47616.hp583651, r := 201678, t := 321032, hrt := by decide, hc1 := Block47616.hc1583651, hpExp := Block47616.hpExp583651, ht := by decide },
  { original := ⟨47829, by norm_num⟩, p := 583651, hp := Block47616.hp583651, r := 321040, t := 76317, hrt := by decide, hc1 := Block47616.hc1583651, hpExp := Block47616.hpExp583651, ht := by decide },
  { original := ⟨47830, by norm_num⟩, p := 583651, hp := Block47616.hp583651, r := 552738, t := 186302, hrt := by decide, hc1 := Block47616.hc1583651, hpExp := Block47616.hpExp583651, ht := by decide },
  { original := ⟨47831, by norm_num⟩, p := 583657, hp := Block47616.hp583657, r := 319994, t := 536098, hrt := by decide, hc1 := Block47616.hc1583657, hpExp := Block47616.hpExp583657, ht := by decide },
  { original := ⟨47832, by norm_num⟩, p := 583669, hp := Block47616.hp583669, r := 116738, t := 529087, hrt := by decide, hc1 := Block47616.hc1583669, hpExp := Block47616.hpExp583669, ht := by decide },
  { original := ⟨47833, by norm_num⟩, p := 583669, hp := Block47616.hp583669, r := 267585, t := 392014, hrt := by decide, hc1 := Block47616.hc1583669, hpExp := Block47616.hpExp583669, ht := by decide },
  { original := ⟨47834, by norm_num⟩, p := 583669, hp := Block47616.hp583669, r := 469395, t := 246237, hrt := by decide, hc1 := Block47616.hc1583669, hpExp := Block47616.hpExp583669, ht := by decide },
  { original := ⟨47835, by norm_num⟩, p := 583673, hp := Block47616.hp583673, r := 357602, t := 363636, hrt := by decide, hc1 := Block47616.hc1583673, hpExp := Block47616.hpExp583673, ht := by decide },
  { original := ⟨47836, by norm_num⟩, p := 583673, hp := Block47616.hp583673, r := 500185, t := 77929, hrt := by decide, hc1 := Block47616.hc1583673, hpExp := Block47616.hpExp583673, ht := by decide },
  { original := ⟨47837, by norm_num⟩, p := 583673, hp := Block47616.hp583673, r := 578984, t := 142108, hrt := by decide, hc1 := Block47616.hc1583673, hpExp := Block47616.hpExp583673, ht := by decide },
  { original := ⟨47838, by norm_num⟩, p := 583697, hp := Block47616.hp583697, r := 580785, t := 394048, hrt := by decide, hc1 := Block47616.hc1583697, hpExp := Block47616.hpExp583697, ht := by decide },
  { original := ⟨47839, by norm_num⟩, p := 583727, hp := Block47616.hp583727, r := 227706, t := 64984, hrt := by decide, hc1 := Block47616.hc1583727, hpExp := Block47616.hpExp583727, ht := by decide },
  { original := ⟨47840, by norm_num⟩, p := 583733, hp := Block47616.hp583733, r := 44221, t := 465579, hrt := by decide, hc1 := Block47616.hc1583733, hpExp := Block47616.hpExp583733, ht := by decide },
  { original := ⟨47841, by norm_num⟩, p := 583733, hp := Block47616.hp583733, r := 88599, t := 575050, hrt := by decide, hc1 := Block47616.hc1583733, hpExp := Block47616.hpExp583733, ht := by decide },
  { original := ⟨47842, by norm_num⟩, p := 583733, hp := Block47616.hp583733, r := 423611, t := 126837, hrt := by decide, hc1 := Block47616.hc1583733, hpExp := Block47616.hpExp583733, ht := by decide },
  { original := ⟨47843, by norm_num⟩, p := 583777, hp := Block47616.hp583777, r := 298818, t := 516681, hrt := by decide, hc1 := Block47616.hc1583777, hpExp := Block47616.hpExp583777, ht := by decide },
  { original := ⟨47844, by norm_num⟩, p := 583783, hp := Block47616.hp583783, r := 552363, t := 400437, hrt := by decide, hc1 := Block47616.hc1583783, hpExp := Block47616.hpExp583783, ht := by decide },
  { original := ⟨47845, by norm_num⟩, p := 583789, hp := Block47616.hp583789, r := 212452, t := 117119, hrt := by decide, hc1 := Block47616.hc1583789, hpExp := Block47616.hpExp583789, ht := by decide },
  { original := ⟨47846, by norm_num⟩, p := 583801, hp := Block47616.hp583801, r := 281616, t := 185622, hrt := by decide, hc1 := Block47616.hc1583801, hpExp := Block47616.hpExp583801, ht := by decide },
  { original := ⟨47847, by norm_num⟩, p := 583801, hp := Block47616.hp583801, r := 352111, t := 1300, hrt := by decide, hc1 := Block47616.hc1583801, hpExp := Block47616.hpExp583801, ht := by decide },
  { original := ⟨47848, by norm_num⟩, p := 583801, hp := Block47616.hp583801, r := 497528, t := 396879, hrt := by decide, hc1 := Block47616.hc1583801, hpExp := Block47616.hpExp583801, ht := by decide },
  { original := ⟨47849, by norm_num⟩, p := 583853, hp := Block47616.hp583853, r := 326092, t := 269325, hrt := by decide, hc1 := Block47616.hc1583853, hpExp := Block47616.hpExp583853, ht := by decide },
  { original := ⟨47850, by norm_num⟩, p := 583859, hp := Block47616.hp583859, r := 216613, t := 300022, hrt := by decide, hc1 := Block47616.hc1583859, hpExp := Block47616.hpExp583859, ht := by decide },
  { original := ⟨47851, by norm_num⟩, p := 583873, hp := Block47616.hp583873, r := 67395, t := 392778, hrt := by decide, hc1 := Block47616.hc1583873, hpExp := Block47616.hpExp583873, ht := by decide },
  { original := ⟨47852, by norm_num⟩, p := 583879, hp := Block47616.hp583879, r := 273727, t := 145337, hrt := by decide, hc1 := Block47616.hc1583879, hpExp := Block47616.hpExp583879, ht := by decide },
  { original := ⟨47853, by norm_num⟩, p := 583903, hp := Block47616.hp583903, r := 80292, t := 195244, hrt := by decide, hc1 := Block47616.hc1583903, hpExp := Block47616.hpExp583903, ht := by decide },
  { original := ⟨47854, by norm_num⟩, p := 583969, hp := Block47616.hp583969, r := 168503, t := 357314, hrt := by decide, hc1 := Block47616.hc1583969, hpExp := Block47616.hpExp583969, ht := by decide },
  { original := ⟨47855, by norm_num⟩, p := 583969, hp := Block47616.hp583969, r := 194809, t := 463226, hrt := by decide, hc1 := Block47616.hc1583969, hpExp := Block47616.hpExp583969, ht := by decide },
  { original := ⟨47856, by norm_num⟩, p := 583969, hp := Block47616.hp583969, r := 573129, t := 347398, hrt := by decide, hc1 := Block47616.hc1583969, hpExp := Block47616.hpExp583969, ht := by decide },
  { original := ⟨47857, by norm_num⟩, p := 583981, hp := Block47616.hp583981, r := 167151, t := 144483, hrt := by decide, hc1 := Block47616.hc1583981, hpExp := Block47616.hpExp583981, ht := by decide },
  { original := ⟨47858, by norm_num⟩, p := 583981, hp := Block47616.hp583981, r := 205467, t := 173101, hrt := by decide, hc1 := Block47616.hc1583981, hpExp := Block47616.hpExp583981, ht := by decide },
  { original := ⟨47859, by norm_num⟩, p := 583981, hp := Block47616.hp583981, r := 458978, t := 266397, hrt := by decide, hc1 := Block47616.hc1583981, hpExp := Block47616.hpExp583981, ht := by decide },
  { original := ⟨47860, by norm_num⟩, p := 583991, hp := Block47616.hp583991, r := 409543, t := 4342, hrt := by decide, hc1 := Block47616.hc1583991, hpExp := Block47616.hpExp583991, ht := by decide },
  { original := ⟨47861, by norm_num⟩, p := 583997, hp := Block47616.hp583997, r := 195318, t := 151283, hrt := by decide, hc1 := Block47616.hc1583997, hpExp := Block47616.hpExp583997, ht := by decide },
  { original := ⟨47862, by norm_num⟩, p := 584027, hp := Block47616.hp584027, r := 394228, t := 120152, hrt := by decide, hc1 := Block47616.hc1584027, hpExp := Block47616.hpExp584027, ht := by decide },
  { original := ⟨47863, by norm_num⟩, p := 584033, hp := Block47616.hp584033, r := 174998, t := 218899, hrt := by decide, hc1 := Block47616.hc1584033, hpExp := Block47616.hpExp584033, ht := by decide },
  { original := ⟨47864, by norm_num⟩, p := 584053, hp := Block47616.hp584053, r := 429198, t := 457219, hrt := by decide, hc1 := Block47616.hc1584053, hpExp := Block47616.hpExp584053, ht := by decide },
  { original := ⟨47865, by norm_num⟩, p := 584057, hp := Block47616.hp584057, r := 510732, t := 354982, hrt := by decide, hc1 := Block47616.hc1584057, hpExp := Block47616.hpExp584057, ht := by decide },
  { original := ⟨47866, by norm_num⟩, p := 584099, hp := Block47616.hp584099, r := 460102, t := 142209, hrt := by decide, hc1 := Block47616.hc1584099, hpExp := Block47616.hpExp584099, ht := by decide },
  { original := ⟨47867, by norm_num⟩, p := 584141, hp := Block47616.hp584141, r := 59283, t := 112286, hrt := by decide, hc1 := Block47616.hc1584141, hpExp := Block47616.hpExp584141, ht := by decide },
  { original := ⟨47868, by norm_num⟩, p := 584167, hp := Block47616.hp584167, r := 548245, t := 576205, hrt := by decide, hc1 := Block47616.hc1584167, hpExp := Block47616.hpExp584167, ht := by decide },
  { original := ⟨47869, by norm_num⟩, p := 584183, hp := Block47616.hp584183, r := 180960, t := 19265, hrt := by decide, hc1 := Block47616.hc1584183, hpExp := Block47616.hpExp584183, ht := by decide },
  { original := ⟨47870, by norm_num⟩, p := 584203, hp := Block47616.hp584203, r := 217202, t := 41679, hrt := by decide, hc1 := Block47616.hc1584203, hpExp := Block47616.hpExp584203, ht := by decide },
  { original := ⟨47871, by norm_num⟩, p := 584249, hp := Block47616.hp584249, r := 371117, t := 167448, hrt := by decide, hc1 := Block47616.hc1584249, hpExp := Block47616.hpExp584249, ht := by decide },
  { original := ⟨47872, by norm_num⟩, p := 584261, hp := Block47616.hp584261, r := 401946, t := 64581, hrt := by decide, hc1 := Block47616.hc1584261, hpExp := Block47616.hpExp584261, ht := by decide },
  { original := ⟨47873, by norm_num⟩, p := 584303, hp := Block47616.hp584303, r := 112316, t := 293889, hrt := by decide, hc1 := Block47616.hc1584303, hpExp := Block47616.hpExp584303, ht := by decide },
  { original := ⟨47874, by norm_num⟩, p := 584303, hp := Block47616.hp584303, r := 453657, t := 537187, hrt := by decide, hc1 := Block47616.hc1584303, hpExp := Block47616.hpExp584303, ht := by decide },
  { original := ⟨47875, by norm_num⟩, p := 584303, hp := Block47616.hp584303, r := 509495, t := 337530, hrt := by decide, hc1 := Block47616.hc1584303, hpExp := Block47616.hpExp584303, ht := by decide },
  { original := ⟨47876, by norm_num⟩, p := 584347, hp := Block47616.hp584347, r := 148777, t := 392782, hrt := by decide, hc1 := Block47616.hc1584347, hpExp := Block47616.hpExp584347, ht := by decide },
  { original := ⟨47877, by norm_num⟩, p := 584357, hp := Block47616.hp584357, r := 54108, t := 85640, hrt := by decide, hc1 := Block47616.hc1584357, hpExp := Block47616.hpExp584357, ht := by decide },
  { original := ⟨47878, by norm_num⟩, p := 584357, hp := Block47616.hp584357, r := 241789, t := 269592, hrt := by decide, hc1 := Block47616.hc1584357, hpExp := Block47616.hpExp584357, ht := by decide },
  { original := ⟨47879, by norm_num⟩, p := 584357, hp := Block47616.hp584357, r := 377859, t := 229125, hrt := by decide, hc1 := Block47616.hc1584357, hpExp := Block47616.hpExp584357, ht := by decide },
  { original := ⟨47880, by norm_num⟩, p := 584359, hp := Block47616.hp584359, r := 40483, t := 471153, hrt := by decide, hc1 := Block47616.hc1584359, hpExp := Block47616.hpExp584359, ht := by decide },
  { original := ⟨47881, by norm_num⟩, p := 584377, hp := Block47616.hp584377, r := 343447, t := 461386, hrt := by decide, hc1 := Block47616.hc1584377, hpExp := Block47616.hpExp584377, ht := by decide },
  { original := ⟨47882, by norm_num⟩, p := 584387, hp := Block47616.hp584387, r := 280698, t := 314541, hrt := by decide, hc1 := Block47616.hc1584387, hpExp := Block47616.hpExp584387, ht := by decide },
  { original := ⟨47883, by norm_num⟩, p := 584411, hp := Block47616.hp584411, r := 55724, t := 371294, hrt := by decide, hc1 := Block47616.hc1584411, hpExp := Block47616.hpExp584411, ht := by decide },
  { original := ⟨47884, by norm_num⟩, p := 584417, hp := Block47616.hp584417, r := 468607, t := 397065, hrt := by decide, hc1 := Block47616.hc1584417, hpExp := Block47616.hpExp584417, ht := by decide },
  { original := ⟨47885, by norm_num⟩, p := 584429, hp := Block47616.hp584429, r := 539979, t := 148550, hrt := by decide, hc1 := Block47616.hc1584429, hpExp := Block47616.hpExp584429, ht := by decide },
  { original := ⟨47886, by norm_num⟩, p := 584447, hp := Block47616.hp584447, r := 437730, t := 132898, hrt := by decide, hc1 := Block47616.hc1584447, hpExp := Block47616.hpExp584447, ht := by decide },
  { original := ⟨47887, by norm_num⟩, p := 584473, hp := Block47616.hp584473, r := 40904, t := 187094, hrt := by decide, hc1 := Block47616.hc1584473, hpExp := Block47616.hpExp584473, ht := by decide },
  { original := ⟨47888, by norm_num⟩, p := 584509, hp := Block47616.hp584509, r := 364423, t := 125023, hrt := by decide, hc1 := Block47616.hc1584509, hpExp := Block47616.hpExp584509, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime47616 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert47616 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert47616_original : CertSeq 47616 cert47616 := by intro i; fin_cases i <;> rfl

theorem cert47616_rawRoot (i : Fin 256) : rawEval (cert47616 i).p (cert47616 i).r = 0 := by
  exact cert_rawRoot (cert47616 i)

@[simp] theorem prime47616_absNorm (i : Fin 256) :
    (prime47616 i).asIdeal.absNorm = (cert47616 i).p := by
  simp [prime47616]

@[simp] theorem prime47616_inertiaDeg (i : Fin 256) :
    (prime47616 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime47616]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert47616_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert47616_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime47616_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime47616_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
