import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block22784
theorem hp259387 : Nat.Prime 259387 := by norm_num
theorem hc1259387 : (K28Cubic.c1 : ZMod 259387) ≠ 0 := by decide
theorem hpExp259387 : ¬ 259387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259397 : Nat.Prime 259397 := by norm_num
theorem hc1259397 : (K28Cubic.c1 : ZMod 259397) ≠ 0 := by decide
theorem hpExp259397 : ¬ 259397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259411 : Nat.Prime 259411 := by norm_num
theorem hc1259411 : (K28Cubic.c1 : ZMod 259411) ≠ 0 := by decide
theorem hpExp259411 : ¬ 259411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259421 : Nat.Prime 259421 := by norm_num
theorem hc1259421 : (K28Cubic.c1 : ZMod 259421) ≠ 0 := by decide
theorem hpExp259421 : ¬ 259421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259451 : Nat.Prime 259451 := by norm_num
theorem hc1259451 : (K28Cubic.c1 : ZMod 259451) ≠ 0 := by decide
theorem hpExp259451 : ¬ 259451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259453 : Nat.Prime 259453 := by norm_num
theorem hc1259453 : (K28Cubic.c1 : ZMod 259453) ≠ 0 := by decide
theorem hpExp259453 : ¬ 259453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259459 : Nat.Prime 259459 := by norm_num
theorem hc1259459 : (K28Cubic.c1 : ZMod 259459) ≠ 0 := by decide
theorem hpExp259459 : ¬ 259459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259499 : Nat.Prime 259499 := by norm_num
theorem hc1259499 : (K28Cubic.c1 : ZMod 259499) ≠ 0 := by decide
theorem hpExp259499 : ¬ 259499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259507 : Nat.Prime 259507 := by norm_num
theorem hc1259507 : (K28Cubic.c1 : ZMod 259507) ≠ 0 := by decide
theorem hpExp259507 : ¬ 259507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259537 : Nat.Prime 259537 := by norm_num
theorem hc1259537 : (K28Cubic.c1 : ZMod 259537) ≠ 0 := by decide
theorem hpExp259537 : ¬ 259537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259583 : Nat.Prime 259583 := by norm_num
theorem hc1259583 : (K28Cubic.c1 : ZMod 259583) ≠ 0 := by decide
theorem hpExp259583 : ¬ 259583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259603 : Nat.Prime 259603 := by norm_num
theorem hc1259603 : (K28Cubic.c1 : ZMod 259603) ≠ 0 := by decide
theorem hpExp259603 : ¬ 259603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259619 : Nat.Prime 259619 := by norm_num
theorem hc1259619 : (K28Cubic.c1 : ZMod 259619) ≠ 0 := by decide
theorem hpExp259619 : ¬ 259619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259621 : Nat.Prime 259621 := by norm_num
theorem hc1259621 : (K28Cubic.c1 : ZMod 259621) ≠ 0 := by decide
theorem hpExp259621 : ¬ 259621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259627 : Nat.Prime 259627 := by norm_num
theorem hc1259627 : (K28Cubic.c1 : ZMod 259627) ≠ 0 := by decide
theorem hpExp259627 : ¬ 259627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259631 : Nat.Prime 259631 := by norm_num
theorem hc1259631 : (K28Cubic.c1 : ZMod 259631) ≠ 0 := by decide
theorem hpExp259631 : ¬ 259631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259639 : Nat.Prime 259639 := by norm_num
theorem hc1259639 : (K28Cubic.c1 : ZMod 259639) ≠ 0 := by decide
theorem hpExp259639 : ¬ 259639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259643 : Nat.Prime 259643 := by norm_num
theorem hc1259643 : (K28Cubic.c1 : ZMod 259643) ≠ 0 := by decide
theorem hpExp259643 : ¬ 259643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259667 : Nat.Prime 259667 := by norm_num
theorem hc1259667 : (K28Cubic.c1 : ZMod 259667) ≠ 0 := by decide
theorem hpExp259667 : ¬ 259667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259681 : Nat.Prime 259681 := by norm_num
theorem hc1259681 : (K28Cubic.c1 : ZMod 259681) ≠ 0 := by decide
theorem hpExp259681 : ¬ 259681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259697 : Nat.Prime 259697 := by norm_num
theorem hc1259697 : (K28Cubic.c1 : ZMod 259697) ≠ 0 := by decide
theorem hpExp259697 : ¬ 259697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259723 : Nat.Prime 259723 := by norm_num
theorem hc1259723 : (K28Cubic.c1 : ZMod 259723) ≠ 0 := by decide
theorem hpExp259723 : ¬ 259723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259733 : Nat.Prime 259733 := by norm_num
theorem hc1259733 : (K28Cubic.c1 : ZMod 259733) ≠ 0 := by decide
theorem hpExp259733 : ¬ 259733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259751 : Nat.Prime 259751 := by norm_num
theorem hc1259751 : (K28Cubic.c1 : ZMod 259751) ≠ 0 := by decide
theorem hpExp259751 : ¬ 259751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259781 : Nat.Prime 259781 := by norm_num
theorem hc1259781 : (K28Cubic.c1 : ZMod 259781) ≠ 0 := by decide
theorem hpExp259781 : ¬ 259781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259801 : Nat.Prime 259801 := by norm_num
theorem hc1259801 : (K28Cubic.c1 : ZMod 259801) ≠ 0 := by decide
theorem hpExp259801 : ¬ 259801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259813 : Nat.Prime 259813 := by norm_num
theorem hc1259813 : (K28Cubic.c1 : ZMod 259813) ≠ 0 := by decide
theorem hpExp259813 : ¬ 259813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259823 : Nat.Prime 259823 := by norm_num
theorem hc1259823 : (K28Cubic.c1 : ZMod 259823) ≠ 0 := by decide
theorem hpExp259823 : ¬ 259823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259829 : Nat.Prime 259829 := by norm_num
theorem hc1259829 : (K28Cubic.c1 : ZMod 259829) ≠ 0 := by decide
theorem hpExp259829 : ¬ 259829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259837 : Nat.Prime 259837 := by norm_num
theorem hc1259837 : (K28Cubic.c1 : ZMod 259837) ≠ 0 := by decide
theorem hpExp259837 : ¬ 259837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259841 : Nat.Prime 259841 := by norm_num
theorem hc1259841 : (K28Cubic.c1 : ZMod 259841) ≠ 0 := by decide
theorem hpExp259841 : ¬ 259841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259867 : Nat.Prime 259867 := by norm_num
theorem hc1259867 : (K28Cubic.c1 : ZMod 259867) ≠ 0 := by decide
theorem hpExp259867 : ¬ 259867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259907 : Nat.Prime 259907 := by norm_num
theorem hc1259907 : (K28Cubic.c1 : ZMod 259907) ≠ 0 := by decide
theorem hpExp259907 : ¬ 259907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259933 : Nat.Prime 259933 := by norm_num
theorem hc1259933 : (K28Cubic.c1 : ZMod 259933) ≠ 0 := by decide
theorem hpExp259933 : ¬ 259933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259937 : Nat.Prime 259937 := by norm_num
theorem hc1259937 : (K28Cubic.c1 : ZMod 259937) ≠ 0 := by decide
theorem hpExp259937 : ¬ 259937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259943 : Nat.Prime 259943 := by norm_num
theorem hc1259943 : (K28Cubic.c1 : ZMod 259943) ≠ 0 := by decide
theorem hpExp259943 : ¬ 259943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259949 : Nat.Prime 259949 := by norm_num
theorem hc1259949 : (K28Cubic.c1 : ZMod 259949) ≠ 0 := by decide
theorem hpExp259949 : ¬ 259949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259967 : Nat.Prime 259967 := by norm_num
theorem hc1259967 : (K28Cubic.c1 : ZMod 259967) ≠ 0 := by decide
theorem hpExp259967 : ¬ 259967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259991 : Nat.Prime 259991 := by norm_num
theorem hc1259991 : (K28Cubic.c1 : ZMod 259991) ≠ 0 := by decide
theorem hpExp259991 : ¬ 259991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259993 : Nat.Prime 259993 := by norm_num
theorem hc1259993 : (K28Cubic.c1 : ZMod 259993) ≠ 0 := by decide
theorem hpExp259993 : ¬ 259993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260003 : Nat.Prime 260003 := by norm_num
theorem hc1260003 : (K28Cubic.c1 : ZMod 260003) ≠ 0 := by decide
theorem hpExp260003 : ¬ 260003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260011 : Nat.Prime 260011 := by norm_num
theorem hc1260011 : (K28Cubic.c1 : ZMod 260011) ≠ 0 := by decide
theorem hpExp260011 : ¬ 260011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260023 : Nat.Prime 260023 := by norm_num
theorem hc1260023 : (K28Cubic.c1 : ZMod 260023) ≠ 0 := by decide
theorem hpExp260023 : ¬ 260023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260089 : Nat.Prime 260089 := by norm_num
theorem hc1260089 : (K28Cubic.c1 : ZMod 260089) ≠ 0 := by decide
theorem hpExp260089 : ¬ 260089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260111 : Nat.Prime 260111 := by norm_num
theorem hc1260111 : (K28Cubic.c1 : ZMod 260111) ≠ 0 := by decide
theorem hpExp260111 : ¬ 260111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260137 : Nat.Prime 260137 := by norm_num
theorem hc1260137 : (K28Cubic.c1 : ZMod 260137) ≠ 0 := by decide
theorem hpExp260137 : ¬ 260137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260171 : Nat.Prime 260171 := by norm_num
theorem hc1260171 : (K28Cubic.c1 : ZMod 260171) ≠ 0 := by decide
theorem hpExp260171 : ¬ 260171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260179 : Nat.Prime 260179 := by norm_num
theorem hc1260179 : (K28Cubic.c1 : ZMod 260179) ≠ 0 := by decide
theorem hpExp260179 : ¬ 260179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260191 : Nat.Prime 260191 := by norm_num
theorem hc1260191 : (K28Cubic.c1 : ZMod 260191) ≠ 0 := by decide
theorem hpExp260191 : ¬ 260191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260201 : Nat.Prime 260201 := by norm_num
theorem hc1260201 : (K28Cubic.c1 : ZMod 260201) ≠ 0 := by decide
theorem hpExp260201 : ¬ 260201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260207 : Nat.Prime 260207 := by norm_num
theorem hc1260207 : (K28Cubic.c1 : ZMod 260207) ≠ 0 := by decide
theorem hpExp260207 : ¬ 260207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260213 : Nat.Prime 260213 := by norm_num
theorem hc1260213 : (K28Cubic.c1 : ZMod 260213) ≠ 0 := by decide
theorem hpExp260213 : ¬ 260213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260231 : Nat.Prime 260231 := by norm_num
theorem hc1260231 : (K28Cubic.c1 : ZMod 260231) ≠ 0 := by decide
theorem hpExp260231 : ¬ 260231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260263 : Nat.Prime 260263 := by norm_num
theorem hc1260263 : (K28Cubic.c1 : ZMod 260263) ≠ 0 := by decide
theorem hpExp260263 : ¬ 260263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260269 : Nat.Prime 260269 := by norm_num
theorem hc1260269 : (K28Cubic.c1 : ZMod 260269) ≠ 0 := by decide
theorem hpExp260269 : ¬ 260269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260339 : Nat.Prime 260339 := by norm_num
theorem hc1260339 : (K28Cubic.c1 : ZMod 260339) ≠ 0 := by decide
theorem hpExp260339 : ¬ 260339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260363 : Nat.Prime 260363 := by norm_num
theorem hc1260363 : (K28Cubic.c1 : ZMod 260363) ≠ 0 := by decide
theorem hpExp260363 : ¬ 260363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260387 : Nat.Prime 260387 := by norm_num
theorem hc1260387 : (K28Cubic.c1 : ZMod 260387) ≠ 0 := by decide
theorem hpExp260387 : ¬ 260387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260411 : Nat.Prime 260411 := by norm_num
theorem hc1260411 : (K28Cubic.c1 : ZMod 260411) ≠ 0 := by decide
theorem hpExp260411 : ¬ 260411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260419 : Nat.Prime 260419 := by norm_num
theorem hc1260419 : (K28Cubic.c1 : ZMod 260419) ≠ 0 := by decide
theorem hpExp260419 : ¬ 260419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260461 : Nat.Prime 260461 := by norm_num
theorem hc1260461 : (K28Cubic.c1 : ZMod 260461) ≠ 0 := by decide
theorem hpExp260461 : ¬ 260461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260483 : Nat.Prime 260483 := by norm_num
theorem hc1260483 : (K28Cubic.c1 : ZMod 260483) ≠ 0 := by decide
theorem hpExp260483 : ¬ 260483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260489 : Nat.Prime 260489 := by norm_num
theorem hc1260489 : (K28Cubic.c1 : ZMod 260489) ≠ 0 := by decide
theorem hpExp260489 : ¬ 260489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260527 : Nat.Prime 260527 := by norm_num
theorem hc1260527 : (K28Cubic.c1 : ZMod 260527) ≠ 0 := by decide
theorem hpExp260527 : ¬ 260527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260549 : Nat.Prime 260549 := by norm_num
theorem hc1260549 : (K28Cubic.c1 : ZMod 260549) ≠ 0 := by decide
theorem hpExp260549 : ¬ 260549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260551 : Nat.Prime 260551 := by norm_num
theorem hc1260551 : (K28Cubic.c1 : ZMod 260551) ≠ 0 := by decide
theorem hpExp260551 : ¬ 260551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260569 : Nat.Prime 260569 := by norm_num
theorem hc1260569 : (K28Cubic.c1 : ZMod 260569) ≠ 0 := by decide
theorem hpExp260569 : ¬ 260569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260581 : Nat.Prime 260581 := by norm_num
theorem hc1260581 : (K28Cubic.c1 : ZMod 260581) ≠ 0 := by decide
theorem hpExp260581 : ¬ 260581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260587 : Nat.Prime 260587 := by norm_num
theorem hc1260587 : (K28Cubic.c1 : ZMod 260587) ≠ 0 := by decide
theorem hpExp260587 : ¬ 260587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260609 : Nat.Prime 260609 := by norm_num
theorem hc1260609 : (K28Cubic.c1 : ZMod 260609) ≠ 0 := by decide
theorem hpExp260609 : ¬ 260609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260629 : Nat.Prime 260629 := by norm_num
theorem hc1260629 : (K28Cubic.c1 : ZMod 260629) ≠ 0 := by decide
theorem hpExp260629 : ¬ 260629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260651 : Nat.Prime 260651 := by norm_num
theorem hc1260651 : (K28Cubic.c1 : ZMod 260651) ≠ 0 := by decide
theorem hpExp260651 : ¬ 260651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260671 : Nat.Prime 260671 := by norm_num
theorem hc1260671 : (K28Cubic.c1 : ZMod 260671) ≠ 0 := by decide
theorem hpExp260671 : ¬ 260671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260677 : Nat.Prime 260677 := by norm_num
theorem hc1260677 : (K28Cubic.c1 : ZMod 260677) ≠ 0 := by decide
theorem hpExp260677 : ¬ 260677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260713 : Nat.Prime 260713 := by norm_num
theorem hc1260713 : (K28Cubic.c1 : ZMod 260713) ≠ 0 := by decide
theorem hpExp260713 : ¬ 260713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260723 : Nat.Prime 260723 := by norm_num
theorem hc1260723 : (K28Cubic.c1 : ZMod 260723) ≠ 0 := by decide
theorem hpExp260723 : ¬ 260723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260747 : Nat.Prime 260747 := by norm_num
theorem hc1260747 : (K28Cubic.c1 : ZMod 260747) ≠ 0 := by decide
theorem hpExp260747 : ¬ 260747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260773 : Nat.Prime 260773 := by norm_num
theorem hc1260773 : (K28Cubic.c1 : ZMod 260773) ≠ 0 := by decide
theorem hpExp260773 : ¬ 260773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260791 : Nat.Prime 260791 := by norm_num
theorem hc1260791 : (K28Cubic.c1 : ZMod 260791) ≠ 0 := by decide
theorem hpExp260791 : ¬ 260791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260807 : Nat.Prime 260807 := by norm_num
theorem hc1260807 : (K28Cubic.c1 : ZMod 260807) ≠ 0 := by decide
theorem hpExp260807 : ¬ 260807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260809 : Nat.Prime 260809 := by norm_num
theorem hc1260809 : (K28Cubic.c1 : ZMod 260809) ≠ 0 := by decide
theorem hpExp260809 : ¬ 260809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260849 : Nat.Prime 260849 := by norm_num
theorem hc1260849 : (K28Cubic.c1 : ZMod 260849) ≠ 0 := by decide
theorem hpExp260849 : ¬ 260849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260857 : Nat.Prime 260857 := by norm_num
theorem hc1260857 : (K28Cubic.c1 : ZMod 260857) ≠ 0 := by decide
theorem hpExp260857 : ¬ 260857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260863 : Nat.Prime 260863 := by norm_num
theorem hc1260863 : (K28Cubic.c1 : ZMod 260863) ≠ 0 := by decide
theorem hpExp260863 : ¬ 260863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260873 : Nat.Prime 260873 := by norm_num
theorem hc1260873 : (K28Cubic.c1 : ZMod 260873) ≠ 0 := by decide
theorem hpExp260873 : ¬ 260873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260893 : Nat.Prime 260893 := by norm_num
theorem hc1260893 : (K28Cubic.c1 : ZMod 260893) ≠ 0 := by decide
theorem hpExp260893 : ¬ 260893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260921 : Nat.Prime 260921 := by norm_num
theorem hc1260921 : (K28Cubic.c1 : ZMod 260921) ≠ 0 := by decide
theorem hpExp260921 : ¬ 260921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260941 : Nat.Prime 260941 := by norm_num
theorem hc1260941 : (K28Cubic.c1 : ZMod 260941) ≠ 0 := by decide
theorem hpExp260941 : ¬ 260941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260951 : Nat.Prime 260951 := by norm_num
theorem hc1260951 : (K28Cubic.c1 : ZMod 260951) ≠ 0 := by decide
theorem hpExp260951 : ¬ 260951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260959 : Nat.Prime 260959 := by norm_num
theorem hc1260959 : (K28Cubic.c1 : ZMod 260959) ≠ 0 := by decide
theorem hpExp260959 : ¬ 260959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260969 : Nat.Prime 260969 := by norm_num
theorem hc1260969 : (K28Cubic.c1 : ZMod 260969) ≠ 0 := by decide
theorem hpExp260969 : ¬ 260969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp260983 : Nat.Prime 260983 := by norm_num
theorem hc1260983 : (K28Cubic.c1 : ZMod 260983) ≠ 0 := by decide
theorem hpExp260983 : ¬ 260983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 260983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261017 : Nat.Prime 261017 := by norm_num
theorem hc1261017 : (K28Cubic.c1 : ZMod 261017) ≠ 0 := by decide
theorem hpExp261017 : ¬ 261017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261031 : Nat.Prime 261031 := by norm_num
theorem hc1261031 : (K28Cubic.c1 : ZMod 261031) ≠ 0 := by decide
theorem hpExp261031 : ¬ 261031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261059 : Nat.Prime 261059 := by norm_num
theorem hc1261059 : (K28Cubic.c1 : ZMod 261059) ≠ 0 := by decide
theorem hpExp261059 : ¬ 261059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261061 : Nat.Prime 261061 := by norm_num
theorem hc1261061 : (K28Cubic.c1 : ZMod 261061) ≠ 0 := by decide
theorem hpExp261061 : ¬ 261061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261077 : Nat.Prime 261077 := by norm_num
theorem hc1261077 : (K28Cubic.c1 : ZMod 261077) ≠ 0 := by decide
theorem hpExp261077 : ¬ 261077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261101 : Nat.Prime 261101 := by norm_num
theorem hc1261101 : (K28Cubic.c1 : ZMod 261101) ≠ 0 := by decide
theorem hpExp261101 : ¬ 261101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261127 : Nat.Prime 261127 := by norm_num
theorem hc1261127 : (K28Cubic.c1 : ZMod 261127) ≠ 0 := by decide
theorem hpExp261127 : ¬ 261127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261169 : Nat.Prime 261169 := by norm_num
theorem hc1261169 : (K28Cubic.c1 : ZMod 261169) ≠ 0 := by decide
theorem hpExp261169 : ¬ 261169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261251 : Nat.Prime 261251 := by norm_num
theorem hc1261251 : (K28Cubic.c1 : ZMod 261251) ≠ 0 := by decide
theorem hpExp261251 : ¬ 261251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261271 : Nat.Prime 261271 := by norm_num
theorem hc1261271 : (K28Cubic.c1 : ZMod 261271) ≠ 0 := by decide
theorem hpExp261271 : ¬ 261271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261281 : Nat.Prime 261281 := by norm_num
theorem hc1261281 : (K28Cubic.c1 : ZMod 261281) ≠ 0 := by decide
theorem hpExp261281 : ¬ 261281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261323 : Nat.Prime 261323 := by norm_num
theorem hc1261323 : (K28Cubic.c1 : ZMod 261323) ≠ 0 := by decide
theorem hpExp261323 : ¬ 261323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261347 : Nat.Prime 261347 := by norm_num
theorem hc1261347 : (K28Cubic.c1 : ZMod 261347) ≠ 0 := by decide
theorem hpExp261347 : ¬ 261347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261353 : Nat.Prime 261353 := by norm_num
theorem hc1261353 : (K28Cubic.c1 : ZMod 261353) ≠ 0 := by decide
theorem hpExp261353 : ¬ 261353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261379 : Nat.Prime 261379 := by norm_num
theorem hc1261379 : (K28Cubic.c1 : ZMod 261379) ≠ 0 := by decide
theorem hpExp261379 : ¬ 261379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261431 : Nat.Prime 261431 := by norm_num
theorem hc1261431 : (K28Cubic.c1 : ZMod 261431) ≠ 0 := by decide
theorem hpExp261431 : ¬ 261431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261433 : Nat.Prime 261433 := by norm_num
theorem hc1261433 : (K28Cubic.c1 : ZMod 261433) ≠ 0 := by decide
theorem hpExp261433 : ¬ 261433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261439 : Nat.Prime 261439 := by norm_num
theorem hc1261439 : (K28Cubic.c1 : ZMod 261439) ≠ 0 := by decide
theorem hpExp261439 : ¬ 261439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261451 : Nat.Prime 261451 := by norm_num
theorem hc1261451 : (K28Cubic.c1 : ZMod 261451) ≠ 0 := by decide
theorem hpExp261451 : ¬ 261451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261467 : Nat.Prime 261467 := by norm_num
theorem hc1261467 : (K28Cubic.c1 : ZMod 261467) ≠ 0 := by decide
theorem hpExp261467 : ¬ 261467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261509 : Nat.Prime 261509 := by norm_num
theorem hc1261509 : (K28Cubic.c1 : ZMod 261509) ≠ 0 := by decide
theorem hpExp261509 : ¬ 261509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261523 : Nat.Prime 261523 := by norm_num
theorem hc1261523 : (K28Cubic.c1 : ZMod 261523) ≠ 0 := by decide
theorem hpExp261523 : ¬ 261523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261577 : Nat.Prime 261577 := by norm_num
theorem hc1261577 : (K28Cubic.c1 : ZMod 261577) ≠ 0 := by decide
theorem hpExp261577 : ¬ 261577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261581 : Nat.Prime 261581 := by norm_num
theorem hc1261581 : (K28Cubic.c1 : ZMod 261581) ≠ 0 := by decide
theorem hpExp261581 : ¬ 261581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261593 : Nat.Prime 261593 := by norm_num
theorem hc1261593 : (K28Cubic.c1 : ZMod 261593) ≠ 0 := by decide
theorem hpExp261593 : ¬ 261593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261601 : Nat.Prime 261601 := by norm_num
theorem hc1261601 : (K28Cubic.c1 : ZMod 261601) ≠ 0 := by decide
theorem hpExp261601 : ¬ 261601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261631 : Nat.Prime 261631 := by norm_num
theorem hc1261631 : (K28Cubic.c1 : ZMod 261631) ≠ 0 := by decide
theorem hpExp261631 : ¬ 261631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261637 : Nat.Prime 261637 := by norm_num
theorem hc1261637 : (K28Cubic.c1 : ZMod 261637) ≠ 0 := by decide
theorem hpExp261637 : ¬ 261637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261641 : Nat.Prime 261641 := by norm_num
theorem hc1261641 : (K28Cubic.c1 : ZMod 261641) ≠ 0 := by decide
theorem hpExp261641 : ¬ 261641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261707 : Nat.Prime 261707 := by norm_num
theorem hc1261707 : (K28Cubic.c1 : ZMod 261707) ≠ 0 := by decide
theorem hpExp261707 : ¬ 261707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261713 : Nat.Prime 261713 := by norm_num
theorem hc1261713 : (K28Cubic.c1 : ZMod 261713) ≠ 0 := by decide
theorem hpExp261713 : ¬ 261713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261721 : Nat.Prime 261721 := by norm_num
theorem hc1261721 : (K28Cubic.c1 : ZMod 261721) ≠ 0 := by decide
theorem hpExp261721 : ¬ 261721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261739 : Nat.Prime 261739 := by norm_num
theorem hc1261739 : (K28Cubic.c1 : ZMod 261739) ≠ 0 := by decide
theorem hpExp261739 : ¬ 261739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261757 : Nat.Prime 261757 := by norm_num
theorem hc1261757 : (K28Cubic.c1 : ZMod 261757) ≠ 0 := by decide
theorem hpExp261757 : ¬ 261757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261773 : Nat.Prime 261773 := by norm_num
theorem hc1261773 : (K28Cubic.c1 : ZMod 261773) ≠ 0 := by decide
theorem hpExp261773 : ¬ 261773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261787 : Nat.Prime 261787 := by norm_num
theorem hc1261787 : (K28Cubic.c1 : ZMod 261787) ≠ 0 := by decide
theorem hpExp261787 : ¬ 261787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261799 : Nat.Prime 261799 := by norm_num
theorem hc1261799 : (K28Cubic.c1 : ZMod 261799) ≠ 0 := by decide
theorem hpExp261799 : ¬ 261799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261823 : Nat.Prime 261823 := by norm_num
theorem hc1261823 : (K28Cubic.c1 : ZMod 261823) ≠ 0 := by decide
theorem hpExp261823 : ¬ 261823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261847 : Nat.Prime 261847 := by norm_num
theorem hc1261847 : (K28Cubic.c1 : ZMod 261847) ≠ 0 := by decide
theorem hpExp261847 : ¬ 261847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261881 : Nat.Prime 261881 := by norm_num
theorem hc1261881 : (K28Cubic.c1 : ZMod 261881) ≠ 0 := by decide
theorem hpExp261881 : ¬ 261881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261959 : Nat.Prime 261959 := by norm_num
theorem hc1261959 : (K28Cubic.c1 : ZMod 261959) ≠ 0 := by decide
theorem hpExp261959 : ¬ 261959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261971 : Nat.Prime 261971 := by norm_num
theorem hc1261971 : (K28Cubic.c1 : ZMod 261971) ≠ 0 := by decide
theorem hpExp261971 : ¬ 261971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261977 : Nat.Prime 261977 := by norm_num
theorem hc1261977 : (K28Cubic.c1 : ZMod 261977) ≠ 0 := by decide
theorem hpExp261977 : ¬ 261977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp261983 : Nat.Prime 261983 := by norm_num
theorem hc1261983 : (K28Cubic.c1 : ZMod 261983) ≠ 0 := by decide
theorem hpExp261983 : ¬ 261983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 261983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262007 : Nat.Prime 262007 := by norm_num
theorem hc1262007 : (K28Cubic.c1 : ZMod 262007) ≠ 0 := by decide
theorem hpExp262007 : ¬ 262007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262049 : Nat.Prime 262049 := by norm_num
theorem hc1262049 : (K28Cubic.c1 : ZMod 262049) ≠ 0 := by decide
theorem hpExp262049 : ¬ 262049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262051 : Nat.Prime 262051 := by norm_num
theorem hc1262051 : (K28Cubic.c1 : ZMod 262051) ≠ 0 := by decide
theorem hpExp262051 : ¬ 262051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262069 : Nat.Prime 262069 := by norm_num
theorem hc1262069 : (K28Cubic.c1 : ZMod 262069) ≠ 0 := by decide
theorem hpExp262069 : ¬ 262069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262103 : Nat.Prime 262103 := by norm_num
theorem hc1262103 : (K28Cubic.c1 : ZMod 262103) ≠ 0 := by decide
theorem hpExp262103 : ¬ 262103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262109 : Nat.Prime 262109 := by norm_num
theorem hc1262109 : (K28Cubic.c1 : ZMod 262109) ≠ 0 := by decide
theorem hpExp262109 : ¬ 262109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262111 : Nat.Prime 262111 := by norm_num
theorem hc1262111 : (K28Cubic.c1 : ZMod 262111) ≠ 0 := by decide
theorem hpExp262111 : ¬ 262111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262121 : Nat.Prime 262121 := by norm_num
theorem hc1262121 : (K28Cubic.c1 : ZMod 262121) ≠ 0 := by decide
theorem hpExp262121 : ¬ 262121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262139 : Nat.Prime 262139 := by norm_num
theorem hc1262139 : (K28Cubic.c1 : ZMod 262139) ≠ 0 := by decide
theorem hpExp262139 : ¬ 262139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262151 : Nat.Prime 262151 := by norm_num
theorem hc1262151 : (K28Cubic.c1 : ZMod 262151) ≠ 0 := by decide
theorem hpExp262151 : ¬ 262151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262153 : Nat.Prime 262153 := by norm_num
theorem hc1262153 : (K28Cubic.c1 : ZMod 262153) ≠ 0 := by decide
theorem hpExp262153 : ¬ 262153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262187 : Nat.Prime 262187 := by norm_num
theorem hc1262187 : (K28Cubic.c1 : ZMod 262187) ≠ 0 := by decide
theorem hpExp262187 : ¬ 262187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262193 : Nat.Prime 262193 := by norm_num
theorem hc1262193 : (K28Cubic.c1 : ZMod 262193) ≠ 0 := by decide
theorem hpExp262193 : ¬ 262193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262217 : Nat.Prime 262217 := by norm_num
theorem hc1262217 : (K28Cubic.c1 : ZMod 262217) ≠ 0 := by decide
theorem hpExp262217 : ¬ 262217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262253 : Nat.Prime 262253 := by norm_num
theorem hc1262253 : (K28Cubic.c1 : ZMod 262253) ≠ 0 := by decide
theorem hpExp262253 : ¬ 262253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262261 : Nat.Prime 262261 := by norm_num
theorem hc1262261 : (K28Cubic.c1 : ZMod 262261) ≠ 0 := by decide
theorem hpExp262261 : ¬ 262261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262271 : Nat.Prime 262271 := by norm_num
theorem hc1262271 : (K28Cubic.c1 : ZMod 262271) ≠ 0 := by decide
theorem hpExp262271 : ¬ 262271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262313 : Nat.Prime 262313 := by norm_num
theorem hc1262313 : (K28Cubic.c1 : ZMod 262313) ≠ 0 := by decide
theorem hpExp262313 : ¬ 262313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262321 : Nat.Prime 262321 := by norm_num
theorem hc1262321 : (K28Cubic.c1 : ZMod 262321) ≠ 0 := by decide
theorem hpExp262321 : ¬ 262321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262337 : Nat.Prime 262337 := by norm_num
theorem hc1262337 : (K28Cubic.c1 : ZMod 262337) ≠ 0 := by decide
theorem hpExp262337 : ¬ 262337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262349 : Nat.Prime 262349 := by norm_num
theorem hc1262349 : (K28Cubic.c1 : ZMod 262349) ≠ 0 := by decide
theorem hpExp262349 : ¬ 262349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262369 : Nat.Prime 262369 := by norm_num
theorem hc1262369 : (K28Cubic.c1 : ZMod 262369) ≠ 0 := by decide
theorem hpExp262369 : ¬ 262369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262387 : Nat.Prime 262387 := by norm_num
theorem hc1262387 : (K28Cubic.c1 : ZMod 262387) ≠ 0 := by decide
theorem hpExp262387 : ¬ 262387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262399 : Nat.Prime 262399 := by norm_num
theorem hc1262399 : (K28Cubic.c1 : ZMod 262399) ≠ 0 := by decide
theorem hpExp262399 : ¬ 262399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262469 : Nat.Prime 262469 := by norm_num
theorem hc1262469 : (K28Cubic.c1 : ZMod 262469) ≠ 0 := by decide
theorem hpExp262469 : ¬ 262469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262501 : Nat.Prime 262501 := by norm_num
theorem hc1262501 : (K28Cubic.c1 : ZMod 262501) ≠ 0 := by decide
theorem hpExp262501 : ¬ 262501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262513 : Nat.Prime 262513 := by norm_num
theorem hc1262513 : (K28Cubic.c1 : ZMod 262513) ≠ 0 := by decide
theorem hpExp262513 : ¬ 262513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262543 : Nat.Prime 262543 := by norm_num
theorem hc1262543 : (K28Cubic.c1 : ZMod 262543) ≠ 0 := by decide
theorem hpExp262543 : ¬ 262543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block22784

/-- Raw-root certificates 22784 through 23039; original columns are stored explicitly. -/
def cert22784 : Fin 256 → RootCert := ![
  { original := ⟨22801, by norm_num⟩, p := 259387, hp := Block22784.hp259387, r := 187709, t := 8092, hrt := by decide, hc1 := Block22784.hc1259387, hpExp := Block22784.hpExp259387, ht := by decide },
  { original := ⟨22802, by norm_num⟩, p := 259397, hp := Block22784.hp259397, r := 71921, t := 193738, hrt := by decide, hc1 := Block22784.hc1259397, hpExp := Block22784.hpExp259397, ht := by decide },
  { original := ⟨22803, by norm_num⟩, p := 259411, hp := Block22784.hp259411, r := 110794, t := 20823, hrt := by decide, hc1 := Block22784.hc1259411, hpExp := Block22784.hpExp259411, ht := by decide },
  { original := ⟨22804, by norm_num⟩, p := 259421, hp := Block22784.hp259421, r := 22003, t := 231474, hrt := by decide, hc1 := Block22784.hc1259421, hpExp := Block22784.hpExp259421, ht := by decide },
  { original := ⟨22805, by norm_num⟩, p := 259451, hp := Block22784.hp259451, r := 196703, t := 90630, hrt := by decide, hc1 := Block22784.hc1259451, hpExp := Block22784.hpExp259451, ht := by decide },
  { original := ⟨22806, by norm_num⟩, p := 259453, hp := Block22784.hp259453, r := 9973, t := 21379, hrt := by decide, hc1 := Block22784.hc1259453, hpExp := Block22784.hpExp259453, ht := by decide },
  { original := ⟨22807, by norm_num⟩, p := 259459, hp := Block22784.hp259459, r := 190307, t := 156454, hrt := by decide, hc1 := Block22784.hc1259459, hpExp := Block22784.hpExp259459, ht := by decide },
  { original := ⟨22808, by norm_num⟩, p := 259499, hp := Block22784.hp259499, r := 151413, t := 241815, hrt := by decide, hc1 := Block22784.hc1259499, hpExp := Block22784.hpExp259499, ht := by decide },
  { original := ⟨22809, by norm_num⟩, p := 259507, hp := Block22784.hp259507, r := 214652, t := 223666, hrt := by decide, hc1 := Block22784.hc1259507, hpExp := Block22784.hpExp259507, ht := by decide },
  { original := ⟨22810, by norm_num⟩, p := 259537, hp := Block22784.hp259537, r := 197151, t := 29145, hrt := by decide, hc1 := Block22784.hc1259537, hpExp := Block22784.hpExp259537, ht := by decide },
  { original := ⟨22811, by norm_num⟩, p := 259537, hp := Block22784.hp259537, r := 246167, t := 156216, hrt := by decide, hc1 := Block22784.hc1259537, hpExp := Block22784.hpExp259537, ht := by decide },
  { original := ⟨22812, by norm_num⟩, p := 259537, hp := Block22784.hp259537, r := 255454, t := 74176, hrt := by decide, hc1 := Block22784.hc1259537, hpExp := Block22784.hpExp259537, ht := by decide },
  { original := ⟨22813, by norm_num⟩, p := 259583, hp := Block22784.hp259583, r := 251215, t := 227938, hrt := by decide, hc1 := Block22784.hc1259583, hpExp := Block22784.hpExp259583, ht := by decide },
  { original := ⟨22814, by norm_num⟩, p := 259603, hp := Block22784.hp259603, r := 19098, t := 153578, hrt := by decide, hc1 := Block22784.hc1259603, hpExp := Block22784.hpExp259603, ht := by decide },
  { original := ⟨22815, by norm_num⟩, p := 259619, hp := Block22784.hp259619, r := 110335, t := 993, hrt := by decide, hc1 := Block22784.hc1259619, hpExp := Block22784.hpExp259619, ht := by decide },
  { original := ⟨22816, by norm_num⟩, p := 259619, hp := Block22784.hp259619, r := 183616, t := 41576, hrt := by decide, hc1 := Block22784.hc1259619, hpExp := Block22784.hpExp259619, ht := by decide },
  { original := ⟨22817, by norm_num⟩, p := 259619, hp := Block22784.hp259619, r := 197811, t := 217050, hrt := by decide, hc1 := Block22784.hc1259619, hpExp := Block22784.hpExp259619, ht := by decide },
  { original := ⟨22818, by norm_num⟩, p := 259621, hp := Block22784.hp259621, r := 139302, t := 106457, hrt := by decide, hc1 := Block22784.hc1259621, hpExp := Block22784.hpExp259621, ht := by decide },
  { original := ⟨22819, by norm_num⟩, p := 259627, hp := Block22784.hp259627, r := 103163, t := 188475, hrt := by decide, hc1 := Block22784.hc1259627, hpExp := Block22784.hpExp259627, ht := by decide },
  { original := ⟨22820, by norm_num⟩, p := 259627, hp := Block22784.hp259627, r := 122472, t := 224294, hrt := by decide, hc1 := Block22784.hc1259627, hpExp := Block22784.hpExp259627, ht := by decide },
  { original := ⟨22821, by norm_num⟩, p := 259627, hp := Block22784.hp259627, r := 215093, t := 106485, hrt := by decide, hc1 := Block22784.hc1259627, hpExp := Block22784.hpExp259627, ht := by decide },
  { original := ⟨22822, by norm_num⟩, p := 259631, hp := Block22784.hp259631, r := 158861, t := 31563, hrt := by decide, hc1 := Block22784.hc1259631, hpExp := Block22784.hpExp259631, ht := by decide },
  { original := ⟨22823, by norm_num⟩, p := 259639, hp := Block22784.hp259639, r := 72968, t := 130870, hrt := by decide, hc1 := Block22784.hc1259639, hpExp := Block22784.hpExp259639, ht := by decide },
  { original := ⟨22824, by norm_num⟩, p := 259639, hp := Block22784.hp259639, r := 88422, t := 250530, hrt := by decide, hc1 := Block22784.hc1259639, hpExp := Block22784.hpExp259639, ht := by decide },
  { original := ⟨22825, by norm_num⟩, p := 259639, hp := Block22784.hp259639, r := 137865, t := 137878, hrt := by decide, hc1 := Block22784.hc1259639, hpExp := Block22784.hpExp259639, ht := by decide },
  { original := ⟨22826, by norm_num⟩, p := 259643, hp := Block22784.hp259643, r := 200921, t := 200588, hrt := by decide, hc1 := Block22784.hc1259643, hpExp := Block22784.hpExp259643, ht := by decide },
  { original := ⟨22827, by norm_num⟩, p := 259643, hp := Block22784.hp259643, r := 202335, t := 190016, hrt := by decide, hc1 := Block22784.hc1259643, hpExp := Block22784.hpExp259643, ht := by decide },
  { original := ⟨22828, by norm_num⟩, p := 259643, hp := Block22784.hp259643, r := 221934, t := 128682, hrt := by decide, hc1 := Block22784.hc1259643, hpExp := Block22784.hpExp259643, ht := by decide },
  { original := ⟨22829, by norm_num⟩, p := 259667, hp := Block22784.hp259667, r := 96020, t := 199983, hrt := by decide, hc1 := Block22784.hc1259667, hpExp := Block22784.hpExp259667, ht := by decide },
  { original := ⟨22830, by norm_num⟩, p := 259681, hp := Block22784.hp259681, r := 106710, t := 86947, hrt := by decide, hc1 := Block22784.hc1259681, hpExp := Block22784.hpExp259681, ht := by decide },
  { original := ⟨22831, by norm_num⟩, p := 259697, hp := Block22784.hp259697, r := 12930, t := 150550, hrt := by decide, hc1 := Block22784.hc1259697, hpExp := Block22784.hpExp259697, ht := by decide },
  { original := ⟨22832, by norm_num⟩, p := 259723, hp := Block22784.hp259723, r := 239127, t := 144144, hrt := by decide, hc1 := Block22784.hc1259723, hpExp := Block22784.hpExp259723, ht := by decide },
  { original := ⟨22833, by norm_num⟩, p := 259733, hp := Block22784.hp259733, r := 85520, t := 85764, hrt := by decide, hc1 := Block22784.hc1259733, hpExp := Block22784.hpExp259733, ht := by decide },
  { original := ⟨22834, by norm_num⟩, p := 259751, hp := Block22784.hp259751, r := 249487, t := 74363, hrt := by decide, hc1 := Block22784.hc1259751, hpExp := Block22784.hpExp259751, ht := by decide },
  { original := ⟨22835, by norm_num⟩, p := 259781, hp := Block22784.hp259781, r := 183874, t := 7032, hrt := by decide, hc1 := Block22784.hc1259781, hpExp := Block22784.hpExp259781, ht := by decide },
  { original := ⟨22836, by norm_num⟩, p := 259801, hp := Block22784.hp259801, r := 3748, t := 50325, hrt := by decide, hc1 := Block22784.hc1259801, hpExp := Block22784.hpExp259801, ht := by decide },
  { original := ⟨22837, by norm_num⟩, p := 259801, hp := Block22784.hp259801, r := 236498, t := 161631, hrt := by decide, hc1 := Block22784.hc1259801, hpExp := Block22784.hpExp259801, ht := by decide },
  { original := ⟨22838, by norm_num⟩, p := 259801, hp := Block22784.hp259801, r := 259012, t := 47845, hrt := by decide, hc1 := Block22784.hc1259801, hpExp := Block22784.hpExp259801, ht := by decide },
  { original := ⟨22839, by norm_num⟩, p := 259813, hp := Block22784.hp259813, r := 5239, t := 47105, hrt := by decide, hc1 := Block22784.hc1259813, hpExp := Block22784.hpExp259813, ht := by decide },
  { original := ⟨22840, by norm_num⟩, p := 259823, hp := Block22784.hp259823, r := 15322, t := 107904, hrt := by decide, hc1 := Block22784.hc1259823, hpExp := Block22784.hpExp259823, ht := by decide },
  { original := ⟨22841, by norm_num⟩, p := 259823, hp := Block22784.hp259823, r := 37265, t := 92397, hrt := by decide, hc1 := Block22784.hc1259823, hpExp := Block22784.hpExp259823, ht := by decide },
  { original := ⟨22842, by norm_num⟩, p := 259823, hp := Block22784.hp259823, r := 100238, t := 59522, hrt := by decide, hc1 := Block22784.hc1259823, hpExp := Block22784.hpExp259823, ht := by decide },
  { original := ⟨22843, by norm_num⟩, p := 259829, hp := Block22784.hp259829, r := 158041, t := 64355, hrt := by decide, hc1 := Block22784.hc1259829, hpExp := Block22784.hpExp259829, ht := by decide },
  { original := ⟨22844, by norm_num⟩, p := 259837, hp := Block22784.hp259837, r := 107271, t := 207600, hrt := by decide, hc1 := Block22784.hc1259837, hpExp := Block22784.hpExp259837, ht := by decide },
  { original := ⟨22845, by norm_num⟩, p := 259841, hp := Block22784.hp259841, r := 19348, t := 213381, hrt := by decide, hc1 := Block22784.hc1259841, hpExp := Block22784.hpExp259841, ht := by decide },
  { original := ⟨22846, by norm_num⟩, p := 259867, hp := Block22784.hp259867, r := 246096, t := 97462, hrt := by decide, hc1 := Block22784.hc1259867, hpExp := Block22784.hpExp259867, ht := by decide },
  { original := ⟨22847, by norm_num⟩, p := 259907, hp := Block22784.hp259907, r := 27915, t := 53872, hrt := by decide, hc1 := Block22784.hc1259907, hpExp := Block22784.hpExp259907, ht := by decide },
  { original := ⟨22848, by norm_num⟩, p := 259907, hp := Block22784.hp259907, r := 129034, t := 136117, hrt := by decide, hc1 := Block22784.hc1259907, hpExp := Block22784.hpExp259907, ht := by decide },
  { original := ⟨22849, by norm_num⟩, p := 259907, hp := Block22784.hp259907, r := 153281, t := 69918, hrt := by decide, hc1 := Block22784.hc1259907, hpExp := Block22784.hpExp259907, ht := by decide },
  { original := ⟨22850, by norm_num⟩, p := 259933, hp := Block22784.hp259933, r := 68859, t := 162792, hrt := by decide, hc1 := Block22784.hc1259933, hpExp := Block22784.hpExp259933, ht := by decide },
  { original := ⟨22851, by norm_num⟩, p := 259933, hp := Block22784.hp259933, r := 119240, t := 148242, hrt := by decide, hc1 := Block22784.hc1259933, hpExp := Block22784.hpExp259933, ht := by decide },
  { original := ⟨22852, by norm_num⟩, p := 259933, hp := Block22784.hp259933, r := 198493, t := 208832, hrt := by decide, hc1 := Block22784.hc1259933, hpExp := Block22784.hpExp259933, ht := by decide },
  { original := ⟨22853, by norm_num⟩, p := 259937, hp := Block22784.hp259937, r := 42327, t := 195988, hrt := by decide, hc1 := Block22784.hc1259937, hpExp := Block22784.hpExp259937, ht := by decide },
  { original := ⟨22854, by norm_num⟩, p := 259937, hp := Block22784.hp259937, r := 65843, t := 169692, hrt := by decide, hc1 := Block22784.hc1259937, hpExp := Block22784.hpExp259937, ht := by decide },
  { original := ⟨22855, by norm_num⟩, p := 259937, hp := Block22784.hp259937, r := 159890, t := 154194, hrt := by decide, hc1 := Block22784.hc1259937, hpExp := Block22784.hpExp259937, ht := by decide },
  { original := ⟨22856, by norm_num⟩, p := 259943, hp := Block22784.hp259943, r := 109551, t := 205837, hrt := by decide, hc1 := Block22784.hc1259943, hpExp := Block22784.hpExp259943, ht := by decide },
  { original := ⟨22857, by norm_num⟩, p := 259949, hp := Block22784.hp259949, r := 153935, t := 234707, hrt := by decide, hc1 := Block22784.hc1259949, hpExp := Block22784.hpExp259949, ht := by decide },
  { original := ⟨22858, by norm_num⟩, p := 259949, hp := Block22784.hp259949, r := 176061, t := 95024, hrt := by decide, hc1 := Block22784.hc1259949, hpExp := Block22784.hpExp259949, ht := by decide },
  { original := ⟨22859, by norm_num⟩, p := 259949, hp := Block22784.hp259949, r := 200326, t := 190167, hrt := by decide, hc1 := Block22784.hc1259949, hpExp := Block22784.hpExp259949, ht := by decide },
  { original := ⟨22860, by norm_num⟩, p := 259967, hp := Block22784.hp259967, r := 209163, t := 149838, hrt := by decide, hc1 := Block22784.hc1259967, hpExp := Block22784.hpExp259967, ht := by decide },
  { original := ⟨22861, by norm_num⟩, p := 259991, hp := Block22784.hp259991, r := 45583, t := 170719, hrt := by decide, hc1 := Block22784.hc1259991, hpExp := Block22784.hpExp259991, ht := by decide },
  { original := ⟨22862, by norm_num⟩, p := 259993, hp := Block22784.hp259993, r := 247960, t := 252842, hrt := by decide, hc1 := Block22784.hc1259993, hpExp := Block22784.hpExp259993, ht := by decide },
  { original := ⟨22863, by norm_num⟩, p := 260003, hp := Block22784.hp260003, r := 46760, t := 139370, hrt := by decide, hc1 := Block22784.hc1260003, hpExp := Block22784.hpExp260003, ht := by decide },
  { original := ⟨22864, by norm_num⟩, p := 260003, hp := Block22784.hp260003, r := 63319, t := 40207, hrt := by decide, hc1 := Block22784.hc1260003, hpExp := Block22784.hpExp260003, ht := by decide },
  { original := ⟨22865, by norm_num⟩, p := 260003, hp := Block22784.hp260003, r := 99779, t := 80426, hrt := by decide, hc1 := Block22784.hc1260003, hpExp := Block22784.hpExp260003, ht := by decide },
  { original := ⟨22866, by norm_num⟩, p := 260011, hp := Block22784.hp260011, r := 139683, t := 75767, hrt := by decide, hc1 := Block22784.hc1260011, hpExp := Block22784.hpExp260011, ht := by decide },
  { original := ⟨22867, by norm_num⟩, p := 260023, hp := Block22784.hp260023, r := 199195, t := 19684, hrt := by decide, hc1 := Block22784.hc1260023, hpExp := Block22784.hpExp260023, ht := by decide },
  { original := ⟨22868, by norm_num⟩, p := 260089, hp := Block22784.hp260089, r := 53361, t := 238057, hrt := by decide, hc1 := Block22784.hc1260089, hpExp := Block22784.hpExp260089, ht := by decide },
  { original := ⟨22869, by norm_num⟩, p := 260089, hp := Block22784.hp260089, r := 76162, t := 36911, hrt := by decide, hc1 := Block22784.hc1260089, hpExp := Block22784.hpExp260089, ht := by decide },
  { original := ⟨22870, by norm_num⟩, p := 260089, hp := Block22784.hp260089, r := 172284, t := 245210, hrt := by decide, hc1 := Block22784.hc1260089, hpExp := Block22784.hpExp260089, ht := by decide },
  { original := ⟨22871, by norm_num⟩, p := 260111, hp := Block22784.hp260111, r := 242913, t := 204801, hrt := by decide, hc1 := Block22784.hc1260111, hpExp := Block22784.hpExp260111, ht := by decide },
  { original := ⟨22872, by norm_num⟩, p := 260137, hp := Block22784.hp260137, r := 4996, t := 153048, hrt := by decide, hc1 := Block22784.hc1260137, hpExp := Block22784.hpExp260137, ht := by decide },
  { original := ⟨22873, by norm_num⟩, p := 260171, hp := Block22784.hp260171, r := 102423, t := 193261, hrt := by decide, hc1 := Block22784.hc1260171, hpExp := Block22784.hpExp260171, ht := by decide },
  { original := ⟨22874, by norm_num⟩, p := 260179, hp := Block22784.hp260179, r := 91622, t := 168540, hrt := by decide, hc1 := Block22784.hc1260179, hpExp := Block22784.hpExp260179, ht := by decide },
  { original := ⟨22875, by norm_num⟩, p := 260191, hp := Block22784.hp260191, r := 196385, t := 231622, hrt := by decide, hc1 := Block22784.hc1260191, hpExp := Block22784.hpExp260191, ht := by decide },
  { original := ⟨22876, by norm_num⟩, p := 260201, hp := Block22784.hp260201, r := 235004, t := 12715, hrt := by decide, hc1 := Block22784.hc1260201, hpExp := Block22784.hpExp260201, ht := by decide },
  { original := ⟨22877, by norm_num⟩, p := 260207, hp := Block22784.hp260207, r := 7807, t := 242123, hrt := by decide, hc1 := Block22784.hc1260207, hpExp := Block22784.hpExp260207, ht := by decide },
  { original := ⟨22878, by norm_num⟩, p := 260207, hp := Block22784.hp260207, r := 10780, t := 26162, hrt := by decide, hc1 := Block22784.hc1260207, hpExp := Block22784.hpExp260207, ht := by decide },
  { original := ⟨22879, by norm_num⟩, p := 260207, hp := Block22784.hp260207, r := 84202, t := 252129, hrt := by decide, hc1 := Block22784.hc1260207, hpExp := Block22784.hpExp260207, ht := by decide },
  { original := ⟨22880, by norm_num⟩, p := 260213, hp := Block22784.hp260213, r := 83541, t := 223805, hrt := by decide, hc1 := Block22784.hc1260213, hpExp := Block22784.hpExp260213, ht := by decide },
  { original := ⟨22881, by norm_num⟩, p := 260213, hp := Block22784.hp260213, r := 87329, t := 34815, hrt := by decide, hc1 := Block22784.hc1260213, hpExp := Block22784.hpExp260213, ht := by decide },
  { original := ⟨22882, by norm_num⟩, p := 260213, hp := Block22784.hp260213, r := 251756, t := 1593, hrt := by decide, hc1 := Block22784.hc1260213, hpExp := Block22784.hpExp260213, ht := by decide },
  { original := ⟨22883, by norm_num⟩, p := 260231, hp := Block22784.hp260231, r := 92754, t := 135028, hrt := by decide, hc1 := Block22784.hc1260231, hpExp := Block22784.hpExp260231, ht := by decide },
  { original := ⟨22884, by norm_num⟩, p := 260263, hp := Block22784.hp260263, r := 71123, t := 19375, hrt := by decide, hc1 := Block22784.hc1260263, hpExp := Block22784.hpExp260263, ht := by decide },
  { original := ⟨22885, by norm_num⟩, p := 260269, hp := Block22784.hp260269, r := 205182, t := 133688, hrt := by decide, hc1 := Block22784.hc1260269, hpExp := Block22784.hpExp260269, ht := by decide },
  { original := ⟨22886, by norm_num⟩, p := 260339, hp := Block22784.hp260339, r := 177226, t := 166691, hrt := by decide, hc1 := Block22784.hc1260339, hpExp := Block22784.hpExp260339, ht := by decide },
  { original := ⟨22887, by norm_num⟩, p := 260363, hp := Block22784.hp260363, r := 86554, t := 205455, hrt := by decide, hc1 := Block22784.hc1260363, hpExp := Block22784.hpExp260363, ht := by decide },
  { original := ⟨22888, by norm_num⟩, p := 260387, hp := Block22784.hp260387, r := 3767, t := 107685, hrt := by decide, hc1 := Block22784.hc1260387, hpExp := Block22784.hpExp260387, ht := by decide },
  { original := ⟨22889, by norm_num⟩, p := 260411, hp := Block22784.hp260411, r := 7265, t := 259380, hrt := by decide, hc1 := Block22784.hc1260411, hpExp := Block22784.hpExp260411, ht := by decide },
  { original := ⟨22890, by norm_num⟩, p := 260411, hp := Block22784.hp260411, r := 26035, t := 66274, hrt := by decide, hc1 := Block22784.hc1260411, hpExp := Block22784.hpExp260411, ht := by decide },
  { original := ⟨22891, by norm_num⟩, p := 260411, hp := Block22784.hp260411, r := 83145, t := 195168, hrt := by decide, hc1 := Block22784.hc1260411, hpExp := Block22784.hpExp260411, ht := by decide },
  { original := ⟨22892, by norm_num⟩, p := 260419, hp := Block22784.hp260419, r := 93649, t := 37553, hrt := by decide, hc1 := Block22784.hc1260419, hpExp := Block22784.hpExp260419, ht := by decide },
  { original := ⟨22893, by norm_num⟩, p := 260419, hp := Block22784.hp260419, r := 124628, t := 236743, hrt := by decide, hc1 := Block22784.hc1260419, hpExp := Block22784.hpExp260419, ht := by decide },
  { original := ⟨22894, by norm_num⟩, p := 260419, hp := Block22784.hp260419, r := 134416, t := 246542, hrt := by decide, hc1 := Block22784.hc1260419, hpExp := Block22784.hpExp260419, ht := by decide },
  { original := ⟨22895, by norm_num⟩, p := 260461, hp := Block22784.hp260461, r := 87764, t := 110337, hrt := by decide, hc1 := Block22784.hc1260461, hpExp := Block22784.hpExp260461, ht := by decide },
  { original := ⟨22896, by norm_num⟩, p := 260483, hp := Block22784.hp260483, r := 19960, t := 109733, hrt := by decide, hc1 := Block22784.hc1260483, hpExp := Block22784.hpExp260483, ht := by decide },
  { original := ⟨22897, by norm_num⟩, p := 260483, hp := Block22784.hp260483, r := 178128, t := 107228, hrt := by decide, hc1 := Block22784.hc1260483, hpExp := Block22784.hpExp260483, ht := by decide },
  { original := ⟨22898, by norm_num⟩, p := 260483, hp := Block22784.hp260483, r := 260479, t := 43522, hrt := by decide, hc1 := Block22784.hc1260483, hpExp := Block22784.hpExp260483, ht := by decide },
  { original := ⟨22899, by norm_num⟩, p := 260489, hp := Block22784.hp260489, r := 139995, t := 66766, hrt := by decide, hc1 := Block22784.hc1260489, hpExp := Block22784.hpExp260489, ht := by decide },
  { original := ⟨22900, by norm_num⟩, p := 260527, hp := Block22784.hp260527, r := 245106, t := 110282, hrt := by decide, hc1 := Block22784.hc1260527, hpExp := Block22784.hpExp260527, ht := by decide },
  { original := ⟨22901, by norm_num⟩, p := 260549, hp := Block22784.hp260549, r := 53834, t := 75878, hrt := by decide, hc1 := Block22784.hc1260549, hpExp := Block22784.hpExp260549, ht := by decide },
  { original := ⟨22902, by norm_num⟩, p := 260549, hp := Block22784.hp260549, r := 107988, t := 233480, hrt := by decide, hc1 := Block22784.hc1260549, hpExp := Block22784.hpExp260549, ht := by decide },
  { original := ⟨22903, by norm_num⟩, p := 260549, hp := Block22784.hp260549, r := 235833, t := 211740, hrt := by decide, hc1 := Block22784.hc1260549, hpExp := Block22784.hpExp260549, ht := by decide },
  { original := ⟨22904, by norm_num⟩, p := 260551, hp := Block22784.hp260551, r := 173955, t := 178941, hrt := by decide, hc1 := Block22784.hc1260551, hpExp := Block22784.hpExp260551, ht := by decide },
  { original := ⟨22905, by norm_num⟩, p := 260551, hp := Block22784.hp260551, r := 182845, t := 45176, hrt := by decide, hc1 := Block22784.hc1260551, hpExp := Block22784.hpExp260551, ht := by decide },
  { original := ⟨22906, by norm_num⟩, p := 260551, hp := Block22784.hp260551, r := 232034, t := 36434, hrt := by decide, hc1 := Block22784.hc1260551, hpExp := Block22784.hpExp260551, ht := by decide },
  { original := ⟨22907, by norm_num⟩, p := 260569, hp := Block22784.hp260569, r := 85261, t := 50597, hrt := by decide, hc1 := Block22784.hc1260569, hpExp := Block22784.hpExp260569, ht := by decide },
  { original := ⟨22908, by norm_num⟩, p := 260581, hp := Block22784.hp260581, r := 128011, t := 116901, hrt := by decide, hc1 := Block22784.hc1260581, hpExp := Block22784.hpExp260581, ht := by decide },
  { original := ⟨22909, by norm_num⟩, p := 260587, hp := Block22784.hp260587, r := 28922, t := 253852, hrt := by decide, hc1 := Block22784.hc1260587, hpExp := Block22784.hpExp260587, ht := by decide },
  { original := ⟨22910, by norm_num⟩, p := 260609, hp := Block22784.hp260609, r := 45019, t := 225262, hrt := by decide, hc1 := Block22784.hc1260609, hpExp := Block22784.hpExp260609, ht := by decide },
  { original := ⟨22911, by norm_num⟩, p := 260609, hp := Block22784.hp260609, r := 174511, t := 181052, hrt := by decide, hc1 := Block22784.hc1260609, hpExp := Block22784.hpExp260609, ht := by decide },
  { original := ⟨22912, by norm_num⟩, p := 260609, hp := Block22784.hp260609, r := 229178, t := 114904, hrt := by decide, hc1 := Block22784.hc1260609, hpExp := Block22784.hpExp260609, ht := by decide },
  { original := ⟨22913, by norm_num⟩, p := 260629, hp := Block22784.hp260629, r := 71734, t := 94923, hrt := by decide, hc1 := Block22784.hc1260629, hpExp := Block22784.hpExp260629, ht := by decide },
  { original := ⟨22914, by norm_num⟩, p := 260651, hp := Block22784.hp260651, r := 252899, t := 63198, hrt := by decide, hc1 := Block22784.hc1260651, hpExp := Block22784.hpExp260651, ht := by decide },
  { original := ⟨22915, by norm_num⟩, p := 260671, hp := Block22784.hp260671, r := 20857, t := 227677, hrt := by decide, hc1 := Block22784.hc1260671, hpExp := Block22784.hpExp260671, ht := by decide },
  { original := ⟨22916, by norm_num⟩, p := 260677, hp := Block22784.hp260677, r := 139210, t := 85197, hrt := by decide, hc1 := Block22784.hc1260677, hpExp := Block22784.hpExp260677, ht := by decide },
  { original := ⟨22917, by norm_num⟩, p := 260713, hp := Block22784.hp260713, r := 8917, t := 133964, hrt := by decide, hc1 := Block22784.hc1260713, hpExp := Block22784.hpExp260713, ht := by decide },
  { original := ⟨22918, by norm_num⟩, p := 260713, hp := Block22784.hp260713, r := 22580, t := 185795, hrt := by decide, hc1 := Block22784.hc1260713, hpExp := Block22784.hpExp260713, ht := by decide },
  { original := ⟨22919, by norm_num⟩, p := 260713, hp := Block22784.hp260713, r := 49193, t := 201667, hrt := by decide, hc1 := Block22784.hc1260713, hpExp := Block22784.hpExp260713, ht := by decide },
  { original := ⟨22920, by norm_num⟩, p := 260723, hp := Block22784.hp260723, r := 189635, t := 38403, hrt := by decide, hc1 := Block22784.hc1260723, hpExp := Block22784.hpExp260723, ht := by decide },
  { original := ⟨22921, by norm_num⟩, p := 260747, hp := Block22784.hp260747, r := 26383, t := 138485, hrt := by decide, hc1 := Block22784.hc1260747, hpExp := Block22784.hpExp260747, ht := by decide },
  { original := ⟨22922, by norm_num⟩, p := 260747, hp := Block22784.hp260747, r := 109569, t := 248159, hrt := by decide, hc1 := Block22784.hc1260747, hpExp := Block22784.hpExp260747, ht := by decide },
  { original := ⟨22923, by norm_num⟩, p := 260747, hp := Block22784.hp260747, r := 247931, t := 134850, hrt := by decide, hc1 := Block22784.hc1260747, hpExp := Block22784.hpExp260747, ht := by decide },
  { original := ⟨22924, by norm_num⟩, p := 260773, hp := Block22784.hp260773, r := 182553, t := 72812, hrt := by decide, hc1 := Block22784.hc1260773, hpExp := Block22784.hpExp260773, ht := by decide },
  { original := ⟨22925, by norm_num⟩, p := 260791, hp := Block22784.hp260791, r := 69412, t := 100242, hrt := by decide, hc1 := Block22784.hc1260791, hpExp := Block22784.hpExp260791, ht := by decide },
  { original := ⟨22926, by norm_num⟩, p := 260807, hp := Block22784.hp260807, r := 212937, t := 94744, hrt := by decide, hc1 := Block22784.hc1260807, hpExp := Block22784.hpExp260807, ht := by decide },
  { original := ⟨22927, by norm_num⟩, p := 260809, hp := Block22784.hp260809, r := 61605, t := 78038, hrt := by decide, hc1 := Block22784.hc1260809, hpExp := Block22784.hpExp260809, ht := by decide },
  { original := ⟨22928, by norm_num⟩, p := 260809, hp := Block22784.hp260809, r := 122109, t := 194538, hrt := by decide, hc1 := Block22784.hc1260809, hpExp := Block22784.hpExp260809, ht := by decide },
  { original := ⟨22929, by norm_num⟩, p := 260809, hp := Block22784.hp260809, r := 170734, t := 249042, hrt := by decide, hc1 := Block22784.hc1260809, hpExp := Block22784.hpExp260809, ht := by decide },
  { original := ⟨22930, by norm_num⟩, p := 260849, hp := Block22784.hp260849, r := 241642, t := 125863, hrt := by decide, hc1 := Block22784.hc1260849, hpExp := Block22784.hpExp260849, ht := by decide },
  { original := ⟨22931, by norm_num⟩, p := 260857, hp := Block22784.hp260857, r := 173733, t := 250995, hrt := by decide, hc1 := Block22784.hc1260857, hpExp := Block22784.hpExp260857, ht := by decide },
  { original := ⟨22932, by norm_num⟩, p := 260863, hp := Block22784.hp260863, r := 2997, t := 152292, hrt := by decide, hc1 := Block22784.hc1260863, hpExp := Block22784.hpExp260863, ht := by decide },
  { original := ⟨22933, by norm_num⟩, p := 260873, hp := Block22784.hp260873, r := 174875, t := 124438, hrt := by decide, hc1 := Block22784.hc1260873, hpExp := Block22784.hpExp260873, ht := by decide },
  { original := ⟨22934, by norm_num⟩, p := 260893, hp := Block22784.hp260893, r := 96373, t := 45886, hrt := by decide, hc1 := Block22784.hc1260893, hpExp := Block22784.hpExp260893, ht := by decide },
  { original := ⟨22935, by norm_num⟩, p := 260921, hp := Block22784.hp260921, r := 119904, t := 161217, hrt := by decide, hc1 := Block22784.hc1260921, hpExp := Block22784.hpExp260921, ht := by decide },
  { original := ⟨22936, by norm_num⟩, p := 260941, hp := Block22784.hp260941, r := 230, t := 93701, hrt := by decide, hc1 := Block22784.hc1260941, hpExp := Block22784.hpExp260941, ht := by decide },
  { original := ⟨22937, by norm_num⟩, p := 260951, hp := Block22784.hp260951, r := 226865, t := 256728, hrt := by decide, hc1 := Block22784.hc1260951, hpExp := Block22784.hpExp260951, ht := by decide },
  { original := ⟨22938, by norm_num⟩, p := 260959, hp := Block22784.hp260959, r := 39317, t := 32606, hrt := by decide, hc1 := Block22784.hc1260959, hpExp := Block22784.hpExp260959, ht := by decide },
  { original := ⟨22939, by norm_num⟩, p := 260969, hp := Block22784.hp260969, r := 59700, t := 117022, hrt := by decide, hc1 := Block22784.hc1260969, hpExp := Block22784.hpExp260969, ht := by decide },
  { original := ⟨22940, by norm_num⟩, p := 260983, hp := Block22784.hp260983, r := 189746, t := 82019, hrt := by decide, hc1 := Block22784.hc1260983, hpExp := Block22784.hpExp260983, ht := by decide },
  { original := ⟨22941, by norm_num⟩, p := 261017, hp := Block22784.hp261017, r := 126885, t := 65862, hrt := by decide, hc1 := Block22784.hc1261017, hpExp := Block22784.hpExp261017, ht := by decide },
  { original := ⟨22942, by norm_num⟩, p := 261031, hp := Block22784.hp261031, r := 32670, t := 80538, hrt := by decide, hc1 := Block22784.hc1261031, hpExp := Block22784.hpExp261031, ht := by decide },
  { original := ⟨22943, by norm_num⟩, p := 261059, hp := Block22784.hp261059, r := 886, t := 139097, hrt := by decide, hc1 := Block22784.hc1261059, hpExp := Block22784.hpExp261059, ht := by decide },
  { original := ⟨22944, by norm_num⟩, p := 261059, hp := Block22784.hp261059, r := 41233, t := 63408, hrt := by decide, hc1 := Block22784.hc1261059, hpExp := Block22784.hpExp261059, ht := by decide },
  { original := ⟨22945, by norm_num⟩, p := 261059, hp := Block22784.hp261059, r := 172096, t := 58554, hrt := by decide, hc1 := Block22784.hc1261059, hpExp := Block22784.hpExp261059, ht := by decide },
  { original := ⟨22946, by norm_num⟩, p := 261061, hp := Block22784.hp261061, r := 190376, t := 40419, hrt := by decide, hc1 := Block22784.hc1261061, hpExp := Block22784.hpExp261061, ht := by decide },
  { original := ⟨22947, by norm_num⟩, p := 261077, hp := Block22784.hp261077, r := 153112, t := 59197, hrt := by decide, hc1 := Block22784.hc1261077, hpExp := Block22784.hpExp261077, ht := by decide },
  { original := ⟨22948, by norm_num⟩, p := 261101, hp := Block22784.hp261101, r := 28310, t := 246519, hrt := by decide, hc1 := Block22784.hc1261101, hpExp := Block22784.hpExp261101, ht := by decide },
  { original := ⟨22949, by norm_num⟩, p := 261127, hp := Block22784.hp261127, r := 106139, t := 204456, hrt := by decide, hc1 := Block22784.hc1261127, hpExp := Block22784.hpExp261127, ht := by decide },
  { original := ⟨22950, by norm_num⟩, p := 261169, hp := Block22784.hp261169, r := 105046, t := 4446, hrt := by decide, hc1 := Block22784.hc1261169, hpExp := Block22784.hpExp261169, ht := by decide },
  { original := ⟨22951, by norm_num⟩, p := 261251, hp := Block22784.hp261251, r := 33392, t := 169464, hrt := by decide, hc1 := Block22784.hc1261251, hpExp := Block22784.hpExp261251, ht := by decide },
  { original := ⟨22952, by norm_num⟩, p := 261251, hp := Block22784.hp261251, r := 134957, t := 171158, hrt := by decide, hc1 := Block22784.hc1261251, hpExp := Block22784.hpExp261251, ht := by decide },
  { original := ⟨22953, by norm_num⟩, p := 261251, hp := Block22784.hp261251, r := 168011, t := 181880, hrt := by decide, hc1 := Block22784.hc1261251, hpExp := Block22784.hpExp261251, ht := by decide },
  { original := ⟨22954, by norm_num⟩, p := 261271, hp := Block22784.hp261271, r := 219002, t := 25815, hrt := by decide, hc1 := Block22784.hc1261271, hpExp := Block22784.hpExp261271, ht := by decide },
  { original := ⟨22955, by norm_num⟩, p := 261281, hp := Block22784.hp261281, r := 15306, t := 26982, hrt := by decide, hc1 := Block22784.hc1261281, hpExp := Block22784.hpExp261281, ht := by decide },
  { original := ⟨22956, by norm_num⟩, p := 261323, hp := Block22784.hp261323, r := 253416, t := 41987, hrt := by decide, hc1 := Block22784.hc1261323, hpExp := Block22784.hpExp261323, ht := by decide },
  { original := ⟨22957, by norm_num⟩, p := 261347, hp := Block22784.hp261347, r := 45803, t := 159266, hrt := by decide, hc1 := Block22784.hc1261347, hpExp := Block22784.hpExp261347, ht := by decide },
  { original := ⟨22958, by norm_num⟩, p := 261347, hp := Block22784.hp261347, r := 69499, t := 61411, hrt := by decide, hc1 := Block22784.hc1261347, hpExp := Block22784.hpExp261347, ht := by decide },
  { original := ⟨22959, by norm_num⟩, p := 261347, hp := Block22784.hp261347, r := 224984, t := 40670, hrt := by decide, hc1 := Block22784.hc1261347, hpExp := Block22784.hpExp261347, ht := by decide },
  { original := ⟨22960, by norm_num⟩, p := 261353, hp := Block22784.hp261353, r := 126602, t := 160338, hrt := by decide, hc1 := Block22784.hc1261353, hpExp := Block22784.hpExp261353, ht := by decide },
  { original := ⟨22961, by norm_num⟩, p := 261379, hp := Block22784.hp261379, r := 254732, t := 112748, hrt := by decide, hc1 := Block22784.hc1261379, hpExp := Block22784.hpExp261379, ht := by decide },
  { original := ⟨22962, by norm_num⟩, p := 261431, hp := Block22784.hp261431, r := 36225, t := 198704, hrt := by decide, hc1 := Block22784.hc1261431, hpExp := Block22784.hpExp261431, ht := by decide },
  { original := ⟨22963, by norm_num⟩, p := 261433, hp := Block22784.hp261433, r := 81665, t := 89283, hrt := by decide, hc1 := Block22784.hc1261433, hpExp := Block22784.hpExp261433, ht := by decide },
  { original := ⟨22964, by norm_num⟩, p := 261439, hp := Block22784.hp261439, r := 238578, t := 165644, hrt := by decide, hc1 := Block22784.hc1261439, hpExp := Block22784.hpExp261439, ht := by decide },
  { original := ⟨22965, by norm_num⟩, p := 261451, hp := Block22784.hp261451, r := 98632, t := 122216, hrt := by decide, hc1 := Block22784.hc1261451, hpExp := Block22784.hpExp261451, ht := by decide },
  { original := ⟨22966, by norm_num⟩, p := 261467, hp := Block22784.hp261467, r := 78672, t := 157866, hrt := by decide, hc1 := Block22784.hc1261467, hpExp := Block22784.hpExp261467, ht := by decide },
  { original := ⟨22967, by norm_num⟩, p := 261509, hp := Block22784.hp261509, r := 150675, t := 158103, hrt := by decide, hc1 := Block22784.hc1261509, hpExp := Block22784.hpExp261509, ht := by decide },
  { original := ⟨22968, by norm_num⟩, p := 261523, hp := Block22784.hp261523, r := 153537, t := 191613, hrt := by decide, hc1 := Block22784.hc1261523, hpExp := Block22784.hpExp261523, ht := by decide },
  { original := ⟨22969, by norm_num⟩, p := 261577, hp := Block22784.hp261577, r := 7202, t := 27968, hrt := by decide, hc1 := Block22784.hc1261577, hpExp := Block22784.hpExp261577, ht := by decide },
  { original := ⟨22970, by norm_num⟩, p := 261581, hp := Block22784.hp261581, r := 81262, t := 39915, hrt := by decide, hc1 := Block22784.hc1261581, hpExp := Block22784.hpExp261581, ht := by decide },
  { original := ⟨22971, by norm_num⟩, p := 261593, hp := Block22784.hp261593, r := 64312, t := 150836, hrt := by decide, hc1 := Block22784.hc1261593, hpExp := Block22784.hpExp261593, ht := by decide },
  { original := ⟨22972, by norm_num⟩, p := 261593, hp := Block22784.hp261593, r := 67964, t := 24007, hrt := by decide, hc1 := Block22784.hc1261593, hpExp := Block22784.hpExp261593, ht := by decide },
  { original := ⟨22973, by norm_num⟩, p := 261593, hp := Block22784.hp261593, r := 205201, t := 86750, hrt := by decide, hc1 := Block22784.hc1261593, hpExp := Block22784.hpExp261593, ht := by decide },
  { original := ⟨22974, by norm_num⟩, p := 261601, hp := Block22784.hp261601, r := 260628, t := 52417, hrt := by decide, hc1 := Block22784.hc1261601, hpExp := Block22784.hpExp261601, ht := by decide },
  { original := ⟨22975, by norm_num⟩, p := 261631, hp := Block22784.hp261631, r := 243916, t := 217094, hrt := by decide, hc1 := Block22784.hc1261631, hpExp := Block22784.hpExp261631, ht := by decide },
  { original := ⟨22976, by norm_num⟩, p := 261637, hp := Block22784.hp261637, r := 64168, t := 14326, hrt := by decide, hc1 := Block22784.hc1261637, hpExp := Block22784.hpExp261637, ht := by decide },
  { original := ⟨22977, by norm_num⟩, p := 261637, hp := Block22784.hp261637, r := 138266, t := 244875, hrt := by decide, hc1 := Block22784.hc1261637, hpExp := Block22784.hpExp261637, ht := by decide },
  { original := ⟨22978, by norm_num⟩, p := 261637, hp := Block22784.hp261637, r := 161822, t := 2436, hrt := by decide, hc1 := Block22784.hc1261637, hpExp := Block22784.hpExp261637, ht := by decide },
  { original := ⟨22979, by norm_num⟩, p := 261641, hp := Block22784.hp261641, r := 230311, t := 20226, hrt := by decide, hc1 := Block22784.hc1261641, hpExp := Block22784.hpExp261641, ht := by decide },
  { original := ⟨22980, by norm_num⟩, p := 261707, hp := Block22784.hp261707, r := 26087, t := 143776, hrt := by decide, hc1 := Block22784.hc1261707, hpExp := Block22784.hpExp261707, ht := by decide },
  { original := ⟨22981, by norm_num⟩, p := 261713, hp := Block22784.hp261713, r := 35044, t := 187323, hrt := by decide, hc1 := Block22784.hc1261713, hpExp := Block22784.hpExp261713, ht := by decide },
  { original := ⟨22982, by norm_num⟩, p := 261721, hp := Block22784.hp261721, r := 260681, t := 219476, hrt := by decide, hc1 := Block22784.hc1261721, hpExp := Block22784.hpExp261721, ht := by decide },
  { original := ⟨22983, by norm_num⟩, p := 261739, hp := Block22784.hp261739, r := 12475, t := 230613, hrt := by decide, hc1 := Block22784.hc1261739, hpExp := Block22784.hpExp261739, ht := by decide },
  { original := ⟨22984, by norm_num⟩, p := 261739, hp := Block22784.hp261739, r := 73067, t := 8389, hrt := by decide, hc1 := Block22784.hc1261739, hpExp := Block22784.hpExp261739, ht := by decide },
  { original := ⟨22985, by norm_num⟩, p := 261739, hp := Block22784.hp261739, r := 214601, t := 22737, hrt := by decide, hc1 := Block22784.hc1261739, hpExp := Block22784.hpExp261739, ht := by decide },
  { original := ⟨22986, by norm_num⟩, p := 261757, hp := Block22784.hp261757, r := 7955, t := 95198, hrt := by decide, hc1 := Block22784.hc1261757, hpExp := Block22784.hpExp261757, ht := by decide },
  { original := ⟨22987, by norm_num⟩, p := 261773, hp := Block22784.hp261773, r := 27952, t := 198127, hrt := by decide, hc1 := Block22784.hc1261773, hpExp := Block22784.hpExp261773, ht := by decide },
  { original := ⟨22988, by norm_num⟩, p := 261773, hp := Block22784.hp261773, r := 157831, t := 44875, hrt := by decide, hc1 := Block22784.hc1261773, hpExp := Block22784.hpExp261773, ht := by decide },
  { original := ⟨22989, by norm_num⟩, p := 261773, hp := Block22784.hp261773, r := 258787, t := 18771, hrt := by decide, hc1 := Block22784.hc1261773, hpExp := Block22784.hpExp261773, ht := by decide },
  { original := ⟨22990, by norm_num⟩, p := 261787, hp := Block22784.hp261787, r := 225256, t := 6049, hrt := by decide, hc1 := Block22784.hc1261787, hpExp := Block22784.hpExp261787, ht := by decide },
  { original := ⟨22991, by norm_num⟩, p := 261799, hp := Block22784.hp261799, r := 24354, t := 14336, hrt := by decide, hc1 := Block22784.hc1261799, hpExp := Block22784.hpExp261799, ht := by decide },
  { original := ⟨22992, by norm_num⟩, p := 261799, hp := Block22784.hp261799, r := 146568, t := 145051, hrt := by decide, hc1 := Block22784.hc1261799, hpExp := Block22784.hpExp261799, ht := by decide },
  { original := ⟨22993, by norm_num⟩, p := 261799, hp := Block22784.hp261799, r := 174095, t := 102412, hrt := by decide, hc1 := Block22784.hc1261799, hpExp := Block22784.hpExp261799, ht := by decide },
  { original := ⟨22994, by norm_num⟩, p := 261823, hp := Block22784.hp261823, r := 35349, t := 37788, hrt := by decide, hc1 := Block22784.hc1261823, hpExp := Block22784.hpExp261823, ht := by decide },
  { original := ⟨22995, by norm_num⟩, p := 261823, hp := Block22784.hp261823, r := 56547, t := 117860, hrt := by decide, hc1 := Block22784.hc1261823, hpExp := Block22784.hpExp261823, ht := by decide },
  { original := ⟨22996, by norm_num⟩, p := 261823, hp := Block22784.hp261823, r := 73053, t := 106175, hrt := by decide, hc1 := Block22784.hc1261823, hpExp := Block22784.hpExp261823, ht := by decide },
  { original := ⟨22997, by norm_num⟩, p := 261847, hp := Block22784.hp261847, r := 101072, t := 59784, hrt := by decide, hc1 := Block22784.hc1261847, hpExp := Block22784.hpExp261847, ht := by decide },
  { original := ⟨22998, by norm_num⟩, p := 261847, hp := Block22784.hp261847, r := 135341, t := 234512, hrt := by decide, hc1 := Block22784.hc1261847, hpExp := Block22784.hpExp261847, ht := by decide },
  { original := ⟨22999, by norm_num⟩, p := 261847, hp := Block22784.hp261847, r := 261524, t := 229398, hrt := by decide, hc1 := Block22784.hc1261847, hpExp := Block22784.hpExp261847, ht := by decide },
  { original := ⟨23000, by norm_num⟩, p := 261881, hp := Block22784.hp261881, r := 184362, t := 249625, hrt := by decide, hc1 := Block22784.hc1261881, hpExp := Block22784.hpExp261881, ht := by decide },
  { original := ⟨23001, by norm_num⟩, p := 261881, hp := Block22784.hp261881, r := 191350, t := 70221, hrt := by decide, hc1 := Block22784.hc1261881, hpExp := Block22784.hpExp261881, ht := by decide },
  { original := ⟨23002, by norm_num⟩, p := 261881, hp := Block22784.hp261881, r := 195473, t := 203916, hrt := by decide, hc1 := Block22784.hc1261881, hpExp := Block22784.hpExp261881, ht := by decide },
  { original := ⟨23003, by norm_num⟩, p := 261959, hp := Block22784.hp261959, r := 114977, t := 106761, hrt := by decide, hc1 := Block22784.hc1261959, hpExp := Block22784.hpExp261959, ht := by decide },
  { original := ⟨23004, by norm_num⟩, p := 261959, hp := Block22784.hp261959, r := 150125, t := 217327, hrt := by decide, hc1 := Block22784.hc1261959, hpExp := Block22784.hpExp261959, ht := by decide },
  { original := ⟨23005, by norm_num⟩, p := 261959, hp := Block22784.hp261959, r := 163986, t := 199830, hrt := by decide, hc1 := Block22784.hc1261959, hpExp := Block22784.hpExp261959, ht := by decide },
  { original := ⟨23006, by norm_num⟩, p := 261971, hp := Block22784.hp261971, r := 21018, t := 79500, hrt := by decide, hc1 := Block22784.hc1261971, hpExp := Block22784.hpExp261971, ht := by decide },
  { original := ⟨23007, by norm_num⟩, p := 261977, hp := Block22784.hp261977, r := 4891, t := 137383, hrt := by decide, hc1 := Block22784.hc1261977, hpExp := Block22784.hpExp261977, ht := by decide },
  { original := ⟨23008, by norm_num⟩, p := 261977, hp := Block22784.hp261977, r := 74860, t := 213529, hrt := by decide, hc1 := Block22784.hc1261977, hpExp := Block22784.hpExp261977, ht := by decide },
  { original := ⟨23009, by norm_num⟩, p := 261977, hp := Block22784.hp261977, r := 100628, t := 173042, hrt := by decide, hc1 := Block22784.hc1261977, hpExp := Block22784.hpExp261977, ht := by decide },
  { original := ⟨23010, by norm_num⟩, p := 261983, hp := Block22784.hp261983, r := 189212, t := 123104, hrt := by decide, hc1 := Block22784.hc1261983, hpExp := Block22784.hpExp261983, ht := by decide },
  { original := ⟨23011, by norm_num⟩, p := 262007, hp := Block22784.hp262007, r := 38295, t := 51180, hrt := by decide, hc1 := Block22784.hc1262007, hpExp := Block22784.hpExp262007, ht := by decide },
  { original := ⟨23012, by norm_num⟩, p := 262049, hp := Block22784.hp262049, r := 62849, t := 109895, hrt := by decide, hc1 := Block22784.hc1262049, hpExp := Block22784.hpExp262049, ht := by decide },
  { original := ⟨23013, by norm_num⟩, p := 262049, hp := Block22784.hp262049, r := 134328, t := 124857, hrt := by decide, hc1 := Block22784.hc1262049, hpExp := Block22784.hpExp262049, ht := by decide },
  { original := ⟨23014, by norm_num⟩, p := 262049, hp := Block22784.hp262049, r := 172940, t := 27297, hrt := by decide, hc1 := Block22784.hc1262049, hpExp := Block22784.hpExp262049, ht := by decide },
  { original := ⟨23015, by norm_num⟩, p := 262051, hp := Block22784.hp262051, r := 213355, t := 251570, hrt := by decide, hc1 := Block22784.hc1262051, hpExp := Block22784.hpExp262051, ht := by decide },
  { original := ⟨23016, by norm_num⟩, p := 262069, hp := Block22784.hp262069, r := 4242, t := 105183, hrt := by decide, hc1 := Block22784.hc1262069, hpExp := Block22784.hpExp262069, ht := by decide },
  { original := ⟨23017, by norm_num⟩, p := 262069, hp := Block22784.hp262069, r := 52033, t := 24301, hrt := by decide, hc1 := Block22784.hc1262069, hpExp := Block22784.hpExp262069, ht := by decide },
  { original := ⟨23018, by norm_num⟩, p := 262069, hp := Block22784.hp262069, r := 143286, t := 132585, hrt := by decide, hc1 := Block22784.hc1262069, hpExp := Block22784.hpExp262069, ht := by decide },
  { original := ⟨23019, by norm_num⟩, p := 262103, hp := Block22784.hp262103, r := 153788, t := 142225, hrt := by decide, hc1 := Block22784.hc1262103, hpExp := Block22784.hpExp262103, ht := by decide },
  { original := ⟨23020, by norm_num⟩, p := 262109, hp := Block22784.hp262109, r := 48578, t := 223221, hrt := by decide, hc1 := Block22784.hc1262109, hpExp := Block22784.hpExp262109, ht := by decide },
  { original := ⟨23021, by norm_num⟩, p := 262111, hp := Block22784.hp262111, r := 109515, t := 151427, hrt := by decide, hc1 := Block22784.hc1262111, hpExp := Block22784.hpExp262111, ht := by decide },
  { original := ⟨23022, by norm_num⟩, p := 262121, hp := Block22784.hp262121, r := 100222, t := 72192, hrt := by decide, hc1 := Block22784.hc1262121, hpExp := Block22784.hpExp262121, ht := by decide },
  { original := ⟨23023, by norm_num⟩, p := 262139, hp := Block22784.hp262139, r := 55719, t := 80659, hrt := by decide, hc1 := Block22784.hc1262139, hpExp := Block22784.hpExp262139, ht := by decide },
  { original := ⟨23024, by norm_num⟩, p := 262151, hp := Block22784.hp262151, r := 201989, t := 175069, hrt := by decide, hc1 := Block22784.hc1262151, hpExp := Block22784.hpExp262151, ht := by decide },
  { original := ⟨23025, by norm_num⟩, p := 262153, hp := Block22784.hp262153, r := 36582, t := 91507, hrt := by decide, hc1 := Block22784.hc1262153, hpExp := Block22784.hpExp262153, ht := by decide },
  { original := ⟨23026, by norm_num⟩, p := 262153, hp := Block22784.hp262153, r := 39122, t := 139030, hrt := by decide, hc1 := Block22784.hc1262153, hpExp := Block22784.hpExp262153, ht := by decide },
  { original := ⟨23027, by norm_num⟩, p := 262153, hp := Block22784.hp262153, r := 77622, t := 31616, hrt := by decide, hc1 := Block22784.hc1262153, hpExp := Block22784.hpExp262153, ht := by decide },
  { original := ⟨23028, by norm_num⟩, p := 262187, hp := Block22784.hp262187, r := 67698, t := 210562, hrt := by decide, hc1 := Block22784.hc1262187, hpExp := Block22784.hpExp262187, ht := by decide },
  { original := ⟨23029, by norm_num⟩, p := 262187, hp := Block22784.hp262187, r := 219692, t := 87057, hrt := by decide, hc1 := Block22784.hc1262187, hpExp := Block22784.hpExp262187, ht := by decide },
  { original := ⟨23030, by norm_num⟩, p := 262187, hp := Block22784.hp262187, r := 241050, t := 226755, hrt := by decide, hc1 := Block22784.hc1262187, hpExp := Block22784.hpExp262187, ht := by decide },
  { original := ⟨23031, by norm_num⟩, p := 262193, hp := Block22784.hp262193, r := 18564, t := 215139, hrt := by decide, hc1 := Block22784.hc1262193, hpExp := Block22784.hpExp262193, ht := by decide },
  { original := ⟨23032, by norm_num⟩, p := 262193, hp := Block22784.hp262193, r := 25082, t := 238905, hrt := by decide, hc1 := Block22784.hc1262193, hpExp := Block22784.hpExp262193, ht := by decide },
  { original := ⟨23033, by norm_num⟩, p := 262193, hp := Block22784.hp262193, r := 70685, t := 70342, hrt := by decide, hc1 := Block22784.hc1262193, hpExp := Block22784.hpExp262193, ht := by decide },
  { original := ⟨23034, by norm_num⟩, p := 262217, hp := Block22784.hp262217, r := 16338, t := 163885, hrt := by decide, hc1 := Block22784.hc1262217, hpExp := Block22784.hpExp262217, ht := by decide },
  { original := ⟨23035, by norm_num⟩, p := 262217, hp := Block22784.hp262217, r := 34681, t := 212827, hrt := by decide, hc1 := Block22784.hc1262217, hpExp := Block22784.hpExp262217, ht := by decide },
  { original := ⟨23036, by norm_num⟩, p := 262217, hp := Block22784.hp262217, r := 203131, t := 147722, hrt := by decide, hc1 := Block22784.hc1262217, hpExp := Block22784.hpExp262217, ht := by decide },
  { original := ⟨23037, by norm_num⟩, p := 262253, hp := Block22784.hp262253, r := 21526, t := 184248, hrt := by decide, hc1 := Block22784.hc1262253, hpExp := Block22784.hpExp262253, ht := by decide },
  { original := ⟨23038, by norm_num⟩, p := 262261, hp := Block22784.hp262261, r := 192085, t := 42351, hrt := by decide, hc1 := Block22784.hc1262261, hpExp := Block22784.hpExp262261, ht := by decide },
  { original := ⟨23039, by norm_num⟩, p := 262271, hp := Block22784.hp262271, r := 65387, t := 227446, hrt := by decide, hc1 := Block22784.hc1262271, hpExp := Block22784.hpExp262271, ht := by decide },
  { original := ⟨23040, by norm_num⟩, p := 262271, hp := Block22784.hp262271, r := 169539, t := 115785, hrt := by decide, hc1 := Block22784.hc1262271, hpExp := Block22784.hpExp262271, ht := by decide },
  { original := ⟨23041, by norm_num⟩, p := 262271, hp := Block22784.hp262271, r := 180561, t := 181311, hrt := by decide, hc1 := Block22784.hc1262271, hpExp := Block22784.hpExp262271, ht := by decide },
  { original := ⟨23042, by norm_num⟩, p := 262313, hp := Block22784.hp262313, r := 234270, t := 92842, hrt := by decide, hc1 := Block22784.hc1262313, hpExp := Block22784.hpExp262313, ht := by decide },
  { original := ⟨23043, by norm_num⟩, p := 262321, hp := Block22784.hp262321, r := 260293, t := 110462, hrt := by decide, hc1 := Block22784.hc1262321, hpExp := Block22784.hpExp262321, ht := by decide },
  { original := ⟨23044, by norm_num⟩, p := 262337, hp := Block22784.hp262337, r := 40300, t := 55881, hrt := by decide, hc1 := Block22784.hc1262337, hpExp := Block22784.hpExp262337, ht := by decide },
  { original := ⟨23045, by norm_num⟩, p := 262337, hp := Block22784.hp262337, r := 180864, t := 92155, hrt := by decide, hc1 := Block22784.hc1262337, hpExp := Block22784.hpExp262337, ht := by decide },
  { original := ⟨23046, by norm_num⟩, p := 262337, hp := Block22784.hp262337, r := 258451, t := 114301, hrt := by decide, hc1 := Block22784.hc1262337, hpExp := Block22784.hpExp262337, ht := by decide },
  { original := ⟨23047, by norm_num⟩, p := 262349, hp := Block22784.hp262349, r := 231901, t := 16929, hrt := by decide, hc1 := Block22784.hc1262349, hpExp := Block22784.hpExp262349, ht := by decide },
  { original := ⟨23048, by norm_num⟩, p := 262369, hp := Block22784.hp262369, r := 77525, t := 162822, hrt := by decide, hc1 := Block22784.hc1262369, hpExp := Block22784.hpExp262369, ht := by decide },
  { original := ⟨23049, by norm_num⟩, p := 262369, hp := Block22784.hp262369, r := 84323, t := 256606, hrt := by decide, hc1 := Block22784.hc1262369, hpExp := Block22784.hpExp262369, ht := by decide },
  { original := ⟨23050, by norm_num⟩, p := 262369, hp := Block22784.hp262369, r := 87277, t := 105310, hrt := by decide, hc1 := Block22784.hc1262369, hpExp := Block22784.hpExp262369, ht := by decide },
  { original := ⟨23051, by norm_num⟩, p := 262387, hp := Block22784.hp262387, r := 56665, t := 21309, hrt := by decide, hc1 := Block22784.hc1262387, hpExp := Block22784.hpExp262387, ht := by decide },
  { original := ⟨23052, by norm_num⟩, p := 262399, hp := Block22784.hp262399, r := 185854, t := 261175, hrt := by decide, hc1 := Block22784.hc1262399, hpExp := Block22784.hpExp262399, ht := by decide },
  { original := ⟨23053, by norm_num⟩, p := 262469, hp := Block22784.hp262469, r := 165371, t := 76184, hrt := by decide, hc1 := Block22784.hc1262469, hpExp := Block22784.hpExp262469, ht := by decide },
  { original := ⟨23054, by norm_num⟩, p := 262501, hp := Block22784.hp262501, r := 23479, t := 71896, hrt := by decide, hc1 := Block22784.hc1262501, hpExp := Block22784.hpExp262501, ht := by decide },
  { original := ⟨23055, by norm_num⟩, p := 262513, hp := Block22784.hp262513, r := 77185, t := 2926, hrt := by decide, hc1 := Block22784.hc1262513, hpExp := Block22784.hpExp262513, ht := by decide },
  { original := ⟨23056, by norm_num⟩, p := 262543, hp := Block22784.hp262543, r := 209216, t := 204876, hrt := by decide, hc1 := Block22784.hc1262543, hpExp := Block22784.hpExp262543, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime22784 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert22784 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert22784_original : CertSeq 22784 cert22784 := by intro i; fin_cases i <;> rfl

theorem cert22784_rawRoot (i : Fin 256) : rawEval (cert22784 i).p (cert22784 i).r = 0 := by
  exact cert_rawRoot (cert22784 i)

@[simp] theorem prime22784_absNorm (i : Fin 256) :
    (prime22784 i).asIdeal.absNorm = (cert22784 i).p := by
  simp [prime22784]

@[simp] theorem prime22784_inertiaDeg (i : Fin 256) :
    (prime22784 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime22784]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert22784_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert22784_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime22784_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime22784_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
