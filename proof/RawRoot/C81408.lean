import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block81408
theorem hp1041329 : Nat.Prime 1041329 := by norm_num
theorem hc11041329 : (K28Cubic.c1 : ZMod 1041329) ≠ 0 := by decide
theorem hpExp1041329 : ¬ 1041329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041373 : Nat.Prime 1041373 := by norm_num
theorem hc11041373 : (K28Cubic.c1 : ZMod 1041373) ≠ 0 := by decide
theorem hpExp1041373 : ¬ 1041373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041449 : Nat.Prime 1041449 := by norm_num
theorem hc11041449 : (K28Cubic.c1 : ZMod 1041449) ≠ 0 := by decide
theorem hpExp1041449 : ¬ 1041449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041461 : Nat.Prime 1041461 := by norm_num
theorem hc11041461 : (K28Cubic.c1 : ZMod 1041461) ≠ 0 := by decide
theorem hpExp1041461 : ¬ 1041461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041497 : Nat.Prime 1041497 := by norm_num
theorem hc11041497 : (K28Cubic.c1 : ZMod 1041497) ≠ 0 := by decide
theorem hpExp1041497 : ¬ 1041497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041511 : Nat.Prime 1041511 := by norm_num
theorem hc11041511 : (K28Cubic.c1 : ZMod 1041511) ≠ 0 := by decide
theorem hpExp1041511 : ¬ 1041511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041517 : Nat.Prime 1041517 := by norm_num
theorem hc11041517 : (K28Cubic.c1 : ZMod 1041517) ≠ 0 := by decide
theorem hpExp1041517 : ¬ 1041517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041553 : Nat.Prime 1041553 := by norm_num
theorem hc11041553 : (K28Cubic.c1 : ZMod 1041553) ≠ 0 := by decide
theorem hpExp1041553 : ¬ 1041553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041559 : Nat.Prime 1041559 := by norm_num
theorem hc11041559 : (K28Cubic.c1 : ZMod 1041559) ≠ 0 := by decide
theorem hpExp1041559 : ¬ 1041559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041571 : Nat.Prime 1041571 := by norm_num
theorem hc11041571 : (K28Cubic.c1 : ZMod 1041571) ≠ 0 := by decide
theorem hpExp1041571 : ¬ 1041571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041577 : Nat.Prime 1041577 := by norm_num
theorem hc11041577 : (K28Cubic.c1 : ZMod 1041577) ≠ 0 := by decide
theorem hpExp1041577 : ¬ 1041577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041583 : Nat.Prime 1041583 := by norm_num
theorem hc11041583 : (K28Cubic.c1 : ZMod 1041583) ≠ 0 := by decide
theorem hpExp1041583 : ¬ 1041583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041643 : Nat.Prime 1041643 := by norm_num
theorem hc11041643 : (K28Cubic.c1 : ZMod 1041643) ≠ 0 := by decide
theorem hpExp1041643 : ¬ 1041643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041671 : Nat.Prime 1041671 := by norm_num
theorem hc11041671 : (K28Cubic.c1 : ZMod 1041671) ≠ 0 := by decide
theorem hpExp1041671 : ¬ 1041671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041673 : Nat.Prime 1041673 := by norm_num
theorem hc11041673 : (K28Cubic.c1 : ZMod 1041673) ≠ 0 := by decide
theorem hpExp1041673 : ¬ 1041673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041701 : Nat.Prime 1041701 := by norm_num
theorem hc11041701 : (K28Cubic.c1 : ZMod 1041701) ≠ 0 := by decide
theorem hpExp1041701 : ¬ 1041701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041737 : Nat.Prime 1041737 := by norm_num
theorem hc11041737 : (K28Cubic.c1 : ZMod 1041737) ≠ 0 := by decide
theorem hpExp1041737 : ¬ 1041737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041757 : Nat.Prime 1041757 := by norm_num
theorem hc11041757 : (K28Cubic.c1 : ZMod 1041757) ≠ 0 := by decide
theorem hpExp1041757 : ¬ 1041757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041793 : Nat.Prime 1041793 := by norm_num
theorem hc11041793 : (K28Cubic.c1 : ZMod 1041793) ≠ 0 := by decide
theorem hpExp1041793 : ¬ 1041793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041829 : Nat.Prime 1041829 := by norm_num
theorem hc11041829 : (K28Cubic.c1 : ZMod 1041829) ≠ 0 := by decide
theorem hpExp1041829 : ¬ 1041829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041841 : Nat.Prime 1041841 := by norm_num
theorem hc11041841 : (K28Cubic.c1 : ZMod 1041841) ≠ 0 := by decide
theorem hpExp1041841 : ¬ 1041841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041853 : Nat.Prime 1041853 := by norm_num
theorem hc11041853 : (K28Cubic.c1 : ZMod 1041853) ≠ 0 := by decide
theorem hpExp1041853 : ¬ 1041853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041857 : Nat.Prime 1041857 := by norm_num
theorem hc11041857 : (K28Cubic.c1 : ZMod 1041857) ≠ 0 := by decide
theorem hpExp1041857 : ¬ 1041857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041863 : Nat.Prime 1041863 := by norm_num
theorem hc11041863 : (K28Cubic.c1 : ZMod 1041863) ≠ 0 := by decide
theorem hpExp1041863 : ¬ 1041863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041869 : Nat.Prime 1041869 := by norm_num
theorem hc11041869 : (K28Cubic.c1 : ZMod 1041869) ≠ 0 := by decide
theorem hpExp1041869 : ¬ 1041869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041889 : Nat.Prime 1041889 := by norm_num
theorem hc11041889 : (K28Cubic.c1 : ZMod 1041889) ≠ 0 := by decide
theorem hpExp1041889 : ¬ 1041889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041907 : Nat.Prime 1041907 := by norm_num
theorem hc11041907 : (K28Cubic.c1 : ZMod 1041907) ≠ 0 := by decide
theorem hpExp1041907 : ¬ 1041907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041949 : Nat.Prime 1041949 := by norm_num
theorem hc11041949 : (K28Cubic.c1 : ZMod 1041949) ≠ 0 := by decide
theorem hpExp1041949 : ¬ 1041949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041961 : Nat.Prime 1041961 := by norm_num
theorem hc11041961 : (K28Cubic.c1 : ZMod 1041961) ≠ 0 := by decide
theorem hpExp1041961 : ¬ 1041961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1041991 : Nat.Prime 1041991 := by norm_num
theorem hc11041991 : (K28Cubic.c1 : ZMod 1041991) ≠ 0 := by decide
theorem hpExp1041991 : ¬ 1041991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1041991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042001 : Nat.Prime 1042001 := by norm_num
theorem hc11042001 : (K28Cubic.c1 : ZMod 1042001) ≠ 0 := by decide
theorem hpExp1042001 : ¬ 1042001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042021 : Nat.Prime 1042021 := by norm_num
theorem hc11042021 : (K28Cubic.c1 : ZMod 1042021) ≠ 0 := by decide
theorem hpExp1042021 : ¬ 1042021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042039 : Nat.Prime 1042039 := by norm_num
theorem hc11042039 : (K28Cubic.c1 : ZMod 1042039) ≠ 0 := by decide
theorem hpExp1042039 : ¬ 1042039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042043 : Nat.Prime 1042043 := by norm_num
theorem hc11042043 : (K28Cubic.c1 : ZMod 1042043) ≠ 0 := by decide
theorem hpExp1042043 : ¬ 1042043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042091 : Nat.Prime 1042091 := by norm_num
theorem hc11042091 : (K28Cubic.c1 : ZMod 1042091) ≠ 0 := by decide
theorem hpExp1042091 : ¬ 1042091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042099 : Nat.Prime 1042099 := by norm_num
theorem hc11042099 : (K28Cubic.c1 : ZMod 1042099) ≠ 0 := by decide
theorem hpExp1042099 : ¬ 1042099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042103 : Nat.Prime 1042103 := by norm_num
theorem hc11042103 : (K28Cubic.c1 : ZMod 1042103) ≠ 0 := by decide
theorem hpExp1042103 : ¬ 1042103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042121 : Nat.Prime 1042121 := by norm_num
theorem hc11042121 : (K28Cubic.c1 : ZMod 1042121) ≠ 0 := by decide
theorem hpExp1042121 : ¬ 1042121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042133 : Nat.Prime 1042133 := by norm_num
theorem hc11042133 : (K28Cubic.c1 : ZMod 1042133) ≠ 0 := by decide
theorem hpExp1042133 : ¬ 1042133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042141 : Nat.Prime 1042141 := by norm_num
theorem hc11042141 : (K28Cubic.c1 : ZMod 1042141) ≠ 0 := by decide
theorem hpExp1042141 : ¬ 1042141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042183 : Nat.Prime 1042183 := by norm_num
theorem hc11042183 : (K28Cubic.c1 : ZMod 1042183) ≠ 0 := by decide
theorem hpExp1042183 : ¬ 1042183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042187 : Nat.Prime 1042187 := by norm_num
theorem hc11042187 : (K28Cubic.c1 : ZMod 1042187) ≠ 0 := by decide
theorem hpExp1042187 : ¬ 1042187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042193 : Nat.Prime 1042193 := by norm_num
theorem hc11042193 : (K28Cubic.c1 : ZMod 1042193) ≠ 0 := by decide
theorem hpExp1042193 : ¬ 1042193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042241 : Nat.Prime 1042241 := by norm_num
theorem hc11042241 : (K28Cubic.c1 : ZMod 1042241) ≠ 0 := by decide
theorem hpExp1042241 : ¬ 1042241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042243 : Nat.Prime 1042243 := by norm_num
theorem hc11042243 : (K28Cubic.c1 : ZMod 1042243) ≠ 0 := by decide
theorem hpExp1042243 : ¬ 1042243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042259 : Nat.Prime 1042259 := by norm_num
theorem hc11042259 : (K28Cubic.c1 : ZMod 1042259) ≠ 0 := by decide
theorem hpExp1042259 : ¬ 1042259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042267 : Nat.Prime 1042267 := by norm_num
theorem hc11042267 : (K28Cubic.c1 : ZMod 1042267) ≠ 0 := by decide
theorem hpExp1042267 : ¬ 1042267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042271 : Nat.Prime 1042271 := by norm_num
theorem hc11042271 : (K28Cubic.c1 : ZMod 1042271) ≠ 0 := by decide
theorem hpExp1042271 : ¬ 1042271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042273 : Nat.Prime 1042273 := by norm_num
theorem hc11042273 : (K28Cubic.c1 : ZMod 1042273) ≠ 0 := by decide
theorem hpExp1042273 : ¬ 1042273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042333 : Nat.Prime 1042333 := by norm_num
theorem hc11042333 : (K28Cubic.c1 : ZMod 1042333) ≠ 0 := by decide
theorem hpExp1042333 : ¬ 1042333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042357 : Nat.Prime 1042357 := by norm_num
theorem hc11042357 : (K28Cubic.c1 : ZMod 1042357) ≠ 0 := by decide
theorem hpExp1042357 : ¬ 1042357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042373 : Nat.Prime 1042373 := by norm_num
theorem hc11042373 : (K28Cubic.c1 : ZMod 1042373) ≠ 0 := by decide
theorem hpExp1042373 : ¬ 1042373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042381 : Nat.Prime 1042381 := by norm_num
theorem hc11042381 : (K28Cubic.c1 : ZMod 1042381) ≠ 0 := by decide
theorem hpExp1042381 : ¬ 1042381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042399 : Nat.Prime 1042399 := by norm_num
theorem hc11042399 : (K28Cubic.c1 : ZMod 1042399) ≠ 0 := by decide
theorem hpExp1042399 : ¬ 1042399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042427 : Nat.Prime 1042427 := by norm_num
theorem hc11042427 : (K28Cubic.c1 : ZMod 1042427) ≠ 0 := by decide
theorem hpExp1042427 : ¬ 1042427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042451 : Nat.Prime 1042451 := by norm_num
theorem hc11042451 : (K28Cubic.c1 : ZMod 1042451) ≠ 0 := by decide
theorem hpExp1042451 : ¬ 1042451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042469 : Nat.Prime 1042469 := by norm_num
theorem hc11042469 : (K28Cubic.c1 : ZMod 1042469) ≠ 0 := by decide
theorem hpExp1042469 : ¬ 1042469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042487 : Nat.Prime 1042487 := by norm_num
theorem hc11042487 : (K28Cubic.c1 : ZMod 1042487) ≠ 0 := by decide
theorem hpExp1042487 : ¬ 1042487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042523 : Nat.Prime 1042523 := by norm_num
theorem hc11042523 : (K28Cubic.c1 : ZMod 1042523) ≠ 0 := by decide
theorem hpExp1042523 : ¬ 1042523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042529 : Nat.Prime 1042529 := by norm_num
theorem hc11042529 : (K28Cubic.c1 : ZMod 1042529) ≠ 0 := by decide
theorem hpExp1042529 : ¬ 1042529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042577 : Nat.Prime 1042577 := by norm_num
theorem hc11042577 : (K28Cubic.c1 : ZMod 1042577) ≠ 0 := by decide
theorem hpExp1042577 : ¬ 1042577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042597 : Nat.Prime 1042597 := by norm_num
theorem hc11042597 : (K28Cubic.c1 : ZMod 1042597) ≠ 0 := by decide
theorem hpExp1042597 : ¬ 1042597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042607 : Nat.Prime 1042607 := by norm_num
theorem hc11042607 : (K28Cubic.c1 : ZMod 1042607) ≠ 0 := by decide
theorem hpExp1042607 : ¬ 1042607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042609 : Nat.Prime 1042609 := by norm_num
theorem hc11042609 : (K28Cubic.c1 : ZMod 1042609) ≠ 0 := by decide
theorem hpExp1042609 : ¬ 1042609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042619 : Nat.Prime 1042619 := by norm_num
theorem hc11042619 : (K28Cubic.c1 : ZMod 1042619) ≠ 0 := by decide
theorem hpExp1042619 : ¬ 1042619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042631 : Nat.Prime 1042631 := by norm_num
theorem hc11042631 : (K28Cubic.c1 : ZMod 1042631) ≠ 0 := by decide
theorem hpExp1042631 : ¬ 1042631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042633 : Nat.Prime 1042633 := by norm_num
theorem hc11042633 : (K28Cubic.c1 : ZMod 1042633) ≠ 0 := by decide
theorem hpExp1042633 : ¬ 1042633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042681 : Nat.Prime 1042681 := by norm_num
theorem hc11042681 : (K28Cubic.c1 : ZMod 1042681) ≠ 0 := by decide
theorem hpExp1042681 : ¬ 1042681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042687 : Nat.Prime 1042687 := by norm_num
theorem hc11042687 : (K28Cubic.c1 : ZMod 1042687) ≠ 0 := by decide
theorem hpExp1042687 : ¬ 1042687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042693 : Nat.Prime 1042693 := by norm_num
theorem hc11042693 : (K28Cubic.c1 : ZMod 1042693) ≠ 0 := by decide
theorem hpExp1042693 : ¬ 1042693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042703 : Nat.Prime 1042703 := by norm_num
theorem hc11042703 : (K28Cubic.c1 : ZMod 1042703) ≠ 0 := by decide
theorem hpExp1042703 : ¬ 1042703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042733 : Nat.Prime 1042733 := by norm_num
theorem hc11042733 : (K28Cubic.c1 : ZMod 1042733) ≠ 0 := by decide
theorem hpExp1042733 : ¬ 1042733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042781 : Nat.Prime 1042781 := by norm_num
theorem hc11042781 : (K28Cubic.c1 : ZMod 1042781) ≠ 0 := by decide
theorem hpExp1042781 : ¬ 1042781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042819 : Nat.Prime 1042819 := by norm_num
theorem hc11042819 : (K28Cubic.c1 : ZMod 1042819) ≠ 0 := by decide
theorem hpExp1042819 : ¬ 1042819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042829 : Nat.Prime 1042829 := by norm_num
theorem hc11042829 : (K28Cubic.c1 : ZMod 1042829) ≠ 0 := by decide
theorem hpExp1042829 : ¬ 1042829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042837 : Nat.Prime 1042837 := by norm_num
theorem hc11042837 : (K28Cubic.c1 : ZMod 1042837) ≠ 0 := by decide
theorem hpExp1042837 : ¬ 1042837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042849 : Nat.Prime 1042849 := by norm_num
theorem hc11042849 : (K28Cubic.c1 : ZMod 1042849) ≠ 0 := by decide
theorem hpExp1042849 : ¬ 1042849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042897 : Nat.Prime 1042897 := by norm_num
theorem hc11042897 : (K28Cubic.c1 : ZMod 1042897) ≠ 0 := by decide
theorem hpExp1042897 : ¬ 1042897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042903 : Nat.Prime 1042903 := by norm_num
theorem hc11042903 : (K28Cubic.c1 : ZMod 1042903) ≠ 0 := by decide
theorem hpExp1042903 : ¬ 1042903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1042949 : Nat.Prime 1042949 := by norm_num
theorem hc11042949 : (K28Cubic.c1 : ZMod 1042949) ≠ 0 := by decide
theorem hpExp1042949 : ¬ 1042949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1042949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043047 : Nat.Prime 1043047 := by norm_num
theorem hc11043047 : (K28Cubic.c1 : ZMod 1043047) ≠ 0 := by decide
theorem hpExp1043047 : ¬ 1043047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043083 : Nat.Prime 1043083 := by norm_num
theorem hc11043083 : (K28Cubic.c1 : ZMod 1043083) ≠ 0 := by decide
theorem hpExp1043083 : ¬ 1043083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043089 : Nat.Prime 1043089 := by norm_num
theorem hc11043089 : (K28Cubic.c1 : ZMod 1043089) ≠ 0 := by decide
theorem hpExp1043089 : ¬ 1043089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043117 : Nat.Prime 1043117 := by norm_num
theorem hc11043117 : (K28Cubic.c1 : ZMod 1043117) ≠ 0 := by decide
theorem hpExp1043117 : ¬ 1043117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043131 : Nat.Prime 1043131 := by norm_num
theorem hc11043131 : (K28Cubic.c1 : ZMod 1043131) ≠ 0 := by decide
theorem hpExp1043131 : ¬ 1043131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043167 : Nat.Prime 1043167 := by norm_num
theorem hc11043167 : (K28Cubic.c1 : ZMod 1043167) ≠ 0 := by decide
theorem hpExp1043167 : ¬ 1043167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043173 : Nat.Prime 1043173 := by norm_num
theorem hc11043173 : (K28Cubic.c1 : ZMod 1043173) ≠ 0 := by decide
theorem hpExp1043173 : ¬ 1043173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043177 : Nat.Prime 1043177 := by norm_num
theorem hc11043177 : (K28Cubic.c1 : ZMod 1043177) ≠ 0 := by decide
theorem hpExp1043177 : ¬ 1043177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043191 : Nat.Prime 1043191 := by norm_num
theorem hc11043191 : (K28Cubic.c1 : ZMod 1043191) ≠ 0 := by decide
theorem hpExp1043191 : ¬ 1043191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043201 : Nat.Prime 1043201 := by norm_num
theorem hc11043201 : (K28Cubic.c1 : ZMod 1043201) ≠ 0 := by decide
theorem hpExp1043201 : ¬ 1043201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043209 : Nat.Prime 1043209 := by norm_num
theorem hc11043209 : (K28Cubic.c1 : ZMod 1043209) ≠ 0 := by decide
theorem hpExp1043209 : ¬ 1043209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043213 : Nat.Prime 1043213 := by norm_num
theorem hc11043213 : (K28Cubic.c1 : ZMod 1043213) ≠ 0 := by decide
theorem hpExp1043213 : ¬ 1043213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043221 : Nat.Prime 1043221 := by norm_num
theorem hc11043221 : (K28Cubic.c1 : ZMod 1043221) ≠ 0 := by decide
theorem hpExp1043221 : ¬ 1043221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043279 : Nat.Prime 1043279 := by norm_num
theorem hc11043279 : (K28Cubic.c1 : ZMod 1043279) ≠ 0 := by decide
theorem hpExp1043279 : ¬ 1043279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043291 : Nat.Prime 1043291 := by norm_num
theorem hc11043291 : (K28Cubic.c1 : ZMod 1043291) ≠ 0 := by decide
theorem hpExp1043291 : ¬ 1043291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043293 : Nat.Prime 1043293 := by norm_num
theorem hc11043293 : (K28Cubic.c1 : ZMod 1043293) ≠ 0 := by decide
theorem hpExp1043293 : ¬ 1043293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043299 : Nat.Prime 1043299 := by norm_num
theorem hc11043299 : (K28Cubic.c1 : ZMod 1043299) ≠ 0 := by decide
theorem hpExp1043299 : ¬ 1043299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043311 : Nat.Prime 1043311 := by norm_num
theorem hc11043311 : (K28Cubic.c1 : ZMod 1043311) ≠ 0 := by decide
theorem hpExp1043311 : ¬ 1043311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043323 : Nat.Prime 1043323 := by norm_num
theorem hc11043323 : (K28Cubic.c1 : ZMod 1043323) ≠ 0 := by decide
theorem hpExp1043323 : ¬ 1043323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043351 : Nat.Prime 1043351 := by norm_num
theorem hc11043351 : (K28Cubic.c1 : ZMod 1043351) ≠ 0 := by decide
theorem hpExp1043351 : ¬ 1043351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043369 : Nat.Prime 1043369 := by norm_num
theorem hc11043369 : (K28Cubic.c1 : ZMod 1043369) ≠ 0 := by decide
theorem hpExp1043369 : ¬ 1043369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043377 : Nat.Prime 1043377 := by norm_num
theorem hc11043377 : (K28Cubic.c1 : ZMod 1043377) ≠ 0 := by decide
theorem hpExp1043377 : ¬ 1043377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043401 : Nat.Prime 1043401 := by norm_num
theorem hc11043401 : (K28Cubic.c1 : ZMod 1043401) ≠ 0 := by decide
theorem hpExp1043401 : ¬ 1043401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043467 : Nat.Prime 1043467 := by norm_num
theorem hc11043467 : (K28Cubic.c1 : ZMod 1043467) ≠ 0 := by decide
theorem hpExp1043467 : ¬ 1043467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043479 : Nat.Prime 1043479 := by norm_num
theorem hc11043479 : (K28Cubic.c1 : ZMod 1043479) ≠ 0 := by decide
theorem hpExp1043479 : ¬ 1043479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043521 : Nat.Prime 1043521 := by norm_num
theorem hc11043521 : (K28Cubic.c1 : ZMod 1043521) ≠ 0 := by decide
theorem hpExp1043521 : ¬ 1043521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043543 : Nat.Prime 1043543 := by norm_num
theorem hc11043543 : (K28Cubic.c1 : ZMod 1043543) ≠ 0 := by decide
theorem hpExp1043543 : ¬ 1043543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043587 : Nat.Prime 1043587 := by norm_num
theorem hc11043587 : (K28Cubic.c1 : ZMod 1043587) ≠ 0 := by decide
theorem hpExp1043587 : ¬ 1043587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043591 : Nat.Prime 1043591 := by norm_num
theorem hc11043591 : (K28Cubic.c1 : ZMod 1043591) ≠ 0 := by decide
theorem hpExp1043591 : ¬ 1043591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043593 : Nat.Prime 1043593 := by norm_num
theorem hc11043593 : (K28Cubic.c1 : ZMod 1043593) ≠ 0 := by decide
theorem hpExp1043593 : ¬ 1043593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043597 : Nat.Prime 1043597 := by norm_num
theorem hc11043597 : (K28Cubic.c1 : ZMod 1043597) ≠ 0 := by decide
theorem hpExp1043597 : ¬ 1043597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043617 : Nat.Prime 1043617 := by norm_num
theorem hc11043617 : (K28Cubic.c1 : ZMod 1043617) ≠ 0 := by decide
theorem hpExp1043617 : ¬ 1043617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043657 : Nat.Prime 1043657 := by norm_num
theorem hc11043657 : (K28Cubic.c1 : ZMod 1043657) ≠ 0 := by decide
theorem hpExp1043657 : ¬ 1043657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043663 : Nat.Prime 1043663 := by norm_num
theorem hc11043663 : (K28Cubic.c1 : ZMod 1043663) ≠ 0 := by decide
theorem hpExp1043663 : ¬ 1043663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043683 : Nat.Prime 1043683 := by norm_num
theorem hc11043683 : (K28Cubic.c1 : ZMod 1043683) ≠ 0 := by decide
theorem hpExp1043683 : ¬ 1043683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043701 : Nat.Prime 1043701 := by norm_num
theorem hc11043701 : (K28Cubic.c1 : ZMod 1043701) ≠ 0 := by decide
theorem hpExp1043701 : ¬ 1043701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043723 : Nat.Prime 1043723 := by norm_num
theorem hc11043723 : (K28Cubic.c1 : ZMod 1043723) ≠ 0 := by decide
theorem hpExp1043723 : ¬ 1043723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043747 : Nat.Prime 1043747 := by norm_num
theorem hc11043747 : (K28Cubic.c1 : ZMod 1043747) ≠ 0 := by decide
theorem hpExp1043747 : ¬ 1043747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043759 : Nat.Prime 1043759 := by norm_num
theorem hc11043759 : (K28Cubic.c1 : ZMod 1043759) ≠ 0 := by decide
theorem hpExp1043759 : ¬ 1043759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043761 : Nat.Prime 1043761 := by norm_num
theorem hc11043761 : (K28Cubic.c1 : ZMod 1043761) ≠ 0 := by decide
theorem hpExp1043761 : ¬ 1043761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043767 : Nat.Prime 1043767 := by norm_num
theorem hc11043767 : (K28Cubic.c1 : ZMod 1043767) ≠ 0 := by decide
theorem hpExp1043767 : ¬ 1043767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043773 : Nat.Prime 1043773 := by norm_num
theorem hc11043773 : (K28Cubic.c1 : ZMod 1043773) ≠ 0 := by decide
theorem hpExp1043773 : ¬ 1043773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043831 : Nat.Prime 1043831 := by norm_num
theorem hc11043831 : (K28Cubic.c1 : ZMod 1043831) ≠ 0 := by decide
theorem hpExp1043831 : ¬ 1043831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043839 : Nat.Prime 1043839 := by norm_num
theorem hc11043839 : (K28Cubic.c1 : ZMod 1043839) ≠ 0 := by decide
theorem hpExp1043839 : ¬ 1043839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043843 : Nat.Prime 1043843 := by norm_num
theorem hc11043843 : (K28Cubic.c1 : ZMod 1043843) ≠ 0 := by decide
theorem hpExp1043843 : ¬ 1043843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043849 : Nat.Prime 1043849 := by norm_num
theorem hc11043849 : (K28Cubic.c1 : ZMod 1043849) ≠ 0 := by decide
theorem hpExp1043849 : ¬ 1043849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043869 : Nat.Prime 1043869 := by norm_num
theorem hc11043869 : (K28Cubic.c1 : ZMod 1043869) ≠ 0 := by decide
theorem hpExp1043869 : ¬ 1043869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043897 : Nat.Prime 1043897 := by norm_num
theorem hc11043897 : (K28Cubic.c1 : ZMod 1043897) ≠ 0 := by decide
theorem hpExp1043897 : ¬ 1043897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043899 : Nat.Prime 1043899 := by norm_num
theorem hc11043899 : (K28Cubic.c1 : ZMod 1043899) ≠ 0 := by decide
theorem hpExp1043899 : ¬ 1043899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043921 : Nat.Prime 1043921 := by norm_num
theorem hc11043921 : (K28Cubic.c1 : ZMod 1043921) ≠ 0 := by decide
theorem hpExp1043921 : ¬ 1043921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043923 : Nat.Prime 1043923 := by norm_num
theorem hc11043923 : (K28Cubic.c1 : ZMod 1043923) ≠ 0 := by decide
theorem hpExp1043923 : ¬ 1043923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1043969 : Nat.Prime 1043969 := by norm_num
theorem hc11043969 : (K28Cubic.c1 : ZMod 1043969) ≠ 0 := by decide
theorem hpExp1043969 : ¬ 1043969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1043969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044041 : Nat.Prime 1044041 := by norm_num
theorem hc11044041 : (K28Cubic.c1 : ZMod 1044041) ≠ 0 := by decide
theorem hpExp1044041 : ¬ 1044041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044053 : Nat.Prime 1044053 := by norm_num
theorem hc11044053 : (K28Cubic.c1 : ZMod 1044053) ≠ 0 := by decide
theorem hpExp1044053 : ¬ 1044053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044079 : Nat.Prime 1044079 := by norm_num
theorem hc11044079 : (K28Cubic.c1 : ZMod 1044079) ≠ 0 := by decide
theorem hpExp1044079 : ¬ 1044079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044133 : Nat.Prime 1044133 := by norm_num
theorem hc11044133 : (K28Cubic.c1 : ZMod 1044133) ≠ 0 := by decide
theorem hpExp1044133 : ¬ 1044133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044149 : Nat.Prime 1044149 := by norm_num
theorem hc11044149 : (K28Cubic.c1 : ZMod 1044149) ≠ 0 := by decide
theorem hpExp1044149 : ¬ 1044149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044161 : Nat.Prime 1044161 := by norm_num
theorem hc11044161 : (K28Cubic.c1 : ZMod 1044161) ≠ 0 := by decide
theorem hpExp1044161 : ¬ 1044161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044167 : Nat.Prime 1044167 := by norm_num
theorem hc11044167 : (K28Cubic.c1 : ZMod 1044167) ≠ 0 := by decide
theorem hpExp1044167 : ¬ 1044167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044179 : Nat.Prime 1044179 := by norm_num
theorem hc11044179 : (K28Cubic.c1 : ZMod 1044179) ≠ 0 := by decide
theorem hpExp1044179 : ¬ 1044179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044187 : Nat.Prime 1044187 := by norm_num
theorem hc11044187 : (K28Cubic.c1 : ZMod 1044187) ≠ 0 := by decide
theorem hpExp1044187 : ¬ 1044187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044193 : Nat.Prime 1044193 := by norm_num
theorem hc11044193 : (K28Cubic.c1 : ZMod 1044193) ≠ 0 := by decide
theorem hpExp1044193 : ¬ 1044193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044209 : Nat.Prime 1044209 := by norm_num
theorem hc11044209 : (K28Cubic.c1 : ZMod 1044209) ≠ 0 := by decide
theorem hpExp1044209 : ¬ 1044209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044217 : Nat.Prime 1044217 := by norm_num
theorem hc11044217 : (K28Cubic.c1 : ZMod 1044217) ≠ 0 := by decide
theorem hpExp1044217 : ¬ 1044217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044227 : Nat.Prime 1044227 := by norm_num
theorem hc11044227 : (K28Cubic.c1 : ZMod 1044227) ≠ 0 := by decide
theorem hpExp1044227 : ¬ 1044227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044247 : Nat.Prime 1044247 := by norm_num
theorem hc11044247 : (K28Cubic.c1 : ZMod 1044247) ≠ 0 := by decide
theorem hpExp1044247 : ¬ 1044247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044257 : Nat.Prime 1044257 := by norm_num
theorem hc11044257 : (K28Cubic.c1 : ZMod 1044257) ≠ 0 := by decide
theorem hpExp1044257 : ¬ 1044257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044271 : Nat.Prime 1044271 := by norm_num
theorem hc11044271 : (K28Cubic.c1 : ZMod 1044271) ≠ 0 := by decide
theorem hpExp1044271 : ¬ 1044271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044283 : Nat.Prime 1044283 := by norm_num
theorem hc11044283 : (K28Cubic.c1 : ZMod 1044283) ≠ 0 := by decide
theorem hpExp1044283 : ¬ 1044283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044289 : Nat.Prime 1044289 := by norm_num
theorem hc11044289 : (K28Cubic.c1 : ZMod 1044289) ≠ 0 := by decide
theorem hpExp1044289 : ¬ 1044289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044299 : Nat.Prime 1044299 := by norm_num
theorem hc11044299 : (K28Cubic.c1 : ZMod 1044299) ≠ 0 := by decide
theorem hpExp1044299 : ¬ 1044299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044343 : Nat.Prime 1044343 := by norm_num
theorem hc11044343 : (K28Cubic.c1 : ZMod 1044343) ≠ 0 := by decide
theorem hpExp1044343 : ¬ 1044343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044347 : Nat.Prime 1044347 := by norm_num
theorem hc11044347 : (K28Cubic.c1 : ZMod 1044347) ≠ 0 := by decide
theorem hpExp1044347 : ¬ 1044347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044371 : Nat.Prime 1044371 := by norm_num
theorem hc11044371 : (K28Cubic.c1 : ZMod 1044371) ≠ 0 := by decide
theorem hpExp1044371 : ¬ 1044371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044383 : Nat.Prime 1044383 := by norm_num
theorem hc11044383 : (K28Cubic.c1 : ZMod 1044383) ≠ 0 := by decide
theorem hpExp1044383 : ¬ 1044383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044391 : Nat.Prime 1044391 := by norm_num
theorem hc11044391 : (K28Cubic.c1 : ZMod 1044391) ≠ 0 := by decide
theorem hpExp1044391 : ¬ 1044391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044443 : Nat.Prime 1044443 := by norm_num
theorem hc11044443 : (K28Cubic.c1 : ZMod 1044443) ≠ 0 := by decide
theorem hpExp1044443 : ¬ 1044443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044451 : Nat.Prime 1044451 := by norm_num
theorem hc11044451 : (K28Cubic.c1 : ZMod 1044451) ≠ 0 := by decide
theorem hpExp1044451 : ¬ 1044451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044457 : Nat.Prime 1044457 := by norm_num
theorem hc11044457 : (K28Cubic.c1 : ZMod 1044457) ≠ 0 := by decide
theorem hpExp1044457 : ¬ 1044457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044509 : Nat.Prime 1044509 := by norm_num
theorem hc11044509 : (K28Cubic.c1 : ZMod 1044509) ≠ 0 := by decide
theorem hpExp1044509 : ¬ 1044509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044517 : Nat.Prime 1044517 := by norm_num
theorem hc11044517 : (K28Cubic.c1 : ZMod 1044517) ≠ 0 := by decide
theorem hpExp1044517 : ¬ 1044517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044529 : Nat.Prime 1044529 := by norm_num
theorem hc11044529 : (K28Cubic.c1 : ZMod 1044529) ≠ 0 := by decide
theorem hpExp1044529 : ¬ 1044529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044559 : Nat.Prime 1044559 := by norm_num
theorem hc11044559 : (K28Cubic.c1 : ZMod 1044559) ≠ 0 := by decide
theorem hpExp1044559 : ¬ 1044559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044587 : Nat.Prime 1044587 := by norm_num
theorem hc11044587 : (K28Cubic.c1 : ZMod 1044587) ≠ 0 := by decide
theorem hpExp1044587 : ¬ 1044587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044619 : Nat.Prime 1044619 := by norm_num
theorem hc11044619 : (K28Cubic.c1 : ZMod 1044619) ≠ 0 := by decide
theorem hpExp1044619 : ¬ 1044619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044629 : Nat.Prime 1044629 := by norm_num
theorem hc11044629 : (K28Cubic.c1 : ZMod 1044629) ≠ 0 := by decide
theorem hpExp1044629 : ¬ 1044629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044653 : Nat.Prime 1044653 := by norm_num
theorem hc11044653 : (K28Cubic.c1 : ZMod 1044653) ≠ 0 := by decide
theorem hpExp1044653 : ¬ 1044653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044689 : Nat.Prime 1044689 := by norm_num
theorem hc11044689 : (K28Cubic.c1 : ZMod 1044689) ≠ 0 := by decide
theorem hpExp1044689 : ¬ 1044689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044697 : Nat.Prime 1044697 := by norm_num
theorem hc11044697 : (K28Cubic.c1 : ZMod 1044697) ≠ 0 := by decide
theorem hpExp1044697 : ¬ 1044697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044733 : Nat.Prime 1044733 := by norm_num
theorem hc11044733 : (K28Cubic.c1 : ZMod 1044733) ≠ 0 := by decide
theorem hpExp1044733 : ¬ 1044733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044737 : Nat.Prime 1044737 := by norm_num
theorem hc11044737 : (K28Cubic.c1 : ZMod 1044737) ≠ 0 := by decide
theorem hpExp1044737 : ¬ 1044737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1044739 : Nat.Prime 1044739 := by norm_num
theorem hc11044739 : (K28Cubic.c1 : ZMod 1044739) ≠ 0 := by decide
theorem hpExp1044739 : ¬ 1044739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1044739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block81408

/-- Raw-root certificates 81408 through 81663; original columns are stored explicitly. -/
def cert81408 : Fin 256 → RootCert := ![
  { original := ⟨81425, by norm_num⟩, p := 1041329, hp := Block81408.hp1041329, r := 41747, t := 81761, hrt := by decide, hc1 := Block81408.hc11041329, hpExp := Block81408.hpExp1041329, ht := by decide },
  { original := ⟨81426, by norm_num⟩, p := 1041373, hp := Block81408.hp1041373, r := 46896, t := 930035, hrt := by decide, hc1 := Block81408.hc11041373, hpExp := Block81408.hpExp1041373, ht := by decide },
  { original := ⟨81427, by norm_num⟩, p := 1041373, hp := Block81408.hp1041373, r := 448834, t := 695816, hrt := by decide, hc1 := Block81408.hc11041373, hpExp := Block81408.hpExp1041373, ht := by decide },
  { original := ⟨81428, by norm_num⟩, p := 1041373, hp := Block81408.hp1041373, r := 832213, t := 456895, hrt := by decide, hc1 := Block81408.hc11041373, hpExp := Block81408.hpExp1041373, ht := by decide },
  { original := ⟨81429, by norm_num⟩, p := 1041449, hp := Block81408.hp1041449, r := 78284, t := 455332, hrt := by decide, hc1 := Block81408.hc11041449, hpExp := Block81408.hpExp1041449, ht := by decide },
  { original := ⟨81430, by norm_num⟩, p := 1041449, hp := Block81408.hp1041449, r := 712295, t := 154633, hrt := by decide, hc1 := Block81408.hc11041449, hpExp := Block81408.hpExp1041449, ht := by decide },
  { original := ⟨81431, by norm_num⟩, p := 1041449, hp := Block81408.hp1041449, r := 976403, t := 431484, hrt := by decide, hc1 := Block81408.hc11041449, hpExp := Block81408.hpExp1041449, ht := by decide },
  { original := ⟨81432, by norm_num⟩, p := 1041461, hp := Block81408.hp1041461, r := 149956, t := 41134, hrt := by decide, hc1 := Block81408.hc11041461, hpExp := Block81408.hpExp1041461, ht := by decide },
  { original := ⟨81433, by norm_num⟩, p := 1041461, hp := Block81408.hp1041461, r := 186950, t := 749008, hrt := by decide, hc1 := Block81408.hc11041461, hpExp := Block81408.hpExp1041461, ht := by decide },
  { original := ⟨81434, by norm_num⟩, p := 1041461, hp := Block81408.hp1041461, r := 514035, t := 251319, hrt := by decide, hc1 := Block81408.hc11041461, hpExp := Block81408.hpExp1041461, ht := by decide },
  { original := ⟨81435, by norm_num⟩, p := 1041497, hp := Block81408.hp1041497, r := 340929, t := 737762, hrt := by decide, hc1 := Block81408.hc11041497, hpExp := Block81408.hpExp1041497, ht := by decide },
  { original := ⟨81436, by norm_num⟩, p := 1041511, hp := Block81408.hp1041511, r := 554750, t := 431350, hrt := by decide, hc1 := Block81408.hc11041511, hpExp := Block81408.hpExp1041511, ht := by decide },
  { original := ⟨81437, by norm_num⟩, p := 1041511, hp := Block81408.hp1041511, r := 879258, t := 135380, hrt := by decide, hc1 := Block81408.hc11041511, hpExp := Block81408.hpExp1041511, ht := by decide },
  { original := ⟨81438, by norm_num⟩, p := 1041511, hp := Block81408.hp1041511, r := 913777, t := 474781, hrt := by decide, hc1 := Block81408.hc11041511, hpExp := Block81408.hpExp1041511, ht := by decide },
  { original := ⟨81439, by norm_num⟩, p := 1041517, hp := Block81408.hp1041517, r := 195823, t := 50951, hrt := by decide, hc1 := Block81408.hc11041517, hpExp := Block81408.hpExp1041517, ht := by decide },
  { original := ⟨81440, by norm_num⟩, p := 1041517, hp := Block81408.hp1041517, r := 532906, t := 594750, hrt := by decide, hc1 := Block81408.hc11041517, hpExp := Block81408.hpExp1041517, ht := by decide },
  { original := ⟨81441, by norm_num⟩, p := 1041517, hp := Block81408.hp1041517, r := 725441, t := 395816, hrt := by decide, hc1 := Block81408.hc11041517, hpExp := Block81408.hpExp1041517, ht := by decide },
  { original := ⟨81442, by norm_num⟩, p := 1041553, hp := Block81408.hp1041553, r := 966409, t := 192503, hrt := by decide, hc1 := Block81408.hc11041553, hpExp := Block81408.hpExp1041553, ht := by decide },
  { original := ⟨81443, by norm_num⟩, p := 1041559, hp := Block81408.hp1041559, r := 1024567, t := 352282, hrt := by decide, hc1 := Block81408.hc11041559, hpExp := Block81408.hpExp1041559, ht := by decide },
  { original := ⟨81444, by norm_num⟩, p := 1041571, hp := Block81408.hp1041571, r := 320245, t := 764556, hrt := by decide, hc1 := Block81408.hc11041571, hpExp := Block81408.hpExp1041571, ht := by decide },
  { original := ⟨81445, by norm_num⟩, p := 1041571, hp := Block81408.hp1041571, r := 697160, t := 921114, hrt := by decide, hc1 := Block81408.hc11041571, hpExp := Block81408.hpExp1041571, ht := by decide },
  { original := ⟨81446, by norm_num⟩, p := 1041571, hp := Block81408.hp1041571, r := 781538, t := 397472, hrt := by decide, hc1 := Block81408.hc11041571, hpExp := Block81408.hpExp1041571, ht := by decide },
  { original := ⟨81447, by norm_num⟩, p := 1041577, hp := Block81408.hp1041577, r := 122514, t := 798263, hrt := by decide, hc1 := Block81408.hc11041577, hpExp := Block81408.hpExp1041577, ht := by decide },
  { original := ⟨81448, by norm_num⟩, p := 1041583, hp := Block81408.hp1041583, r := 671766, t := 832658, hrt := by decide, hc1 := Block81408.hc11041583, hpExp := Block81408.hpExp1041583, ht := by decide },
  { original := ⟨81449, by norm_num⟩, p := 1041643, hp := Block81408.hp1041643, r := 992565, t := 1020835, hrt := by decide, hc1 := Block81408.hc11041643, hpExp := Block81408.hpExp1041643, ht := by decide },
  { original := ⟨81450, by norm_num⟩, p := 1041671, hp := Block81408.hp1041671, r := 48207, t := 171377, hrt := by decide, hc1 := Block81408.hc11041671, hpExp := Block81408.hpExp1041671, ht := by decide },
  { original := ⟨81451, by norm_num⟩, p := 1041671, hp := Block81408.hp1041671, r := 301762, t := 940214, hrt := by decide, hc1 := Block81408.hc11041671, hpExp := Block81408.hpExp1041671, ht := by decide },
  { original := ⟨81452, by norm_num⟩, p := 1041671, hp := Block81408.hp1041671, r := 528681, t := 971751, hrt := by decide, hc1 := Block81408.hc11041671, hpExp := Block81408.hpExp1041671, ht := by decide },
  { original := ⟨81453, by norm_num⟩, p := 1041673, hp := Block81408.hp1041673, r := 206130, t := 728041, hrt := by decide, hc1 := Block81408.hc11041673, hpExp := Block81408.hpExp1041673, ht := by decide },
  { original := ⟨81454, by norm_num⟩, p := 1041673, hp := Block81408.hp1041673, r := 732259, t := 857597, hrt := by decide, hc1 := Block81408.hc11041673, hpExp := Block81408.hpExp1041673, ht := by decide },
  { original := ⟨81455, by norm_num⟩, p := 1041673, hp := Block81408.hp1041673, r := 948190, t := 497708, hrt := by decide, hc1 := Block81408.hc11041673, hpExp := Block81408.hpExp1041673, ht := by decide },
  { original := ⟨81456, by norm_num⟩, p := 1041701, hp := Block81408.hp1041701, r := 186072, t := 972599, hrt := by decide, hc1 := Block81408.hc11041701, hpExp := Block81408.hpExp1041701, ht := by decide },
  { original := ⟨81457, by norm_num⟩, p := 1041701, hp := Block81408.hp1041701, r := 234888, t := 566489, hrt := by decide, hc1 := Block81408.hc11041701, hpExp := Block81408.hpExp1041701, ht := by decide },
  { original := ⟨81458, by norm_num⟩, p := 1041701, hp := Block81408.hp1041701, r := 471488, t := 544314, hrt := by decide, hc1 := Block81408.hc11041701, hpExp := Block81408.hpExp1041701, ht := by decide },
  { original := ⟨81459, by norm_num⟩, p := 1041737, hp := Block81408.hp1041737, r := 293965, t := 575502, hrt := by decide, hc1 := Block81408.hc11041737, hpExp := Block81408.hpExp1041737, ht := by decide },
  { original := ⟨81460, by norm_num⟩, p := 1041757, hp := Block81408.hp1041757, r := 329499, t := 325378, hrt := by decide, hc1 := Block81408.hc11041757, hpExp := Block81408.hpExp1041757, ht := by decide },
  { original := ⟨81461, by norm_num⟩, p := 1041793, hp := Block81408.hp1041793, r := 580622, t := 352926, hrt := by decide, hc1 := Block81408.hc11041793, hpExp := Block81408.hpExp1041793, ht := by decide },
  { original := ⟨81462, by norm_num⟩, p := 1041829, hp := Block81408.hp1041829, r := 457637, t := 344939, hrt := by decide, hc1 := Block81408.hc11041829, hpExp := Block81408.hpExp1041829, ht := by decide },
  { original := ⟨81463, by norm_num⟩, p := 1041841, hp := Block81408.hp1041841, r := 844936, t := 1000398, hrt := by decide, hc1 := Block81408.hc11041841, hpExp := Block81408.hpExp1041841, ht := by decide },
  { original := ⟨81464, by norm_num⟩, p := 1041853, hp := Block81408.hp1041853, r := 103980, t := 652838, hrt := by decide, hc1 := Block81408.hc11041853, hpExp := Block81408.hpExp1041853, ht := by decide },
  { original := ⟨81465, by norm_num⟩, p := 1041857, hp := Block81408.hp1041857, r := 233358, t := 748914, hrt := by decide, hc1 := Block81408.hc11041857, hpExp := Block81408.hpExp1041857, ht := by decide },
  { original := ⟨81466, by norm_num⟩, p := 1041857, hp := Block81408.hp1041857, r := 793518, t := 620194, hrt := by decide, hc1 := Block81408.hc11041857, hpExp := Block81408.hpExp1041857, ht := by decide },
  { original := ⟨81467, by norm_num⟩, p := 1041857, hp := Block81408.hp1041857, r := 821676, t := 714606, hrt := by decide, hc1 := Block81408.hc11041857, hpExp := Block81408.hpExp1041857, ht := by decide },
  { original := ⟨81468, by norm_num⟩, p := 1041863, hp := Block81408.hp1041863, r := 169770, t := 572043, hrt := by decide, hc1 := Block81408.hc11041863, hpExp := Block81408.hpExp1041863, ht := by decide },
  { original := ⟨81469, by norm_num⟩, p := 1041869, hp := Block81408.hp1041869, r := 14934, t := 71808, hrt := by decide, hc1 := Block81408.hc11041869, hpExp := Block81408.hpExp1041869, ht := by decide },
  { original := ⟨81470, by norm_num⟩, p := 1041869, hp := Block81408.hp1041869, r := 105954, t := 422051, hrt := by decide, hc1 := Block81408.hc11041869, hpExp := Block81408.hpExp1041869, ht := by decide },
  { original := ⟨81471, by norm_num⟩, p := 1041869, hp := Block81408.hp1041869, r := 869385, t := 548010, hrt := by decide, hc1 := Block81408.hc11041869, hpExp := Block81408.hpExp1041869, ht := by decide },
  { original := ⟨81472, by norm_num⟩, p := 1041889, hp := Block81408.hp1041889, r := 473391, t := 383401, hrt := by decide, hc1 := Block81408.hc11041889, hpExp := Block81408.hpExp1041889, ht := by decide },
  { original := ⟨81473, by norm_num⟩, p := 1041907, hp := Block81408.hp1041907, r := 175064, t := 265379, hrt := by decide, hc1 := Block81408.hc11041907, hpExp := Block81408.hpExp1041907, ht := by decide },
  { original := ⟨81474, by norm_num⟩, p := 1041907, hp := Block81408.hp1041907, r := 834708, t := 751857, hrt := by decide, hc1 := Block81408.hc11041907, hpExp := Block81408.hpExp1041907, ht := by decide },
  { original := ⟨81475, by norm_num⟩, p := 1041907, hp := Block81408.hp1041907, r := 955347, t := 24671, hrt := by decide, hc1 := Block81408.hc11041907, hpExp := Block81408.hpExp1041907, ht := by decide },
  { original := ⟨81476, by norm_num⟩, p := 1041949, hp := Block81408.hp1041949, r := 51839, t := 996620, hrt := by decide, hc1 := Block81408.hc11041949, hpExp := Block81408.hpExp1041949, ht := by decide },
  { original := ⟨81477, by norm_num⟩, p := 1041961, hp := Block81408.hp1041961, r := 830491, t := 582672, hrt := by decide, hc1 := Block81408.hc11041961, hpExp := Block81408.hpExp1041961, ht := by decide },
  { original := ⟨81478, by norm_num⟩, p := 1041991, hp := Block81408.hp1041991, r := 490883, t := 544273, hrt := by decide, hc1 := Block81408.hc11041991, hpExp := Block81408.hpExp1041991, ht := by decide },
  { original := ⟨81479, by norm_num⟩, p := 1042001, hp := Block81408.hp1042001, r := 321881, t := 784799, hrt := by decide, hc1 := Block81408.hc11042001, hpExp := Block81408.hpExp1042001, ht := by decide },
  { original := ⟨81480, by norm_num⟩, p := 1042021, hp := Block81408.hp1042021, r := 575910, t := 293414, hrt := by decide, hc1 := Block81408.hc11042021, hpExp := Block81408.hpExp1042021, ht := by decide },
  { original := ⟨81481, by norm_num⟩, p := 1042039, hp := Block81408.hp1042039, r := 535964, t := 904695, hrt := by decide, hc1 := Block81408.hc11042039, hpExp := Block81408.hpExp1042039, ht := by decide },
  { original := ⟨81482, by norm_num⟩, p := 1042039, hp := Block81408.hp1042039, r := 790297, t := 169921, hrt := by decide, hc1 := Block81408.hc11042039, hpExp := Block81408.hpExp1042039, ht := by decide },
  { original := ⟨81483, by norm_num⟩, p := 1042039, hp := Block81408.hp1042039, r := 974351, t := 1009462, hrt := by decide, hc1 := Block81408.hc11042039, hpExp := Block81408.hpExp1042039, ht := by decide },
  { original := ⟨81484, by norm_num⟩, p := 1042043, hp := Block81408.hp1042043, r := 81894, t := 350314, hrt := by decide, hc1 := Block81408.hc11042043, hpExp := Block81408.hpExp1042043, ht := by decide },
  { original := ⟨81485, by norm_num⟩, p := 1042043, hp := Block81408.hp1042043, r := 152433, t := 580193, hrt := by decide, hc1 := Block81408.hc11042043, hpExp := Block81408.hpExp1042043, ht := by decide },
  { original := ⟨81486, by norm_num⟩, p := 1042043, hp := Block81408.hp1042043, r := 639918, t := 111536, hrt := by decide, hc1 := Block81408.hc11042043, hpExp := Block81408.hpExp1042043, ht := by decide },
  { original := ⟨81487, by norm_num⟩, p := 1042091, hp := Block81408.hp1042091, r := 283860, t := 454266, hrt := by decide, hc1 := Block81408.hc11042091, hpExp := Block81408.hpExp1042091, ht := by decide },
  { original := ⟨81488, by norm_num⟩, p := 1042099, hp := Block81408.hp1042099, r := 767948, t := 867242, hrt := by decide, hc1 := Block81408.hc11042099, hpExp := Block81408.hpExp1042099, ht := by decide },
  { original := ⟨81489, by norm_num⟩, p := 1042103, hp := Block81408.hp1042103, r := 770029, t := 465613, hrt := by decide, hc1 := Block81408.hc11042103, hpExp := Block81408.hpExp1042103, ht := by decide },
  { original := ⟨81490, by norm_num⟩, p := 1042121, hp := Block81408.hp1042121, r := 535746, t := 792013, hrt := by decide, hc1 := Block81408.hc11042121, hpExp := Block81408.hpExp1042121, ht := by decide },
  { original := ⟨81491, by norm_num⟩, p := 1042133, hp := Block81408.hp1042133, r := 697547, t := 219403, hrt := by decide, hc1 := Block81408.hc11042133, hpExp := Block81408.hpExp1042133, ht := by decide },
  { original := ⟨81492, by norm_num⟩, p := 1042141, hp := Block81408.hp1042141, r := 1027669, t := 231432, hrt := by decide, hc1 := Block81408.hc11042141, hpExp := Block81408.hpExp1042141, ht := by decide },
  { original := ⟨81493, by norm_num⟩, p := 1042183, hp := Block81408.hp1042183, r := 322217, t := 776701, hrt := by decide, hc1 := Block81408.hc11042183, hpExp := Block81408.hpExp1042183, ht := by decide },
  { original := ⟨81494, by norm_num⟩, p := 1042187, hp := Block81408.hp1042187, r := 325246, t := 946315, hrt := by decide, hc1 := Block81408.hc11042187, hpExp := Block81408.hpExp1042187, ht := by decide },
  { original := ⟨81495, by norm_num⟩, p := 1042187, hp := Block81408.hp1042187, r := 381350, t := 505299, hrt := by decide, hc1 := Block81408.hc11042187, hpExp := Block81408.hpExp1042187, ht := by decide },
  { original := ⟨81496, by norm_num⟩, p := 1042187, hp := Block81408.hp1042187, r := 816232, t := 632760, hrt := by decide, hc1 := Block81408.hc11042187, hpExp := Block81408.hpExp1042187, ht := by decide },
  { original := ⟨81497, by norm_num⟩, p := 1042193, hp := Block81408.hp1042193, r := 822711, t := 350716, hrt := by decide, hc1 := Block81408.hc11042193, hpExp := Block81408.hpExp1042193, ht := by decide },
  { original := ⟨81498, by norm_num⟩, p := 1042193, hp := Block81408.hp1042193, r := 903477, t := 542044, hrt := by decide, hc1 := Block81408.hc11042193, hpExp := Block81408.hpExp1042193, ht := by decide },
  { original := ⟨81499, by norm_num⟩, p := 1042193, hp := Block81408.hp1042193, r := 1037347, t := 149433, hrt := by decide, hc1 := Block81408.hc11042193, hpExp := Block81408.hpExp1042193, ht := by decide },
  { original := ⟨81500, by norm_num⟩, p := 1042241, hp := Block81408.hp1042241, r := 225324, t := 476830, hrt := by decide, hc1 := Block81408.hc11042241, hpExp := Block81408.hpExp1042241, ht := by decide },
  { original := ⟨81501, by norm_num⟩, p := 1042243, hp := Block81408.hp1042243, r := 137027, t := 744869, hrt := by decide, hc1 := Block81408.hc11042243, hpExp := Block81408.hpExp1042243, ht := by decide },
  { original := ⟨81502, by norm_num⟩, p := 1042243, hp := Block81408.hp1042243, r := 455646, t := 827823, hrt := by decide, hc1 := Block81408.hc11042243, hpExp := Block81408.hpExp1042243, ht := by decide },
  { original := ⟨81503, by norm_num⟩, p := 1042243, hp := Block81408.hp1042243, r := 558236, t := 511794, hrt := by decide, hc1 := Block81408.hc11042243, hpExp := Block81408.hpExp1042243, ht := by decide },
  { original := ⟨81504, by norm_num⟩, p := 1042259, hp := Block81408.hp1042259, r := 779522, t := 63326, hrt := by decide, hc1 := Block81408.hc11042259, hpExp := Block81408.hpExp1042259, ht := by decide },
  { original := ⟨81505, by norm_num⟩, p := 1042267, hp := Block81408.hp1042267, r := 271560, t := 301389, hrt := by decide, hc1 := Block81408.hc11042267, hpExp := Block81408.hpExp1042267, ht := by decide },
  { original := ⟨81506, by norm_num⟩, p := 1042271, hp := Block81408.hp1042271, r := 519143, t := 28923, hrt := by decide, hc1 := Block81408.hc11042271, hpExp := Block81408.hpExp1042271, ht := by decide },
  { original := ⟨81507, by norm_num⟩, p := 1042273, hp := Block81408.hp1042273, r := 698761, t := 476319, hrt := by decide, hc1 := Block81408.hc11042273, hpExp := Block81408.hpExp1042273, ht := by decide },
  { original := ⟨81508, by norm_num⟩, p := 1042333, hp := Block81408.hp1042333, r := 94541, t := 36903, hrt := by decide, hc1 := Block81408.hc11042333, hpExp := Block81408.hpExp1042333, ht := by decide },
  { original := ⟨81509, by norm_num⟩, p := 1042357, hp := Block81408.hp1042357, r := 703194, t := 543798, hrt := by decide, hc1 := Block81408.hc11042357, hpExp := Block81408.hpExp1042357, ht := by decide },
  { original := ⟨81510, by norm_num⟩, p := 1042373, hp := Block81408.hp1042373, r := 124343, t := 893494, hrt := by decide, hc1 := Block81408.hc11042373, hpExp := Block81408.hpExp1042373, ht := by decide },
  { original := ⟨81511, by norm_num⟩, p := 1042373, hp := Block81408.hp1042373, r := 202062, t := 724743, hrt := by decide, hc1 := Block81408.hc11042373, hpExp := Block81408.hpExp1042373, ht := by decide },
  { original := ⟨81512, by norm_num⟩, p := 1042373, hp := Block81408.hp1042373, r := 496864, t := 466509, hrt := by decide, hc1 := Block81408.hc11042373, hpExp := Block81408.hpExp1042373, ht := by decide },
  { original := ⟨81513, by norm_num⟩, p := 1042381, hp := Block81408.hp1042381, r := 137044, t := 693654, hrt := by decide, hc1 := Block81408.hc11042381, hpExp := Block81408.hpExp1042381, ht := by decide },
  { original := ⟨81514, by norm_num⟩, p := 1042399, hp := Block81408.hp1042399, r := 85422, t := 259826, hrt := by decide, hc1 := Block81408.hc11042399, hpExp := Block81408.hpExp1042399, ht := by decide },
  { original := ⟨81515, by norm_num⟩, p := 1042399, hp := Block81408.hp1042399, r := 310724, t := 851062, hrt := by decide, hc1 := Block81408.hc11042399, hpExp := Block81408.hpExp1042399, ht := by decide },
  { original := ⟨81516, by norm_num⟩, p := 1042399, hp := Block81408.hp1042399, r := 925949, t := 973910, hrt := by decide, hc1 := Block81408.hc11042399, hpExp := Block81408.hpExp1042399, ht := by decide },
  { original := ⟨81517, by norm_num⟩, p := 1042427, hp := Block81408.hp1042427, r := 301484, t := 1025968, hrt := by decide, hc1 := Block81408.hc11042427, hpExp := Block81408.hpExp1042427, ht := by decide },
  { original := ⟨81518, by norm_num⟩, p := 1042451, hp := Block81408.hp1042451, r := 509688, t := 24609, hrt := by decide, hc1 := Block81408.hc11042451, hpExp := Block81408.hpExp1042451, ht := by decide },
  { original := ⟨81519, by norm_num⟩, p := 1042469, hp := Block81408.hp1042469, r := 965511, t := 359350, hrt := by decide, hc1 := Block81408.hc11042469, hpExp := Block81408.hpExp1042469, ht := by decide },
  { original := ⟨81520, by norm_num⟩, p := 1042487, hp := Block81408.hp1042487, r := 813689, t := 329261, hrt := by decide, hc1 := Block81408.hc11042487, hpExp := Block81408.hpExp1042487, ht := by decide },
  { original := ⟨81521, by norm_num⟩, p := 1042523, hp := Block81408.hp1042523, r := 261391, t := 802000, hrt := by decide, hc1 := Block81408.hc11042523, hpExp := Block81408.hpExp1042523, ht := by decide },
  { original := ⟨81522, by norm_num⟩, p := 1042529, hp := Block81408.hp1042529, r := 588557, t := 4213, hrt := by decide, hc1 := Block81408.hc11042529, hpExp := Block81408.hpExp1042529, ht := by decide },
  { original := ⟨81523, by norm_num⟩, p := 1042577, hp := Block81408.hp1042577, r := 186946, t := 773440, hrt := by decide, hc1 := Block81408.hc11042577, hpExp := Block81408.hpExp1042577, ht := by decide },
  { original := ⟨81524, by norm_num⟩, p := 1042577, hp := Block81408.hp1042577, r := 365364, t := 394801, hrt := by decide, hc1 := Block81408.hc11042577, hpExp := Block81408.hpExp1042577, ht := by decide },
  { original := ⟨81525, by norm_num⟩, p := 1042577, hp := Block81408.hp1042577, r := 379820, t := 916913, hrt := by decide, hc1 := Block81408.hc11042577, hpExp := Block81408.hpExp1042577, ht := by decide },
  { original := ⟨81526, by norm_num⟩, p := 1042597, hp := Block81408.hp1042597, r := 234647, t := 493536, hrt := by decide, hc1 := Block81408.hc11042597, hpExp := Block81408.hpExp1042597, ht := by decide },
  { original := ⟨81527, by norm_num⟩, p := 1042597, hp := Block81408.hp1042597, r := 326001, t := 397903, hrt := by decide, hc1 := Block81408.hc11042597, hpExp := Block81408.hpExp1042597, ht := by decide },
  { original := ⟨81528, by norm_num⟩, p := 1042597, hp := Block81408.hp1042597, r := 970980, t := 151158, hrt := by decide, hc1 := Block81408.hc11042597, hpExp := Block81408.hpExp1042597, ht := by decide },
  { original := ⟨81529, by norm_num⟩, p := 1042607, hp := Block81408.hp1042607, r := 967132, t := 782431, hrt := by decide, hc1 := Block81408.hc11042607, hpExp := Block81408.hpExp1042607, ht := by decide },
  { original := ⟨81530, by norm_num⟩, p := 1042609, hp := Block81408.hp1042609, r := 173762, t := 977057, hrt := by decide, hc1 := Block81408.hc11042609, hpExp := Block81408.hpExp1042609, ht := by decide },
  { original := ⟨81531, by norm_num⟩, p := 1042619, hp := Block81408.hp1042619, r := 413963, t := 721949, hrt := by decide, hc1 := Block81408.hc11042619, hpExp := Block81408.hpExp1042619, ht := by decide },
  { original := ⟨81532, by norm_num⟩, p := 1042631, hp := Block81408.hp1042631, r := 856831, t := 607859, hrt := by decide, hc1 := Block81408.hc11042631, hpExp := Block81408.hpExp1042631, ht := by decide },
  { original := ⟨81533, by norm_num⟩, p := 1042633, hp := Block81408.hp1042633, r := 527894, t := 283448, hrt := by decide, hc1 := Block81408.hc11042633, hpExp := Block81408.hpExp1042633, ht := by decide },
  { original := ⟨81534, by norm_num⟩, p := 1042681, hp := Block81408.hp1042681, r := 153242, t := 598301, hrt := by decide, hc1 := Block81408.hc11042681, hpExp := Block81408.hpExp1042681, ht := by decide },
  { original := ⟨81535, by norm_num⟩, p := 1042687, hp := Block81408.hp1042687, r := 275862, t := 563670, hrt := by decide, hc1 := Block81408.hc11042687, hpExp := Block81408.hpExp1042687, ht := by decide },
  { original := ⟨81536, by norm_num⟩, p := 1042693, hp := Block81408.hp1042693, r := 531548, t := 100369, hrt := by decide, hc1 := Block81408.hc11042693, hpExp := Block81408.hpExp1042693, ht := by decide },
  { original := ⟨81537, by norm_num⟩, p := 1042703, hp := Block81408.hp1042703, r := 339960, t := 189570, hrt := by decide, hc1 := Block81408.hc11042703, hpExp := Block81408.hpExp1042703, ht := by decide },
  { original := ⟨81538, by norm_num⟩, p := 1042703, hp := Block81408.hp1042703, r := 904488, t := 777059, hrt := by decide, hc1 := Block81408.hc11042703, hpExp := Block81408.hpExp1042703, ht := by decide },
  { original := ⟨81539, by norm_num⟩, p := 1042703, hp := Block81408.hp1042703, r := 934300, t := 76074, hrt := by decide, hc1 := Block81408.hc11042703, hpExp := Block81408.hpExp1042703, ht := by decide },
  { original := ⟨81540, by norm_num⟩, p := 1042733, hp := Block81408.hp1042733, r := 729042, t := 762025, hrt := by decide, hc1 := Block81408.hc11042733, hpExp := Block81408.hpExp1042733, ht := by decide },
  { original := ⟨81541, by norm_num⟩, p := 1042781, hp := Block81408.hp1042781, r := 1013665, t := 699617, hrt := by decide, hc1 := Block81408.hc11042781, hpExp := Block81408.hpExp1042781, ht := by decide },
  { original := ⟨81542, by norm_num⟩, p := 1042819, hp := Block81408.hp1042819, r := 514212, t := 848514, hrt := by decide, hc1 := Block81408.hc11042819, hpExp := Block81408.hpExp1042819, ht := by decide },
  { original := ⟨81543, by norm_num⟩, p := 1042829, hp := Block81408.hp1042829, r := 992465, t := 675485, hrt := by decide, hc1 := Block81408.hc11042829, hpExp := Block81408.hpExp1042829, ht := by decide },
  { original := ⟨81544, by norm_num⟩, p := 1042837, hp := Block81408.hp1042837, r := 85029, t := 202560, hrt := by decide, hc1 := Block81408.hc11042837, hpExp := Block81408.hpExp1042837, ht := by decide },
  { original := ⟨81545, by norm_num⟩, p := 1042849, hp := Block81408.hp1042849, r := 276057, t := 730835, hrt := by decide, hc1 := Block81408.hc11042849, hpExp := Block81408.hpExp1042849, ht := by decide },
  { original := ⟨81546, by norm_num⟩, p := 1042897, hp := Block81408.hp1042897, r := 67166, t := 40033, hrt := by decide, hc1 := Block81408.hc11042897, hpExp := Block81408.hpExp1042897, ht := by decide },
  { original := ⟨81547, by norm_num⟩, p := 1042903, hp := Block81408.hp1042903, r := 20689, t := 147447, hrt := by decide, hc1 := Block81408.hc11042903, hpExp := Block81408.hpExp1042903, ht := by decide },
  { original := ⟨81548, by norm_num⟩, p := 1042949, hp := Block81408.hp1042949, r := 219984, t := 43056, hrt := by decide, hc1 := Block81408.hc11042949, hpExp := Block81408.hpExp1042949, ht := by decide },
  { original := ⟨81549, by norm_num⟩, p := 1043047, hp := Block81408.hp1043047, r := 354386, t := 523454, hrt := by decide, hc1 := Block81408.hc11043047, hpExp := Block81408.hpExp1043047, ht := by decide },
  { original := ⟨81550, by norm_num⟩, p := 1043083, hp := Block81408.hp1043083, r := 254388, t := 620778, hrt := by decide, hc1 := Block81408.hc11043083, hpExp := Block81408.hpExp1043083, ht := by decide },
  { original := ⟨81551, by norm_num⟩, p := 1043089, hp := Block81408.hp1043089, r := 888801, t := 556559, hrt := by decide, hc1 := Block81408.hc11043089, hpExp := Block81408.hpExp1043089, ht := by decide },
  { original := ⟨81552, by norm_num⟩, p := 1043117, hp := Block81408.hp1043117, r := 953203, t := 199817, hrt := by decide, hc1 := Block81408.hc11043117, hpExp := Block81408.hpExp1043117, ht := by decide },
  { original := ⟨81553, by norm_num⟩, p := 1043131, hp := Block81408.hp1043131, r := 894883, t := 90769, hrt := by decide, hc1 := Block81408.hc11043131, hpExp := Block81408.hpExp1043131, ht := by decide },
  { original := ⟨81554, by norm_num⟩, p := 1043167, hp := Block81408.hp1043167, r := 533419, t := 874816, hrt := by decide, hc1 := Block81408.hc11043167, hpExp := Block81408.hpExp1043167, ht := by decide },
  { original := ⟨81555, by norm_num⟩, p := 1043173, hp := Block81408.hp1043173, r := 113279, t := 774166, hrt := by decide, hc1 := Block81408.hc11043173, hpExp := Block81408.hpExp1043173, ht := by decide },
  { original := ⟨81556, by norm_num⟩, p := 1043177, hp := Block81408.hp1043177, r := 330499, t := 507207, hrt := by decide, hc1 := Block81408.hc11043177, hpExp := Block81408.hpExp1043177, ht := by decide },
  { original := ⟨81557, by norm_num⟩, p := 1043177, hp := Block81408.hp1043177, r := 359078, t := 779465, hrt := by decide, hc1 := Block81408.hc11043177, hpExp := Block81408.hpExp1043177, ht := by decide },
  { original := ⟨81558, by norm_num⟩, p := 1043177, hp := Block81408.hp1043177, r := 829070, t := 799682, hrt := by decide, hc1 := Block81408.hc11043177, hpExp := Block81408.hpExp1043177, ht := by decide },
  { original := ⟨81559, by norm_num⟩, p := 1043191, hp := Block81408.hp1043191, r := 21635, t := 518322, hrt := by decide, hc1 := Block81408.hc11043191, hpExp := Block81408.hpExp1043191, ht := by decide },
  { original := ⟨81560, by norm_num⟩, p := 1043191, hp := Block81408.hp1043191, r := 190126, t := 570565, hrt := by decide, hc1 := Block81408.hc11043191, hpExp := Block81408.hpExp1043191, ht := by decide },
  { original := ⟨81561, by norm_num⟩, p := 1043191, hp := Block81408.hp1043191, r := 605793, t := 997495, hrt := by decide, hc1 := Block81408.hc11043191, hpExp := Block81408.hpExp1043191, ht := by decide },
  { original := ⟨81562, by norm_num⟩, p := 1043201, hp := Block81408.hp1043201, r := 738706, t := 117091, hrt := by decide, hc1 := Block81408.hc11043201, hpExp := Block81408.hpExp1043201, ht := by decide },
  { original := ⟨81563, by norm_num⟩, p := 1043209, hp := Block81408.hp1043209, r := 863024, t := 806530, hrt := by decide, hc1 := Block81408.hc11043209, hpExp := Block81408.hpExp1043209, ht := by decide },
  { original := ⟨81564, by norm_num⟩, p := 1043213, hp := Block81408.hp1043213, r := 999611, t := 433441, hrt := by decide, hc1 := Block81408.hc11043213, hpExp := Block81408.hpExp1043213, ht := by decide },
  { original := ⟨81565, by norm_num⟩, p := 1043221, hp := Block81408.hp1043221, r := 344815, t := 172705, hrt := by decide, hc1 := Block81408.hc11043221, hpExp := Block81408.hpExp1043221, ht := by decide },
  { original := ⟨81566, by norm_num⟩, p := 1043221, hp := Block81408.hp1043221, r := 559520, t := 792481, hrt := by decide, hc1 := Block81408.hc11043221, hpExp := Block81408.hpExp1043221, ht := by decide },
  { original := ⟨81567, by norm_num⟩, p := 1043221, hp := Block81408.hp1043221, r := 702079, t := 78035, hrt := by decide, hc1 := Block81408.hc11043221, hpExp := Block81408.hpExp1043221, ht := by decide },
  { original := ⟨81568, by norm_num⟩, p := 1043279, hp := Block81408.hp1043279, r := 98149, t := 617416, hrt := by decide, hc1 := Block81408.hc11043279, hpExp := Block81408.hpExp1043279, ht := by decide },
  { original := ⟨81569, by norm_num⟩, p := 1043291, hp := Block81408.hp1043291, r := 718520, t := 337571, hrt := by decide, hc1 := Block81408.hc11043291, hpExp := Block81408.hpExp1043291, ht := by decide },
  { original := ⟨81570, by norm_num⟩, p := 1043293, hp := Block81408.hp1043293, r := 110676, t := 1024120, hrt := by decide, hc1 := Block81408.hc11043293, hpExp := Block81408.hpExp1043293, ht := by decide },
  { original := ⟨81571, by norm_num⟩, p := 1043299, hp := Block81408.hp1043299, r := 213258, t := 715915, hrt := by decide, hc1 := Block81408.hc11043299, hpExp := Block81408.hpExp1043299, ht := by decide },
  { original := ⟨81572, by norm_num⟩, p := 1043311, hp := Block81408.hp1043311, r := 303684, t := 175905, hrt := by decide, hc1 := Block81408.hc11043311, hpExp := Block81408.hpExp1043311, ht := by decide },
  { original := ⟨81573, by norm_num⟩, p := 1043311, hp := Block81408.hp1043311, r := 735511, t := 174064, hrt := by decide, hc1 := Block81408.hc11043311, hpExp := Block81408.hpExp1043311, ht := by decide },
  { original := ⟨81574, by norm_num⟩, p := 1043311, hp := Block81408.hp1043311, r := 1006142, t := 693342, hrt := by decide, hc1 := Block81408.hc11043311, hpExp := Block81408.hpExp1043311, ht := by decide },
  { original := ⟨81575, by norm_num⟩, p := 1043323, hp := Block81408.hp1043323, r := 37195, t := 586451, hrt := by decide, hc1 := Block81408.hc11043323, hpExp := Block81408.hpExp1043323, ht := by decide },
  { original := ⟨81576, by norm_num⟩, p := 1043323, hp := Block81408.hp1043323, r := 354997, t := 50698, hrt := by decide, hc1 := Block81408.hc11043323, hpExp := Block81408.hpExp1043323, ht := by decide },
  { original := ⟨81577, by norm_num⟩, p := 1043323, hp := Block81408.hp1043323, r := 592813, t := 406174, hrt := by decide, hc1 := Block81408.hc11043323, hpExp := Block81408.hpExp1043323, ht := by decide },
  { original := ⟨81578, by norm_num⟩, p := 1043351, hp := Block81408.hp1043351, r := 439712, t := 662949, hrt := by decide, hc1 := Block81408.hc11043351, hpExp := Block81408.hpExp1043351, ht := by decide },
  { original := ⟨81579, by norm_num⟩, p := 1043369, hp := Block81408.hp1043369, r := 881643, t := 754021, hrt := by decide, hc1 := Block81408.hc11043369, hpExp := Block81408.hpExp1043369, ht := by decide },
  { original := ⟨81580, by norm_num⟩, p := 1043377, hp := Block81408.hp1043377, r := 32357, t := 728748, hrt := by decide, hc1 := Block81408.hc11043377, hpExp := Block81408.hpExp1043377, ht := by decide },
  { original := ⟨81581, by norm_num⟩, p := 1043401, hp := Block81408.hp1043401, r := 914401, t := 991161, hrt := by decide, hc1 := Block81408.hc11043401, hpExp := Block81408.hpExp1043401, ht := by decide },
  { original := ⟨81582, by norm_num⟩, p := 1043467, hp := Block81408.hp1043467, r := 142020, t := 816295, hrt := by decide, hc1 := Block81408.hc11043467, hpExp := Block81408.hpExp1043467, ht := by decide },
  { original := ⟨81583, by norm_num⟩, p := 1043467, hp := Block81408.hp1043467, r := 843203, t := 960324, hrt := by decide, hc1 := Block81408.hc11043467, hpExp := Block81408.hpExp1043467, ht := by decide },
  { original := ⟨81584, by norm_num⟩, p := 1043467, hp := Block81408.hp1043467, r := 893458, t := 310315, hrt := by decide, hc1 := Block81408.hc11043467, hpExp := Block81408.hpExp1043467, ht := by decide },
  { original := ⟨81585, by norm_num⟩, p := 1043479, hp := Block81408.hp1043479, r := 935334, t := 742144, hrt := by decide, hc1 := Block81408.hc11043479, hpExp := Block81408.hpExp1043479, ht := by decide },
  { original := ⟨81586, by norm_num⟩, p := 1043521, hp := Block81408.hp1043521, r := 605805, t := 315710, hrt := by decide, hc1 := Block81408.hc11043521, hpExp := Block81408.hpExp1043521, ht := by decide },
  { original := ⟨81587, by norm_num⟩, p := 1043543, hp := Block81408.hp1043543, r := 830662, t := 573325, hrt := by decide, hc1 := Block81408.hc11043543, hpExp := Block81408.hpExp1043543, ht := by decide },
  { original := ⟨81588, by norm_num⟩, p := 1043587, hp := Block81408.hp1043587, r := 105226, t := 693602, hrt := by decide, hc1 := Block81408.hc11043587, hpExp := Block81408.hpExp1043587, ht := by decide },
  { original := ⟨81589, by norm_num⟩, p := 1043587, hp := Block81408.hp1043587, r := 674209, t := 695554, hrt := by decide, hc1 := Block81408.hc11043587, hpExp := Block81408.hpExp1043587, ht := by decide },
  { original := ⟨81590, by norm_num⟩, p := 1043587, hp := Block81408.hp1043587, r := 810762, t := 698018, hrt := by decide, hc1 := Block81408.hc11043587, hpExp := Block81408.hpExp1043587, ht := by decide },
  { original := ⟨81591, by norm_num⟩, p := 1043591, hp := Block81408.hp1043591, r := 50302, t := 85240, hrt := by decide, hc1 := Block81408.hc11043591, hpExp := Block81408.hpExp1043591, ht := by decide },
  { original := ⟨81592, by norm_num⟩, p := 1043593, hp := Block81408.hp1043593, r := 937418, t := 640093, hrt := by decide, hc1 := Block81408.hc11043593, hpExp := Block81408.hpExp1043593, ht := by decide },
  { original := ⟨81593, by norm_num⟩, p := 1043597, hp := Block81408.hp1043597, r := 674845, t := 500528, hrt := by decide, hc1 := Block81408.hc11043597, hpExp := Block81408.hpExp1043597, ht := by decide },
  { original := ⟨81594, by norm_num⟩, p := 1043617, hp := Block81408.hp1043617, r := 670896, t := 24015, hrt := by decide, hc1 := Block81408.hc11043617, hpExp := Block81408.hpExp1043617, ht := by decide },
  { original := ⟨81595, by norm_num⟩, p := 1043657, hp := Block81408.hp1043657, r := 1015656, t := 154343, hrt := by decide, hc1 := Block81408.hc11043657, hpExp := Block81408.hpExp1043657, ht := by decide },
  { original := ⟨81596, by norm_num⟩, p := 1043663, hp := Block81408.hp1043663, r := 280217, t := 260267, hrt := by decide, hc1 := Block81408.hc11043663, hpExp := Block81408.hpExp1043663, ht := by decide },
  { original := ⟨81597, by norm_num⟩, p := 1043683, hp := Block81408.hp1043683, r := 344879, t := 435192, hrt := by decide, hc1 := Block81408.hc11043683, hpExp := Block81408.hpExp1043683, ht := by decide },
  { original := ⟨81598, by norm_num⟩, p := 1043701, hp := Block81408.hp1043701, r := 560152, t := 366489, hrt := by decide, hc1 := Block81408.hc11043701, hpExp := Block81408.hpExp1043701, ht := by decide },
  { original := ⟨81599, by norm_num⟩, p := 1043701, hp := Block81408.hp1043701, r := 578243, t := 802547, hrt := by decide, hc1 := Block81408.hc11043701, hpExp := Block81408.hpExp1043701, ht := by decide },
  { original := ⟨81600, by norm_num⟩, p := 1043701, hp := Block81408.hp1043701, r := 667646, t := 918366, hrt := by decide, hc1 := Block81408.hc11043701, hpExp := Block81408.hpExp1043701, ht := by decide },
  { original := ⟨81601, by norm_num⟩, p := 1043723, hp := Block81408.hp1043723, r := 78180, t := 14091, hrt := by decide, hc1 := Block81408.hc11043723, hpExp := Block81408.hpExp1043723, ht := by decide },
  { original := ⟨81602, by norm_num⟩, p := 1043723, hp := Block81408.hp1043723, r := 319808, t := 826094, hrt := by decide, hc1 := Block81408.hc11043723, hpExp := Block81408.hpExp1043723, ht := by decide },
  { original := ⟨81603, by norm_num⟩, p := 1043723, hp := Block81408.hp1043723, r := 561728, t := 203538, hrt := by decide, hc1 := Block81408.hc11043723, hpExp := Block81408.hpExp1043723, ht := by decide },
  { original := ⟨81604, by norm_num⟩, p := 1043747, hp := Block81408.hp1043747, r := 770769, t := 94461, hrt := by decide, hc1 := Block81408.hc11043747, hpExp := Block81408.hpExp1043747, ht := by decide },
  { original := ⟨81605, by norm_num⟩, p := 1043759, hp := Block81408.hp1043759, r := 366896, t := 83695, hrt := by decide, hc1 := Block81408.hc11043759, hpExp := Block81408.hpExp1043759, ht := by decide },
  { original := ⟨81606, by norm_num⟩, p := 1043761, hp := Block81408.hp1043761, r := 878845, t := 748565, hrt := by decide, hc1 := Block81408.hc11043761, hpExp := Block81408.hpExp1043761, ht := by decide },
  { original := ⟨81607, by norm_num⟩, p := 1043767, hp := Block81408.hp1043767, r := 380231, t := 974663, hrt := by decide, hc1 := Block81408.hc11043767, hpExp := Block81408.hpExp1043767, ht := by decide },
  { original := ⟨81608, by norm_num⟩, p := 1043773, hp := Block81408.hp1043773, r := 900780, t := 629563, hrt := by decide, hc1 := Block81408.hc11043773, hpExp := Block81408.hpExp1043773, ht := by decide },
  { original := ⟨81609, by norm_num⟩, p := 1043831, hp := Block81408.hp1043831, r := 333151, t := 314628, hrt := by decide, hc1 := Block81408.hc11043831, hpExp := Block81408.hpExp1043831, ht := by decide },
  { original := ⟨81610, by norm_num⟩, p := 1043839, hp := Block81408.hp1043839, r := 97886, t := 806314, hrt := by decide, hc1 := Block81408.hc11043839, hpExp := Block81408.hpExp1043839, ht := by decide },
  { original := ⟨81611, by norm_num⟩, p := 1043839, hp := Block81408.hp1043839, r := 694449, t := 588780, hrt := by decide, hc1 := Block81408.hc11043839, hpExp := Block81408.hpExp1043839, ht := by decide },
  { original := ⟨81612, by norm_num⟩, p := 1043839, hp := Block81408.hp1043839, r := 812181, t := 692584, hrt := by decide, hc1 := Block81408.hc11043839, hpExp := Block81408.hpExp1043839, ht := by decide },
  { original := ⟨81613, by norm_num⟩, p := 1043843, hp := Block81408.hp1043843, r := 107702, t := 856920, hrt := by decide, hc1 := Block81408.hc11043843, hpExp := Block81408.hpExp1043843, ht := by decide },
  { original := ⟨81614, by norm_num⟩, p := 1043849, hp := Block81408.hp1043849, r := 156938, t := 798932, hrt := by decide, hc1 := Block81408.hc11043849, hpExp := Block81408.hpExp1043849, ht := by decide },
  { original := ⟨81615, by norm_num⟩, p := 1043849, hp := Block81408.hp1043849, r := 237805, t := 122411, hrt := by decide, hc1 := Block81408.hc11043849, hpExp := Block81408.hpExp1043849, ht := by decide },
  { original := ⟨81616, by norm_num⟩, p := 1043849, hp := Block81408.hp1043849, r := 448282, t := 122506, hrt := by decide, hc1 := Block81408.hc11043849, hpExp := Block81408.hpExp1043849, ht := by decide },
  { original := ⟨81617, by norm_num⟩, p := 1043869, hp := Block81408.hp1043869, r := 1018870, t := 345877, hrt := by decide, hc1 := Block81408.hc11043869, hpExp := Block81408.hpExp1043869, ht := by decide },
  { original := ⟨81618, by norm_num⟩, p := 1043897, hp := Block81408.hp1043897, r := 622138, t := 879405, hrt := by decide, hc1 := Block81408.hc11043897, hpExp := Block81408.hpExp1043897, ht := by decide },
  { original := ⟨81619, by norm_num⟩, p := 1043899, hp := Block81408.hp1043899, r := 105730, t := 137654, hrt := by decide, hc1 := Block81408.hc11043899, hpExp := Block81408.hpExp1043899, ht := by decide },
  { original := ⟨81620, by norm_num⟩, p := 1043899, hp := Block81408.hp1043899, r := 125497, t := 450896, hrt := by decide, hc1 := Block81408.hc11043899, hpExp := Block81408.hpExp1043899, ht := by decide },
  { original := ⟨81621, by norm_num⟩, p := 1043899, hp := Block81408.hp1043899, r := 467989, t := 455349, hrt := by decide, hc1 := Block81408.hc11043899, hpExp := Block81408.hpExp1043899, ht := by decide },
  { original := ⟨81622, by norm_num⟩, p := 1043921, hp := Block81408.hp1043921, r := 384762, t := 437738, hrt := by decide, hc1 := Block81408.hc11043921, hpExp := Block81408.hpExp1043921, ht := by decide },
  { original := ⟨81623, by norm_num⟩, p := 1043923, hp := Block81408.hp1043923, r := 442390, t := 920561, hrt := by decide, hc1 := Block81408.hc11043923, hpExp := Block81408.hpExp1043923, ht := by decide },
  { original := ⟨81624, by norm_num⟩, p := 1043969, hp := Block81408.hp1043969, r := 348213, t := 879985, hrt := by decide, hc1 := Block81408.hc11043969, hpExp := Block81408.hpExp1043969, ht := by decide },
  { original := ⟨81625, by norm_num⟩, p := 1044041, hp := Block81408.hp1044041, r := 265607, t := 875124, hrt := by decide, hc1 := Block81408.hc11044041, hpExp := Block81408.hpExp1044041, ht := by decide },
  { original := ⟨81626, by norm_num⟩, p := 1044041, hp := Block81408.hp1044041, r := 479356, t := 109992, hrt := by decide, hc1 := Block81408.hc11044041, hpExp := Block81408.hpExp1044041, ht := by decide },
  { original := ⟨81627, by norm_num⟩, p := 1044041, hp := Block81408.hp1044041, r := 525608, t := 58925, hrt := by decide, hc1 := Block81408.hc11044041, hpExp := Block81408.hpExp1044041, ht := by decide },
  { original := ⟨81628, by norm_num⟩, p := 1044053, hp := Block81408.hp1044053, r := 799870, t := 772245, hrt := by decide, hc1 := Block81408.hc11044053, hpExp := Block81408.hpExp1044053, ht := by decide },
  { original := ⟨81629, by norm_num⟩, p := 1044079, hp := Block81408.hp1044079, r := 158504, t := 770776, hrt := by decide, hc1 := Block81408.hc11044079, hpExp := Block81408.hpExp1044079, ht := by decide },
  { original := ⟨81630, by norm_num⟩, p := 1044079, hp := Block81408.hp1044079, r := 599480, t := 518515, hrt := by decide, hc1 := Block81408.hc11044079, hpExp := Block81408.hpExp1044079, ht := by decide },
  { original := ⟨81631, by norm_num⟩, p := 1044079, hp := Block81408.hp1044079, r := 1043354, t := 798867, hrt := by decide, hc1 := Block81408.hc11044079, hpExp := Block81408.hpExp1044079, ht := by decide },
  { original := ⟨81632, by norm_num⟩, p := 1044133, hp := Block81408.hp1044133, r := 396952, t := 349940, hrt := by decide, hc1 := Block81408.hc11044133, hpExp := Block81408.hpExp1044133, ht := by decide },
  { original := ⟨81633, by norm_num⟩, p := 1044149, hp := Block81408.hp1044149, r := 65001, t := 769847, hrt := by decide, hc1 := Block81408.hc11044149, hpExp := Block81408.hpExp1044149, ht := by decide },
  { original := ⟨81634, by norm_num⟩, p := 1044149, hp := Block81408.hp1044149, r := 412186, t := 596712, hrt := by decide, hc1 := Block81408.hc11044149, hpExp := Block81408.hpExp1044149, ht := by decide },
  { original := ⟨81635, by norm_num⟩, p := 1044149, hp := Block81408.hp1044149, r := 453605, t := 721739, hrt := by decide, hc1 := Block81408.hc11044149, hpExp := Block81408.hpExp1044149, ht := by decide },
  { original := ⟨81636, by norm_num⟩, p := 1044161, hp := Block81408.hp1044161, r := 762581, t := 1013553, hrt := by decide, hc1 := Block81408.hc11044161, hpExp := Block81408.hpExp1044161, ht := by decide },
  { original := ⟨81637, by norm_num⟩, p := 1044167, hp := Block81408.hp1044167, r := 887949, t := 945082, hrt := by decide, hc1 := Block81408.hc11044167, hpExp := Block81408.hpExp1044167, ht := by decide },
  { original := ⟨81638, by norm_num⟩, p := 1044179, hp := Block81408.hp1044179, r := 144067, t := 734227, hrt := by decide, hc1 := Block81408.hc11044179, hpExp := Block81408.hpExp1044179, ht := by decide },
  { original := ⟨81639, by norm_num⟩, p := 1044187, hp := Block81408.hp1044187, r := 286702, t := 108502, hrt := by decide, hc1 := Block81408.hc11044187, hpExp := Block81408.hpExp1044187, ht := by decide },
  { original := ⟨81640, by norm_num⟩, p := 1044193, hp := Block81408.hp1044193, r := 863581, t := 441255, hrt := by decide, hc1 := Block81408.hc11044193, hpExp := Block81408.hpExp1044193, ht := by decide },
  { original := ⟨81641, by norm_num⟩, p := 1044209, hp := Block81408.hp1044209, r := 203019, t := 108997, hrt := by decide, hc1 := Block81408.hc11044209, hpExp := Block81408.hpExp1044209, ht := by decide },
  { original := ⟨81642, by norm_num⟩, p := 1044209, hp := Block81408.hp1044209, r := 659922, t := 144780, hrt := by decide, hc1 := Block81408.hc11044209, hpExp := Block81408.hpExp1044209, ht := by decide },
  { original := ⟨81643, by norm_num⟩, p := 1044209, hp := Block81408.hp1044209, r := 746703, t := 790432, hrt := by decide, hc1 := Block81408.hc11044209, hpExp := Block81408.hpExp1044209, ht := by decide },
  { original := ⟨81644, by norm_num⟩, p := 1044217, hp := Block81408.hp1044217, r := 326037, t := 335297, hrt := by decide, hc1 := Block81408.hc11044217, hpExp := Block81408.hpExp1044217, ht := by decide },
  { original := ⟨81645, by norm_num⟩, p := 1044227, hp := Block81408.hp1044227, r := 851137, t := 786164, hrt := by decide, hc1 := Block81408.hc11044227, hpExp := Block81408.hpExp1044227, ht := by decide },
  { original := ⟨81646, by norm_num⟩, p := 1044247, hp := Block81408.hp1044247, r := 229234, t := 553109, hrt := by decide, hc1 := Block81408.hc11044247, hpExp := Block81408.hpExp1044247, ht := by decide },
  { original := ⟨81647, by norm_num⟩, p := 1044247, hp := Block81408.hp1044247, r := 269382, t := 334835, hrt := by decide, hc1 := Block81408.hc11044247, hpExp := Block81408.hpExp1044247, ht := by decide },
  { original := ⟨81648, by norm_num⟩, p := 1044247, hp := Block81408.hp1044247, r := 459359, t := 156303, hrt := by decide, hc1 := Block81408.hc11044247, hpExp := Block81408.hpExp1044247, ht := by decide },
  { original := ⟨81649, by norm_num⟩, p := 1044257, hp := Block81408.hp1044257, r := 53129, t := 216563, hrt := by decide, hc1 := Block81408.hc11044257, hpExp := Block81408.hpExp1044257, ht := by decide },
  { original := ⟨81650, by norm_num⟩, p := 1044257, hp := Block81408.hp1044257, r := 616874, t := 670819, hrt := by decide, hc1 := Block81408.hc11044257, hpExp := Block81408.hpExp1044257, ht := by decide },
  { original := ⟨81651, by norm_num⟩, p := 1044257, hp := Block81408.hp1044257, r := 1041463, t := 156875, hrt := by decide, hc1 := Block81408.hc11044257, hpExp := Block81408.hpExp1044257, ht := by decide },
  { original := ⟨81652, by norm_num⟩, p := 1044271, hp := Block81408.hp1044271, r := 269057, t := 250997, hrt := by decide, hc1 := Block81408.hc11044271, hpExp := Block81408.hpExp1044271, ht := by decide },
  { original := ⟨81653, by norm_num⟩, p := 1044283, hp := Block81408.hp1044283, r := 757882, t := 825890, hrt := by decide, hc1 := Block81408.hc11044283, hpExp := Block81408.hpExp1044283, ht := by decide },
  { original := ⟨81654, by norm_num⟩, p := 1044289, hp := Block81408.hp1044289, r := 90345, t := 182610, hrt := by decide, hc1 := Block81408.hc11044289, hpExp := Block81408.hpExp1044289, ht := by decide },
  { original := ⟨81655, by norm_num⟩, p := 1044299, hp := Block81408.hp1044299, r := 796852, t := 1019875, hrt := by decide, hc1 := Block81408.hc11044299, hpExp := Block81408.hpExp1044299, ht := by decide },
  { original := ⟨81656, by norm_num⟩, p := 1044343, hp := Block81408.hp1044343, r := 465965, t := 897154, hrt := by decide, hc1 := Block81408.hc11044343, hpExp := Block81408.hpExp1044343, ht := by decide },
  { original := ⟨81657, by norm_num⟩, p := 1044343, hp := Block81408.hp1044343, r := 699833, t := 792549, hrt := by decide, hc1 := Block81408.hc11044343, hpExp := Block81408.hpExp1044343, ht := by decide },
  { original := ⟨81658, by norm_num⟩, p := 1044343, hp := Block81408.hp1044343, r := 1014003, t := 398983, hrt := by decide, hc1 := Block81408.hc11044343, hpExp := Block81408.hpExp1044343, ht := by decide },
  { original := ⟨81659, by norm_num⟩, p := 1044347, hp := Block81408.hp1044347, r := 320757, t := 703598, hrt := by decide, hc1 := Block81408.hc11044347, hpExp := Block81408.hpExp1044347, ht := by decide },
  { original := ⟨81660, by norm_num⟩, p := 1044371, hp := Block81408.hp1044371, r := 704044, t := 793275, hrt := by decide, hc1 := Block81408.hc11044371, hpExp := Block81408.hpExp1044371, ht := by decide },
  { original := ⟨81661, by norm_num⟩, p := 1044383, hp := Block81408.hp1044383, r := 165123, t := 410218, hrt := by decide, hc1 := Block81408.hc11044383, hpExp := Block81408.hpExp1044383, ht := by decide },
  { original := ⟨81662, by norm_num⟩, p := 1044391, hp := Block81408.hp1044391, r := 395677, t := 258203, hrt := by decide, hc1 := Block81408.hc11044391, hpExp := Block81408.hpExp1044391, ht := by decide },
  { original := ⟨81663, by norm_num⟩, p := 1044443, hp := Block81408.hp1044443, r := 639619, t := 304764, hrt := by decide, hc1 := Block81408.hc11044443, hpExp := Block81408.hpExp1044443, ht := by decide },
  { original := ⟨81664, by norm_num⟩, p := 1044451, hp := Block81408.hp1044451, r := 879917, t := 916083, hrt := by decide, hc1 := Block81408.hc11044451, hpExp := Block81408.hpExp1044451, ht := by decide },
  { original := ⟨81665, by norm_num⟩, p := 1044457, hp := Block81408.hp1044457, r := 476014, t := 210052, hrt := by decide, hc1 := Block81408.hc11044457, hpExp := Block81408.hpExp1044457, ht := by decide },
  { original := ⟨81666, by norm_num⟩, p := 1044457, hp := Block81408.hp1044457, r := 625034, t := 387254, hrt := by decide, hc1 := Block81408.hc11044457, hpExp := Block81408.hpExp1044457, ht := by decide },
  { original := ⟨81667, by norm_num⟩, p := 1044457, hp := Block81408.hp1044457, r := 1016005, t := 447151, hrt := by decide, hc1 := Block81408.hc11044457, hpExp := Block81408.hpExp1044457, ht := by decide },
  { original := ⟨81668, by norm_num⟩, p := 1044509, hp := Block81408.hp1044509, r := 203847, t := 849503, hrt := by decide, hc1 := Block81408.hc11044509, hpExp := Block81408.hpExp1044509, ht := by decide },
  { original := ⟨81669, by norm_num⟩, p := 1044517, hp := Block81408.hp1044517, r := 392086, t := 559885, hrt := by decide, hc1 := Block81408.hc11044517, hpExp := Block81408.hpExp1044517, ht := by decide },
  { original := ⟨81670, by norm_num⟩, p := 1044529, hp := Block81408.hp1044529, r := 225377, t := 969556, hrt := by decide, hc1 := Block81408.hc11044529, hpExp := Block81408.hpExp1044529, ht := by decide },
  { original := ⟨81671, by norm_num⟩, p := 1044559, hp := Block81408.hp1044559, r := 301965, t := 7589, hrt := by decide, hc1 := Block81408.hc11044559, hpExp := Block81408.hpExp1044559, ht := by decide },
  { original := ⟨81672, by norm_num⟩, p := 1044587, hp := Block81408.hp1044587, r := 280992, t := 196788, hrt := by decide, hc1 := Block81408.hc11044587, hpExp := Block81408.hpExp1044587, ht := by decide },
  { original := ⟨81673, by norm_num⟩, p := 1044619, hp := Block81408.hp1044619, r := 532257, t := 15675, hrt := by decide, hc1 := Block81408.hc11044619, hpExp := Block81408.hpExp1044619, ht := by decide },
  { original := ⟨81674, by norm_num⟩, p := 1044629, hp := Block81408.hp1044629, r := 582806, t := 720644, hrt := by decide, hc1 := Block81408.hc11044629, hpExp := Block81408.hpExp1044629, ht := by decide },
  { original := ⟨81675, by norm_num⟩, p := 1044653, hp := Block81408.hp1044653, r := 583635, t := 533680, hrt := by decide, hc1 := Block81408.hc11044653, hpExp := Block81408.hpExp1044653, ht := by decide },
  { original := ⟨81676, by norm_num⟩, p := 1044689, hp := Block81408.hp1044689, r := 353185, t := 395786, hrt := by decide, hc1 := Block81408.hc11044689, hpExp := Block81408.hpExp1044689, ht := by decide },
  { original := ⟨81677, by norm_num⟩, p := 1044697, hp := Block81408.hp1044697, r := 462619, t := 678605, hrt := by decide, hc1 := Block81408.hc11044697, hpExp := Block81408.hpExp1044697, ht := by decide },
  { original := ⟨81678, by norm_num⟩, p := 1044733, hp := Block81408.hp1044733, r := 627276, t := 655841, hrt := by decide, hc1 := Block81408.hc11044733, hpExp := Block81408.hpExp1044733, ht := by decide },
  { original := ⟨81679, by norm_num⟩, p := 1044737, hp := Block81408.hp1044737, r := 955519, t := 913689, hrt := by decide, hc1 := Block81408.hc11044737, hpExp := Block81408.hpExp1044737, ht := by decide },
  { original := ⟨81680, by norm_num⟩, p := 1044739, hp := Block81408.hp1044739, r := 424881, t := 725238, hrt := by decide, hc1 := Block81408.hc11044739, hpExp := Block81408.hpExp1044739, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime81408 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert81408 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert81408_original : CertSeq 81408 cert81408 := by intro i; fin_cases i <;> rfl

theorem cert81408_rawRoot (i : Fin 256) : rawEval (cert81408 i).p (cert81408 i).r = 0 := by
  exact cert_rawRoot (cert81408 i)

@[simp] theorem prime81408_absNorm (i : Fin 256) :
    (prime81408 i).asIdeal.absNorm = (cert81408 i).p := by
  simp [prime81408]

@[simp] theorem prime81408_inertiaDeg (i : Fin 256) :
    (prime81408 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime81408]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert81408_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert81408_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime81408_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime81408_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
