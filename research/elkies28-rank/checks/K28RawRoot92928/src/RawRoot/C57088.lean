import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block57088
theorem hp710023 : Nat.Prime 710023 := by norm_num
theorem hc1710023 : (K28Cubic.c1 : ZMod 710023) ≠ 0 := by decide
theorem hpExp710023 : ¬ 710023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710027 : Nat.Prime 710027 := by norm_num
theorem hc1710027 : (K28Cubic.c1 : ZMod 710027) ≠ 0 := by decide
theorem hpExp710027 : ¬ 710027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710051 : Nat.Prime 710051 := by norm_num
theorem hc1710051 : (K28Cubic.c1 : ZMod 710051) ≠ 0 := by decide
theorem hpExp710051 : ¬ 710051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710053 : Nat.Prime 710053 := by norm_num
theorem hc1710053 : (K28Cubic.c1 : ZMod 710053) ≠ 0 := by decide
theorem hpExp710053 : ¬ 710053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710081 : Nat.Prime 710081 := by norm_num
theorem hc1710081 : (K28Cubic.c1 : ZMod 710081) ≠ 0 := by decide
theorem hpExp710081 : ¬ 710081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710089 : Nat.Prime 710089 := by norm_num
theorem hc1710089 : (K28Cubic.c1 : ZMod 710089) ≠ 0 := by decide
theorem hpExp710089 : ¬ 710089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710219 : Nat.Prime 710219 := by norm_num
theorem hc1710219 : (K28Cubic.c1 : ZMod 710219) ≠ 0 := by decide
theorem hpExp710219 : ¬ 710219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710221 : Nat.Prime 710221 := by norm_num
theorem hc1710221 : (K28Cubic.c1 : ZMod 710221) ≠ 0 := by decide
theorem hpExp710221 : ¬ 710221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710257 : Nat.Prime 710257 := by norm_num
theorem hc1710257 : (K28Cubic.c1 : ZMod 710257) ≠ 0 := by decide
theorem hpExp710257 : ¬ 710257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710261 : Nat.Prime 710261 := by norm_num
theorem hc1710261 : (K28Cubic.c1 : ZMod 710261) ≠ 0 := by decide
theorem hpExp710261 : ¬ 710261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710293 : Nat.Prime 710293 := by norm_num
theorem hc1710293 : (K28Cubic.c1 : ZMod 710293) ≠ 0 := by decide
theorem hpExp710293 : ¬ 710293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710299 : Nat.Prime 710299 := by norm_num
theorem hc1710299 : (K28Cubic.c1 : ZMod 710299) ≠ 0 := by decide
theorem hpExp710299 : ¬ 710299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710323 : Nat.Prime 710323 := by norm_num
theorem hc1710323 : (K28Cubic.c1 : ZMod 710323) ≠ 0 := by decide
theorem hpExp710323 : ¬ 710323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710341 : Nat.Prime 710341 := by norm_num
theorem hc1710341 : (K28Cubic.c1 : ZMod 710341) ≠ 0 := by decide
theorem hpExp710341 : ¬ 710341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710371 : Nat.Prime 710371 := by norm_num
theorem hc1710371 : (K28Cubic.c1 : ZMod 710371) ≠ 0 := by decide
theorem hpExp710371 : ¬ 710371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710377 : Nat.Prime 710377 := by norm_num
theorem hc1710377 : (K28Cubic.c1 : ZMod 710377) ≠ 0 := by decide
theorem hpExp710377 : ¬ 710377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710389 : Nat.Prime 710389 := by norm_num
theorem hc1710389 : (K28Cubic.c1 : ZMod 710389) ≠ 0 := by decide
theorem hpExp710389 : ¬ 710389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710399 : Nat.Prime 710399 := by norm_num
theorem hc1710399 : (K28Cubic.c1 : ZMod 710399) ≠ 0 := by decide
theorem hpExp710399 : ¬ 710399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710443 : Nat.Prime 710443 := by norm_num
theorem hc1710443 : (K28Cubic.c1 : ZMod 710443) ≠ 0 := by decide
theorem hpExp710443 : ¬ 710443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710449 : Nat.Prime 710449 := by norm_num
theorem hc1710449 : (K28Cubic.c1 : ZMod 710449) ≠ 0 := by decide
theorem hpExp710449 : ¬ 710449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710459 : Nat.Prime 710459 := by norm_num
theorem hc1710459 : (K28Cubic.c1 : ZMod 710459) ≠ 0 := by decide
theorem hpExp710459 : ¬ 710459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710473 : Nat.Prime 710473 := by norm_num
theorem hc1710473 : (K28Cubic.c1 : ZMod 710473) ≠ 0 := by decide
theorem hpExp710473 : ¬ 710473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710483 : Nat.Prime 710483 := by norm_num
theorem hc1710483 : (K28Cubic.c1 : ZMod 710483) ≠ 0 := by decide
theorem hpExp710483 : ¬ 710483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710513 : Nat.Prime 710513 := by norm_num
theorem hc1710513 : (K28Cubic.c1 : ZMod 710513) ≠ 0 := by decide
theorem hpExp710513 : ¬ 710513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710527 : Nat.Prime 710527 := by norm_num
theorem hc1710527 : (K28Cubic.c1 : ZMod 710527) ≠ 0 := by decide
theorem hpExp710527 : ¬ 710527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710557 : Nat.Prime 710557 := by norm_num
theorem hc1710557 : (K28Cubic.c1 : ZMod 710557) ≠ 0 := by decide
theorem hpExp710557 : ¬ 710557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710573 : Nat.Prime 710573 := by norm_num
theorem hc1710573 : (K28Cubic.c1 : ZMod 710573) ≠ 0 := by decide
theorem hpExp710573 : ¬ 710573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710599 : Nat.Prime 710599 := by norm_num
theorem hc1710599 : (K28Cubic.c1 : ZMod 710599) ≠ 0 := by decide
theorem hpExp710599 : ¬ 710599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710609 : Nat.Prime 710609 := by norm_num
theorem hc1710609 : (K28Cubic.c1 : ZMod 710609) ≠ 0 := by decide
theorem hpExp710609 : ¬ 710609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710621 : Nat.Prime 710621 := by norm_num
theorem hc1710621 : (K28Cubic.c1 : ZMod 710621) ≠ 0 := by decide
theorem hpExp710621 : ¬ 710621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710623 : Nat.Prime 710623 := by norm_num
theorem hc1710623 : (K28Cubic.c1 : ZMod 710623) ≠ 0 := by decide
theorem hpExp710623 : ¬ 710623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710627 : Nat.Prime 710627 := by norm_num
theorem hc1710627 : (K28Cubic.c1 : ZMod 710627) ≠ 0 := by decide
theorem hpExp710627 : ¬ 710627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710663 : Nat.Prime 710663 := by norm_num
theorem hc1710663 : (K28Cubic.c1 : ZMod 710663) ≠ 0 := by decide
theorem hpExp710663 : ¬ 710663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710693 : Nat.Prime 710693 := by norm_num
theorem hc1710693 : (K28Cubic.c1 : ZMod 710693) ≠ 0 := by decide
theorem hpExp710693 : ¬ 710693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710713 : Nat.Prime 710713 := by norm_num
theorem hc1710713 : (K28Cubic.c1 : ZMod 710713) ≠ 0 := by decide
theorem hpExp710713 : ¬ 710713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710777 : Nat.Prime 710777 := by norm_num
theorem hc1710777 : (K28Cubic.c1 : ZMod 710777) ≠ 0 := by decide
theorem hpExp710777 : ¬ 710777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710791 : Nat.Prime 710791 := by norm_num
theorem hc1710791 : (K28Cubic.c1 : ZMod 710791) ≠ 0 := by decide
theorem hpExp710791 : ¬ 710791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710851 : Nat.Prime 710851 := by norm_num
theorem hc1710851 : (K28Cubic.c1 : ZMod 710851) ≠ 0 := by decide
theorem hpExp710851 : ¬ 710851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710873 : Nat.Prime 710873 := by norm_num
theorem hc1710873 : (K28Cubic.c1 : ZMod 710873) ≠ 0 := by decide
theorem hpExp710873 : ¬ 710873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710887 : Nat.Prime 710887 := by norm_num
theorem hc1710887 : (K28Cubic.c1 : ZMod 710887) ≠ 0 := by decide
theorem hpExp710887 : ¬ 710887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710909 : Nat.Prime 710909 := by norm_num
theorem hc1710909 : (K28Cubic.c1 : ZMod 710909) ≠ 0 := by decide
theorem hpExp710909 : ¬ 710909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710911 : Nat.Prime 710911 := by norm_num
theorem hc1710911 : (K28Cubic.c1 : ZMod 710911) ≠ 0 := by decide
theorem hpExp710911 : ¬ 710911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710917 : Nat.Prime 710917 := by norm_num
theorem hc1710917 : (K28Cubic.c1 : ZMod 710917) ≠ 0 := by decide
theorem hpExp710917 : ¬ 710917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710933 : Nat.Prime 710933 := by norm_num
theorem hc1710933 : (K28Cubic.c1 : ZMod 710933) ≠ 0 := by decide
theorem hpExp710933 : ¬ 710933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710951 : Nat.Prime 710951 := by norm_num
theorem hc1710951 : (K28Cubic.c1 : ZMod 710951) ≠ 0 := by decide
theorem hpExp710951 : ¬ 710951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710959 : Nat.Prime 710959 := by norm_num
theorem hc1710959 : (K28Cubic.c1 : ZMod 710959) ≠ 0 := by decide
theorem hpExp710959 : ¬ 710959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710987 : Nat.Prime 710987 := by norm_num
theorem hc1710987 : (K28Cubic.c1 : ZMod 710987) ≠ 0 := by decide
theorem hpExp710987 : ¬ 710987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711001 : Nat.Prime 711001 := by norm_num
theorem hc1711001 : (K28Cubic.c1 : ZMod 711001) ≠ 0 := by decide
theorem hpExp711001 : ¬ 711001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711023 : Nat.Prime 711023 := by norm_num
theorem hc1711023 : (K28Cubic.c1 : ZMod 711023) ≠ 0 := by decide
theorem hpExp711023 : ¬ 711023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711049 : Nat.Prime 711049 := by norm_num
theorem hc1711049 : (K28Cubic.c1 : ZMod 711049) ≠ 0 := by decide
theorem hpExp711049 : ¬ 711049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711089 : Nat.Prime 711089 := by norm_num
theorem hc1711089 : (K28Cubic.c1 : ZMod 711089) ≠ 0 := by decide
theorem hpExp711089 : ¬ 711089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711097 : Nat.Prime 711097 := by norm_num
theorem hc1711097 : (K28Cubic.c1 : ZMod 711097) ≠ 0 := by decide
theorem hpExp711097 : ¬ 711097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711121 : Nat.Prime 711121 := by norm_num
theorem hc1711121 : (K28Cubic.c1 : ZMod 711121) ≠ 0 := by decide
theorem hpExp711121 : ¬ 711121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711163 : Nat.Prime 711163 := by norm_num
theorem hc1711163 : (K28Cubic.c1 : ZMod 711163) ≠ 0 := by decide
theorem hpExp711163 : ¬ 711163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711181 : Nat.Prime 711181 := by norm_num
theorem hc1711181 : (K28Cubic.c1 : ZMod 711181) ≠ 0 := by decide
theorem hpExp711181 : ¬ 711181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711187 : Nat.Prime 711187 := by norm_num
theorem hc1711187 : (K28Cubic.c1 : ZMod 711187) ≠ 0 := by decide
theorem hpExp711187 : ¬ 711187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711209 : Nat.Prime 711209 := by norm_num
theorem hc1711209 : (K28Cubic.c1 : ZMod 711209) ≠ 0 := by decide
theorem hpExp711209 : ¬ 711209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711223 : Nat.Prime 711223 := by norm_num
theorem hc1711223 : (K28Cubic.c1 : ZMod 711223) ≠ 0 := by decide
theorem hpExp711223 : ¬ 711223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711259 : Nat.Prime 711259 := by norm_num
theorem hc1711259 : (K28Cubic.c1 : ZMod 711259) ≠ 0 := by decide
theorem hpExp711259 : ¬ 711259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711287 : Nat.Prime 711287 := by norm_num
theorem hc1711287 : (K28Cubic.c1 : ZMod 711287) ≠ 0 := by decide
theorem hpExp711287 : ¬ 711287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711299 : Nat.Prime 711299 := by norm_num
theorem hc1711299 : (K28Cubic.c1 : ZMod 711299) ≠ 0 := by decide
theorem hpExp711299 : ¬ 711299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711317 : Nat.Prime 711317 := by norm_num
theorem hc1711317 : (K28Cubic.c1 : ZMod 711317) ≠ 0 := by decide
theorem hpExp711317 : ¬ 711317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711329 : Nat.Prime 711329 := by norm_num
theorem hc1711329 : (K28Cubic.c1 : ZMod 711329) ≠ 0 := by decide
theorem hpExp711329 : ¬ 711329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711353 : Nat.Prime 711353 := by norm_num
theorem hc1711353 : (K28Cubic.c1 : ZMod 711353) ≠ 0 := by decide
theorem hpExp711353 : ¬ 711353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711397 : Nat.Prime 711397 := by norm_num
theorem hc1711397 : (K28Cubic.c1 : ZMod 711397) ≠ 0 := by decide
theorem hpExp711397 : ¬ 711397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711409 : Nat.Prime 711409 := by norm_num
theorem hc1711409 : (K28Cubic.c1 : ZMod 711409) ≠ 0 := by decide
theorem hpExp711409 : ¬ 711409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711427 : Nat.Prime 711427 := by norm_num
theorem hc1711427 : (K28Cubic.c1 : ZMod 711427) ≠ 0 := by decide
theorem hpExp711427 : ¬ 711427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711437 : Nat.Prime 711437 := by norm_num
theorem hc1711437 : (K28Cubic.c1 : ZMod 711437) ≠ 0 := by decide
theorem hpExp711437 : ¬ 711437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711479 : Nat.Prime 711479 := by norm_num
theorem hc1711479 : (K28Cubic.c1 : ZMod 711479) ≠ 0 := by decide
theorem hpExp711479 : ¬ 711479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711497 : Nat.Prime 711497 := by norm_num
theorem hc1711497 : (K28Cubic.c1 : ZMod 711497) ≠ 0 := by decide
theorem hpExp711497 : ¬ 711497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711499 : Nat.Prime 711499 := by norm_num
theorem hc1711499 : (K28Cubic.c1 : ZMod 711499) ≠ 0 := by decide
theorem hpExp711499 : ¬ 711499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711523 : Nat.Prime 711523 := by norm_num
theorem hc1711523 : (K28Cubic.c1 : ZMod 711523) ≠ 0 := by decide
theorem hpExp711523 : ¬ 711523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711539 : Nat.Prime 711539 := by norm_num
theorem hc1711539 : (K28Cubic.c1 : ZMod 711539) ≠ 0 := by decide
theorem hpExp711539 : ¬ 711539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711583 : Nat.Prime 711583 := by norm_num
theorem hc1711583 : (K28Cubic.c1 : ZMod 711583) ≠ 0 := by decide
theorem hpExp711583 : ¬ 711583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711589 : Nat.Prime 711589 := by norm_num
theorem hc1711589 : (K28Cubic.c1 : ZMod 711589) ≠ 0 := by decide
theorem hpExp711589 : ¬ 711589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711617 : Nat.Prime 711617 := by norm_num
theorem hc1711617 : (K28Cubic.c1 : ZMod 711617) ≠ 0 := by decide
theorem hpExp711617 : ¬ 711617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711629 : Nat.Prime 711629 := by norm_num
theorem hc1711629 : (K28Cubic.c1 : ZMod 711629) ≠ 0 := by decide
theorem hpExp711629 : ¬ 711629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711649 : Nat.Prime 711649 := by norm_num
theorem hc1711649 : (K28Cubic.c1 : ZMod 711649) ≠ 0 := by decide
theorem hpExp711649 : ¬ 711649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711653 : Nat.Prime 711653 := by norm_num
theorem hc1711653 : (K28Cubic.c1 : ZMod 711653) ≠ 0 := by decide
theorem hpExp711653 : ¬ 711653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711679 : Nat.Prime 711679 := by norm_num
theorem hc1711679 : (K28Cubic.c1 : ZMod 711679) ≠ 0 := by decide
theorem hpExp711679 : ¬ 711679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711691 : Nat.Prime 711691 := by norm_num
theorem hc1711691 : (K28Cubic.c1 : ZMod 711691) ≠ 0 := by decide
theorem hpExp711691 : ¬ 711691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711707 : Nat.Prime 711707 := by norm_num
theorem hc1711707 : (K28Cubic.c1 : ZMod 711707) ≠ 0 := by decide
theorem hpExp711707 : ¬ 711707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711709 : Nat.Prime 711709 := by norm_num
theorem hc1711709 : (K28Cubic.c1 : ZMod 711709) ≠ 0 := by decide
theorem hpExp711709 : ¬ 711709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711713 : Nat.Prime 711713 := by norm_num
theorem hc1711713 : (K28Cubic.c1 : ZMod 711713) ≠ 0 := by decide
theorem hpExp711713 : ¬ 711713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711731 : Nat.Prime 711731 := by norm_num
theorem hc1711731 : (K28Cubic.c1 : ZMod 711731) ≠ 0 := by decide
theorem hpExp711731 : ¬ 711731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711749 : Nat.Prime 711749 := by norm_num
theorem hc1711749 : (K28Cubic.c1 : ZMod 711749) ≠ 0 := by decide
theorem hpExp711749 : ¬ 711749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711757 : Nat.Prime 711757 := by norm_num
theorem hc1711757 : (K28Cubic.c1 : ZMod 711757) ≠ 0 := by decide
theorem hpExp711757 : ¬ 711757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711793 : Nat.Prime 711793 := by norm_num
theorem hc1711793 : (K28Cubic.c1 : ZMod 711793) ≠ 0 := by decide
theorem hpExp711793 : ¬ 711793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711811 : Nat.Prime 711811 := by norm_num
theorem hc1711811 : (K28Cubic.c1 : ZMod 711811) ≠ 0 := by decide
theorem hpExp711811 : ¬ 711811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711817 : Nat.Prime 711817 := by norm_num
theorem hc1711817 : (K28Cubic.c1 : ZMod 711817) ≠ 0 := by decide
theorem hpExp711817 : ¬ 711817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711829 : Nat.Prime 711829 := by norm_num
theorem hc1711829 : (K28Cubic.c1 : ZMod 711829) ≠ 0 := by decide
theorem hpExp711829 : ¬ 711829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711839 : Nat.Prime 711839 := by norm_num
theorem hc1711839 : (K28Cubic.c1 : ZMod 711839) ≠ 0 := by decide
theorem hpExp711839 : ¬ 711839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711859 : Nat.Prime 711859 := by norm_num
theorem hc1711859 : (K28Cubic.c1 : ZMod 711859) ≠ 0 := by decide
theorem hpExp711859 : ¬ 711859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711877 : Nat.Prime 711877 := by norm_num
theorem hc1711877 : (K28Cubic.c1 : ZMod 711877) ≠ 0 := by decide
theorem hpExp711877 : ¬ 711877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711923 : Nat.Prime 711923 := by norm_num
theorem hc1711923 : (K28Cubic.c1 : ZMod 711923) ≠ 0 := by decide
theorem hpExp711923 : ¬ 711923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711929 : Nat.Prime 711929 := by norm_num
theorem hc1711929 : (K28Cubic.c1 : ZMod 711929) ≠ 0 := by decide
theorem hpExp711929 : ¬ 711929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711967 : Nat.Prime 711967 := by norm_num
theorem hc1711967 : (K28Cubic.c1 : ZMod 711967) ≠ 0 := by decide
theorem hpExp711967 : ¬ 711967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp711983 : Nat.Prime 711983 := by norm_num
theorem hc1711983 : (K28Cubic.c1 : ZMod 711983) ≠ 0 := by decide
theorem hpExp711983 : ¬ 711983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 711983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712007 : Nat.Prime 712007 := by norm_num
theorem hc1712007 : (K28Cubic.c1 : ZMod 712007) ≠ 0 := by decide
theorem hpExp712007 : ¬ 712007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712021 : Nat.Prime 712021 := by norm_num
theorem hc1712021 : (K28Cubic.c1 : ZMod 712021) ≠ 0 := by decide
theorem hpExp712021 : ¬ 712021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712067 : Nat.Prime 712067 := by norm_num
theorem hc1712067 : (K28Cubic.c1 : ZMod 712067) ≠ 0 := by decide
theorem hpExp712067 : ¬ 712067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712093 : Nat.Prime 712093 := by norm_num
theorem hc1712093 : (K28Cubic.c1 : ZMod 712093) ≠ 0 := by decide
theorem hpExp712093 : ¬ 712093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712109 : Nat.Prime 712109 := by norm_num
theorem hc1712109 : (K28Cubic.c1 : ZMod 712109) ≠ 0 := by decide
theorem hpExp712109 : ¬ 712109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712121 : Nat.Prime 712121 := by norm_num
theorem hc1712121 : (K28Cubic.c1 : ZMod 712121) ≠ 0 := by decide
theorem hpExp712121 : ¬ 712121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712133 : Nat.Prime 712133 := by norm_num
theorem hc1712133 : (K28Cubic.c1 : ZMod 712133) ≠ 0 := by decide
theorem hpExp712133 : ¬ 712133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712157 : Nat.Prime 712157 := by norm_num
theorem hc1712157 : (K28Cubic.c1 : ZMod 712157) ≠ 0 := by decide
theorem hpExp712157 : ¬ 712157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712183 : Nat.Prime 712183 := by norm_num
theorem hc1712183 : (K28Cubic.c1 : ZMod 712183) ≠ 0 := by decide
theorem hpExp712183 : ¬ 712183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712199 : Nat.Prime 712199 := by norm_num
theorem hc1712199 : (K28Cubic.c1 : ZMod 712199) ≠ 0 := by decide
theorem hpExp712199 : ¬ 712199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712219 : Nat.Prime 712219 := by norm_num
theorem hc1712219 : (K28Cubic.c1 : ZMod 712219) ≠ 0 := by decide
theorem hpExp712219 : ¬ 712219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712279 : Nat.Prime 712279 := by norm_num
theorem hc1712279 : (K28Cubic.c1 : ZMod 712279) ≠ 0 := by decide
theorem hpExp712279 : ¬ 712279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712289 : Nat.Prime 712289 := by norm_num
theorem hc1712289 : (K28Cubic.c1 : ZMod 712289) ≠ 0 := by decide
theorem hpExp712289 : ¬ 712289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712301 : Nat.Prime 712301 := by norm_num
theorem hc1712301 : (K28Cubic.c1 : ZMod 712301) ≠ 0 := by decide
theorem hpExp712301 : ¬ 712301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712303 : Nat.Prime 712303 := by norm_num
theorem hc1712303 : (K28Cubic.c1 : ZMod 712303) ≠ 0 := by decide
theorem hpExp712303 : ¬ 712303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712319 : Nat.Prime 712319 := by norm_num
theorem hc1712319 : (K28Cubic.c1 : ZMod 712319) ≠ 0 := by decide
theorem hpExp712319 : ¬ 712319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712331 : Nat.Prime 712331 := by norm_num
theorem hc1712331 : (K28Cubic.c1 : ZMod 712331) ≠ 0 := by decide
theorem hpExp712331 : ¬ 712331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712339 : Nat.Prime 712339 := by norm_num
theorem hc1712339 : (K28Cubic.c1 : ZMod 712339) ≠ 0 := by decide
theorem hpExp712339 : ¬ 712339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712357 : Nat.Prime 712357 := by norm_num
theorem hc1712357 : (K28Cubic.c1 : ZMod 712357) ≠ 0 := by decide
theorem hpExp712357 : ¬ 712357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712417 : Nat.Prime 712417 := by norm_num
theorem hc1712417 : (K28Cubic.c1 : ZMod 712417) ≠ 0 := by decide
theorem hpExp712417 : ¬ 712417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712429 : Nat.Prime 712429 := by norm_num
theorem hc1712429 : (K28Cubic.c1 : ZMod 712429) ≠ 0 := by decide
theorem hpExp712429 : ¬ 712429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712433 : Nat.Prime 712433 := by norm_num
theorem hc1712433 : (K28Cubic.c1 : ZMod 712433) ≠ 0 := by decide
theorem hpExp712433 : ¬ 712433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712447 : Nat.Prime 712447 := by norm_num
theorem hc1712447 : (K28Cubic.c1 : ZMod 712447) ≠ 0 := by decide
theorem hpExp712447 : ¬ 712447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712483 : Nat.Prime 712483 := by norm_num
theorem hc1712483 : (K28Cubic.c1 : ZMod 712483) ≠ 0 := by decide
theorem hpExp712483 : ¬ 712483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712489 : Nat.Prime 712489 := by norm_num
theorem hc1712489 : (K28Cubic.c1 : ZMod 712489) ≠ 0 := by decide
theorem hpExp712489 : ¬ 712489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712499 : Nat.Prime 712499 := by norm_num
theorem hc1712499 : (K28Cubic.c1 : ZMod 712499) ≠ 0 := by decide
theorem hpExp712499 : ¬ 712499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712507 : Nat.Prime 712507 := by norm_num
theorem hc1712507 : (K28Cubic.c1 : ZMod 712507) ≠ 0 := by decide
theorem hpExp712507 : ¬ 712507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712511 : Nat.Prime 712511 := by norm_num
theorem hc1712511 : (K28Cubic.c1 : ZMod 712511) ≠ 0 := by decide
theorem hpExp712511 : ¬ 712511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712561 : Nat.Prime 712561 := by norm_num
theorem hc1712561 : (K28Cubic.c1 : ZMod 712561) ≠ 0 := by decide
theorem hpExp712561 : ¬ 712561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712571 : Nat.Prime 712571 := by norm_num
theorem hc1712571 : (K28Cubic.c1 : ZMod 712571) ≠ 0 := by decide
theorem hpExp712571 : ¬ 712571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712603 : Nat.Prime 712603 := by norm_num
theorem hc1712603 : (K28Cubic.c1 : ZMod 712603) ≠ 0 := by decide
theorem hpExp712603 : ¬ 712603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712651 : Nat.Prime 712651 := by norm_num
theorem hc1712651 : (K28Cubic.c1 : ZMod 712651) ≠ 0 := by decide
theorem hpExp712651 : ¬ 712651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712669 : Nat.Prime 712669 := by norm_num
theorem hc1712669 : (K28Cubic.c1 : ZMod 712669) ≠ 0 := by decide
theorem hpExp712669 : ¬ 712669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712681 : Nat.Prime 712681 := by norm_num
theorem hc1712681 : (K28Cubic.c1 : ZMod 712681) ≠ 0 := by decide
theorem hpExp712681 : ¬ 712681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712687 : Nat.Prime 712687 := by norm_num
theorem hc1712687 : (K28Cubic.c1 : ZMod 712687) ≠ 0 := by decide
theorem hpExp712687 : ¬ 712687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712693 : Nat.Prime 712693 := by norm_num
theorem hc1712693 : (K28Cubic.c1 : ZMod 712693) ≠ 0 := by decide
theorem hpExp712693 : ¬ 712693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712697 : Nat.Prime 712697 := by norm_num
theorem hc1712697 : (K28Cubic.c1 : ZMod 712697) ≠ 0 := by decide
theorem hpExp712697 : ¬ 712697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712711 : Nat.Prime 712711 := by norm_num
theorem hc1712711 : (K28Cubic.c1 : ZMod 712711) ≠ 0 := by decide
theorem hpExp712711 : ¬ 712711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712781 : Nat.Prime 712781 := by norm_num
theorem hc1712781 : (K28Cubic.c1 : ZMod 712781) ≠ 0 := by decide
theorem hpExp712781 : ¬ 712781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712819 : Nat.Prime 712819 := by norm_num
theorem hc1712819 : (K28Cubic.c1 : ZMod 712819) ≠ 0 := by decide
theorem hpExp712819 : ¬ 712819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712837 : Nat.Prime 712837 := by norm_num
theorem hc1712837 : (K28Cubic.c1 : ZMod 712837) ≠ 0 := by decide
theorem hpExp712837 : ¬ 712837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712841 : Nat.Prime 712841 := by norm_num
theorem hc1712841 : (K28Cubic.c1 : ZMod 712841) ≠ 0 := by decide
theorem hpExp712841 : ¬ 712841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712847 : Nat.Prime 712847 := by norm_num
theorem hc1712847 : (K28Cubic.c1 : ZMod 712847) ≠ 0 := by decide
theorem hpExp712847 : ¬ 712847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712883 : Nat.Prime 712883 := by norm_num
theorem hc1712883 : (K28Cubic.c1 : ZMod 712883) ≠ 0 := by decide
theorem hpExp712883 : ¬ 712883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712891 : Nat.Prime 712891 := by norm_num
theorem hc1712891 : (K28Cubic.c1 : ZMod 712891) ≠ 0 := by decide
theorem hpExp712891 : ¬ 712891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712909 : Nat.Prime 712909 := by norm_num
theorem hc1712909 : (K28Cubic.c1 : ZMod 712909) ≠ 0 := by decide
theorem hpExp712909 : ¬ 712909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712913 : Nat.Prime 712913 := by norm_num
theorem hc1712913 : (K28Cubic.c1 : ZMod 712913) ≠ 0 := by decide
theorem hpExp712913 : ¬ 712913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712927 : Nat.Prime 712927 := by norm_num
theorem hc1712927 : (K28Cubic.c1 : ZMod 712927) ≠ 0 := by decide
theorem hpExp712927 : ¬ 712927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712939 : Nat.Prime 712939 := by norm_num
theorem hc1712939 : (K28Cubic.c1 : ZMod 712939) ≠ 0 := by decide
theorem hpExp712939 : ¬ 712939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712951 : Nat.Prime 712951 := by norm_num
theorem hc1712951 : (K28Cubic.c1 : ZMod 712951) ≠ 0 := by decide
theorem hpExp712951 : ¬ 712951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712973 : Nat.Prime 712973 := by norm_num
theorem hc1712973 : (K28Cubic.c1 : ZMod 712973) ≠ 0 := by decide
theorem hpExp712973 : ¬ 712973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp712981 : Nat.Prime 712981 := by norm_num
theorem hc1712981 : (K28Cubic.c1 : ZMod 712981) ≠ 0 := by decide
theorem hpExp712981 : ¬ 712981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 712981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713021 : Nat.Prime 713021 := by norm_num
theorem hc1713021 : (K28Cubic.c1 : ZMod 713021) ≠ 0 := by decide
theorem hpExp713021 : ¬ 713021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713039 : Nat.Prime 713039 := by norm_num
theorem hc1713039 : (K28Cubic.c1 : ZMod 713039) ≠ 0 := by decide
theorem hpExp713039 : ¬ 713039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713059 : Nat.Prime 713059 := by norm_num
theorem hc1713059 : (K28Cubic.c1 : ZMod 713059) ≠ 0 := by decide
theorem hpExp713059 : ¬ 713059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713107 : Nat.Prime 713107 := by norm_num
theorem hc1713107 : (K28Cubic.c1 : ZMod 713107) ≠ 0 := by decide
theorem hpExp713107 : ¬ 713107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713117 : Nat.Prime 713117 := by norm_num
theorem hc1713117 : (K28Cubic.c1 : ZMod 713117) ≠ 0 := by decide
theorem hpExp713117 : ¬ 713117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713129 : Nat.Prime 713129 := by norm_num
theorem hc1713129 : (K28Cubic.c1 : ZMod 713129) ≠ 0 := by decide
theorem hpExp713129 : ¬ 713129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713147 : Nat.Prime 713147 := by norm_num
theorem hc1713147 : (K28Cubic.c1 : ZMod 713147) ≠ 0 := by decide
theorem hpExp713147 : ¬ 713147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713159 : Nat.Prime 713159 := by norm_num
theorem hc1713159 : (K28Cubic.c1 : ZMod 713159) ≠ 0 := by decide
theorem hpExp713159 : ¬ 713159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713171 : Nat.Prime 713171 := by norm_num
theorem hc1713171 : (K28Cubic.c1 : ZMod 713171) ≠ 0 := by decide
theorem hpExp713171 : ¬ 713171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713177 : Nat.Prime 713177 := by norm_num
theorem hc1713177 : (K28Cubic.c1 : ZMod 713177) ≠ 0 := by decide
theorem hpExp713177 : ¬ 713177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713189 : Nat.Prime 713189 := by norm_num
theorem hc1713189 : (K28Cubic.c1 : ZMod 713189) ≠ 0 := by decide
theorem hpExp713189 : ¬ 713189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713191 : Nat.Prime 713191 := by norm_num
theorem hc1713191 : (K28Cubic.c1 : ZMod 713191) ≠ 0 := by decide
theorem hpExp713191 : ¬ 713191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713227 : Nat.Prime 713227 := by norm_num
theorem hc1713227 : (K28Cubic.c1 : ZMod 713227) ≠ 0 := by decide
theorem hpExp713227 : ¬ 713227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713233 : Nat.Prime 713233 := by norm_num
theorem hc1713233 : (K28Cubic.c1 : ZMod 713233) ≠ 0 := by decide
theorem hpExp713233 : ¬ 713233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713239 : Nat.Prime 713239 := by norm_num
theorem hc1713239 : (K28Cubic.c1 : ZMod 713239) ≠ 0 := by decide
theorem hpExp713239 : ¬ 713239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713243 : Nat.Prime 713243 := by norm_num
theorem hc1713243 : (K28Cubic.c1 : ZMod 713243) ≠ 0 := by decide
theorem hpExp713243 : ¬ 713243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713261 : Nat.Prime 713261 := by norm_num
theorem hc1713261 : (K28Cubic.c1 : ZMod 713261) ≠ 0 := by decide
theorem hpExp713261 : ¬ 713261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713267 : Nat.Prime 713267 := by norm_num
theorem hc1713267 : (K28Cubic.c1 : ZMod 713267) ≠ 0 := by decide
theorem hpExp713267 : ¬ 713267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713281 : Nat.Prime 713281 := by norm_num
theorem hc1713281 : (K28Cubic.c1 : ZMod 713281) ≠ 0 := by decide
theorem hpExp713281 : ¬ 713281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713287 : Nat.Prime 713287 := by norm_num
theorem hc1713287 : (K28Cubic.c1 : ZMod 713287) ≠ 0 := by decide
theorem hpExp713287 : ¬ 713287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713309 : Nat.Prime 713309 := by norm_num
theorem hc1713309 : (K28Cubic.c1 : ZMod 713309) ≠ 0 := by decide
theorem hpExp713309 : ¬ 713309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713347 : Nat.Prime 713347 := by norm_num
theorem hc1713347 : (K28Cubic.c1 : ZMod 713347) ≠ 0 := by decide
theorem hpExp713347 : ¬ 713347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block57088

/-- Raw-root certificates 57088 through 57343; original columns are stored explicitly. -/
def cert57088 : Fin 256 → RootCert := ![
  { original := ⟨57105, by norm_num⟩, p := 710023, hp := Block57088.hp710023, r := 652171, t := 573015, hrt := by decide, hc1 := Block57088.hc1710023, hpExp := Block57088.hpExp710023, ht := by decide },
  { original := ⟨57106, by norm_num⟩, p := 710027, hp := Block57088.hp710027, r := 520666, t := 136781, hrt := by decide, hc1 := Block57088.hc1710027, hpExp := Block57088.hpExp710027, ht := by decide },
  { original := ⟨57107, by norm_num⟩, p := 710051, hp := Block57088.hp710051, r := 27468, t := 330749, hrt := by decide, hc1 := Block57088.hc1710051, hpExp := Block57088.hpExp710051, ht := by decide },
  { original := ⟨57108, by norm_num⟩, p := 710053, hp := Block57088.hp710053, r := 642153, t := 634863, hrt := by decide, hc1 := Block57088.hc1710053, hpExp := Block57088.hpExp710053, ht := by decide },
  { original := ⟨57109, by norm_num⟩, p := 710081, hp := Block57088.hp710081, r := 62940, t := 368, hrt := by decide, hc1 := Block57088.hc1710081, hpExp := Block57088.hpExp710081, ht := by decide },
  { original := ⟨57110, by norm_num⟩, p := 710081, hp := Block57088.hp710081, r := 233001, t := 252976, hrt := by decide, hc1 := Block57088.hc1710081, hpExp := Block57088.hpExp710081, ht := by decide },
  { original := ⟨57111, by norm_num⟩, p := 710081, hp := Block57088.hp710081, r := 247671, t := 456737, hrt := by decide, hc1 := Block57088.hc1710081, hpExp := Block57088.hpExp710081, ht := by decide },
  { original := ⟨57112, by norm_num⟩, p := 710089, hp := Block57088.hp710089, r := 657620, t := 133134, hrt := by decide, hc1 := Block57088.hc1710089, hpExp := Block57088.hpExp710089, ht := by decide },
  { original := ⟨57113, by norm_num⟩, p := 710219, hp := Block57088.hp710219, r := 351170, t := 253939, hrt := by decide, hc1 := Block57088.hc1710219, hpExp := Block57088.hpExp710219, ht := by decide },
  { original := ⟨57114, by norm_num⟩, p := 710219, hp := Block57088.hp710219, r := 628694, t := 508536, hrt := by decide, hc1 := Block57088.hc1710219, hpExp := Block57088.hpExp710219, ht := by decide },
  { original := ⟨57115, by norm_num⟩, p := 710219, hp := Block57088.hp710219, r := 647964, t := 657963, hrt := by decide, hc1 := Block57088.hc1710219, hpExp := Block57088.hpExp710219, ht := by decide },
  { original := ⟨57116, by norm_num⟩, p := 710221, hp := Block57088.hp710221, r := 280094, t := 31814, hrt := by decide, hc1 := Block57088.hc1710221, hpExp := Block57088.hpExp710221, ht := by decide },
  { original := ⟨57117, by norm_num⟩, p := 710257, hp := Block57088.hp710257, r := 300515, t := 668393, hrt := by decide, hc1 := Block57088.hc1710257, hpExp := Block57088.hpExp710257, ht := by decide },
  { original := ⟨57118, by norm_num⟩, p := 710257, hp := Block57088.hp710257, r := 625421, t := 384906, hrt := by decide, hc1 := Block57088.hc1710257, hpExp := Block57088.hpExp710257, ht := by decide },
  { original := ⟨57119, by norm_num⟩, p := 710257, hp := Block57088.hp710257, r := 640275, t := 367215, hrt := by decide, hc1 := Block57088.hc1710257, hpExp := Block57088.hpExp710257, ht := by decide },
  { original := ⟨57120, by norm_num⟩, p := 710261, hp := Block57088.hp710261, r := 597418, t := 49881, hrt := by decide, hc1 := Block57088.hc1710261, hpExp := Block57088.hpExp710261, ht := by decide },
  { original := ⟨57121, by norm_num⟩, p := 710293, hp := Block57088.hp710293, r := 45427, t := 705165, hrt := by decide, hc1 := Block57088.hc1710293, hpExp := Block57088.hpExp710293, ht := by decide },
  { original := ⟨57122, by norm_num⟩, p := 710299, hp := Block57088.hp710299, r := 35977, t := 496796, hrt := by decide, hc1 := Block57088.hc1710299, hpExp := Block57088.hpExp710299, ht := by decide },
  { original := ⟨57123, by norm_num⟩, p := 710299, hp := Block57088.hp710299, r := 276502, t := 217930, hrt := by decide, hc1 := Block57088.hc1710299, hpExp := Block57088.hpExp710299, ht := by decide },
  { original := ⟨57124, by norm_num⟩, p := 710299, hp := Block57088.hp710299, r := 596791, t := 705872, hrt := by decide, hc1 := Block57088.hc1710299, hpExp := Block57088.hpExp710299, ht := by decide },
  { original := ⟨57125, by norm_num⟩, p := 710323, hp := Block57088.hp710323, r := 486699, t := 259718, hrt := by decide, hc1 := Block57088.hc1710323, hpExp := Block57088.hpExp710323, ht := by decide },
  { original := ⟨57126, by norm_num⟩, p := 710341, hp := Block57088.hp710341, r := 459098, t := 560337, hrt := by decide, hc1 := Block57088.hc1710341, hpExp := Block57088.hpExp710341, ht := by decide },
  { original := ⟨57127, by norm_num⟩, p := 710371, hp := Block57088.hp710371, r := 250927, t := 554317, hrt := by decide, hc1 := Block57088.hc1710371, hpExp := Block57088.hpExp710371, ht := by decide },
  { original := ⟨57128, by norm_num⟩, p := 710371, hp := Block57088.hp710371, r := 253574, t := 192030, hrt := by decide, hc1 := Block57088.hc1710371, hpExp := Block57088.hpExp710371, ht := by decide },
  { original := ⟨57129, by norm_num⟩, p := 710371, hp := Block57088.hp710371, r := 510414, t := 674395, hrt := by decide, hc1 := Block57088.hc1710371, hpExp := Block57088.hpExp710371, ht := by decide },
  { original := ⟨57130, by norm_num⟩, p := 710377, hp := Block57088.hp710377, r := 402139, t := 143540, hrt := by decide, hc1 := Block57088.hc1710377, hpExp := Block57088.hpExp710377, ht := by decide },
  { original := ⟨57131, by norm_num⟩, p := 710389, hp := Block57088.hp710389, r := 458981, t := 363140, hrt := by decide, hc1 := Block57088.hc1710389, hpExp := Block57088.hpExp710389, ht := by decide },
  { original := ⟨57132, by norm_num⟩, p := 710399, hp := Block57088.hp710399, r := 576687, t := 588634, hrt := by decide, hc1 := Block57088.hc1710399, hpExp := Block57088.hpExp710399, ht := by decide },
  { original := ⟨57133, by norm_num⟩, p := 710443, hp := Block57088.hp710443, r := 207873, t := 64759, hrt := by decide, hc1 := Block57088.hc1710443, hpExp := Block57088.hpExp710443, ht := by decide },
  { original := ⟨57134, by norm_num⟩, p := 710443, hp := Block57088.hp710443, r := 325885, t := 244586, hrt := by decide, hc1 := Block57088.hc1710443, hpExp := Block57088.hpExp710443, ht := by decide },
  { original := ⟨57135, by norm_num⟩, p := 710443, hp := Block57088.hp710443, r := 474634, t := 401098, hrt := by decide, hc1 := Block57088.hc1710443, hpExp := Block57088.hpExp710443, ht := by decide },
  { original := ⟨57136, by norm_num⟩, p := 710449, hp := Block57088.hp710449, r := 432662, t := 11784, hrt := by decide, hc1 := Block57088.hc1710449, hpExp := Block57088.hpExp710449, ht := by decide },
  { original := ⟨57137, by norm_num⟩, p := 710459, hp := Block57088.hp710459, r := 573894, t := 693215, hrt := by decide, hc1 := Block57088.hc1710459, hpExp := Block57088.hpExp710459, ht := by decide },
  { original := ⟨57138, by norm_num⟩, p := 710473, hp := Block57088.hp710473, r := 600015, t := 202155, hrt := by decide, hc1 := Block57088.hc1710473, hpExp := Block57088.hpExp710473, ht := by decide },
  { original := ⟨57139, by norm_num⟩, p := 710483, hp := Block57088.hp710483, r := 7371, t := 37203, hrt := by decide, hc1 := Block57088.hc1710483, hpExp := Block57088.hpExp710483, ht := by decide },
  { original := ⟨57140, by norm_num⟩, p := 710483, hp := Block57088.hp710483, r := 48633, t := 591390, hrt := by decide, hc1 := Block57088.hc1710483, hpExp := Block57088.hpExp710483, ht := by decide },
  { original := ⟨57141, by norm_num⟩, p := 710483, hp := Block57088.hp710483, r := 476978, t := 81890, hrt := by decide, hc1 := Block57088.hc1710483, hpExp := Block57088.hpExp710483, ht := by decide },
  { original := ⟨57142, by norm_num⟩, p := 710513, hp := Block57088.hp710513, r := 220657, t := 431854, hrt := by decide, hc1 := Block57088.hc1710513, hpExp := Block57088.hpExp710513, ht := by decide },
  { original := ⟨57143, by norm_num⟩, p := 710513, hp := Block57088.hp710513, r := 385216, t := 484904, hrt := by decide, hc1 := Block57088.hc1710513, hpExp := Block57088.hpExp710513, ht := by decide },
  { original := ⟨57144, by norm_num⟩, p := 710513, hp := Block57088.hp710513, r := 567804, t := 504268, hrt := by decide, hc1 := Block57088.hc1710513, hpExp := Block57088.hpExp710513, ht := by decide },
  { original := ⟨57145, by norm_num⟩, p := 710527, hp := Block57088.hp710527, r := 450276, t := 297106, hrt := by decide, hc1 := Block57088.hc1710527, hpExp := Block57088.hpExp710527, ht := by decide },
  { original := ⟨57146, by norm_num⟩, p := 710557, hp := Block57088.hp710557, r := 420734, t := 675298, hrt := by decide, hc1 := Block57088.hc1710557, hpExp := Block57088.hpExp710557, ht := by decide },
  { original := ⟨57147, by norm_num⟩, p := 710573, hp := Block57088.hp710573, r := 243032, t := 330426, hrt := by decide, hc1 := Block57088.hc1710573, hpExp := Block57088.hpExp710573, ht := by decide },
  { original := ⟨57148, by norm_num⟩, p := 710599, hp := Block57088.hp710599, r := 685999, t := 632487, hrt := by decide, hc1 := Block57088.hc1710599, hpExp := Block57088.hpExp710599, ht := by decide },
  { original := ⟨57149, by norm_num⟩, p := 710609, hp := Block57088.hp710609, r := 258007, t := 550920, hrt := by decide, hc1 := Block57088.hc1710609, hpExp := Block57088.hpExp710609, ht := by decide },
  { original := ⟨57150, by norm_num⟩, p := 710621, hp := Block57088.hp710621, r := 535851, t := 100391, hrt := by decide, hc1 := Block57088.hc1710621, hpExp := Block57088.hpExp710621, ht := by decide },
  { original := ⟨57151, by norm_num⟩, p := 710623, hp := Block57088.hp710623, r := 463324, t := 513555, hrt := by decide, hc1 := Block57088.hc1710623, hpExp := Block57088.hpExp710623, ht := by decide },
  { original := ⟨57152, by norm_num⟩, p := 710627, hp := Block57088.hp710627, r := 86522, t := 343874, hrt := by decide, hc1 := Block57088.hc1710627, hpExp := Block57088.hpExp710627, ht := by decide },
  { original := ⟨57153, by norm_num⟩, p := 710663, hp := Block57088.hp710663, r := 267421, t := 291918, hrt := by decide, hc1 := Block57088.hc1710663, hpExp := Block57088.hpExp710663, ht := by decide },
  { original := ⟨57154, by norm_num⟩, p := 710693, hp := Block57088.hp710693, r := 140366, t := 602520, hrt := by decide, hc1 := Block57088.hc1710693, hpExp := Block57088.hpExp710693, ht := by decide },
  { original := ⟨57155, by norm_num⟩, p := 710693, hp := Block57088.hp710693, r := 187528, t := 13782, hrt := by decide, hc1 := Block57088.hc1710693, hpExp := Block57088.hpExp710693, ht := by decide },
  { original := ⟨57156, by norm_num⟩, p := 710693, hp := Block57088.hp710693, r := 642908, t := 94391, hrt := by decide, hc1 := Block57088.hc1710693, hpExp := Block57088.hpExp710693, ht := by decide },
  { original := ⟨57157, by norm_num⟩, p := 710713, hp := Block57088.hp710713, r := 362180, t := 606363, hrt := by decide, hc1 := Block57088.hc1710713, hpExp := Block57088.hpExp710713, ht := by decide },
  { original := ⟨57158, by norm_num⟩, p := 710777, hp := Block57088.hp710777, r := 215900, t := 237810, hrt := by decide, hc1 := Block57088.hc1710777, hpExp := Block57088.hpExp710777, ht := by decide },
  { original := ⟨57159, by norm_num⟩, p := 710791, hp := Block57088.hp710791, r := 550845, t := 546536, hrt := by decide, hc1 := Block57088.hc1710791, hpExp := Block57088.hpExp710791, ht := by decide },
  { original := ⟨57160, by norm_num⟩, p := 710851, hp := Block57088.hp710851, r := 492560, t := 468174, hrt := by decide, hc1 := Block57088.hc1710851, hpExp := Block57088.hpExp710851, ht := by decide },
  { original := ⟨57161, by norm_num⟩, p := 710873, hp := Block57088.hp710873, r := 118217, t := 176655, hrt := by decide, hc1 := Block57088.hc1710873, hpExp := Block57088.hpExp710873, ht := by decide },
  { original := ⟨57162, by norm_num⟩, p := 710887, hp := Block57088.hp710887, r := 141056, t := 373668, hrt := by decide, hc1 := Block57088.hc1710887, hpExp := Block57088.hpExp710887, ht := by decide },
  { original := ⟨57163, by norm_num⟩, p := 710909, hp := Block57088.hp710909, r := 31204, t := 502314, hrt := by decide, hc1 := Block57088.hc1710909, hpExp := Block57088.hpExp710909, ht := by decide },
  { original := ⟨57164, by norm_num⟩, p := 710911, hp := Block57088.hp710911, r := 250104, t := 105755, hrt := by decide, hc1 := Block57088.hc1710911, hpExp := Block57088.hpExp710911, ht := by decide },
  { original := ⟨57165, by norm_num⟩, p := 710917, hp := Block57088.hp710917, r := 257320, t := 354606, hrt := by decide, hc1 := Block57088.hc1710917, hpExp := Block57088.hpExp710917, ht := by decide },
  { original := ⟨57166, by norm_num⟩, p := 710933, hp := Block57088.hp710933, r := 98938, t := 578380, hrt := by decide, hc1 := Block57088.hc1710933, hpExp := Block57088.hpExp710933, ht := by decide },
  { original := ⟨57167, by norm_num⟩, p := 710951, hp := Block57088.hp710951, r := 125225, t := 65421, hrt := by decide, hc1 := Block57088.hc1710951, hpExp := Block57088.hpExp710951, ht := by decide },
  { original := ⟨57168, by norm_num⟩, p := 710959, hp := Block57088.hp710959, r := 578756, t := 327568, hrt := by decide, hc1 := Block57088.hc1710959, hpExp := Block57088.hpExp710959, ht := by decide },
  { original := ⟨57169, by norm_num⟩, p := 710987, hp := Block57088.hp710987, r := 333570, t := 568978, hrt := by decide, hc1 := Block57088.hc1710987, hpExp := Block57088.hpExp710987, ht := by decide },
  { original := ⟨57170, by norm_num⟩, p := 711001, hp := Block57088.hp711001, r := 233881, t := 550906, hrt := by decide, hc1 := Block57088.hc1711001, hpExp := Block57088.hpExp711001, ht := by decide },
  { original := ⟨57171, by norm_num⟩, p := 711001, hp := Block57088.hp711001, r := 286675, t := 727, hrt := by decide, hc1 := Block57088.hc1711001, hpExp := Block57088.hpExp711001, ht := by decide },
  { original := ⟨57172, by norm_num⟩, p := 711001, hp := Block57088.hp711001, r := 573422, t := 159368, hrt := by decide, hc1 := Block57088.hc1711001, hpExp := Block57088.hpExp711001, ht := by decide },
  { original := ⟨57173, by norm_num⟩, p := 711023, hp := Block57088.hp711023, r := 277572, t := 432732, hrt := by decide, hc1 := Block57088.hc1711023, hpExp := Block57088.hpExp711023, ht := by decide },
  { original := ⟨57174, by norm_num⟩, p := 711049, hp := Block57088.hp711049, r := 693389, t := 659778, hrt := by decide, hc1 := Block57088.hc1711049, hpExp := Block57088.hpExp711049, ht := by decide },
  { original := ⟨57175, by norm_num⟩, p := 711089, hp := Block57088.hp711089, r := 378038, t := 648432, hrt := by decide, hc1 := Block57088.hc1711089, hpExp := Block57088.hpExp711089, ht := by decide },
  { original := ⟨57176, by norm_num⟩, p := 711097, hp := Block57088.hp711097, r := 135414, t := 293283, hrt := by decide, hc1 := Block57088.hc1711097, hpExp := Block57088.hpExp711097, ht := by decide },
  { original := ⟨57177, by norm_num⟩, p := 711121, hp := Block57088.hp711121, r := 441665, t := 60900, hrt := by decide, hc1 := Block57088.hc1711121, hpExp := Block57088.hpExp711121, ht := by decide },
  { original := ⟨57178, by norm_num⟩, p := 711163, hp := Block57088.hp711163, r := 121788, t := 622680, hrt := by decide, hc1 := Block57088.hc1711163, hpExp := Block57088.hpExp711163, ht := by decide },
  { original := ⟨57179, by norm_num⟩, p := 711181, hp := Block57088.hp711181, r := 19723, t := 578075, hrt := by decide, hc1 := Block57088.hc1711181, hpExp := Block57088.hpExp711181, ht := by decide },
  { original := ⟨57180, by norm_num⟩, p := 711187, hp := Block57088.hp711187, r := 597590, t := 162043, hrt := by decide, hc1 := Block57088.hc1711187, hpExp := Block57088.hpExp711187, ht := by decide },
  { original := ⟨57181, by norm_num⟩, p := 711209, hp := Block57088.hp711209, r := 191486, t := 287942, hrt := by decide, hc1 := Block57088.hc1711209, hpExp := Block57088.hpExp711209, ht := by decide },
  { original := ⟨57182, by norm_num⟩, p := 711223, hp := Block57088.hp711223, r := 436469, t := 215114, hrt := by decide, hc1 := Block57088.hc1711223, hpExp := Block57088.hpExp711223, ht := by decide },
  { original := ⟨57183, by norm_num⟩, p := 711259, hp := Block57088.hp711259, r := 398632, t := 525333, hrt := by decide, hc1 := Block57088.hc1711259, hpExp := Block57088.hpExp711259, ht := by decide },
  { original := ⟨57184, by norm_num⟩, p := 711287, hp := Block57088.hp711287, r := 138725, t := 410908, hrt := by decide, hc1 := Block57088.hc1711287, hpExp := Block57088.hpExp711287, ht := by decide },
  { original := ⟨57185, by norm_num⟩, p := 711287, hp := Block57088.hp711287, r := 374171, t := 533918, hrt := by decide, hc1 := Block57088.hc1711287, hpExp := Block57088.hpExp711287, ht := by decide },
  { original := ⟨57186, by norm_num⟩, p := 711287, hp := Block57088.hp711287, r := 411276, t := 477748, hrt := by decide, hc1 := Block57088.hc1711287, hpExp := Block57088.hpExp711287, ht := by decide },
  { original := ⟨57187, by norm_num⟩, p := 711299, hp := Block57088.hp711299, r := 485036, t := 210703, hrt := by decide, hc1 := Block57088.hc1711299, hpExp := Block57088.hpExp711299, ht := by decide },
  { original := ⟨57188, by norm_num⟩, p := 711317, hp := Block57088.hp711317, r := 409824, t := 335275, hrt := by decide, hc1 := Block57088.hc1711317, hpExp := Block57088.hpExp711317, ht := by decide },
  { original := ⟨57189, by norm_num⟩, p := 711329, hp := Block57088.hp711329, r := 68595, t := 253913, hrt := by decide, hc1 := Block57088.hc1711329, hpExp := Block57088.hpExp711329, ht := by decide },
  { original := ⟨57190, by norm_num⟩, p := 711353, hp := Block57088.hp711353, r := 164944, t := 99356, hrt := by decide, hc1 := Block57088.hc1711353, hpExp := Block57088.hpExp711353, ht := by decide },
  { original := ⟨57191, by norm_num⟩, p := 711397, hp := Block57088.hp711397, r := 320715, t := 364007, hrt := by decide, hc1 := Block57088.hc1711397, hpExp := Block57088.hpExp711397, ht := by decide },
  { original := ⟨57192, by norm_num⟩, p := 711409, hp := Block57088.hp711409, r := 47558, t := 285532, hrt := by decide, hc1 := Block57088.hc1711409, hpExp := Block57088.hpExp711409, ht := by decide },
  { original := ⟨57193, by norm_num⟩, p := 711427, hp := Block57088.hp711427, r := 277222, t := 648600, hrt := by decide, hc1 := Block57088.hc1711427, hpExp := Block57088.hpExp711427, ht := by decide },
  { original := ⟨57194, by norm_num⟩, p := 711437, hp := Block57088.hp711437, r := 340174, t := 128145, hrt := by decide, hc1 := Block57088.hc1711437, hpExp := Block57088.hpExp711437, ht := by decide },
  { original := ⟨57195, by norm_num⟩, p := 711437, hp := Block57088.hp711437, r := 562680, t := 262340, hrt := by decide, hc1 := Block57088.hc1711437, hpExp := Block57088.hpExp711437, ht := by decide },
  { original := ⟨57196, by norm_num⟩, p := 711437, hp := Block57088.hp711437, r := 678864, t := 320952, hrt := by decide, hc1 := Block57088.hc1711437, hpExp := Block57088.hpExp711437, ht := by decide },
  { original := ⟨57197, by norm_num⟩, p := 711479, hp := Block57088.hp711479, r := 562320, t := 553747, hrt := by decide, hc1 := Block57088.hc1711479, hpExp := Block57088.hpExp711479, ht := by decide },
  { original := ⟨57198, by norm_num⟩, p := 711497, hp := Block57088.hp711497, r := 79448, t := 449032, hrt := by decide, hc1 := Block57088.hc1711497, hpExp := Block57088.hpExp711497, ht := by decide },
  { original := ⟨57199, by norm_num⟩, p := 711497, hp := Block57088.hp711497, r := 183430, t := 412435, hrt := by decide, hc1 := Block57088.hc1711497, hpExp := Block57088.hpExp711497, ht := by decide },
  { original := ⟨57200, by norm_num⟩, p := 711497, hp := Block57088.hp711497, r := 200653, t := 561527, hrt := by decide, hc1 := Block57088.hc1711497, hpExp := Block57088.hpExp711497, ht := by decide },
  { original := ⟨57201, by norm_num⟩, p := 711499, hp := Block57088.hp711499, r := 419609, t := 253884, hrt := by decide, hc1 := Block57088.hc1711499, hpExp := Block57088.hpExp711499, ht := by decide },
  { original := ⟨57202, by norm_num⟩, p := 711523, hp := Block57088.hp711523, r := 119280, t := 295582, hrt := by decide, hc1 := Block57088.hc1711523, hpExp := Block57088.hpExp711523, ht := by decide },
  { original := ⟨57203, by norm_num⟩, p := 711523, hp := Block57088.hp711523, r := 325432, t := 95363, hrt := by decide, hc1 := Block57088.hc1711523, hpExp := Block57088.hpExp711523, ht := by decide },
  { original := ⟨57204, by norm_num⟩, p := 711523, hp := Block57088.hp711523, r := 390297, t := 320578, hrt := by decide, hc1 := Block57088.hc1711523, hpExp := Block57088.hpExp711523, ht := by decide },
  { original := ⟨57205, by norm_num⟩, p := 711539, hp := Block57088.hp711539, r := 264439, t := 230492, hrt := by decide, hc1 := Block57088.hc1711539, hpExp := Block57088.hpExp711539, ht := by decide },
  { original := ⟨57206, by norm_num⟩, p := 711539, hp := Block57088.hp711539, r := 551160, t := 79603, hrt := by decide, hc1 := Block57088.hc1711539, hpExp := Block57088.hpExp711539, ht := by decide },
  { original := ⟨57207, by norm_num⟩, p := 711539, hp := Block57088.hp711539, r := 670255, t := 401444, hrt := by decide, hc1 := Block57088.hc1711539, hpExp := Block57088.hpExp711539, ht := by decide },
  { original := ⟨57208, by norm_num⟩, p := 711583, hp := Block57088.hp711583, r := 314411, t := 399678, hrt := by decide, hc1 := Block57088.hc1711583, hpExp := Block57088.hpExp711583, ht := by decide },
  { original := ⟨57209, by norm_num⟩, p := 711583, hp := Block57088.hp711583, r := 324639, t := 597136, hrt := by decide, hc1 := Block57088.hc1711583, hpExp := Block57088.hpExp711583, ht := by decide },
  { original := ⟨57210, by norm_num⟩, p := 711583, hp := Block57088.hp711583, r := 665411, t := 426352, hrt := by decide, hc1 := Block57088.hc1711583, hpExp := Block57088.hpExp711583, ht := by decide },
  { original := ⟨57211, by norm_num⟩, p := 711589, hp := Block57088.hp711589, r := 674245, t := 360481, hrt := by decide, hc1 := Block57088.hc1711589, hpExp := Block57088.hpExp711589, ht := by decide },
  { original := ⟨57212, by norm_num⟩, p := 711617, hp := Block57088.hp711617, r := 220331, t := 90604, hrt := by decide, hc1 := Block57088.hc1711617, hpExp := Block57088.hpExp711617, ht := by decide },
  { original := ⟨57213, by norm_num⟩, p := 711629, hp := Block57088.hp711629, r := 199824, t := 131042, hrt := by decide, hc1 := Block57088.hc1711629, hpExp := Block57088.hpExp711629, ht := by decide },
  { original := ⟨57214, by norm_num⟩, p := 711649, hp := Block57088.hp711649, r := 154925, t := 179088, hrt := by decide, hc1 := Block57088.hc1711649, hpExp := Block57088.hpExp711649, ht := by decide },
  { original := ⟨57215, by norm_num⟩, p := 711649, hp := Block57088.hp711649, r := 373610, t := 45995, hrt := by decide, hc1 := Block57088.hc1711649, hpExp := Block57088.hpExp711649, ht := by decide },
  { original := ⟨57216, by norm_num⟩, p := 711649, hp := Block57088.hp711649, r := 607945, t := 486566, hrt := by decide, hc1 := Block57088.hc1711649, hpExp := Block57088.hpExp711649, ht := by decide },
  { original := ⟨57217, by norm_num⟩, p := 711653, hp := Block57088.hp711653, r := 108491, t := 212179, hrt := by decide, hc1 := Block57088.hc1711653, hpExp := Block57088.hpExp711653, ht := by decide },
  { original := ⟨57218, by norm_num⟩, p := 711679, hp := Block57088.hp711679, r := 502643, t := 556216, hrt := by decide, hc1 := Block57088.hc1711679, hpExp := Block57088.hpExp711679, ht := by decide },
  { original := ⟨57219, by norm_num⟩, p := 711691, hp := Block57088.hp711691, r := 428930, t := 391816, hrt := by decide, hc1 := Block57088.hc1711691, hpExp := Block57088.hpExp711691, ht := by decide },
  { original := ⟨57220, by norm_num⟩, p := 711707, hp := Block57088.hp711707, r := 433291, t := 15474, hrt := by decide, hc1 := Block57088.hc1711707, hpExp := Block57088.hpExp711707, ht := by decide },
  { original := ⟨57221, by norm_num⟩, p := 711707, hp := Block57088.hp711707, r := 488871, t := 71577, hrt := by decide, hc1 := Block57088.hc1711707, hpExp := Block57088.hpExp711707, ht := by decide },
  { original := ⟨57222, by norm_num⟩, p := 711707, hp := Block57088.hp711707, r := 696728, t := 624656, hrt := by decide, hc1 := Block57088.hc1711707, hpExp := Block57088.hpExp711707, ht := by decide },
  { original := ⟨57223, by norm_num⟩, p := 711709, hp := Block57088.hp711709, r := 112113, t := 181696, hrt := by decide, hc1 := Block57088.hc1711709, hpExp := Block57088.hpExp711709, ht := by decide },
  { original := ⟨57224, by norm_num⟩, p := 711709, hp := Block57088.hp711709, r := 384873, t := 471941, hrt := by decide, hc1 := Block57088.hc1711709, hpExp := Block57088.hpExp711709, ht := by decide },
  { original := ⟨57225, by norm_num⟩, p := 711709, hp := Block57088.hp711709, r := 651664, t := 58072, hrt := by decide, hc1 := Block57088.hc1711709, hpExp := Block57088.hpExp711709, ht := by decide },
  { original := ⟨57226, by norm_num⟩, p := 711713, hp := Block57088.hp711713, r := 610257, t := 176259, hrt := by decide, hc1 := Block57088.hc1711713, hpExp := Block57088.hpExp711713, ht := by decide },
  { original := ⟨57227, by norm_num⟩, p := 711731, hp := Block57088.hp711731, r := 347501, t := 443821, hrt := by decide, hc1 := Block57088.hc1711731, hpExp := Block57088.hpExp711731, ht := by decide },
  { original := ⟨57228, by norm_num⟩, p := 711731, hp := Block57088.hp711731, r := 458071, t := 256758, hrt := by decide, hc1 := Block57088.hc1711731, hpExp := Block57088.hpExp711731, ht := by decide },
  { original := ⟨57229, by norm_num⟩, p := 711731, hp := Block57088.hp711731, r := 644557, t := 11152, hrt := by decide, hc1 := Block57088.hc1711731, hpExp := Block57088.hpExp711731, ht := by decide },
  { original := ⟨57230, by norm_num⟩, p := 711749, hp := Block57088.hp711749, r := 9981, t := 282554, hrt := by decide, hc1 := Block57088.hc1711749, hpExp := Block57088.hpExp711749, ht := by decide },
  { original := ⟨57231, by norm_num⟩, p := 711757, hp := Block57088.hp711757, r := 100169, t := 648898, hrt := by decide, hc1 := Block57088.hc1711757, hpExp := Block57088.hpExp711757, ht := by decide },
  { original := ⟨57232, by norm_num⟩, p := 711793, hp := Block57088.hp711793, r := 83637, t := 542033, hrt := by decide, hc1 := Block57088.hc1711793, hpExp := Block57088.hpExp711793, ht := by decide },
  { original := ⟨57233, by norm_num⟩, p := 711811, hp := Block57088.hp711811, r := 221975, t := 72693, hrt := by decide, hc1 := Block57088.hc1711811, hpExp := Block57088.hpExp711811, ht := by decide },
  { original := ⟨57234, by norm_num⟩, p := 711817, hp := Block57088.hp711817, r := 19284, t := 280199, hrt := by decide, hc1 := Block57088.hc1711817, hpExp := Block57088.hpExp711817, ht := by decide },
  { original := ⟨57235, by norm_num⟩, p := 711829, hp := Block57088.hp711829, r := 603630, t := 43134, hrt := by decide, hc1 := Block57088.hc1711829, hpExp := Block57088.hpExp711829, ht := by decide },
  { original := ⟨57236, by norm_num⟩, p := 711839, hp := Block57088.hp711839, r := 481930, t := 45784, hrt := by decide, hc1 := Block57088.hc1711839, hpExp := Block57088.hpExp711839, ht := by decide },
  { original := ⟨57237, by norm_num⟩, p := 711859, hp := Block57088.hp711859, r := 684708, t := 515549, hrt := by decide, hc1 := Block57088.hc1711859, hpExp := Block57088.hpExp711859, ht := by decide },
  { original := ⟨57238, by norm_num⟩, p := 711877, hp := Block57088.hp711877, r := 50567, t := 339931, hrt := by decide, hc1 := Block57088.hc1711877, hpExp := Block57088.hpExp711877, ht := by decide },
  { original := ⟨57239, by norm_num⟩, p := 711877, hp := Block57088.hp711877, r := 318174, t := 602710, hrt := by decide, hc1 := Block57088.hc1711877, hpExp := Block57088.hpExp711877, ht := by decide },
  { original := ⟨57240, by norm_num⟩, p := 711877, hp := Block57088.hp711877, r := 512294, t := 481113, hrt := by decide, hc1 := Block57088.hc1711877, hpExp := Block57088.hpExp711877, ht := by decide },
  { original := ⟨57241, by norm_num⟩, p := 711923, hp := Block57088.hp711923, r := 607263, t := 571195, hrt := by decide, hc1 := Block57088.hc1711923, hpExp := Block57088.hpExp711923, ht := by decide },
  { original := ⟨57242, by norm_num⟩, p := 711929, hp := Block57088.hp711929, r := 492533, t := 601136, hrt := by decide, hc1 := Block57088.hc1711929, hpExp := Block57088.hpExp711929, ht := by decide },
  { original := ⟨57243, by norm_num⟩, p := 711929, hp := Block57088.hp711929, r := 541264, t := 241612, hrt := by decide, hc1 := Block57088.hc1711929, hpExp := Block57088.hpExp711929, ht := by decide },
  { original := ⟨57244, by norm_num⟩, p := 711929, hp := Block57088.hp711929, r := 617691, t := 581110, hrt := by decide, hc1 := Block57088.hc1711929, hpExp := Block57088.hpExp711929, ht := by decide },
  { original := ⟨57245, by norm_num⟩, p := 711967, hp := Block57088.hp711967, r := 60285, t := 79994, hrt := by decide, hc1 := Block57088.hc1711967, hpExp := Block57088.hpExp711967, ht := by decide },
  { original := ⟨57246, by norm_num⟩, p := 711967, hp := Block57088.hp711967, r := 438256, t := 476404, hrt := by decide, hc1 := Block57088.hc1711967, hpExp := Block57088.hpExp711967, ht := by decide },
  { original := ⟨57247, by norm_num⟩, p := 711967, hp := Block57088.hp711967, r := 662867, t := 155569, hrt := by decide, hc1 := Block57088.hc1711967, hpExp := Block57088.hpExp711967, ht := by decide },
  { original := ⟨57248, by norm_num⟩, p := 711983, hp := Block57088.hp711983, r := 640083, t := 133511, hrt := by decide, hc1 := Block57088.hc1711983, hpExp := Block57088.hpExp711983, ht := by decide },
  { original := ⟨57249, by norm_num⟩, p := 712007, hp := Block57088.hp712007, r := 609503, t := 5192, hrt := by decide, hc1 := Block57088.hc1712007, hpExp := Block57088.hpExp712007, ht := by decide },
  { original := ⟨57250, by norm_num⟩, p := 712021, hp := Block57088.hp712021, r := 269156, t := 237592, hrt := by decide, hc1 := Block57088.hc1712021, hpExp := Block57088.hpExp712021, ht := by decide },
  { original := ⟨57251, by norm_num⟩, p := 712067, hp := Block57088.hp712067, r := 7916, t := 264738, hrt := by decide, hc1 := Block57088.hc1712067, hpExp := Block57088.hpExp712067, ht := by decide },
  { original := ⟨57252, by norm_num⟩, p := 712067, hp := Block57088.hp712067, r := 120646, t := 35377, hrt := by decide, hc1 := Block57088.hc1712067, hpExp := Block57088.hpExp712067, ht := by decide },
  { original := ⟨57253, by norm_num⟩, p := 712067, hp := Block57088.hp712067, r := 508655, t := 411952, hrt := by decide, hc1 := Block57088.hc1712067, hpExp := Block57088.hpExp712067, ht := by decide },
  { original := ⟨57254, by norm_num⟩, p := 712093, hp := Block57088.hp712093, r := 74894, t := 324855, hrt := by decide, hc1 := Block57088.hc1712093, hpExp := Block57088.hpExp712093, ht := by decide },
  { original := ⟨57255, by norm_num⟩, p := 712093, hp := Block57088.hp712093, r := 286999, t := 702521, hrt := by decide, hc1 := Block57088.hc1712093, hpExp := Block57088.hpExp712093, ht := by decide },
  { original := ⟨57256, by norm_num⟩, p := 712093, hp := Block57088.hp712093, r := 587307, t := 396810, hrt := by decide, hc1 := Block57088.hc1712093, hpExp := Block57088.hpExp712093, ht := by decide },
  { original := ⟨57257, by norm_num⟩, p := 712109, hp := Block57088.hp712109, r := 374931, t := 217159, hrt := by decide, hc1 := Block57088.hc1712109, hpExp := Block57088.hpExp712109, ht := by decide },
  { original := ⟨57258, by norm_num⟩, p := 712109, hp := Block57088.hp712109, r := 388588, t := 247887, hrt := by decide, hc1 := Block57088.hc1712109, hpExp := Block57088.hpExp712109, ht := by decide },
  { original := ⟨57259, by norm_num⟩, p := 712109, hp := Block57088.hp712109, r := 432717, t := 247063, hrt := by decide, hc1 := Block57088.hc1712109, hpExp := Block57088.hpExp712109, ht := by decide },
  { original := ⟨57260, by norm_num⟩, p := 712121, hp := Block57088.hp712121, r := 151675, t := 263486, hrt := by decide, hc1 := Block57088.hc1712121, hpExp := Block57088.hpExp712121, ht := by decide },
  { original := ⟨57261, by norm_num⟩, p := 712133, hp := Block57088.hp712133, r := 115470, t := 139123, hrt := by decide, hc1 := Block57088.hc1712133, hpExp := Block57088.hpExp712133, ht := by decide },
  { original := ⟨57262, by norm_num⟩, p := 712157, hp := Block57088.hp712157, r := 405456, t := 419156, hrt := by decide, hc1 := Block57088.hc1712157, hpExp := Block57088.hpExp712157, ht := by decide },
  { original := ⟨57263, by norm_num⟩, p := 712183, hp := Block57088.hp712183, r := 582296, t := 576013, hrt := by decide, hc1 := Block57088.hc1712183, hpExp := Block57088.hpExp712183, ht := by decide },
  { original := ⟨57264, by norm_num⟩, p := 712199, hp := Block57088.hp712199, r := 158538, t := 227127, hrt := by decide, hc1 := Block57088.hc1712199, hpExp := Block57088.hpExp712199, ht := by decide },
  { original := ⟨57265, by norm_num⟩, p := 712219, hp := Block57088.hp712219, r := 457710, t := 14316, hrt := by decide, hc1 := Block57088.hc1712219, hpExp := Block57088.hpExp712219, ht := by decide },
  { original := ⟨57266, by norm_num⟩, p := 712219, hp := Block57088.hp712219, r := 561285, t := 360206, hrt := by decide, hc1 := Block57088.hc1712219, hpExp := Block57088.hpExp712219, ht := by decide },
  { original := ⟨57267, by norm_num⟩, p := 712219, hp := Block57088.hp712219, r := 569257, t := 337697, hrt := by decide, hc1 := Block57088.hc1712219, hpExp := Block57088.hpExp712219, ht := by decide },
  { original := ⟨57268, by norm_num⟩, p := 712279, hp := Block57088.hp712279, r := 19603, t := 175316, hrt := by decide, hc1 := Block57088.hc1712279, hpExp := Block57088.hpExp712279, ht := by decide },
  { original := ⟨57269, by norm_num⟩, p := 712289, hp := Block57088.hp712289, r := 625221, t := 607799, hrt := by decide, hc1 := Block57088.hc1712289, hpExp := Block57088.hpExp712289, ht := by decide },
  { original := ⟨57270, by norm_num⟩, p := 712301, hp := Block57088.hp712301, r := 527423, t := 139624, hrt := by decide, hc1 := Block57088.hc1712301, hpExp := Block57088.hpExp712301, ht := by decide },
  { original := ⟨57271, by norm_num⟩, p := 712303, hp := Block57088.hp712303, r := 204853, t := 647068, hrt := by decide, hc1 := Block57088.hc1712303, hpExp := Block57088.hpExp712303, ht := by decide },
  { original := ⟨57272, by norm_num⟩, p := 712319, hp := Block57088.hp712319, r := 464066, t := 291619, hrt := by decide, hc1 := Block57088.hc1712319, hpExp := Block57088.hpExp712319, ht := by decide },
  { original := ⟨57273, by norm_num⟩, p := 712331, hp := Block57088.hp712331, r := 123952, t := 108531, hrt := by decide, hc1 := Block57088.hc1712331, hpExp := Block57088.hpExp712331, ht := by decide },
  { original := ⟨57274, by norm_num⟩, p := 712331, hp := Block57088.hp712331, r := 361700, t := 476177, hrt := by decide, hc1 := Block57088.hc1712331, hpExp := Block57088.hpExp712331, ht := by decide },
  { original := ⟨57275, by norm_num⟩, p := 712331, hp := Block57088.hp712331, r := 411891, t := 127623, hrt := by decide, hc1 := Block57088.hc1712331, hpExp := Block57088.hpExp712331, ht := by decide },
  { original := ⟨57276, by norm_num⟩, p := 712339, hp := Block57088.hp712339, r := 675249, t := 709705, hrt := by decide, hc1 := Block57088.hc1712339, hpExp := Block57088.hpExp712339, ht := by decide },
  { original := ⟨57277, by norm_num⟩, p := 712357, hp := Block57088.hp712357, r := 358137, t := 176133, hrt := by decide, hc1 := Block57088.hc1712357, hpExp := Block57088.hpExp712357, ht := by decide },
  { original := ⟨57278, by norm_num⟩, p := 712417, hp := Block57088.hp712417, r := 556340, t := 485866, hrt := by decide, hc1 := Block57088.hc1712417, hpExp := Block57088.hpExp712417, ht := by decide },
  { original := ⟨57279, by norm_num⟩, p := 712429, hp := Block57088.hp712429, r := 423917, t := 563821, hrt := by decide, hc1 := Block57088.hc1712429, hpExp := Block57088.hpExp712429, ht := by decide },
  { original := ⟨57280, by norm_num⟩, p := 712433, hp := Block57088.hp712433, r := 37952, t := 514046, hrt := by decide, hc1 := Block57088.hc1712433, hpExp := Block57088.hpExp712433, ht := by decide },
  { original := ⟨57281, by norm_num⟩, p := 712447, hp := Block57088.hp712447, r := 263064, t := 355403, hrt := by decide, hc1 := Block57088.hc1712447, hpExp := Block57088.hpExp712447, ht := by decide },
  { original := ⟨57282, by norm_num⟩, p := 712483, hp := Block57088.hp712483, r := 1894, t := 73863, hrt := by decide, hc1 := Block57088.hc1712483, hpExp := Block57088.hpExp712483, ht := by decide },
  { original := ⟨57283, by norm_num⟩, p := 712489, hp := Block57088.hp712489, r := 91206, t := 679552, hrt := by decide, hc1 := Block57088.hc1712489, hpExp := Block57088.hpExp712489, ht := by decide },
  { original := ⟨57284, by norm_num⟩, p := 712489, hp := Block57088.hp712489, r := 424776, t := 208380, hrt := by decide, hc1 := Block57088.hc1712489, hpExp := Block57088.hpExp712489, ht := by decide },
  { original := ⟨57285, by norm_num⟩, p := 712489, hp := Block57088.hp712489, r := 509455, t := 537046, hrt := by decide, hc1 := Block57088.hc1712489, hpExp := Block57088.hpExp712489, ht := by decide },
  { original := ⟨57286, by norm_num⟩, p := 712499, hp := Block57088.hp712499, r := 348957, t := 65837, hrt := by decide, hc1 := Block57088.hc1712499, hpExp := Block57088.hpExp712499, ht := by decide },
  { original := ⟨57287, by norm_num⟩, p := 712507, hp := Block57088.hp712507, r := 457703, t := 274596, hrt := by decide, hc1 := Block57088.hc1712507, hpExp := Block57088.hpExp712507, ht := by decide },
  { original := ⟨57288, by norm_num⟩, p := 712511, hp := Block57088.hp712511, r := 160075, t := 259709, hrt := by decide, hc1 := Block57088.hc1712511, hpExp := Block57088.hpExp712511, ht := by decide },
  { original := ⟨57289, by norm_num⟩, p := 712511, hp := Block57088.hp712511, r := 213808, t := 263114, hrt := by decide, hc1 := Block57088.hc1712511, hpExp := Block57088.hpExp712511, ht := by decide },
  { original := ⟨57290, by norm_num⟩, p := 712511, hp := Block57088.hp712511, r := 229645, t := 189688, hrt := by decide, hc1 := Block57088.hc1712511, hpExp := Block57088.hpExp712511, ht := by decide },
  { original := ⟨57291, by norm_num⟩, p := 712561, hp := Block57088.hp712561, r := 1755, t := 450586, hrt := by decide, hc1 := Block57088.hc1712561, hpExp := Block57088.hpExp712561, ht := by decide },
  { original := ⟨57292, by norm_num⟩, p := 712561, hp := Block57088.hp712561, r := 141586, t := 343434, hrt := by decide, hc1 := Block57088.hc1712561, hpExp := Block57088.hpExp712561, ht := by decide },
  { original := ⟨57293, by norm_num⟩, p := 712561, hp := Block57088.hp712561, r := 493616, t := 631102, hrt := by decide, hc1 := Block57088.hc1712561, hpExp := Block57088.hpExp712561, ht := by decide },
  { original := ⟨57294, by norm_num⟩, p := 712571, hp := Block57088.hp712571, r := 285057, t := 354812, hrt := by decide, hc1 := Block57088.hc1712571, hpExp := Block57088.hpExp712571, ht := by decide },
  { original := ⟨57295, by norm_num⟩, p := 712603, hp := Block57088.hp712603, r := 71514, t := 91289, hrt := by decide, hc1 := Block57088.hc1712603, hpExp := Block57088.hpExp712603, ht := by decide },
  { original := ⟨57296, by norm_num⟩, p := 712651, hp := Block57088.hp712651, r := 406046, t := 7576, hrt := by decide, hc1 := Block57088.hc1712651, hpExp := Block57088.hpExp712651, ht := by decide },
  { original := ⟨57297, by norm_num⟩, p := 712669, hp := Block57088.hp712669, r := 519323, t := 680552, hrt := by decide, hc1 := Block57088.hc1712669, hpExp := Block57088.hpExp712669, ht := by decide },
  { original := ⟨57298, by norm_num⟩, p := 712681, hp := Block57088.hp712681, r := 151549, t := 197494, hrt := by decide, hc1 := Block57088.hc1712681, hpExp := Block57088.hpExp712681, ht := by decide },
  { original := ⟨57299, by norm_num⟩, p := 712687, hp := Block57088.hp712687, r := 104815, t := 260481, hrt := by decide, hc1 := Block57088.hc1712687, hpExp := Block57088.hpExp712687, ht := by decide },
  { original := ⟨57300, by norm_num⟩, p := 712693, hp := Block57088.hp712693, r := 503785, t := 702115, hrt := by decide, hc1 := Block57088.hc1712693, hpExp := Block57088.hpExp712693, ht := by decide },
  { original := ⟨57301, by norm_num⟩, p := 712697, hp := Block57088.hp712697, r := 386625, t := 698862, hrt := by decide, hc1 := Block57088.hc1712697, hpExp := Block57088.hpExp712697, ht := by decide },
  { original := ⟨57302, by norm_num⟩, p := 712711, hp := Block57088.hp712711, r := 228843, t := 374369, hrt := by decide, hc1 := Block57088.hc1712711, hpExp := Block57088.hpExp712711, ht := by decide },
  { original := ⟨57303, by norm_num⟩, p := 712711, hp := Block57088.hp712711, r := 455029, t := 253774, hrt := by decide, hc1 := Block57088.hc1712711, hpExp := Block57088.hpExp712711, ht := by decide },
  { original := ⟨57304, by norm_num⟩, p := 712711, hp := Block57088.hp712711, r := 639350, t := 84568, hrt := by decide, hc1 := Block57088.hc1712711, hpExp := Block57088.hpExp712711, ht := by decide },
  { original := ⟨57305, by norm_num⟩, p := 712781, hp := Block57088.hp712781, r := 128535, t := 352653, hrt := by decide, hc1 := Block57088.hc1712781, hpExp := Block57088.hpExp712781, ht := by decide },
  { original := ⟨57306, by norm_num⟩, p := 712781, hp := Block57088.hp712781, r := 402213, t := 393372, hrt := by decide, hc1 := Block57088.hc1712781, hpExp := Block57088.hpExp712781, ht := by decide },
  { original := ⟨57307, by norm_num⟩, p := 712781, hp := Block57088.hp712781, r := 703128, t := 679537, hrt := by decide, hc1 := Block57088.hc1712781, hpExp := Block57088.hpExp712781, ht := by decide },
  { original := ⟨57308, by norm_num⟩, p := 712819, hp := Block57088.hp712819, r := 458906, t := 266419, hrt := by decide, hc1 := Block57088.hc1712819, hpExp := Block57088.hpExp712819, ht := by decide },
  { original := ⟨57309, by norm_num⟩, p := 712837, hp := Block57088.hp712837, r := 600583, t := 301957, hrt := by decide, hc1 := Block57088.hc1712837, hpExp := Block57088.hpExp712837, ht := by decide },
  { original := ⟨57310, by norm_num⟩, p := 712841, hp := Block57088.hp712841, r := 430059, t := 192691, hrt := by decide, hc1 := Block57088.hc1712841, hpExp := Block57088.hpExp712841, ht := by decide },
  { original := ⟨57311, by norm_num⟩, p := 712847, hp := Block57088.hp712847, r := 152346, t := 306430, hrt := by decide, hc1 := Block57088.hc1712847, hpExp := Block57088.hpExp712847, ht := by decide },
  { original := ⟨57312, by norm_num⟩, p := 712883, hp := Block57088.hp712883, r := 459339, t := 3202, hrt := by decide, hc1 := Block57088.hc1712883, hpExp := Block57088.hpExp712883, ht := by decide },
  { original := ⟨57313, by norm_num⟩, p := 712883, hp := Block57088.hp712883, r := 461350, t := 705257, hrt := by decide, hc1 := Block57088.hc1712883, hpExp := Block57088.hpExp712883, ht := by decide },
  { original := ⟨57314, by norm_num⟩, p := 712883, hp := Block57088.hp712883, r := 488212, t := 4424, hrt := by decide, hc1 := Block57088.hc1712883, hpExp := Block57088.hpExp712883, ht := by decide },
  { original := ⟨57315, by norm_num⟩, p := 712891, hp := Block57088.hp712891, r := 12555, t := 348647, hrt := by decide, hc1 := Block57088.hc1712891, hpExp := Block57088.hpExp712891, ht := by decide },
  { original := ⟨57316, by norm_num⟩, p := 712909, hp := Block57088.hp712909, r := 490579, t := 614847, hrt := by decide, hc1 := Block57088.hc1712909, hpExp := Block57088.hpExp712909, ht := by decide },
  { original := ⟨57317, by norm_num⟩, p := 712913, hp := Block57088.hp712913, r := 179186, t := 209247, hrt := by decide, hc1 := Block57088.hc1712913, hpExp := Block57088.hpExp712913, ht := by decide },
  { original := ⟨57318, by norm_num⟩, p := 712927, hp := Block57088.hp712927, r := 100211, t := 683300, hrt := by decide, hc1 := Block57088.hc1712927, hpExp := Block57088.hpExp712927, ht := by decide },
  { original := ⟨57319, by norm_num⟩, p := 712927, hp := Block57088.hp712927, r := 307364, t := 535915, hrt := by decide, hc1 := Block57088.hc1712927, hpExp := Block57088.hpExp712927, ht := by decide },
  { original := ⟨57320, by norm_num⟩, p := 712927, hp := Block57088.hp712927, r := 447631, t := 206639, hrt := by decide, hc1 := Block57088.hc1712927, hpExp := Block57088.hpExp712927, ht := by decide },
  { original := ⟨57321, by norm_num⟩, p := 712939, hp := Block57088.hp712939, r := 446683, t := 95003, hrt := by decide, hc1 := Block57088.hc1712939, hpExp := Block57088.hpExp712939, ht := by decide },
  { original := ⟨57322, by norm_num⟩, p := 712951, hp := Block57088.hp712951, r := 424570, t := 227547, hrt := by decide, hc1 := Block57088.hc1712951, hpExp := Block57088.hpExp712951, ht := by decide },
  { original := ⟨57323, by norm_num⟩, p := 712973, hp := Block57088.hp712973, r := 565467, t := 347179, hrt := by decide, hc1 := Block57088.hc1712973, hpExp := Block57088.hpExp712973, ht := by decide },
  { original := ⟨57324, by norm_num⟩, p := 712981, hp := Block57088.hp712981, r := 410664, t := 920, hrt := by decide, hc1 := Block57088.hc1712981, hpExp := Block57088.hpExp712981, ht := by decide },
  { original := ⟨57325, by norm_num⟩, p := 713021, hp := Block57088.hp713021, r := 257119, t := 603094, hrt := by decide, hc1 := Block57088.hc1713021, hpExp := Block57088.hpExp713021, ht := by decide },
  { original := ⟨57326, by norm_num⟩, p := 713039, hp := Block57088.hp713039, r := 207086, t := 304078, hrt := by decide, hc1 := Block57088.hc1713039, hpExp := Block57088.hpExp713039, ht := by decide },
  { original := ⟨57327, by norm_num⟩, p := 713059, hp := Block57088.hp713059, r := 36123, t := 419616, hrt := by decide, hc1 := Block57088.hc1713059, hpExp := Block57088.hpExp713059, ht := by decide },
  { original := ⟨57328, by norm_num⟩, p := 713107, hp := Block57088.hp713107, r := 517910, t := 569080, hrt := by decide, hc1 := Block57088.hc1713107, hpExp := Block57088.hpExp713107, ht := by decide },
  { original := ⟨57329, by norm_num⟩, p := 713117, hp := Block57088.hp713117, r := 7990, t := 431418, hrt := by decide, hc1 := Block57088.hc1713117, hpExp := Block57088.hpExp713117, ht := by decide },
  { original := ⟨57330, by norm_num⟩, p := 713117, hp := Block57088.hp713117, r := 60956, t := 46300, hrt := by decide, hc1 := Block57088.hc1713117, hpExp := Block57088.hpExp713117, ht := by decide },
  { original := ⟨57331, by norm_num⟩, p := 713117, hp := Block57088.hp713117, r := 687538, t := 235399, hrt := by decide, hc1 := Block57088.hc1713117, hpExp := Block57088.hpExp713117, ht := by decide },
  { original := ⟨57332, by norm_num⟩, p := 713129, hp := Block57088.hp713129, r := 451864, t := 438748, hrt := by decide, hc1 := Block57088.hc1713129, hpExp := Block57088.hpExp713129, ht := by decide },
  { original := ⟨57333, by norm_num⟩, p := 713129, hp := Block57088.hp713129, r := 581127, t := 652204, hrt := by decide, hc1 := Block57088.hc1713129, hpExp := Block57088.hpExp713129, ht := by decide },
  { original := ⟨57334, by norm_num⟩, p := 713129, hp := Block57088.hp713129, r := 669742, t := 335306, hrt := by decide, hc1 := Block57088.hc1713129, hpExp := Block57088.hpExp713129, ht := by decide },
  { original := ⟨57335, by norm_num⟩, p := 713147, hp := Block57088.hp713147, r := 139186, t := 519142, hrt := by decide, hc1 := Block57088.hc1713147, hpExp := Block57088.hpExp713147, ht := by decide },
  { original := ⟨57336, by norm_num⟩, p := 713147, hp := Block57088.hp713147, r := 530601, t := 440451, hrt := by decide, hc1 := Block57088.hc1713147, hpExp := Block57088.hpExp713147, ht := by decide },
  { original := ⟨57337, by norm_num⟩, p := 713147, hp := Block57088.hp713147, r := 544671, t := 466701, hrt := by decide, hc1 := Block57088.hc1713147, hpExp := Block57088.hpExp713147, ht := by decide },
  { original := ⟨57338, by norm_num⟩, p := 713159, hp := Block57088.hp713159, r := 10706, t := 25984, hrt := by decide, hc1 := Block57088.hc1713159, hpExp := Block57088.hpExp713159, ht := by decide },
  { original := ⟨57339, by norm_num⟩, p := 713159, hp := Block57088.hp713159, r := 107667, t := 640554, hrt := by decide, hc1 := Block57088.hc1713159, hpExp := Block57088.hpExp713159, ht := by decide },
  { original := ⟨57340, by norm_num⟩, p := 713159, hp := Block57088.hp713159, r := 241273, t := 46621, hrt := by decide, hc1 := Block57088.hc1713159, hpExp := Block57088.hpExp713159, ht := by decide },
  { original := ⟨57341, by norm_num⟩, p := 713171, hp := Block57088.hp713171, r := 447984, t := 576599, hrt := by decide, hc1 := Block57088.hc1713171, hpExp := Block57088.hpExp713171, ht := by decide },
  { original := ⟨57342, by norm_num⟩, p := 713177, hp := Block57088.hp713177, r := 12649, t := 383951, hrt := by decide, hc1 := Block57088.hc1713177, hpExp := Block57088.hpExp713177, ht := by decide },
  { original := ⟨57343, by norm_num⟩, p := 713189, hp := Block57088.hp713189, r := 423510, t := 681682, hrt := by decide, hc1 := Block57088.hc1713189, hpExp := Block57088.hpExp713189, ht := by decide },
  { original := ⟨57344, by norm_num⟩, p := 713191, hp := Block57088.hp713191, r := 241218, t := 561701, hrt := by decide, hc1 := Block57088.hc1713191, hpExp := Block57088.hpExp713191, ht := by decide },
  { original := ⟨57345, by norm_num⟩, p := 713227, hp := Block57088.hp713227, r := 287452, t := 587415, hrt := by decide, hc1 := Block57088.hc1713227, hpExp := Block57088.hpExp713227, ht := by decide },
  { original := ⟨57346, by norm_num⟩, p := 713233, hp := Block57088.hp713233, r := 429663, t := 168031, hrt := by decide, hc1 := Block57088.hc1713233, hpExp := Block57088.hpExp713233, ht := by decide },
  { original := ⟨57347, by norm_num⟩, p := 713239, hp := Block57088.hp713239, r := 500298, t := 313704, hrt := by decide, hc1 := Block57088.hc1713239, hpExp := Block57088.hpExp713239, ht := by decide },
  { original := ⟨57348, by norm_num⟩, p := 713239, hp := Block57088.hp713239, r := 539432, t := 108812, hrt := by decide, hc1 := Block57088.hc1713239, hpExp := Block57088.hpExp713239, ht := by decide },
  { original := ⟨57349, by norm_num⟩, p := 713239, hp := Block57088.hp713239, r := 584466, t := 290723, hrt := by decide, hc1 := Block57088.hc1713239, hpExp := Block57088.hpExp713239, ht := by decide },
  { original := ⟨57350, by norm_num⟩, p := 713243, hp := Block57088.hp713243, r := 53978, t := 78655, hrt := by decide, hc1 := Block57088.hc1713243, hpExp := Block57088.hpExp713243, ht := by decide },
  { original := ⟨57351, by norm_num⟩, p := 713243, hp := Block57088.hp713243, r := 151532, t := 462043, hrt := by decide, hc1 := Block57088.hc1713243, hpExp := Block57088.hpExp713243, ht := by decide },
  { original := ⟨57352, by norm_num⟩, p := 713243, hp := Block57088.hp713243, r := 395746, t := 172545, hrt := by decide, hc1 := Block57088.hc1713243, hpExp := Block57088.hpExp713243, ht := by decide },
  { original := ⟨57353, by norm_num⟩, p := 713261, hp := Block57088.hp713261, r := 626444, t := 560203, hrt := by decide, hc1 := Block57088.hc1713261, hpExp := Block57088.hpExp713261, ht := by decide },
  { original := ⟨57354, by norm_num⟩, p := 713267, hp := Block57088.hp713267, r := 361578, t := 507979, hrt := by decide, hc1 := Block57088.hc1713267, hpExp := Block57088.hpExp713267, ht := by decide },
  { original := ⟨57355, by norm_num⟩, p := 713281, hp := Block57088.hp713281, r := 271466, t := 281700, hrt := by decide, hc1 := Block57088.hc1713281, hpExp := Block57088.hpExp713281, ht := by decide },
  { original := ⟨57356, by norm_num⟩, p := 713281, hp := Block57088.hp713281, r := 328983, t := 640957, hrt := by decide, hc1 := Block57088.hc1713281, hpExp := Block57088.hpExp713281, ht := by decide },
  { original := ⟨57357, by norm_num⟩, p := 713281, hp := Block57088.hp713281, r := 710501, t := 503905, hrt := by decide, hc1 := Block57088.hc1713281, hpExp := Block57088.hpExp713281, ht := by decide },
  { original := ⟨57358, by norm_num⟩, p := 713287, hp := Block57088.hp713287, r := 179927, t := 701548, hrt := by decide, hc1 := Block57088.hc1713287, hpExp := Block57088.hpExp713287, ht := by decide },
  { original := ⟨57359, by norm_num⟩, p := 713309, hp := Block57088.hp713309, r := 46811, t := 54262, hrt := by decide, hc1 := Block57088.hc1713309, hpExp := Block57088.hpExp713309, ht := by decide },
  { original := ⟨57360, by norm_num⟩, p := 713347, hp := Block57088.hp713347, r := 142222, t := 220060, hrt := by decide, hc1 := Block57088.hc1713347, hpExp := Block57088.hpExp713347, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime57088 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert57088 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert57088_original : CertSeq 57088 cert57088 := by intro i; fin_cases i <;> rfl

theorem cert57088_rawRoot (i : Fin 256) : rawEval (cert57088 i).p (cert57088 i).r = 0 := by
  exact cert_rawRoot (cert57088 i)

@[simp] theorem prime57088_absNorm (i : Fin 256) :
    (prime57088 i).asIdeal.absNorm = (cert57088 i).p := by
  simp [prime57088]

@[simp] theorem prime57088_inertiaDeg (i : Fin 256) :
    (prime57088 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime57088]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert57088_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert57088_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime57088_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime57088_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
