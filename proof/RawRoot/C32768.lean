import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block32768
theorem hp387187 : Nat.Prime 387187 := by norm_num
theorem hc1387187 : (K28Cubic.c1 : ZMod 387187) ≠ 0 := by decide
theorem hpExp387187 : ¬ 387187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387199 : Nat.Prime 387199 := by norm_num
theorem hc1387199 : (K28Cubic.c1 : ZMod 387199) ≠ 0 := by decide
theorem hpExp387199 : ¬ 387199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387203 : Nat.Prime 387203 := by norm_num
theorem hc1387203 : (K28Cubic.c1 : ZMod 387203) ≠ 0 := by decide
theorem hpExp387203 : ¬ 387203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387253 : Nat.Prime 387253 := by norm_num
theorem hc1387253 : (K28Cubic.c1 : ZMod 387253) ≠ 0 := by decide
theorem hpExp387253 : ¬ 387253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387263 : Nat.Prime 387263 := by norm_num
theorem hc1387263 : (K28Cubic.c1 : ZMod 387263) ≠ 0 := by decide
theorem hpExp387263 : ¬ 387263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387269 : Nat.Prime 387269 := by norm_num
theorem hc1387269 : (K28Cubic.c1 : ZMod 387269) ≠ 0 := by decide
theorem hpExp387269 : ¬ 387269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387281 : Nat.Prime 387281 := by norm_num
theorem hc1387281 : (K28Cubic.c1 : ZMod 387281) ≠ 0 := by decide
theorem hpExp387281 : ¬ 387281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387307 : Nat.Prime 387307 := by norm_num
theorem hc1387307 : (K28Cubic.c1 : ZMod 387307) ≠ 0 := by decide
theorem hpExp387307 : ¬ 387307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387313 : Nat.Prime 387313 := by norm_num
theorem hc1387313 : (K28Cubic.c1 : ZMod 387313) ≠ 0 := by decide
theorem hpExp387313 : ¬ 387313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387329 : Nat.Prime 387329 := by norm_num
theorem hc1387329 : (K28Cubic.c1 : ZMod 387329) ≠ 0 := by decide
theorem hpExp387329 : ¬ 387329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387341 : Nat.Prime 387341 := by norm_num
theorem hc1387341 : (K28Cubic.c1 : ZMod 387341) ≠ 0 := by decide
theorem hpExp387341 : ¬ 387341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387371 : Nat.Prime 387371 := by norm_num
theorem hc1387371 : (K28Cubic.c1 : ZMod 387371) ≠ 0 := by decide
theorem hpExp387371 : ¬ 387371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387397 : Nat.Prime 387397 := by norm_num
theorem hc1387397 : (K28Cubic.c1 : ZMod 387397) ≠ 0 := by decide
theorem hpExp387397 : ¬ 387397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387433 : Nat.Prime 387433 := by norm_num
theorem hc1387433 : (K28Cubic.c1 : ZMod 387433) ≠ 0 := by decide
theorem hpExp387433 : ¬ 387433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387437 : Nat.Prime 387437 := by norm_num
theorem hc1387437 : (K28Cubic.c1 : ZMod 387437) ≠ 0 := by decide
theorem hpExp387437 : ¬ 387437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387503 : Nat.Prime 387503 := by norm_num
theorem hc1387503 : (K28Cubic.c1 : ZMod 387503) ≠ 0 := by decide
theorem hpExp387503 : ¬ 387503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387509 : Nat.Prime 387509 := by norm_num
theorem hc1387509 : (K28Cubic.c1 : ZMod 387509) ≠ 0 := by decide
theorem hpExp387509 : ¬ 387509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387529 : Nat.Prime 387529 := by norm_num
theorem hc1387529 : (K28Cubic.c1 : ZMod 387529) ≠ 0 := by decide
theorem hpExp387529 : ¬ 387529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387551 : Nat.Prime 387551 := by norm_num
theorem hc1387551 : (K28Cubic.c1 : ZMod 387551) ≠ 0 := by decide
theorem hpExp387551 : ¬ 387551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387577 : Nat.Prime 387577 := by norm_num
theorem hc1387577 : (K28Cubic.c1 : ZMod 387577) ≠ 0 := by decide
theorem hpExp387577 : ¬ 387577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387587 : Nat.Prime 387587 := by norm_num
theorem hc1387587 : (K28Cubic.c1 : ZMod 387587) ≠ 0 := by decide
theorem hpExp387587 : ¬ 387587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387613 : Nat.Prime 387613 := by norm_num
theorem hc1387613 : (K28Cubic.c1 : ZMod 387613) ≠ 0 := by decide
theorem hpExp387613 : ¬ 387613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387631 : Nat.Prime 387631 := by norm_num
theorem hc1387631 : (K28Cubic.c1 : ZMod 387631) ≠ 0 := by decide
theorem hpExp387631 : ¬ 387631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387659 : Nat.Prime 387659 := by norm_num
theorem hc1387659 : (K28Cubic.c1 : ZMod 387659) ≠ 0 := by decide
theorem hpExp387659 : ¬ 387659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387677 : Nat.Prime 387677 := by norm_num
theorem hc1387677 : (K28Cubic.c1 : ZMod 387677) ≠ 0 := by decide
theorem hpExp387677 : ¬ 387677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387679 : Nat.Prime 387679 := by norm_num
theorem hc1387679 : (K28Cubic.c1 : ZMod 387679) ≠ 0 := by decide
theorem hpExp387679 : ¬ 387679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387683 : Nat.Prime 387683 := by norm_num
theorem hc1387683 : (K28Cubic.c1 : ZMod 387683) ≠ 0 := by decide
theorem hpExp387683 : ¬ 387683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387727 : Nat.Prime 387727 := by norm_num
theorem hc1387727 : (K28Cubic.c1 : ZMod 387727) ≠ 0 := by decide
theorem hpExp387727 : ¬ 387727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387763 : Nat.Prime 387763 := by norm_num
theorem hc1387763 : (K28Cubic.c1 : ZMod 387763) ≠ 0 := by decide
theorem hpExp387763 : ¬ 387763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387791 : Nat.Prime 387791 := by norm_num
theorem hc1387791 : (K28Cubic.c1 : ZMod 387791) ≠ 0 := by decide
theorem hpExp387791 : ¬ 387791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387799 : Nat.Prime 387799 := by norm_num
theorem hc1387799 : (K28Cubic.c1 : ZMod 387799) ≠ 0 := by decide
theorem hpExp387799 : ¬ 387799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387839 : Nat.Prime 387839 := by norm_num
theorem hc1387839 : (K28Cubic.c1 : ZMod 387839) ≠ 0 := by decide
theorem hpExp387839 : ¬ 387839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387911 : Nat.Prime 387911 := by norm_num
theorem hc1387911 : (K28Cubic.c1 : ZMod 387911) ≠ 0 := by decide
theorem hpExp387911 : ¬ 387911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387913 : Nat.Prime 387913 := by norm_num
theorem hc1387913 : (K28Cubic.c1 : ZMod 387913) ≠ 0 := by decide
theorem hpExp387913 : ¬ 387913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387917 : Nat.Prime 387917 := by norm_num
theorem hc1387917 : (K28Cubic.c1 : ZMod 387917) ≠ 0 := by decide
theorem hpExp387917 : ¬ 387917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387971 : Nat.Prime 387971 := by norm_num
theorem hc1387971 : (K28Cubic.c1 : ZMod 387971) ≠ 0 := by decide
theorem hpExp387971 : ¬ 387971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp387977 : Nat.Prime 387977 := by norm_num
theorem hc1387977 : (K28Cubic.c1 : ZMod 387977) ≠ 0 := by decide
theorem hpExp387977 : ¬ 387977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 387977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388051 : Nat.Prime 388051 := by norm_num
theorem hc1388051 : (K28Cubic.c1 : ZMod 388051) ≠ 0 := by decide
theorem hpExp388051 : ¬ 388051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388057 : Nat.Prime 388057 := by norm_num
theorem hc1388057 : (K28Cubic.c1 : ZMod 388057) ≠ 0 := by decide
theorem hpExp388057 : ¬ 388057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388067 : Nat.Prime 388067 := by norm_num
theorem hc1388067 : (K28Cubic.c1 : ZMod 388067) ≠ 0 := by decide
theorem hpExp388067 : ¬ 388067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388081 : Nat.Prime 388081 := by norm_num
theorem hc1388081 : (K28Cubic.c1 : ZMod 388081) ≠ 0 := by decide
theorem hpExp388081 : ¬ 388081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388099 : Nat.Prime 388099 := by norm_num
theorem hc1388099 : (K28Cubic.c1 : ZMod 388099) ≠ 0 := by decide
theorem hpExp388099 : ¬ 388099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388117 : Nat.Prime 388117 := by norm_num
theorem hc1388117 : (K28Cubic.c1 : ZMod 388117) ≠ 0 := by decide
theorem hpExp388117 : ¬ 388117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388169 : Nat.Prime 388169 := by norm_num
theorem hc1388169 : (K28Cubic.c1 : ZMod 388169) ≠ 0 := by decide
theorem hpExp388169 : ¬ 388169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388177 : Nat.Prime 388177 := by norm_num
theorem hc1388177 : (K28Cubic.c1 : ZMod 388177) ≠ 0 := by decide
theorem hpExp388177 : ¬ 388177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388183 : Nat.Prime 388183 := by norm_num
theorem hc1388183 : (K28Cubic.c1 : ZMod 388183) ≠ 0 := by decide
theorem hpExp388183 : ¬ 388183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388187 : Nat.Prime 388187 := by norm_num
theorem hc1388187 : (K28Cubic.c1 : ZMod 388187) ≠ 0 := by decide
theorem hpExp388187 : ¬ 388187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388211 : Nat.Prime 388211 := by norm_num
theorem hc1388211 : (K28Cubic.c1 : ZMod 388211) ≠ 0 := by decide
theorem hpExp388211 : ¬ 388211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388231 : Nat.Prime 388231 := by norm_num
theorem hc1388231 : (K28Cubic.c1 : ZMod 388231) ≠ 0 := by decide
theorem hpExp388231 : ¬ 388231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388273 : Nat.Prime 388273 := by norm_num
theorem hc1388273 : (K28Cubic.c1 : ZMod 388273) ≠ 0 := by decide
theorem hpExp388273 : ¬ 388273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388301 : Nat.Prime 388301 := by norm_num
theorem hc1388301 : (K28Cubic.c1 : ZMod 388301) ≠ 0 := by decide
theorem hpExp388301 : ¬ 388301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388313 : Nat.Prime 388313 := by norm_num
theorem hc1388313 : (K28Cubic.c1 : ZMod 388313) ≠ 0 := by decide
theorem hpExp388313 : ¬ 388313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388319 : Nat.Prime 388319 := by norm_num
theorem hc1388319 : (K28Cubic.c1 : ZMod 388319) ≠ 0 := by decide
theorem hpExp388319 : ¬ 388319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388351 : Nat.Prime 388351 := by norm_num
theorem hc1388351 : (K28Cubic.c1 : ZMod 388351) ≠ 0 := by decide
theorem hpExp388351 : ¬ 388351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388363 : Nat.Prime 388363 := by norm_num
theorem hc1388363 : (K28Cubic.c1 : ZMod 388363) ≠ 0 := by decide
theorem hpExp388363 : ¬ 388363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388369 : Nat.Prime 388369 := by norm_num
theorem hc1388369 : (K28Cubic.c1 : ZMod 388369) ≠ 0 := by decide
theorem hpExp388369 : ¬ 388369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388373 : Nat.Prime 388373 := by norm_num
theorem hc1388373 : (K28Cubic.c1 : ZMod 388373) ≠ 0 := by decide
theorem hpExp388373 : ¬ 388373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388403 : Nat.Prime 388403 := by norm_num
theorem hc1388403 : (K28Cubic.c1 : ZMod 388403) ≠ 0 := by decide
theorem hpExp388403 : ¬ 388403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388459 : Nat.Prime 388459 := by norm_num
theorem hc1388459 : (K28Cubic.c1 : ZMod 388459) ≠ 0 := by decide
theorem hpExp388459 : ¬ 388459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388489 : Nat.Prime 388489 := by norm_num
theorem hc1388489 : (K28Cubic.c1 : ZMod 388489) ≠ 0 := by decide
theorem hpExp388489 : ¬ 388489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388499 : Nat.Prime 388499 := by norm_num
theorem hc1388499 : (K28Cubic.c1 : ZMod 388499) ≠ 0 := by decide
theorem hpExp388499 : ¬ 388499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388519 : Nat.Prime 388519 := by norm_num
theorem hc1388519 : (K28Cubic.c1 : ZMod 388519) ≠ 0 := by decide
theorem hpExp388519 : ¬ 388519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388529 : Nat.Prime 388529 := by norm_num
theorem hc1388529 : (K28Cubic.c1 : ZMod 388529) ≠ 0 := by decide
theorem hpExp388529 : ¬ 388529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388541 : Nat.Prime 388541 := by norm_num
theorem hc1388541 : (K28Cubic.c1 : ZMod 388541) ≠ 0 := by decide
theorem hpExp388541 : ¬ 388541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388573 : Nat.Prime 388573 := by norm_num
theorem hc1388573 : (K28Cubic.c1 : ZMod 388573) ≠ 0 := by decide
theorem hpExp388573 : ¬ 388573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388621 : Nat.Prime 388621 := by norm_num
theorem hc1388621 : (K28Cubic.c1 : ZMod 388621) ≠ 0 := by decide
theorem hpExp388621 : ¬ 388621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388651 : Nat.Prime 388651 := by norm_num
theorem hc1388651 : (K28Cubic.c1 : ZMod 388651) ≠ 0 := by decide
theorem hpExp388651 : ¬ 388651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388657 : Nat.Prime 388657 := by norm_num
theorem hc1388657 : (K28Cubic.c1 : ZMod 388657) ≠ 0 := by decide
theorem hpExp388657 : ¬ 388657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388673 : Nat.Prime 388673 := by norm_num
theorem hc1388673 : (K28Cubic.c1 : ZMod 388673) ≠ 0 := by decide
theorem hpExp388673 : ¬ 388673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388697 : Nat.Prime 388697 := by norm_num
theorem hc1388697 : (K28Cubic.c1 : ZMod 388697) ≠ 0 := by decide
theorem hpExp388697 : ¬ 388697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388699 : Nat.Prime 388699 := by norm_num
theorem hc1388699 : (K28Cubic.c1 : ZMod 388699) ≠ 0 := by decide
theorem hpExp388699 : ¬ 388699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388711 : Nat.Prime 388711 := by norm_num
theorem hc1388711 : (K28Cubic.c1 : ZMod 388711) ≠ 0 := by decide
theorem hpExp388711 : ¬ 388711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388727 : Nat.Prime 388727 := by norm_num
theorem hc1388727 : (K28Cubic.c1 : ZMod 388727) ≠ 0 := by decide
theorem hpExp388727 : ¬ 388727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388757 : Nat.Prime 388757 := by norm_num
theorem hc1388757 : (K28Cubic.c1 : ZMod 388757) ≠ 0 := by decide
theorem hpExp388757 : ¬ 388757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388777 : Nat.Prime 388777 := by norm_num
theorem hc1388777 : (K28Cubic.c1 : ZMod 388777) ≠ 0 := by decide
theorem hpExp388777 : ¬ 388777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388789 : Nat.Prime 388789 := by norm_num
theorem hc1388789 : (K28Cubic.c1 : ZMod 388789) ≠ 0 := by decide
theorem hpExp388789 : ¬ 388789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388793 : Nat.Prime 388793 := by norm_num
theorem hc1388793 : (K28Cubic.c1 : ZMod 388793) ≠ 0 := by decide
theorem hpExp388793 : ¬ 388793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388813 : Nat.Prime 388813 := by norm_num
theorem hc1388813 : (K28Cubic.c1 : ZMod 388813) ≠ 0 := by decide
theorem hpExp388813 : ¬ 388813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388837 : Nat.Prime 388837 := by norm_num
theorem hc1388837 : (K28Cubic.c1 : ZMod 388837) ≠ 0 := by decide
theorem hpExp388837 : ¬ 388837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388859 : Nat.Prime 388859 := by norm_num
theorem hc1388859 : (K28Cubic.c1 : ZMod 388859) ≠ 0 := by decide
theorem hpExp388859 : ¬ 388859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388891 : Nat.Prime 388891 := by norm_num
theorem hc1388891 : (K28Cubic.c1 : ZMod 388891) ≠ 0 := by decide
theorem hpExp388891 : ¬ 388891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388897 : Nat.Prime 388897 := by norm_num
theorem hc1388897 : (K28Cubic.c1 : ZMod 388897) ≠ 0 := by decide
theorem hpExp388897 : ¬ 388897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388901 : Nat.Prime 388901 := by norm_num
theorem hc1388901 : (K28Cubic.c1 : ZMod 388901) ≠ 0 := by decide
theorem hpExp388901 : ¬ 388901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388903 : Nat.Prime 388903 := by norm_num
theorem hc1388903 : (K28Cubic.c1 : ZMod 388903) ≠ 0 := by decide
theorem hpExp388903 : ¬ 388903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388937 : Nat.Prime 388937 := by norm_num
theorem hc1388937 : (K28Cubic.c1 : ZMod 388937) ≠ 0 := by decide
theorem hpExp388937 : ¬ 388937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388961 : Nat.Prime 388961 := by norm_num
theorem hc1388961 : (K28Cubic.c1 : ZMod 388961) ≠ 0 := by decide
theorem hpExp388961 : ¬ 388961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp388963 : Nat.Prime 388963 := by norm_num
theorem hc1388963 : (K28Cubic.c1 : ZMod 388963) ≠ 0 := by decide
theorem hpExp388963 : ¬ 388963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 388963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389003 : Nat.Prime 389003 := by norm_num
theorem hc1389003 : (K28Cubic.c1 : ZMod 389003) ≠ 0 := by decide
theorem hpExp389003 : ¬ 389003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389023 : Nat.Prime 389023 := by norm_num
theorem hc1389023 : (K28Cubic.c1 : ZMod 389023) ≠ 0 := by decide
theorem hpExp389023 : ¬ 389023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389027 : Nat.Prime 389027 := by norm_num
theorem hc1389027 : (K28Cubic.c1 : ZMod 389027) ≠ 0 := by decide
theorem hpExp389027 : ¬ 389027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389057 : Nat.Prime 389057 := by norm_num
theorem hc1389057 : (K28Cubic.c1 : ZMod 389057) ≠ 0 := by decide
theorem hpExp389057 : ¬ 389057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389083 : Nat.Prime 389083 := by norm_num
theorem hc1389083 : (K28Cubic.c1 : ZMod 389083) ≠ 0 := by decide
theorem hpExp389083 : ¬ 389083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389089 : Nat.Prime 389089 := by norm_num
theorem hc1389089 : (K28Cubic.c1 : ZMod 389089) ≠ 0 := by decide
theorem hpExp389089 : ¬ 389089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389099 : Nat.Prime 389099 := by norm_num
theorem hc1389099 : (K28Cubic.c1 : ZMod 389099) ≠ 0 := by decide
theorem hpExp389099 : ¬ 389099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389173 : Nat.Prime 389173 := by norm_num
theorem hc1389173 : (K28Cubic.c1 : ZMod 389173) ≠ 0 := by decide
theorem hpExp389173 : ¬ 389173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389227 : Nat.Prime 389227 := by norm_num
theorem hc1389227 : (K28Cubic.c1 : ZMod 389227) ≠ 0 := by decide
theorem hpExp389227 : ¬ 389227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389269 : Nat.Prime 389269 := by norm_num
theorem hc1389269 : (K28Cubic.c1 : ZMod 389269) ≠ 0 := by decide
theorem hpExp389269 : ¬ 389269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389273 : Nat.Prime 389273 := by norm_num
theorem hc1389273 : (K28Cubic.c1 : ZMod 389273) ≠ 0 := by decide
theorem hpExp389273 : ¬ 389273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389297 : Nat.Prime 389297 := by norm_num
theorem hc1389297 : (K28Cubic.c1 : ZMod 389297) ≠ 0 := by decide
theorem hpExp389297 : ¬ 389297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389299 : Nat.Prime 389299 := by norm_num
theorem hc1389299 : (K28Cubic.c1 : ZMod 389299) ≠ 0 := by decide
theorem hpExp389299 : ¬ 389299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389369 : Nat.Prime 389369 := by norm_num
theorem hc1389369 : (K28Cubic.c1 : ZMod 389369) ≠ 0 := by decide
theorem hpExp389369 : ¬ 389369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389399 : Nat.Prime 389399 := by norm_num
theorem hc1389399 : (K28Cubic.c1 : ZMod 389399) ≠ 0 := by decide
theorem hpExp389399 : ¬ 389399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389401 : Nat.Prime 389401 := by norm_num
theorem hc1389401 : (K28Cubic.c1 : ZMod 389401) ≠ 0 := by decide
theorem hpExp389401 : ¬ 389401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389461 : Nat.Prime 389461 := by norm_num
theorem hc1389461 : (K28Cubic.c1 : ZMod 389461) ≠ 0 := by decide
theorem hpExp389461 : ¬ 389461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389479 : Nat.Prime 389479 := by norm_num
theorem hc1389479 : (K28Cubic.c1 : ZMod 389479) ≠ 0 := by decide
theorem hpExp389479 : ¬ 389479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389507 : Nat.Prime 389507 := by norm_num
theorem hc1389507 : (K28Cubic.c1 : ZMod 389507) ≠ 0 := by decide
theorem hpExp389507 : ¬ 389507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389513 : Nat.Prime 389513 := by norm_num
theorem hc1389513 : (K28Cubic.c1 : ZMod 389513) ≠ 0 := by decide
theorem hpExp389513 : ¬ 389513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389533 : Nat.Prime 389533 := by norm_num
theorem hc1389533 : (K28Cubic.c1 : ZMod 389533) ≠ 0 := by decide
theorem hpExp389533 : ¬ 389533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389539 : Nat.Prime 389539 := by norm_num
theorem hc1389539 : (K28Cubic.c1 : ZMod 389539) ≠ 0 := by decide
theorem hpExp389539 : ¬ 389539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389563 : Nat.Prime 389563 := by norm_num
theorem hc1389563 : (K28Cubic.c1 : ZMod 389563) ≠ 0 := by decide
theorem hpExp389563 : ¬ 389563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389567 : Nat.Prime 389567 := by norm_num
theorem hc1389567 : (K28Cubic.c1 : ZMod 389567) ≠ 0 := by decide
theorem hpExp389567 : ¬ 389567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389569 : Nat.Prime 389569 := by norm_num
theorem hc1389569 : (K28Cubic.c1 : ZMod 389569) ≠ 0 := by decide
theorem hpExp389569 : ¬ 389569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389621 : Nat.Prime 389621 := by norm_num
theorem hc1389621 : (K28Cubic.c1 : ZMod 389621) ≠ 0 := by decide
theorem hpExp389621 : ¬ 389621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389629 : Nat.Prime 389629 := by norm_num
theorem hc1389629 : (K28Cubic.c1 : ZMod 389629) ≠ 0 := by decide
theorem hpExp389629 : ¬ 389629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389659 : Nat.Prime 389659 := by norm_num
theorem hc1389659 : (K28Cubic.c1 : ZMod 389659) ≠ 0 := by decide
theorem hpExp389659 : ¬ 389659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389699 : Nat.Prime 389699 := by norm_num
theorem hc1389699 : (K28Cubic.c1 : ZMod 389699) ≠ 0 := by decide
theorem hpExp389699 : ¬ 389699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389713 : Nat.Prime 389713 := by norm_num
theorem hc1389713 : (K28Cubic.c1 : ZMod 389713) ≠ 0 := by decide
theorem hpExp389713 : ¬ 389713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389743 : Nat.Prime 389743 := by norm_num
theorem hc1389743 : (K28Cubic.c1 : ZMod 389743) ≠ 0 := by decide
theorem hpExp389743 : ¬ 389743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389761 : Nat.Prime 389761 := by norm_num
theorem hc1389761 : (K28Cubic.c1 : ZMod 389761) ≠ 0 := by decide
theorem hpExp389761 : ¬ 389761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389783 : Nat.Prime 389783 := by norm_num
theorem hc1389783 : (K28Cubic.c1 : ZMod 389783) ≠ 0 := by decide
theorem hpExp389783 : ¬ 389783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389797 : Nat.Prime 389797 := by norm_num
theorem hc1389797 : (K28Cubic.c1 : ZMod 389797) ≠ 0 := by decide
theorem hpExp389797 : ¬ 389797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389819 : Nat.Prime 389819 := by norm_num
theorem hc1389819 : (K28Cubic.c1 : ZMod 389819) ≠ 0 := by decide
theorem hpExp389819 : ¬ 389819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389849 : Nat.Prime 389849 := by norm_num
theorem hc1389849 : (K28Cubic.c1 : ZMod 389849) ≠ 0 := by decide
theorem hpExp389849 : ¬ 389849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389867 : Nat.Prime 389867 := by norm_num
theorem hc1389867 : (K28Cubic.c1 : ZMod 389867) ≠ 0 := by decide
theorem hpExp389867 : ¬ 389867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389897 : Nat.Prime 389897 := by norm_num
theorem hc1389897 : (K28Cubic.c1 : ZMod 389897) ≠ 0 := by decide
theorem hpExp389897 : ¬ 389897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389903 : Nat.Prime 389903 := by norm_num
theorem hc1389903 : (K28Cubic.c1 : ZMod 389903) ≠ 0 := by decide
theorem hpExp389903 : ¬ 389903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389911 : Nat.Prime 389911 := by norm_num
theorem hc1389911 : (K28Cubic.c1 : ZMod 389911) ≠ 0 := by decide
theorem hpExp389911 : ¬ 389911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389927 : Nat.Prime 389927 := by norm_num
theorem hc1389927 : (K28Cubic.c1 : ZMod 389927) ≠ 0 := by decide
theorem hpExp389927 : ¬ 389927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389941 : Nat.Prime 389941 := by norm_num
theorem hc1389941 : (K28Cubic.c1 : ZMod 389941) ≠ 0 := by decide
theorem hpExp389941 : ¬ 389941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389957 : Nat.Prime 389957 := by norm_num
theorem hc1389957 : (K28Cubic.c1 : ZMod 389957) ≠ 0 := by decide
theorem hpExp389957 : ¬ 389957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389981 : Nat.Prime 389981 := by norm_num
theorem hc1389981 : (K28Cubic.c1 : ZMod 389981) ≠ 0 := by decide
theorem hpExp389981 : ¬ 389981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp389999 : Nat.Prime 389999 := by norm_num
theorem hc1389999 : (K28Cubic.c1 : ZMod 389999) ≠ 0 := by decide
theorem hpExp389999 : ¬ 389999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 389999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390001 : Nat.Prime 390001 := by norm_num
theorem hc1390001 : (K28Cubic.c1 : ZMod 390001) ≠ 0 := by decide
theorem hpExp390001 : ¬ 390001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390067 : Nat.Prime 390067 := by norm_num
theorem hc1390067 : (K28Cubic.c1 : ZMod 390067) ≠ 0 := by decide
theorem hpExp390067 : ¬ 390067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390097 : Nat.Prime 390097 := by norm_num
theorem hc1390097 : (K28Cubic.c1 : ZMod 390097) ≠ 0 := by decide
theorem hpExp390097 : ¬ 390097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390107 : Nat.Prime 390107 := by norm_num
theorem hc1390107 : (K28Cubic.c1 : ZMod 390107) ≠ 0 := by decide
theorem hpExp390107 : ¬ 390107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390109 : Nat.Prime 390109 := by norm_num
theorem hc1390109 : (K28Cubic.c1 : ZMod 390109) ≠ 0 := by decide
theorem hpExp390109 : ¬ 390109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390113 : Nat.Prime 390113 := by norm_num
theorem hc1390113 : (K28Cubic.c1 : ZMod 390113) ≠ 0 := by decide
theorem hpExp390113 : ¬ 390113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390193 : Nat.Prime 390193 := by norm_num
theorem hc1390193 : (K28Cubic.c1 : ZMod 390193) ≠ 0 := by decide
theorem hpExp390193 : ¬ 390193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390199 : Nat.Prime 390199 := by norm_num
theorem hc1390199 : (K28Cubic.c1 : ZMod 390199) ≠ 0 := by decide
theorem hpExp390199 : ¬ 390199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390209 : Nat.Prime 390209 := by norm_num
theorem hc1390209 : (K28Cubic.c1 : ZMod 390209) ≠ 0 := by decide
theorem hpExp390209 : ¬ 390209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390223 : Nat.Prime 390223 := by norm_num
theorem hc1390223 : (K28Cubic.c1 : ZMod 390223) ≠ 0 := by decide
theorem hpExp390223 : ¬ 390223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390281 : Nat.Prime 390281 := by norm_num
theorem hc1390281 : (K28Cubic.c1 : ZMod 390281) ≠ 0 := by decide
theorem hpExp390281 : ¬ 390281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390307 : Nat.Prime 390307 := by norm_num
theorem hc1390307 : (K28Cubic.c1 : ZMod 390307) ≠ 0 := by decide
theorem hpExp390307 : ¬ 390307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390323 : Nat.Prime 390323 := by norm_num
theorem hc1390323 : (K28Cubic.c1 : ZMod 390323) ≠ 0 := by decide
theorem hpExp390323 : ¬ 390323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390343 : Nat.Prime 390343 := by norm_num
theorem hc1390343 : (K28Cubic.c1 : ZMod 390343) ≠ 0 := by decide
theorem hpExp390343 : ¬ 390343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390353 : Nat.Prime 390353 := by norm_num
theorem hc1390353 : (K28Cubic.c1 : ZMod 390353) ≠ 0 := by decide
theorem hpExp390353 : ¬ 390353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390359 : Nat.Prime 390359 := by norm_num
theorem hc1390359 : (K28Cubic.c1 : ZMod 390359) ≠ 0 := by decide
theorem hpExp390359 : ¬ 390359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390373 : Nat.Prime 390373 := by norm_num
theorem hc1390373 : (K28Cubic.c1 : ZMod 390373) ≠ 0 := by decide
theorem hpExp390373 : ¬ 390373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390389 : Nat.Prime 390389 := by norm_num
theorem hc1390389 : (K28Cubic.c1 : ZMod 390389) ≠ 0 := by decide
theorem hpExp390389 : ¬ 390389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390391 : Nat.Prime 390391 := by norm_num
theorem hc1390391 : (K28Cubic.c1 : ZMod 390391) ≠ 0 := by decide
theorem hpExp390391 : ¬ 390391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390407 : Nat.Prime 390407 := by norm_num
theorem hc1390407 : (K28Cubic.c1 : ZMod 390407) ≠ 0 := by decide
theorem hpExp390407 : ¬ 390407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390413 : Nat.Prime 390413 := by norm_num
theorem hc1390413 : (K28Cubic.c1 : ZMod 390413) ≠ 0 := by decide
theorem hpExp390413 : ¬ 390413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390421 : Nat.Prime 390421 := by norm_num
theorem hc1390421 : (K28Cubic.c1 : ZMod 390421) ≠ 0 := by decide
theorem hpExp390421 : ¬ 390421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390433 : Nat.Prime 390433 := by norm_num
theorem hc1390433 : (K28Cubic.c1 : ZMod 390433) ≠ 0 := by decide
theorem hpExp390433 : ¬ 390433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390437 : Nat.Prime 390437 := by norm_num
theorem hc1390437 : (K28Cubic.c1 : ZMod 390437) ≠ 0 := by decide
theorem hpExp390437 : ¬ 390437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390463 : Nat.Prime 390463 := by norm_num
theorem hc1390463 : (K28Cubic.c1 : ZMod 390463) ≠ 0 := by decide
theorem hpExp390463 : ¬ 390463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390479 : Nat.Prime 390479 := by norm_num
theorem hc1390479 : (K28Cubic.c1 : ZMod 390479) ≠ 0 := by decide
theorem hpExp390479 : ¬ 390479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390493 : Nat.Prime 390493 := by norm_num
theorem hc1390493 : (K28Cubic.c1 : ZMod 390493) ≠ 0 := by decide
theorem hpExp390493 : ¬ 390493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390499 : Nat.Prime 390499 := by norm_num
theorem hc1390499 : (K28Cubic.c1 : ZMod 390499) ≠ 0 := by decide
theorem hpExp390499 : ¬ 390499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390527 : Nat.Prime 390527 := by norm_num
theorem hc1390527 : (K28Cubic.c1 : ZMod 390527) ≠ 0 := by decide
theorem hpExp390527 : ¬ 390527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390553 : Nat.Prime 390553 := by norm_num
theorem hc1390553 : (K28Cubic.c1 : ZMod 390553) ≠ 0 := by decide
theorem hpExp390553 : ¬ 390553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390581 : Nat.Prime 390581 := by norm_num
theorem hc1390581 : (K28Cubic.c1 : ZMod 390581) ≠ 0 := by decide
theorem hpExp390581 : ¬ 390581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390647 : Nat.Prime 390647 := by norm_num
theorem hc1390647 : (K28Cubic.c1 : ZMod 390647) ≠ 0 := by decide
theorem hpExp390647 : ¬ 390647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390671 : Nat.Prime 390671 := by norm_num
theorem hc1390671 : (K28Cubic.c1 : ZMod 390671) ≠ 0 := by decide
theorem hpExp390671 : ¬ 390671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390673 : Nat.Prime 390673 := by norm_num
theorem hc1390673 : (K28Cubic.c1 : ZMod 390673) ≠ 0 := by decide
theorem hpExp390673 : ¬ 390673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390703 : Nat.Prime 390703 := by norm_num
theorem hc1390703 : (K28Cubic.c1 : ZMod 390703) ≠ 0 := by decide
theorem hpExp390703 : ¬ 390703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390707 : Nat.Prime 390707 := by norm_num
theorem hc1390707 : (K28Cubic.c1 : ZMod 390707) ≠ 0 := by decide
theorem hpExp390707 : ¬ 390707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block32768

/-- Raw-root certificates 32768 through 33023; original columns are stored explicitly. -/
def cert32768 : Fin 256 → RootCert := ![
  { original := ⟨32785, by norm_num⟩, p := 387187, hp := Block32768.hp387187, r := 273193, t := 159641, hrt := by decide, hc1 := Block32768.hc1387187, hpExp := Block32768.hpExp387187, ht := by decide },
  { original := ⟨32786, by norm_num⟩, p := 387199, hp := Block32768.hp387199, r := 261516, t := 277438, hrt := by decide, hc1 := Block32768.hc1387199, hpExp := Block32768.hpExp387199, ht := by decide },
  { original := ⟨32787, by norm_num⟩, p := 387203, hp := Block32768.hp387203, r := 103157, t := 224360, hrt := by decide, hc1 := Block32768.hc1387203, hpExp := Block32768.hpExp387203, ht := by decide },
  { original := ⟨32788, by norm_num⟩, p := 387253, hp := Block32768.hp387253, r := 31664, t := 315983, hrt := by decide, hc1 := Block32768.hc1387253, hpExp := Block32768.hpExp387253, ht := by decide },
  { original := ⟨32789, by norm_num⟩, p := 387253, hp := Block32768.hp387253, r := 81905, t := 148399, hrt := by decide, hc1 := Block32768.hc1387253, hpExp := Block32768.hpExp387253, ht := by decide },
  { original := ⟨32790, by norm_num⟩, p := 387253, hp := Block32768.hp387253, r := 296096, t := 310124, hrt := by decide, hc1 := Block32768.hc1387253, hpExp := Block32768.hpExp387253, ht := by decide },
  { original := ⟨32791, by norm_num⟩, p := 387263, hp := Block32768.hp387263, r := 169020, t := 341583, hrt := by decide, hc1 := Block32768.hc1387263, hpExp := Block32768.hpExp387263, ht := by decide },
  { original := ⟨32792, by norm_num⟩, p := 387269, hp := Block32768.hp387269, r := 166450, t := 38706, hrt := by decide, hc1 := Block32768.hc1387269, hpExp := Block32768.hpExp387269, ht := by decide },
  { original := ⟨32793, by norm_num⟩, p := 387281, hp := Block32768.hp387281, r := 359089, t := 87348, hrt := by decide, hc1 := Block32768.hc1387281, hpExp := Block32768.hpExp387281, ht := by decide },
  { original := ⟨32794, by norm_num⟩, p := 387307, hp := Block32768.hp387307, r := 161603, t := 169433, hrt := by decide, hc1 := Block32768.hc1387307, hpExp := Block32768.hpExp387307, ht := by decide },
  { original := ⟨32795, by norm_num⟩, p := 387313, hp := Block32768.hp387313, r := 372931, t := 260584, hrt := by decide, hc1 := Block32768.hc1387313, hpExp := Block32768.hpExp387313, ht := by decide },
  { original := ⟨32796, by norm_num⟩, p := 387329, hp := Block32768.hp387329, r := 385292, t := 251017, hrt := by decide, hc1 := Block32768.hc1387329, hpExp := Block32768.hpExp387329, ht := by decide },
  { original := ⟨32797, by norm_num⟩, p := 387341, hp := Block32768.hp387341, r := 204449, t := 22474, hrt := by decide, hc1 := Block32768.hc1387341, hpExp := Block32768.hpExp387341, ht := by decide },
  { original := ⟨32798, by norm_num⟩, p := 387341, hp := Block32768.hp387341, r := 211082, t := 270419, hrt := by decide, hc1 := Block32768.hc1387341, hpExp := Block32768.hpExp387341, ht := by decide },
  { original := ⟨32799, by norm_num⟩, p := 387341, hp := Block32768.hp387341, r := 282935, t := 94448, hrt := by decide, hc1 := Block32768.hc1387341, hpExp := Block32768.hpExp387341, ht := by decide },
  { original := ⟨32800, by norm_num⟩, p := 387371, hp := Block32768.hp387371, r := 333558, t := 301164, hrt := by decide, hc1 := Block32768.hc1387371, hpExp := Block32768.hpExp387371, ht := by decide },
  { original := ⟨32801, by norm_num⟩, p := 387397, hp := Block32768.hp387397, r := 8226, t := 86238, hrt := by decide, hc1 := Block32768.hc1387397, hpExp := Block32768.hpExp387397, ht := by decide },
  { original := ⟨32802, by norm_num⟩, p := 387397, hp := Block32768.hp387397, r := 75382, t := 330593, hrt := by decide, hc1 := Block32768.hc1387397, hpExp := Block32768.hpExp387397, ht := by decide },
  { original := ⟨32803, by norm_num⟩, p := 387397, hp := Block32768.hp387397, r := 340672, t := 357963, hrt := by decide, hc1 := Block32768.hc1387397, hpExp := Block32768.hpExp387397, ht := by decide },
  { original := ⟨32804, by norm_num⟩, p := 387433, hp := Block32768.hp387433, r := 101427, t := 26320, hrt := by decide, hc1 := Block32768.hc1387433, hpExp := Block32768.hpExp387433, ht := by decide },
  { original := ⟨32805, by norm_num⟩, p := 387433, hp := Block32768.hp387433, r := 112426, t := 293342, hrt := by decide, hc1 := Block32768.hc1387433, hpExp := Block32768.hpExp387433, ht := by decide },
  { original := ⟨32806, by norm_num⟩, p := 387433, hp := Block32768.hp387433, r := 296198, t := 67771, hrt := by decide, hc1 := Block32768.hc1387433, hpExp := Block32768.hpExp387433, ht := by decide },
  { original := ⟨32807, by norm_num⟩, p := 387437, hp := Block32768.hp387437, r := 117077, t := 89030, hrt := by decide, hc1 := Block32768.hc1387437, hpExp := Block32768.hpExp387437, ht := by decide },
  { original := ⟨32808, by norm_num⟩, p := 387503, hp := Block32768.hp387503, r := 95405, t := 239456, hrt := by decide, hc1 := Block32768.hc1387503, hpExp := Block32768.hpExp387503, ht := by decide },
  { original := ⟨32809, by norm_num⟩, p := 387509, hp := Block32768.hp387509, r := 96655, t := 313028, hrt := by decide, hc1 := Block32768.hc1387509, hpExp := Block32768.hpExp387509, ht := by decide },
  { original := ⟨32810, by norm_num⟩, p := 387529, hp := Block32768.hp387529, r := 247588, t := 5957, hrt := by decide, hc1 := Block32768.hc1387529, hpExp := Block32768.hpExp387529, ht := by decide },
  { original := ⟨32811, by norm_num⟩, p := 387551, hp := Block32768.hp387551, r := 253902, t := 290397, hrt := by decide, hc1 := Block32768.hc1387551, hpExp := Block32768.hpExp387551, ht := by decide },
  { original := ⟨32812, by norm_num⟩, p := 387577, hp := Block32768.hp387577, r := 362065, t := 223973, hrt := by decide, hc1 := Block32768.hc1387577, hpExp := Block32768.hpExp387577, ht := by decide },
  { original := ⟨32813, by norm_num⟩, p := 387587, hp := Block32768.hp387587, r := 179613, t := 75662, hrt := by decide, hc1 := Block32768.hc1387587, hpExp := Block32768.hpExp387587, ht := by decide },
  { original := ⟨32814, by norm_num⟩, p := 387613, hp := Block32768.hp387613, r := 262219, t := 72337, hrt := by decide, hc1 := Block32768.hc1387613, hpExp := Block32768.hpExp387613, ht := by decide },
  { original := ⟨32815, by norm_num⟩, p := 387631, hp := Block32768.hp387631, r := 87224, t := 321062, hrt := by decide, hc1 := Block32768.hc1387631, hpExp := Block32768.hpExp387631, ht := by decide },
  { original := ⟨32816, by norm_num⟩, p := 387659, hp := Block32768.hp387659, r := 304044, t := 9081, hrt := by decide, hc1 := Block32768.hc1387659, hpExp := Block32768.hpExp387659, ht := by decide },
  { original := ⟨32817, by norm_num⟩, p := 387677, hp := Block32768.hp387677, r := 60505, t := 208725, hrt := by decide, hc1 := Block32768.hc1387677, hpExp := Block32768.hpExp387677, ht := by decide },
  { original := ⟨32818, by norm_num⟩, p := 387679, hp := Block32768.hp387679, r := 316022, t := 177375, hrt := by decide, hc1 := Block32768.hc1387679, hpExp := Block32768.hpExp387679, ht := by decide },
  { original := ⟨32819, by norm_num⟩, p := 387683, hp := Block32768.hp387683, r := 231796, t := 354361, hrt := by decide, hc1 := Block32768.hc1387683, hpExp := Block32768.hpExp387683, ht := by decide },
  { original := ⟨32820, by norm_num⟩, p := 387727, hp := Block32768.hp387727, r := 284346, t := 16557, hrt := by decide, hc1 := Block32768.hc1387727, hpExp := Block32768.hpExp387727, ht := by decide },
  { original := ⟨32821, by norm_num⟩, p := 387763, hp := Block32768.hp387763, r := 283516, t := 58574, hrt := by decide, hc1 := Block32768.hc1387763, hpExp := Block32768.hpExp387763, ht := by decide },
  { original := ⟨32822, by norm_num⟩, p := 387791, hp := Block32768.hp387791, r := 155038, t := 377782, hrt := by decide, hc1 := Block32768.hc1387791, hpExp := Block32768.hpExp387791, ht := by decide },
  { original := ⟨32823, by norm_num⟩, p := 387791, hp := Block32768.hp387791, r := 165000, t := 180234, hrt := by decide, hc1 := Block32768.hc1387791, hpExp := Block32768.hpExp387791, ht := by decide },
  { original := ⟨32824, by norm_num⟩, p := 387791, hp := Block32768.hp387791, r := 238521, t := 217566, hrt := by decide, hc1 := Block32768.hc1387791, hpExp := Block32768.hpExp387791, ht := by decide },
  { original := ⟨32825, by norm_num⟩, p := 387799, hp := Block32768.hp387799, r := 367986, t := 344059, hrt := by decide, hc1 := Block32768.hc1387799, hpExp := Block32768.hpExp387799, ht := by decide },
  { original := ⟨32826, by norm_num⟩, p := 387839, hp := Block32768.hp387839, r := 6862, t := 198500, hrt := by decide, hc1 := Block32768.hc1387839, hpExp := Block32768.hpExp387839, ht := by decide },
  { original := ⟨32827, by norm_num⟩, p := 387839, hp := Block32768.hp387839, r := 82142, t := 375352, hrt := by decide, hc1 := Block32768.hc1387839, hpExp := Block32768.hpExp387839, ht := by decide },
  { original := ⟨32828, by norm_num⟩, p := 387839, hp := Block32768.hp387839, r := 346002, t := 201826, hrt := by decide, hc1 := Block32768.hc1387839, hpExp := Block32768.hpExp387839, ht := by decide },
  { original := ⟨32829, by norm_num⟩, p := 387911, hp := Block32768.hp387911, r := 94837, t := 84473, hrt := by decide, hc1 := Block32768.hc1387911, hpExp := Block32768.hpExp387911, ht := by decide },
  { original := ⟨32830, by norm_num⟩, p := 387913, hp := Block32768.hp387913, r := 146679, t := 265267, hrt := by decide, hc1 := Block32768.hc1387913, hpExp := Block32768.hpExp387913, ht := by decide },
  { original := ⟨32831, by norm_num⟩, p := 387913, hp := Block32768.hp387913, r := 184935, t := 342558, hrt := by decide, hc1 := Block32768.hc1387913, hpExp := Block32768.hpExp387913, ht := by decide },
  { original := ⟨32832, by norm_num⟩, p := 387913, hp := Block32768.hp387913, r := 225935, t := 168001, hrt := by decide, hc1 := Block32768.hc1387913, hpExp := Block32768.hpExp387913, ht := by decide },
  { original := ⟨32833, by norm_num⟩, p := 387917, hp := Block32768.hp387917, r := 147306, t := 351784, hrt := by decide, hc1 := Block32768.hc1387917, hpExp := Block32768.hpExp387917, ht := by decide },
  { original := ⟨32834, by norm_num⟩, p := 387917, hp := Block32768.hp387917, r := 148976, t := 308512, hrt := by decide, hc1 := Block32768.hc1387917, hpExp := Block32768.hpExp387917, ht := by decide },
  { original := ⟨32835, by norm_num⟩, p := 387917, hp := Block32768.hp387917, r := 301471, t := 115538, hrt := by decide, hc1 := Block32768.hc1387917, hpExp := Block32768.hpExp387917, ht := by decide },
  { original := ⟨32836, by norm_num⟩, p := 387971, hp := Block32768.hp387971, r := 79707, t := 239098, hrt := by decide, hc1 := Block32768.hc1387971, hpExp := Block32768.hpExp387971, ht := by decide },
  { original := ⟨32837, by norm_num⟩, p := 387977, hp := Block32768.hp387977, r := 55889, t := 219324, hrt := by decide, hc1 := Block32768.hc1387977, hpExp := Block32768.hpExp387977, ht := by decide },
  { original := ⟨32838, by norm_num⟩, p := 388051, hp := Block32768.hp388051, r := 47563, t := 116513, hrt := by decide, hc1 := Block32768.hc1388051, hpExp := Block32768.hpExp388051, ht := by decide },
  { original := ⟨32839, by norm_num⟩, p := 388051, hp := Block32768.hp388051, r := 279055, t := 197086, hrt := by decide, hc1 := Block32768.hc1388051, hpExp := Block32768.hpExp388051, ht := by decide },
  { original := ⟨32840, by norm_num⟩, p := 388051, hp := Block32768.hp388051, r := 284953, t := 74452, hrt := by decide, hc1 := Block32768.hc1388051, hpExp := Block32768.hpExp388051, ht := by decide },
  { original := ⟨32841, by norm_num⟩, p := 388057, hp := Block32768.hp388057, r := 372304, t := 12633, hrt := by decide, hc1 := Block32768.hc1388057, hpExp := Block32768.hpExp388057, ht := by decide },
  { original := ⟨32842, by norm_num⟩, p := 388067, hp := Block32768.hp388067, r := 368534, t := 91103, hrt := by decide, hc1 := Block32768.hc1388067, hpExp := Block32768.hpExp388067, ht := by decide },
  { original := ⟨32843, by norm_num⟩, p := 388081, hp := Block32768.hp388081, r := 289443, t := 141677, hrt := by decide, hc1 := Block32768.hc1388081, hpExp := Block32768.hpExp388081, ht := by decide },
  { original := ⟨32844, by norm_num⟩, p := 388081, hp := Block32768.hp388081, r := 291419, t := 339178, hrt := by decide, hc1 := Block32768.hc1388081, hpExp := Block32768.hpExp388081, ht := by decide },
  { original := ⟨32845, by norm_num⟩, p := 388081, hp := Block32768.hp388081, r := 384738, t := 295307, hrt := by decide, hc1 := Block32768.hc1388081, hpExp := Block32768.hpExp388081, ht := by decide },
  { original := ⟨32846, by norm_num⟩, p := 388099, hp := Block32768.hp388099, r := 25516, t := 113643, hrt := by decide, hc1 := Block32768.hc1388099, hpExp := Block32768.hpExp388099, ht := by decide },
  { original := ⟨32847, by norm_num⟩, p := 388117, hp := Block32768.hp388117, r := 90968, t := 335993, hrt := by decide, hc1 := Block32768.hc1388117, hpExp := Block32768.hpExp388117, ht := by decide },
  { original := ⟨32848, by norm_num⟩, p := 388169, hp := Block32768.hp388169, r := 312796, t := 210695, hrt := by decide, hc1 := Block32768.hc1388169, hpExp := Block32768.hpExp388169, ht := by decide },
  { original := ⟨32849, by norm_num⟩, p := 388177, hp := Block32768.hp388177, r := 127434, t := 248791, hrt := by decide, hc1 := Block32768.hc1388177, hpExp := Block32768.hpExp388177, ht := by decide },
  { original := ⟨32850, by norm_num⟩, p := 388183, hp := Block32768.hp388183, r := 351655, t := 271870, hrt := by decide, hc1 := Block32768.hc1388183, hpExp := Block32768.hpExp388183, ht := by decide },
  { original := ⟨32851, by norm_num⟩, p := 388187, hp := Block32768.hp388187, r := 225879, t := 296838, hrt := by decide, hc1 := Block32768.hc1388187, hpExp := Block32768.hpExp388187, ht := by decide },
  { original := ⟨32852, by norm_num⟩, p := 388211, hp := Block32768.hp388211, r := 34617, t := 146977, hrt := by decide, hc1 := Block32768.hc1388211, hpExp := Block32768.hpExp388211, ht := by decide },
  { original := ⟨32853, by norm_num⟩, p := 388211, hp := Block32768.hp388211, r := 61174, t := 184487, hrt := by decide, hc1 := Block32768.hc1388211, hpExp := Block32768.hpExp388211, ht := by decide },
  { original := ⟨32854, by norm_num⟩, p := 388211, hp := Block32768.hp388211, r := 266938, t := 56747, hrt := by decide, hc1 := Block32768.hc1388211, hpExp := Block32768.hpExp388211, ht := by decide },
  { original := ⟨32855, by norm_num⟩, p := 388231, hp := Block32768.hp388231, r := 362403, t := 275956, hrt := by decide, hc1 := Block32768.hc1388231, hpExp := Block32768.hpExp388231, ht := by decide },
  { original := ⟨32856, by norm_num⟩, p := 388273, hp := Block32768.hp388273, r := 217071, t := 212095, hrt := by decide, hc1 := Block32768.hc1388273, hpExp := Block32768.hpExp388273, ht := by decide },
  { original := ⟨32857, by norm_num⟩, p := 388301, hp := Block32768.hp388301, r := 320819, t := 23710, hrt := by decide, hc1 := Block32768.hc1388301, hpExp := Block32768.hpExp388301, ht := by decide },
  { original := ⟨32858, by norm_num⟩, p := 388313, hp := Block32768.hp388313, r := 22663, t := 379038, hrt := by decide, hc1 := Block32768.hc1388313, hpExp := Block32768.hpExp388313, ht := by decide },
  { original := ⟨32859, by norm_num⟩, p := 388319, hp := Block32768.hp388319, r := 140016, t := 207756, hrt := by decide, hc1 := Block32768.hc1388319, hpExp := Block32768.hpExp388319, ht := by decide },
  { original := ⟨32860, by norm_num⟩, p := 388351, hp := Block32768.hp388351, r := 187910, t := 246297, hrt := by decide, hc1 := Block32768.hc1388351, hpExp := Block32768.hpExp388351, ht := by decide },
  { original := ⟨32861, by norm_num⟩, p := 388351, hp := Block32768.hp388351, r := 208706, t := 336802, hrt := by decide, hc1 := Block32768.hc1388351, hpExp := Block32768.hpExp388351, ht := by decide },
  { original := ⟨32862, by norm_num⟩, p := 388351, hp := Block32768.hp388351, r := 237480, t := 193603, hrt := by decide, hc1 := Block32768.hc1388351, hpExp := Block32768.hpExp388351, ht := by decide },
  { original := ⟨32863, by norm_num⟩, p := 388363, hp := Block32768.hp388363, r := 77892, t := 232485, hrt := by decide, hc1 := Block32768.hc1388363, hpExp := Block32768.hpExp388363, ht := by decide },
  { original := ⟨32864, by norm_num⟩, p := 388363, hp := Block32768.hp388363, r := 104453, t := 349073, hrt := by decide, hc1 := Block32768.hc1388363, hpExp := Block32768.hpExp388363, ht := by decide },
  { original := ⟨32865, by norm_num⟩, p := 388363, hp := Block32768.hp388363, r := 263522, t := 195168, hrt := by decide, hc1 := Block32768.hc1388363, hpExp := Block32768.hpExp388363, ht := by decide },
  { original := ⟨32866, by norm_num⟩, p := 388369, hp := Block32768.hp388369, r := 315159, t := 354927, hrt := by decide, hc1 := Block32768.hc1388369, hpExp := Block32768.hpExp388369, ht := by decide },
  { original := ⟨32867, by norm_num⟩, p := 388373, hp := Block32768.hp388373, r := 342062, t := 121158, hrt := by decide, hc1 := Block32768.hc1388373, hpExp := Block32768.hpExp388373, ht := by decide },
  { original := ⟨32868, by norm_num⟩, p := 388403, hp := Block32768.hp388403, r := 47155, t := 9072, hrt := by decide, hc1 := Block32768.hc1388403, hpExp := Block32768.hpExp388403, ht := by decide },
  { original := ⟨32869, by norm_num⟩, p := 388459, hp := Block32768.hp388459, r := 29583, t := 13254, hrt := by decide, hc1 := Block32768.hc1388459, hpExp := Block32768.hpExp388459, ht := by decide },
  { original := ⟨32870, by norm_num⟩, p := 388489, hp := Block32768.hp388489, r := 35752, t := 228651, hrt := by decide, hc1 := Block32768.hc1388489, hpExp := Block32768.hpExp388489, ht := by decide },
  { original := ⟨32871, by norm_num⟩, p := 388499, hp := Block32768.hp388499, r := 303826, t := 104485, hrt := by decide, hc1 := Block32768.hc1388499, hpExp := Block32768.hpExp388499, ht := by decide },
  { original := ⟨32872, by norm_num⟩, p := 388519, hp := Block32768.hp388519, r := 117651, t := 378292, hrt := by decide, hc1 := Block32768.hc1388519, hpExp := Block32768.hpExp388519, ht := by decide },
  { original := ⟨32873, by norm_num⟩, p := 388529, hp := Block32768.hp388529, r := 108590, t := 333415, hrt := by decide, hc1 := Block32768.hc1388529, hpExp := Block32768.hpExp388529, ht := by decide },
  { original := ⟨32874, by norm_num⟩, p := 388529, hp := Block32768.hp388529, r := 152987, t := 234274, hrt := by decide, hc1 := Block32768.hc1388529, hpExp := Block32768.hpExp388529, ht := by decide },
  { original := ⟨32875, by norm_num⟩, p := 388529, hp := Block32768.hp388529, r := 178060, t := 209369, hrt := by decide, hc1 := Block32768.hc1388529, hpExp := Block32768.hpExp388529, ht := by decide },
  { original := ⟨32876, by norm_num⟩, p := 388541, hp := Block32768.hp388541, r := 97365, t := 187219, hrt := by decide, hc1 := Block32768.hc1388541, hpExp := Block32768.hpExp388541, ht := by decide },
  { original := ⟨32877, by norm_num⟩, p := 388573, hp := Block32768.hp388573, r := 122224, t := 299979, hrt := by decide, hc1 := Block32768.hc1388573, hpExp := Block32768.hpExp388573, ht := by decide },
  { original := ⟨32878, by norm_num⟩, p := 388621, hp := Block32768.hp388621, r := 76423, t := 319631, hrt := by decide, hc1 := Block32768.hc1388621, hpExp := Block32768.hpExp388621, ht := by decide },
  { original := ⟨32879, by norm_num⟩, p := 388651, hp := Block32768.hp388651, r := 99950, t := 310355, hrt := by decide, hc1 := Block32768.hc1388651, hpExp := Block32768.hpExp388651, ht := by decide },
  { original := ⟨32880, by norm_num⟩, p := 388657, hp := Block32768.hp388657, r := 104912, t := 148834, hrt := by decide, hc1 := Block32768.hc1388657, hpExp := Block32768.hpExp388657, ht := by decide },
  { original := ⟨32881, by norm_num⟩, p := 388657, hp := Block32768.hp388657, r := 270011, t := 282745, hrt := by decide, hc1 := Block32768.hc1388657, hpExp := Block32768.hpExp388657, ht := by decide },
  { original := ⟨32882, by norm_num⟩, p := 388657, hp := Block32768.hp388657, r := 360584, t := 345735, hrt := by decide, hc1 := Block32768.hc1388657, hpExp := Block32768.hpExp388657, ht := by decide },
  { original := ⟨32883, by norm_num⟩, p := 388673, hp := Block32768.hp388673, r := 31220, t := 108642, hrt := by decide, hc1 := Block32768.hc1388673, hpExp := Block32768.hpExp388673, ht := by decide },
  { original := ⟨32884, by norm_num⟩, p := 388697, hp := Block32768.hp388697, r := 222296, t := 122588, hrt := by decide, hc1 := Block32768.hc1388697, hpExp := Block32768.hpExp388697, ht := by decide },
  { original := ⟨32885, by norm_num⟩, p := 388699, hp := Block32768.hp388699, r := 91360, t := 362603, hrt := by decide, hc1 := Block32768.hc1388699, hpExp := Block32768.hpExp388699, ht := by decide },
  { original := ⟨32886, by norm_num⟩, p := 388711, hp := Block32768.hp388711, r := 208984, t := 50883, hrt := by decide, hc1 := Block32768.hc1388711, hpExp := Block32768.hpExp388711, ht := by decide },
  { original := ⟨32887, by norm_num⟩, p := 388727, hp := Block32768.hp388727, r := 52646, t := 211925, hrt := by decide, hc1 := Block32768.hc1388727, hpExp := Block32768.hpExp388727, ht := by decide },
  { original := ⟨32888, by norm_num⟩, p := 388757, hp := Block32768.hp388757, r := 219689, t := 154233, hrt := by decide, hc1 := Block32768.hc1388757, hpExp := Block32768.hpExp388757, ht := by decide },
  { original := ⟨32889, by norm_num⟩, p := 388757, hp := Block32768.hp388757, r := 352235, t := 231549, hrt := by decide, hc1 := Block32768.hc1388757, hpExp := Block32768.hpExp388757, ht := by decide },
  { original := ⟨32890, by norm_num⟩, p := 388757, hp := Block32768.hp388757, r := 368748, t := 2975, hrt := by decide, hc1 := Block32768.hc1388757, hpExp := Block32768.hpExp388757, ht := by decide },
  { original := ⟨32891, by norm_num⟩, p := 388777, hp := Block32768.hp388777, r := 359736, t := 318028, hrt := by decide, hc1 := Block32768.hc1388777, hpExp := Block32768.hpExp388777, ht := by decide },
  { original := ⟨32892, by norm_num⟩, p := 388789, hp := Block32768.hp388789, r := 249036, t := 69409, hrt := by decide, hc1 := Block32768.hc1388789, hpExp := Block32768.hpExp388789, ht := by decide },
  { original := ⟨32893, by norm_num⟩, p := 388789, hp := Block32768.hp388789, r := 307850, t := 46682, hrt := by decide, hc1 := Block32768.hc1388789, hpExp := Block32768.hpExp388789, ht := by decide },
  { original := ⟨32894, by norm_num⟩, p := 388789, hp := Block32768.hp388789, r := 377791, t := 272698, hrt := by decide, hc1 := Block32768.hc1388789, hpExp := Block32768.hpExp388789, ht := by decide },
  { original := ⟨32895, by norm_num⟩, p := 388793, hp := Block32768.hp388793, r := 304220, t := 358656, hrt := by decide, hc1 := Block32768.hc1388793, hpExp := Block32768.hpExp388793, ht := by decide },
  { original := ⟨32896, by norm_num⟩, p := 388813, hp := Block32768.hp388813, r := 110853, t := 141993, hrt := by decide, hc1 := Block32768.hc1388813, hpExp := Block32768.hpExp388813, ht := by decide },
  { original := ⟨32897, by norm_num⟩, p := 388837, hp := Block32768.hp388837, r := 206770, t := 362298, hrt := by decide, hc1 := Block32768.hc1388837, hpExp := Block32768.hpExp388837, ht := by decide },
  { original := ⟨32898, by norm_num⟩, p := 388837, hp := Block32768.hp388837, r := 297944, t := 201393, hrt := by decide, hc1 := Block32768.hc1388837, hpExp := Block32768.hpExp388837, ht := by decide },
  { original := ⟨32899, by norm_num⟩, p := 388837, hp := Block32768.hp388837, r := 341425, t := 213983, hrt := by decide, hc1 := Block32768.hc1388837, hpExp := Block32768.hpExp388837, ht := by decide },
  { original := ⟨32900, by norm_num⟩, p := 388859, hp := Block32768.hp388859, r := 23985, t := 150305, hrt := by decide, hc1 := Block32768.hc1388859, hpExp := Block32768.hpExp388859, ht := by decide },
  { original := ⟨32901, by norm_num⟩, p := 388891, hp := Block32768.hp388891, r := 355003, t := 131523, hrt := by decide, hc1 := Block32768.hc1388891, hpExp := Block32768.hpExp388891, ht := by decide },
  { original := ⟨32902, by norm_num⟩, p := 388897, hp := Block32768.hp388897, r := 114931, t := 105354, hrt := by decide, hc1 := Block32768.hc1388897, hpExp := Block32768.hpExp388897, ht := by decide },
  { original := ⟨32903, by norm_num⟩, p := 388901, hp := Block32768.hp388901, r := 133924, t := 196447, hrt := by decide, hc1 := Block32768.hc1388901, hpExp := Block32768.hpExp388901, ht := by decide },
  { original := ⟨32904, by norm_num⟩, p := 388903, hp := Block32768.hp388903, r := 61057, t := 216972, hrt := by decide, hc1 := Block32768.hc1388903, hpExp := Block32768.hpExp388903, ht := by decide },
  { original := ⟨32905, by norm_num⟩, p := 388903, hp := Block32768.hp388903, r := 251700, t := 171338, hrt := by decide, hc1 := Block32768.hc1388903, hpExp := Block32768.hpExp388903, ht := by decide },
  { original := ⟨32906, by norm_num⟩, p := 388903, hp := Block32768.hp388903, r := 275114, t := 593, hrt := by decide, hc1 := Block32768.hc1388903, hpExp := Block32768.hpExp388903, ht := by decide },
  { original := ⟨32907, by norm_num⟩, p := 388937, hp := Block32768.hp388937, r := 319135, t := 353673, hrt := by decide, hc1 := Block32768.hc1388937, hpExp := Block32768.hpExp388937, ht := by decide },
  { original := ⟨32908, by norm_num⟩, p := 388961, hp := Block32768.hp388961, r := 192269, t := 90392, hrt := by decide, hc1 := Block32768.hc1388961, hpExp := Block32768.hpExp388961, ht := by decide },
  { original := ⟨32909, by norm_num⟩, p := 388963, hp := Block32768.hp388963, r := 248958, t := 74339, hrt := by decide, hc1 := Block32768.hc1388963, hpExp := Block32768.hpExp388963, ht := by decide },
  { original := ⟨32910, by norm_num⟩, p := 389003, hp := Block32768.hp389003, r := 298685, t := 247779, hrt := by decide, hc1 := Block32768.hc1389003, hpExp := Block32768.hpExp389003, ht := by decide },
  { original := ⟨32911, by norm_num⟩, p := 389023, hp := Block32768.hp389023, r := 150382, t := 264376, hrt := by decide, hc1 := Block32768.hc1389023, hpExp := Block32768.hpExp389023, ht := by decide },
  { original := ⟨32912, by norm_num⟩, p := 389023, hp := Block32768.hp389023, r := 290354, t := 212454, hrt := by decide, hc1 := Block32768.hc1389023, hpExp := Block32768.hpExp389023, ht := by decide },
  { original := ⟨32913, by norm_num⟩, p := 389023, hp := Block32768.hp389023, r := 358963, t := 301216, hrt := by decide, hc1 := Block32768.hc1389023, hpExp := Block32768.hpExp389023, ht := by decide },
  { original := ⟨32914, by norm_num⟩, p := 389027, hp := Block32768.hp389027, r := 109146, t := 330971, hrt := by decide, hc1 := Block32768.hc1389027, hpExp := Block32768.hpExp389027, ht := by decide },
  { original := ⟨32915, by norm_num⟩, p := 389057, hp := Block32768.hp389057, r := 55840, t := 255221, hrt := by decide, hc1 := Block32768.hc1389057, hpExp := Block32768.hpExp389057, ht := by decide },
  { original := ⟨32916, by norm_num⟩, p := 389083, hp := Block32768.hp389083, r := 70487, t := 87239, hrt := by decide, hc1 := Block32768.hc1389083, hpExp := Block32768.hpExp389083, ht := by decide },
  { original := ⟨32917, by norm_num⟩, p := 389089, hp := Block32768.hp389089, r := 375783, t := 284400, hrt := by decide, hc1 := Block32768.hc1389089, hpExp := Block32768.hpExp389089, ht := by decide },
  { original := ⟨32918, by norm_num⟩, p := 389099, hp := Block32768.hp389099, r := 240830, t := 372141, hrt := by decide, hc1 := Block32768.hc1389099, hpExp := Block32768.hpExp389099, ht := by decide },
  { original := ⟨32919, by norm_num⟩, p := 389173, hp := Block32768.hp389173, r := 241554, t := 373683, hrt := by decide, hc1 := Block32768.hc1389173, hpExp := Block32768.hpExp389173, ht := by decide },
  { original := ⟨32920, by norm_num⟩, p := 389227, hp := Block32768.hp389227, r := 180747, t := 149421, hrt := by decide, hc1 := Block32768.hc1389227, hpExp := Block32768.hpExp389227, ht := by decide },
  { original := ⟨32921, by norm_num⟩, p := 389227, hp := Block32768.hp389227, r := 196752, t := 291328, hrt := by decide, hc1 := Block32768.hc1389227, hpExp := Block32768.hpExp389227, ht := by decide },
  { original := ⟨32922, by norm_num⟩, p := 389227, hp := Block32768.hp389227, r := 205861, t := 337705, hrt := by decide, hc1 := Block32768.hc1389227, hpExp := Block32768.hpExp389227, ht := by decide },
  { original := ⟨32923, by norm_num⟩, p := 389269, hp := Block32768.hp389269, r := 109756, t := 214198, hrt := by decide, hc1 := Block32768.hc1389269, hpExp := Block32768.hpExp389269, ht := by decide },
  { original := ⟨32924, by norm_num⟩, p := 389269, hp := Block32768.hp389269, r := 277150, t := 80657, hrt := by decide, hc1 := Block32768.hc1389269, hpExp := Block32768.hpExp389269, ht := by decide },
  { original := ⟨32925, by norm_num⟩, p := 389269, hp := Block32768.hp389269, r := 387567, t := 94414, hrt := by decide, hc1 := Block32768.hc1389269, hpExp := Block32768.hpExp389269, ht := by decide },
  { original := ⟨32926, by norm_num⟩, p := 389273, hp := Block32768.hp389273, r := 130330, t := 87516, hrt := by decide, hc1 := Block32768.hc1389273, hpExp := Block32768.hpExp389273, ht := by decide },
  { original := ⟨32927, by norm_num⟩, p := 389297, hp := Block32768.hp389297, r := 193622, t := 294955, hrt := by decide, hc1 := Block32768.hc1389297, hpExp := Block32768.hpExp389297, ht := by decide },
  { original := ⟨32928, by norm_num⟩, p := 389299, hp := Block32768.hp389299, r := 39789, t := 171159, hrt := by decide, hc1 := Block32768.hc1389299, hpExp := Block32768.hpExp389299, ht := by decide },
  { original := ⟨32929, by norm_num⟩, p := 389369, hp := Block32768.hp389369, r := 92765, t := 348027, hrt := by decide, hc1 := Block32768.hc1389369, hpExp := Block32768.hpExp389369, ht := by decide },
  { original := ⟨32930, by norm_num⟩, p := 389399, hp := Block32768.hp389399, r := 217299, t := 165700, hrt := by decide, hc1 := Block32768.hc1389399, hpExp := Block32768.hpExp389399, ht := by decide },
  { original := ⟨32931, by norm_num⟩, p := 389401, hp := Block32768.hp389401, r := 156261, t := 274115, hrt := by decide, hc1 := Block32768.hc1389401, hpExp := Block32768.hpExp389401, ht := by decide },
  { original := ⟨32932, by norm_num⟩, p := 389401, hp := Block32768.hp389401, r := 174997, t := 115078, hrt := by decide, hc1 := Block32768.hc1389401, hpExp := Block32768.hpExp389401, ht := by decide },
  { original := ⟨32933, by norm_num⟩, p := 389401, hp := Block32768.hp389401, r := 330344, t := 208, hrt := by decide, hc1 := Block32768.hc1389401, hpExp := Block32768.hpExp389401, ht := by decide },
  { original := ⟨32934, by norm_num⟩, p := 389461, hp := Block32768.hp389461, r := 122151, t := 288180, hrt := by decide, hc1 := Block32768.hc1389461, hpExp := Block32768.hpExp389461, ht := by decide },
  { original := ⟨32935, by norm_num⟩, p := 389461, hp := Block32768.hp389461, r := 160099, t := 352289, hrt := by decide, hc1 := Block32768.hc1389461, hpExp := Block32768.hpExp389461, ht := by decide },
  { original := ⟨32936, by norm_num⟩, p := 389461, hp := Block32768.hp389461, r := 237758, t := 138453, hrt := by decide, hc1 := Block32768.hc1389461, hpExp := Block32768.hpExp389461, ht := by decide },
  { original := ⟨32937, by norm_num⟩, p := 389479, hp := Block32768.hp389479, r := 302607, t := 359754, hrt := by decide, hc1 := Block32768.hc1389479, hpExp := Block32768.hpExp389479, ht := by decide },
  { original := ⟨32938, by norm_num⟩, p := 389507, hp := Block32768.hp389507, r := 346618, t := 2779, hrt := by decide, hc1 := Block32768.hc1389507, hpExp := Block32768.hpExp389507, ht := by decide },
  { original := ⟨32939, by norm_num⟩, p := 389513, hp := Block32768.hp389513, r := 154211, t := 158946, hrt := by decide, hc1 := Block32768.hc1389513, hpExp := Block32768.hpExp389513, ht := by decide },
  { original := ⟨32940, by norm_num⟩, p := 389533, hp := Block32768.hp389533, r := 111804, t := 318904, hrt := by decide, hc1 := Block32768.hc1389533, hpExp := Block32768.hpExp389533, ht := by decide },
  { original := ⟨32941, by norm_num⟩, p := 389539, hp := Block32768.hp389539, r := 177717, t := 233708, hrt := by decide, hc1 := Block32768.hc1389539, hpExp := Block32768.hpExp389539, ht := by decide },
  { original := ⟨32942, by norm_num⟩, p := 389539, hp := Block32768.hp389539, r := 329182, t := 285792, hrt := by decide, hc1 := Block32768.hc1389539, hpExp := Block32768.hpExp389539, ht := by decide },
  { original := ⟨32943, by norm_num⟩, p := 389539, hp := Block32768.hp389539, r := 347320, t := 259578, hrt := by decide, hc1 := Block32768.hc1389539, hpExp := Block32768.hpExp389539, ht := by decide },
  { original := ⟨32944, by norm_num⟩, p := 389563, hp := Block32768.hp389563, r := 88761, t := 163555, hrt := by decide, hc1 := Block32768.hc1389563, hpExp := Block32768.hpExp389563, ht := by decide },
  { original := ⟨32945, by norm_num⟩, p := 389567, hp := Block32768.hp389567, r := 29286, t := 9541, hrt := by decide, hc1 := Block32768.hc1389567, hpExp := Block32768.hpExp389567, ht := by decide },
  { original := ⟨32946, by norm_num⟩, p := 389567, hp := Block32768.hp389567, r := 120380, t := 75244, hrt := by decide, hc1 := Block32768.hc1389567, hpExp := Block32768.hpExp389567, ht := by decide },
  { original := ⟨32947, by norm_num⟩, p := 389567, hp := Block32768.hp389567, r := 263919, t := 304782, hrt := by decide, hc1 := Block32768.hc1389567, hpExp := Block32768.hpExp389567, ht := by decide },
  { original := ⟨32948, by norm_num⟩, p := 389569, hp := Block32768.hp389569, r := 129745, t := 307194, hrt := by decide, hc1 := Block32768.hc1389569, hpExp := Block32768.hpExp389569, ht := by decide },
  { original := ⟨32949, by norm_num⟩, p := 389569, hp := Block32768.hp389569, r := 213709, t := 161745, hrt := by decide, hc1 := Block32768.hc1389569, hpExp := Block32768.hpExp389569, ht := by decide },
  { original := ⟨32950, by norm_num⟩, p := 389569, hp := Block32768.hp389569, r := 384991, t := 310199, hrt := by decide, hc1 := Block32768.hc1389569, hpExp := Block32768.hpExp389569, ht := by decide },
  { original := ⟨32951, by norm_num⟩, p := 389621, hp := Block32768.hp389621, r := 47426, t := 269414, hrt := by decide, hc1 := Block32768.hc1389621, hpExp := Block32768.hpExp389621, ht := by decide },
  { original := ⟨32952, by norm_num⟩, p := 389629, hp := Block32768.hp389629, r := 193613, t := 187497, hrt := by decide, hc1 := Block32768.hc1389629, hpExp := Block32768.hpExp389629, ht := by decide },
  { original := ⟨32953, by norm_num⟩, p := 389659, hp := Block32768.hp389659, r := 311468, t := 217778, hrt := by decide, hc1 := Block32768.hc1389659, hpExp := Block32768.hpExp389659, ht := by decide },
  { original := ⟨32954, by norm_num⟩, p := 389699, hp := Block32768.hp389699, r := 46321, t := 351992, hrt := by decide, hc1 := Block32768.hc1389699, hpExp := Block32768.hpExp389699, ht := by decide },
  { original := ⟨32955, by norm_num⟩, p := 389713, hp := Block32768.hp389713, r := 222503, t := 65735, hrt := by decide, hc1 := Block32768.hc1389713, hpExp := Block32768.hpExp389713, ht := by decide },
  { original := ⟨32956, by norm_num⟩, p := 389743, hp := Block32768.hp389743, r := 121157, t := 135647, hrt := by decide, hc1 := Block32768.hc1389743, hpExp := Block32768.hpExp389743, ht := by decide },
  { original := ⟨32957, by norm_num⟩, p := 389743, hp := Block32768.hp389743, r := 198062, t := 237374, hrt := by decide, hc1 := Block32768.hc1389743, hpExp := Block32768.hpExp389743, ht := by decide },
  { original := ⟨32958, by norm_num⟩, p := 389743, hp := Block32768.hp389743, r := 265310, t := 16722, hrt := by decide, hc1 := Block32768.hc1389743, hpExp := Block32768.hpExp389743, ht := by decide },
  { original := ⟨32959, by norm_num⟩, p := 389761, hp := Block32768.hp389761, r := 344822, t := 112681, hrt := by decide, hc1 := Block32768.hc1389761, hpExp := Block32768.hpExp389761, ht := by decide },
  { original := ⟨32960, by norm_num⟩, p := 389783, hp := Block32768.hp389783, r := 216706, t := 370793, hrt := by decide, hc1 := Block32768.hc1389783, hpExp := Block32768.hpExp389783, ht := by decide },
  { original := ⟨32961, by norm_num⟩, p := 389783, hp := Block32768.hp389783, r := 292286, t := 207658, hrt := by decide, hc1 := Block32768.hc1389783, hpExp := Block32768.hpExp389783, ht := by decide },
  { original := ⟨32962, by norm_num⟩, p := 389783, hp := Block32768.hp389783, r := 298531, t := 201115, hrt := by decide, hc1 := Block32768.hc1389783, hpExp := Block32768.hpExp389783, ht := by decide },
  { original := ⟨32963, by norm_num⟩, p := 389797, hp := Block32768.hp389797, r := 48380, t := 209315, hrt := by decide, hc1 := Block32768.hc1389797, hpExp := Block32768.hpExp389797, ht := by decide },
  { original := ⟨32964, by norm_num⟩, p := 389797, hp := Block32768.hp389797, r := 87109, t := 333806, hrt := by decide, hc1 := Block32768.hc1389797, hpExp := Block32768.hpExp389797, ht := by decide },
  { original := ⟨32965, by norm_num⟩, p := 389797, hp := Block32768.hp389797, r := 237667, t := 236473, hrt := by decide, hc1 := Block32768.hc1389797, hpExp := Block32768.hpExp389797, ht := by decide },
  { original := ⟨32966, by norm_num⟩, p := 389819, hp := Block32768.hp389819, r := 141037, t := 284570, hrt := by decide, hc1 := Block32768.hc1389819, hpExp := Block32768.hpExp389819, ht := by decide },
  { original := ⟨32967, by norm_num⟩, p := 389819, hp := Block32768.hp389819, r := 244274, t := 47414, hrt := by decide, hc1 := Block32768.hc1389819, hpExp := Block32768.hpExp389819, ht := by decide },
  { original := ⟨32968, by norm_num⟩, p := 389819, hp := Block32768.hp389819, r := 321074, t := 57835, hrt := by decide, hc1 := Block32768.hc1389819, hpExp := Block32768.hpExp389819, ht := by decide },
  { original := ⟨32969, by norm_num⟩, p := 389849, hp := Block32768.hp389849, r := 360315, t := 378280, hrt := by decide, hc1 := Block32768.hc1389849, hpExp := Block32768.hpExp389849, ht := by decide },
  { original := ⟨32970, by norm_num⟩, p := 389867, hp := Block32768.hp389867, r := 95713, t := 277156, hrt := by decide, hc1 := Block32768.hc1389867, hpExp := Block32768.hpExp389867, ht := by decide },
  { original := ⟨32971, by norm_num⟩, p := 389897, hp := Block32768.hp389897, r := 250676, t := 112798, hrt := by decide, hc1 := Block32768.hc1389897, hpExp := Block32768.hpExp389897, ht := by decide },
  { original := ⟨32972, by norm_num⟩, p := 389903, hp := Block32768.hp389903, r := 155898, t := 332954, hrt := by decide, hc1 := Block32768.hc1389903, hpExp := Block32768.hpExp389903, ht := by decide },
  { original := ⟨32973, by norm_num⟩, p := 389911, hp := Block32768.hp389911, r := 316436, t := 78802, hrt := by decide, hc1 := Block32768.hc1389911, hpExp := Block32768.hpExp389911, ht := by decide },
  { original := ⟨32974, by norm_num⟩, p := 389927, hp := Block32768.hp389927, r := 38628, t := 165226, hrt := by decide, hc1 := Block32768.hc1389927, hpExp := Block32768.hpExp389927, ht := by decide },
  { original := ⟨32975, by norm_num⟩, p := 389941, hp := Block32768.hp389941, r := 145400, t := 220622, hrt := by decide, hc1 := Block32768.hc1389941, hpExp := Block32768.hpExp389941, ht := by decide },
  { original := ⟨32976, by norm_num⟩, p := 389957, hp := Block32768.hp389957, r := 2574, t := 350343, hrt := by decide, hc1 := Block32768.hc1389957, hpExp := Block32768.hpExp389957, ht := by decide },
  { original := ⟨32977, by norm_num⟩, p := 389957, hp := Block32768.hp389957, r := 167359, t := 219931, hrt := by decide, hc1 := Block32768.hc1389957, hpExp := Block32768.hpExp389957, ht := by decide },
  { original := ⟨32978, by norm_num⟩, p := 389957, hp := Block32768.hp389957, r := 198785, t := 209640, hrt := by decide, hc1 := Block32768.hc1389957, hpExp := Block32768.hpExp389957, ht := by decide },
  { original := ⟨32979, by norm_num⟩, p := 389981, hp := Block32768.hp389981, r := 300888, t := 87800, hrt := by decide, hc1 := Block32768.hc1389981, hpExp := Block32768.hpExp389981, ht := by decide },
  { original := ⟨32980, by norm_num⟩, p := 389999, hp := Block32768.hp389999, r := 5575, t := 46184, hrt := by decide, hc1 := Block32768.hc1389999, hpExp := Block32768.hpExp389999, ht := by decide },
  { original := ⟨32981, by norm_num⟩, p := 390001, hp := Block32768.hp390001, r := 103898, t := 235647, hrt := by decide, hc1 := Block32768.hc1390001, hpExp := Block32768.hpExp390001, ht := by decide },
  { original := ⟨32982, by norm_num⟩, p := 390067, hp := Block32768.hp390067, r := 222362, t := 24956, hrt := by decide, hc1 := Block32768.hc1390067, hpExp := Block32768.hpExp390067, ht := by decide },
  { original := ⟨32983, by norm_num⟩, p := 390097, hp := Block32768.hp390097, r := 90291, t := 323443, hrt := by decide, hc1 := Block32768.hc1390097, hpExp := Block32768.hpExp390097, ht := by decide },
  { original := ⟨32984, by norm_num⟩, p := 390107, hp := Block32768.hp390107, r := 285661, t := 273503, hrt := by decide, hc1 := Block32768.hc1390107, hpExp := Block32768.hpExp390107, ht := by decide },
  { original := ⟨32985, by norm_num⟩, p := 390109, hp := Block32768.hp390109, r := 276496, t := 200702, hrt := by decide, hc1 := Block32768.hc1390109, hpExp := Block32768.hpExp390109, ht := by decide },
  { original := ⟨32986, by norm_num⟩, p := 390113, hp := Block32768.hp390113, r := 244410, t := 290732, hrt := by decide, hc1 := Block32768.hc1390113, hpExp := Block32768.hpExp390113, ht := by decide },
  { original := ⟨32987, by norm_num⟩, p := 390193, hp := Block32768.hp390193, r := 57864, t := 346304, hrt := by decide, hc1 := Block32768.hc1390193, hpExp := Block32768.hpExp390193, ht := by decide },
  { original := ⟨32988, by norm_num⟩, p := 390193, hp := Block32768.hp390193, r := 72794, t := 120690, hrt := by decide, hc1 := Block32768.hc1390193, hpExp := Block32768.hpExp390193, ht := by decide },
  { original := ⟨32989, by norm_num⟩, p := 390193, hp := Block32768.hp390193, r := 344163, t := 313392, hrt := by decide, hc1 := Block32768.hc1390193, hpExp := Block32768.hpExp390193, ht := by decide },
  { original := ⟨32990, by norm_num⟩, p := 390199, hp := Block32768.hp390199, r := 21671, t := 148465, hrt := by decide, hc1 := Block32768.hc1390199, hpExp := Block32768.hpExp390199, ht := by decide },
  { original := ⟨32991, by norm_num⟩, p := 390199, hp := Block32768.hp390199, r := 196251, t := 227536, hrt := by decide, hc1 := Block32768.hc1390199, hpExp := Block32768.hpExp390199, ht := by decide },
  { original := ⟨32992, by norm_num⟩, p := 390199, hp := Block32768.hp390199, r := 313501, t := 14198, hrt := by decide, hc1 := Block32768.hc1390199, hpExp := Block32768.hpExp390199, ht := by decide },
  { original := ⟨32993, by norm_num⟩, p := 390209, hp := Block32768.hp390209, r := 247616, t := 247861, hrt := by decide, hc1 := Block32768.hc1390209, hpExp := Block32768.hpExp390209, ht := by decide },
  { original := ⟨32994, by norm_num⟩, p := 390209, hp := Block32768.hp390209, r := 282823, t := 60653, hrt := by decide, hc1 := Block32768.hc1390209, hpExp := Block32768.hpExp390209, ht := by decide },
  { original := ⟨32995, by norm_num⟩, p := 390209, hp := Block32768.hp390209, r := 377060, t := 81695, hrt := by decide, hc1 := Block32768.hc1390209, hpExp := Block32768.hpExp390209, ht := by decide },
  { original := ⟨32996, by norm_num⟩, p := 390223, hp := Block32768.hp390223, r := 237825, t := 319109, hrt := by decide, hc1 := Block32768.hc1390223, hpExp := Block32768.hpExp390223, ht := by decide },
  { original := ⟨32997, by norm_num⟩, p := 390281, hp := Block32768.hp390281, r := 202001, t := 312975, hrt := by decide, hc1 := Block32768.hc1390281, hpExp := Block32768.hpExp390281, ht := by decide },
  { original := ⟨32998, by norm_num⟩, p := 390307, hp := Block32768.hp390307, r := 40161, t := 354027, hrt := by decide, hc1 := Block32768.hc1390307, hpExp := Block32768.hpExp390307, ht := by decide },
  { original := ⟨32999, by norm_num⟩, p := 390307, hp := Block32768.hp390307, r := 87691, t := 260779, hrt := by decide, hc1 := Block32768.hc1390307, hpExp := Block32768.hpExp390307, ht := by decide },
  { original := ⟨33000, by norm_num⟩, p := 390307, hp := Block32768.hp390307, r := 173896, t := 165808, hrt := by decide, hc1 := Block32768.hc1390307, hpExp := Block32768.hpExp390307, ht := by decide },
  { original := ⟨33001, by norm_num⟩, p := 390323, hp := Block32768.hp390323, r := 249703, t := 244644, hrt := by decide, hc1 := Block32768.hc1390323, hpExp := Block32768.hpExp390323, ht := by decide },
  { original := ⟨33002, by norm_num⟩, p := 390343, hp := Block32768.hp390343, r := 184204, t := 331399, hrt := by decide, hc1 := Block32768.hc1390343, hpExp := Block32768.hpExp390343, ht := by decide },
  { original := ⟨33003, by norm_num⟩, p := 390353, hp := Block32768.hp390353, r := 41561, t := 144095, hrt := by decide, hc1 := Block32768.hc1390353, hpExp := Block32768.hpExp390353, ht := by decide },
  { original := ⟨33004, by norm_num⟩, p := 390353, hp := Block32768.hp390353, r := 168480, t := 130301, hrt := by decide, hc1 := Block32768.hc1390353, hpExp := Block32768.hpExp390353, ht := by decide },
  { original := ⟨33005, by norm_num⟩, p := 390353, hp := Block32768.hp390353, r := 381394, t := 115957, hrt := by decide, hc1 := Block32768.hc1390353, hpExp := Block32768.hpExp390353, ht := by decide },
  { original := ⟨33006, by norm_num⟩, p := 390359, hp := Block32768.hp390359, r := 151924, t := 160238, hrt := by decide, hc1 := Block32768.hc1390359, hpExp := Block32768.hpExp390359, ht := by decide },
  { original := ⟨33007, by norm_num⟩, p := 390359, hp := Block32768.hp390359, r := 233479, t := 75496, hrt := by decide, hc1 := Block32768.hc1390359, hpExp := Block32768.hpExp390359, ht := by decide },
  { original := ⟨33008, by norm_num⟩, p := 390359, hp := Block32768.hp390359, r := 349069, t := 154625, hrt := by decide, hc1 := Block32768.hc1390359, hpExp := Block32768.hpExp390359, ht := by decide },
  { original := ⟨33009, by norm_num⟩, p := 390373, hp := Block32768.hp390373, r := 5039, t := 157046, hrt := by decide, hc1 := Block32768.hc1390373, hpExp := Block32768.hpExp390373, ht := by decide },
  { original := ⟨33010, by norm_num⟩, p := 390389, hp := Block32768.hp390389, r := 263736, t := 59011, hrt := by decide, hc1 := Block32768.hc1390389, hpExp := Block32768.hpExp390389, ht := by decide },
  { original := ⟨33011, by norm_num⟩, p := 390391, hp := Block32768.hp390391, r := 63656, t := 357037, hrt := by decide, hc1 := Block32768.hc1390391, hpExp := Block32768.hpExp390391, ht := by decide },
  { original := ⟨33012, by norm_num⟩, p := 390391, hp := Block32768.hp390391, r := 90092, t := 139228, hrt := by decide, hc1 := Block32768.hc1390391, hpExp := Block32768.hpExp390391, ht := by decide },
  { original := ⟨33013, by norm_num⟩, p := 390391, hp := Block32768.hp390391, r := 215262, t := 284517, hrt := by decide, hc1 := Block32768.hc1390391, hpExp := Block32768.hpExp390391, ht := by decide },
  { original := ⟨33014, by norm_num⟩, p := 390407, hp := Block32768.hp390407, r := 12800, t := 308127, hrt := by decide, hc1 := Block32768.hc1390407, hpExp := Block32768.hpExp390407, ht := by decide },
  { original := ⟨33015, by norm_num⟩, p := 390407, hp := Block32768.hp390407, r := 190918, t := 126710, hrt := by decide, hc1 := Block32768.hc1390407, hpExp := Block32768.hpExp390407, ht := by decide },
  { original := ⟨33016, by norm_num⟩, p := 390407, hp := Block32768.hp390407, r := 284825, t := 345977, hrt := by decide, hc1 := Block32768.hc1390407, hpExp := Block32768.hpExp390407, ht := by decide },
  { original := ⟨33017, by norm_num⟩, p := 390413, hp := Block32768.hp390413, r := 382272, t := 246357, hrt := by decide, hc1 := Block32768.hc1390413, hpExp := Block32768.hpExp390413, ht := by decide },
  { original := ⟨33018, by norm_num⟩, p := 390421, hp := Block32768.hp390421, r := 266023, t := 305290, hrt := by decide, hc1 := Block32768.hc1390421, hpExp := Block32768.hpExp390421, ht := by decide },
  { original := ⟨33019, by norm_num⟩, p := 390433, hp := Block32768.hp390433, r := 306514, t := 272481, hrt := by decide, hc1 := Block32768.hc1390433, hpExp := Block32768.hpExp390433, ht := by decide },
  { original := ⟨33020, by norm_num⟩, p := 390437, hp := Block32768.hp390437, r := 268721, t := 177152, hrt := by decide, hc1 := Block32768.hc1390437, hpExp := Block32768.hpExp390437, ht := by decide },
  { original := ⟨33021, by norm_num⟩, p := 390463, hp := Block32768.hp390463, r := 233724, t := 386243, hrt := by decide, hc1 := Block32768.hc1390463, hpExp := Block32768.hpExp390463, ht := by decide },
  { original := ⟨33022, by norm_num⟩, p := 390479, hp := Block32768.hp390479, r := 88115, t := 341682, hrt := by decide, hc1 := Block32768.hc1390479, hpExp := Block32768.hpExp390479, ht := by decide },
  { original := ⟨33023, by norm_num⟩, p := 390493, hp := Block32768.hp390493, r := 150703, t := 38400, hrt := by decide, hc1 := Block32768.hc1390493, hpExp := Block32768.hpExp390493, ht := by decide },
  { original := ⟨33024, by norm_num⟩, p := 390493, hp := Block32768.hp390493, r := 180629, t := 136175, hrt := by decide, hc1 := Block32768.hc1390493, hpExp := Block32768.hpExp390493, ht := by decide },
  { original := ⟨33025, by norm_num⟩, p := 390493, hp := Block32768.hp390493, r := 269332, t := 215918, hrt := by decide, hc1 := Block32768.hc1390493, hpExp := Block32768.hpExp390493, ht := by decide },
  { original := ⟨33026, by norm_num⟩, p := 390499, hp := Block32768.hp390499, r := 125317, t := 34300, hrt := by decide, hc1 := Block32768.hc1390499, hpExp := Block32768.hpExp390499, ht := by decide },
  { original := ⟨33027, by norm_num⟩, p := 390527, hp := Block32768.hp390527, r := 134348, t := 87157, hrt := by decide, hc1 := Block32768.hc1390527, hpExp := Block32768.hpExp390527, ht := by decide },
  { original := ⟨33028, by norm_num⟩, p := 390527, hp := Block32768.hp390527, r := 215647, t := 168464, hrt := by decide, hc1 := Block32768.hc1390527, hpExp := Block32768.hpExp390527, ht := by decide },
  { original := ⟨33029, by norm_num⟩, p := 390527, hp := Block32768.hp390527, r := 274096, t := 134906, hrt := by decide, hc1 := Block32768.hc1390527, hpExp := Block32768.hpExp390527, ht := by decide },
  { original := ⟨33030, by norm_num⟩, p := 390553, hp := Block32768.hp390553, r := 170239, t := 40449, hrt := by decide, hc1 := Block32768.hc1390553, hpExp := Block32768.hpExp390553, ht := by decide },
  { original := ⟨33031, by norm_num⟩, p := 390581, hp := Block32768.hp390581, r := 355687, t := 19376, hrt := by decide, hc1 := Block32768.hc1390581, hpExp := Block32768.hpExp390581, ht := by decide },
  { original := ⟨33032, by norm_num⟩, p := 390647, hp := Block32768.hp390647, r := 87324, t := 66576, hrt := by decide, hc1 := Block32768.hc1390647, hpExp := Block32768.hpExp390647, ht := by decide },
  { original := ⟨33033, by norm_num⟩, p := 390647, hp := Block32768.hp390647, r := 152629, t := 35706, hrt := by decide, hc1 := Block32768.hc1390647, hpExp := Block32768.hpExp390647, ht := by decide },
  { original := ⟨33034, by norm_num⟩, p := 390647, hp := Block32768.hp390647, r := 176896, t := 288365, hrt := by decide, hc1 := Block32768.hc1390647, hpExp := Block32768.hpExp390647, ht := by decide },
  { original := ⟨33035, by norm_num⟩, p := 390671, hp := Block32768.hp390671, r := 330706, t := 248200, hrt := by decide, hc1 := Block32768.hc1390671, hpExp := Block32768.hpExp390671, ht := by decide },
  { original := ⟨33036, by norm_num⟩, p := 390673, hp := Block32768.hp390673, r := 69485, t := 61359, hrt := by decide, hc1 := Block32768.hc1390673, hpExp := Block32768.hpExp390673, ht := by decide },
  { original := ⟨33037, by norm_num⟩, p := 390673, hp := Block32768.hp390673, r := 113583, t := 321425, hrt := by decide, hc1 := Block32768.hc1390673, hpExp := Block32768.hpExp390673, ht := by decide },
  { original := ⟨33038, by norm_num⟩, p := 390673, hp := Block32768.hp390673, r := 116652, t := 7889, hrt := by decide, hc1 := Block32768.hc1390673, hpExp := Block32768.hpExp390673, ht := by decide },
  { original := ⟨33039, by norm_num⟩, p := 390703, hp := Block32768.hp390703, r := 1700, t := 66598, hrt := by decide, hc1 := Block32768.hc1390703, hpExp := Block32768.hpExp390703, ht := by decide },
  { original := ⟨33040, by norm_num⟩, p := 390707, hp := Block32768.hp390707, r := 220420, t := 49777, hrt := by decide, hc1 := Block32768.hc1390707, hpExp := Block32768.hpExp390707, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime32768 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert32768 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert32768_original : CertSeq 32768 cert32768 := by intro i; fin_cases i <;> rfl

theorem cert32768_rawRoot (i : Fin 256) : rawEval (cert32768 i).p (cert32768 i).r = 0 := by
  exact cert_rawRoot (cert32768 i)

@[simp] theorem prime32768_absNorm (i : Fin 256) :
    (prime32768 i).asIdeal.absNorm = (cert32768 i).p := by
  simp [prime32768]

@[simp] theorem prime32768_inertiaDeg (i : Fin 256) :
    (prime32768 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime32768]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert32768_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert32768_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime32768_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime32768_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
