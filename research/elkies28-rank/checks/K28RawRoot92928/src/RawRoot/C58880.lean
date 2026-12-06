import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block58880
theorem hp734207 : Nat.Prime 734207 := by norm_num
theorem hc1734207 : (K28Cubic.c1 : ZMod 734207) ≠ 0 := by decide
theorem hpExp734207 : ¬ 734207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734221 : Nat.Prime 734221 := by norm_num
theorem hc1734221 : (K28Cubic.c1 : ZMod 734221) ≠ 0 := by decide
theorem hpExp734221 : ¬ 734221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734233 : Nat.Prime 734233 := by norm_num
theorem hc1734233 : (K28Cubic.c1 : ZMod 734233) ≠ 0 := by decide
theorem hpExp734233 : ¬ 734233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734273 : Nat.Prime 734273 := by norm_num
theorem hc1734273 : (K28Cubic.c1 : ZMod 734273) ≠ 0 := by decide
theorem hpExp734273 : ¬ 734273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734291 : Nat.Prime 734291 := by norm_num
theorem hc1734291 : (K28Cubic.c1 : ZMod 734291) ≠ 0 := by decide
theorem hpExp734291 : ¬ 734291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734303 : Nat.Prime 734303 := by norm_num
theorem hc1734303 : (K28Cubic.c1 : ZMod 734303) ≠ 0 := by decide
theorem hpExp734303 : ¬ 734303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734329 : Nat.Prime 734329 := by norm_num
theorem hc1734329 : (K28Cubic.c1 : ZMod 734329) ≠ 0 := by decide
theorem hpExp734329 : ¬ 734329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734347 : Nat.Prime 734347 := by norm_num
theorem hc1734347 : (K28Cubic.c1 : ZMod 734347) ≠ 0 := by decide
theorem hpExp734347 : ¬ 734347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734381 : Nat.Prime 734381 := by norm_num
theorem hc1734381 : (K28Cubic.c1 : ZMod 734381) ≠ 0 := by decide
theorem hpExp734381 : ¬ 734381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734401 : Nat.Prime 734401 := by norm_num
theorem hc1734401 : (K28Cubic.c1 : ZMod 734401) ≠ 0 := by decide
theorem hpExp734401 : ¬ 734401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734411 : Nat.Prime 734411 := by norm_num
theorem hc1734411 : (K28Cubic.c1 : ZMod 734411) ≠ 0 := by decide
theorem hpExp734411 : ¬ 734411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734431 : Nat.Prime 734431 := by norm_num
theorem hc1734431 : (K28Cubic.c1 : ZMod 734431) ≠ 0 := by decide
theorem hpExp734431 : ¬ 734431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734443 : Nat.Prime 734443 := by norm_num
theorem hc1734443 : (K28Cubic.c1 : ZMod 734443) ≠ 0 := by decide
theorem hpExp734443 : ¬ 734443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734471 : Nat.Prime 734471 := by norm_num
theorem hc1734471 : (K28Cubic.c1 : ZMod 734471) ≠ 0 := by decide
theorem hpExp734471 : ¬ 734471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734477 : Nat.Prime 734477 := by norm_num
theorem hc1734477 : (K28Cubic.c1 : ZMod 734477) ≠ 0 := by decide
theorem hpExp734477 : ¬ 734477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734479 : Nat.Prime 734479 := by norm_num
theorem hc1734479 : (K28Cubic.c1 : ZMod 734479) ≠ 0 := by decide
theorem hpExp734479 : ¬ 734479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734497 : Nat.Prime 734497 := by norm_num
theorem hc1734497 : (K28Cubic.c1 : ZMod 734497) ≠ 0 := by decide
theorem hpExp734497 : ¬ 734497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734537 : Nat.Prime 734537 := by norm_num
theorem hc1734537 : (K28Cubic.c1 : ZMod 734537) ≠ 0 := by decide
theorem hpExp734537 : ¬ 734537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734549 : Nat.Prime 734549 := by norm_num
theorem hc1734549 : (K28Cubic.c1 : ZMod 734549) ≠ 0 := by decide
theorem hpExp734549 : ¬ 734549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734557 : Nat.Prime 734557 := by norm_num
theorem hc1734557 : (K28Cubic.c1 : ZMod 734557) ≠ 0 := by decide
theorem hpExp734557 : ¬ 734557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734567 : Nat.Prime 734567 := by norm_num
theorem hc1734567 : (K28Cubic.c1 : ZMod 734567) ≠ 0 := by decide
theorem hpExp734567 : ¬ 734567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734647 : Nat.Prime 734647 := by norm_num
theorem hc1734647 : (K28Cubic.c1 : ZMod 734647) ≠ 0 := by decide
theorem hpExp734647 : ¬ 734647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734663 : Nat.Prime 734663 := by norm_num
theorem hc1734663 : (K28Cubic.c1 : ZMod 734663) ≠ 0 := by decide
theorem hpExp734663 : ¬ 734663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734687 : Nat.Prime 734687 := by norm_num
theorem hc1734687 : (K28Cubic.c1 : ZMod 734687) ≠ 0 := by decide
theorem hpExp734687 : ¬ 734687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734707 : Nat.Prime 734707 := by norm_num
theorem hc1734707 : (K28Cubic.c1 : ZMod 734707) ≠ 0 := by decide
theorem hpExp734707 : ¬ 734707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734717 : Nat.Prime 734717 := by norm_num
theorem hc1734717 : (K28Cubic.c1 : ZMod 734717) ≠ 0 := by decide
theorem hpExp734717 : ¬ 734717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734729 : Nat.Prime 734729 := by norm_num
theorem hc1734729 : (K28Cubic.c1 : ZMod 734729) ≠ 0 := by decide
theorem hpExp734729 : ¬ 734729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734737 : Nat.Prime 734737 := by norm_num
theorem hc1734737 : (K28Cubic.c1 : ZMod 734737) ≠ 0 := by decide
theorem hpExp734737 : ¬ 734737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734743 : Nat.Prime 734743 := by norm_num
theorem hc1734743 : (K28Cubic.c1 : ZMod 734743) ≠ 0 := by decide
theorem hpExp734743 : ¬ 734743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734771 : Nat.Prime 734771 := by norm_num
theorem hc1734771 : (K28Cubic.c1 : ZMod 734771) ≠ 0 := by decide
theorem hpExp734771 : ¬ 734771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734803 : Nat.Prime 734803 := by norm_num
theorem hc1734803 : (K28Cubic.c1 : ZMod 734803) ≠ 0 := by decide
theorem hpExp734803 : ¬ 734803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734807 : Nat.Prime 734807 := by norm_num
theorem hc1734807 : (K28Cubic.c1 : ZMod 734807) ≠ 0 := by decide
theorem hpExp734807 : ¬ 734807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734813 : Nat.Prime 734813 := by norm_num
theorem hc1734813 : (K28Cubic.c1 : ZMod 734813) ≠ 0 := by decide
theorem hpExp734813 : ¬ 734813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734837 : Nat.Prime 734837 := by norm_num
theorem hc1734837 : (K28Cubic.c1 : ZMod 734837) ≠ 0 := by decide
theorem hpExp734837 : ¬ 734837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734849 : Nat.Prime 734849 := by norm_num
theorem hc1734849 : (K28Cubic.c1 : ZMod 734849) ≠ 0 := by decide
theorem hpExp734849 : ¬ 734849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734869 : Nat.Prime 734869 := by norm_num
theorem hc1734869 : (K28Cubic.c1 : ZMod 734869) ≠ 0 := by decide
theorem hpExp734869 : ¬ 734869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734897 : Nat.Prime 734897 := by norm_num
theorem hc1734897 : (K28Cubic.c1 : ZMod 734897) ≠ 0 := by decide
theorem hpExp734897 : ¬ 734897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734911 : Nat.Prime 734911 := by norm_num
theorem hc1734911 : (K28Cubic.c1 : ZMod 734911) ≠ 0 := by decide
theorem hpExp734911 : ¬ 734911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734933 : Nat.Prime 734933 := by norm_num
theorem hc1734933 : (K28Cubic.c1 : ZMod 734933) ≠ 0 := by decide
theorem hpExp734933 : ¬ 734933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp734971 : Nat.Prime 734971 := by norm_num
theorem hc1734971 : (K28Cubic.c1 : ZMod 734971) ≠ 0 := by decide
theorem hpExp734971 : ¬ 734971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 734971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735001 : Nat.Prime 735001 := by norm_num
theorem hc1735001 : (K28Cubic.c1 : ZMod 735001) ≠ 0 := by decide
theorem hpExp735001 : ¬ 735001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735061 : Nat.Prime 735061 := by norm_num
theorem hc1735061 : (K28Cubic.c1 : ZMod 735061) ≠ 0 := by decide
theorem hpExp735061 : ¬ 735061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735067 : Nat.Prime 735067 := by norm_num
theorem hc1735067 : (K28Cubic.c1 : ZMod 735067) ≠ 0 := by decide
theorem hpExp735067 : ¬ 735067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735107 : Nat.Prime 735107 := by norm_num
theorem hc1735107 : (K28Cubic.c1 : ZMod 735107) ≠ 0 := by decide
theorem hpExp735107 : ¬ 735107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735143 : Nat.Prime 735143 := by norm_num
theorem hc1735143 : (K28Cubic.c1 : ZMod 735143) ≠ 0 := by decide
theorem hpExp735143 : ¬ 735143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735157 : Nat.Prime 735157 := by norm_num
theorem hc1735157 : (K28Cubic.c1 : ZMod 735157) ≠ 0 := by decide
theorem hpExp735157 : ¬ 735157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735169 : Nat.Prime 735169 := by norm_num
theorem hc1735169 : (K28Cubic.c1 : ZMod 735169) ≠ 0 := by decide
theorem hpExp735169 : ¬ 735169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735181 : Nat.Prime 735181 := by norm_num
theorem hc1735181 : (K28Cubic.c1 : ZMod 735181) ≠ 0 := by decide
theorem hpExp735181 : ¬ 735181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735193 : Nat.Prime 735193 := by norm_num
theorem hc1735193 : (K28Cubic.c1 : ZMod 735193) ≠ 0 := by decide
theorem hpExp735193 : ¬ 735193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735209 : Nat.Prime 735209 := by norm_num
theorem hc1735209 : (K28Cubic.c1 : ZMod 735209) ≠ 0 := by decide
theorem hpExp735209 : ¬ 735209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735211 : Nat.Prime 735211 := by norm_num
theorem hc1735211 : (K28Cubic.c1 : ZMod 735211) ≠ 0 := by decide
theorem hpExp735211 : ¬ 735211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735247 : Nat.Prime 735247 := by norm_num
theorem hc1735247 : (K28Cubic.c1 : ZMod 735247) ≠ 0 := by decide
theorem hpExp735247 : ¬ 735247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735271 : Nat.Prime 735271 := by norm_num
theorem hc1735271 : (K28Cubic.c1 : ZMod 735271) ≠ 0 := by decide
theorem hpExp735271 : ¬ 735271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735283 : Nat.Prime 735283 := by norm_num
theorem hc1735283 : (K28Cubic.c1 : ZMod 735283) ≠ 0 := by decide
theorem hpExp735283 : ¬ 735283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735337 : Nat.Prime 735337 := by norm_num
theorem hc1735337 : (K28Cubic.c1 : ZMod 735337) ≠ 0 := by decide
theorem hpExp735337 : ¬ 735337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735341 : Nat.Prime 735341 := by norm_num
theorem hc1735341 : (K28Cubic.c1 : ZMod 735341) ≠ 0 := by decide
theorem hpExp735341 : ¬ 735341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735359 : Nat.Prime 735359 := by norm_num
theorem hc1735359 : (K28Cubic.c1 : ZMod 735359) ≠ 0 := by decide
theorem hpExp735359 : ¬ 735359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735367 : Nat.Prime 735367 := by norm_num
theorem hc1735367 : (K28Cubic.c1 : ZMod 735367) ≠ 0 := by decide
theorem hpExp735367 : ¬ 735367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735373 : Nat.Prime 735373 := by norm_num
theorem hc1735373 : (K28Cubic.c1 : ZMod 735373) ≠ 0 := by decide
theorem hpExp735373 : ¬ 735373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735391 : Nat.Prime 735391 := by norm_num
theorem hc1735391 : (K28Cubic.c1 : ZMod 735391) ≠ 0 := by decide
theorem hpExp735391 : ¬ 735391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735419 : Nat.Prime 735419 := by norm_num
theorem hc1735419 : (K28Cubic.c1 : ZMod 735419) ≠ 0 := by decide
theorem hpExp735419 : ¬ 735419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735421 : Nat.Prime 735421 := by norm_num
theorem hc1735421 : (K28Cubic.c1 : ZMod 735421) ≠ 0 := by decide
theorem hpExp735421 : ¬ 735421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735431 : Nat.Prime 735431 := by norm_num
theorem hc1735431 : (K28Cubic.c1 : ZMod 735431) ≠ 0 := by decide
theorem hpExp735431 : ¬ 735431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735439 : Nat.Prime 735439 := by norm_num
theorem hc1735439 : (K28Cubic.c1 : ZMod 735439) ≠ 0 := by decide
theorem hpExp735439 : ¬ 735439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735443 : Nat.Prime 735443 := by norm_num
theorem hc1735443 : (K28Cubic.c1 : ZMod 735443) ≠ 0 := by decide
theorem hpExp735443 : ¬ 735443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735467 : Nat.Prime 735467 := by norm_num
theorem hc1735467 : (K28Cubic.c1 : ZMod 735467) ≠ 0 := by decide
theorem hpExp735467 : ¬ 735467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735491 : Nat.Prime 735491 := by norm_num
theorem hc1735491 : (K28Cubic.c1 : ZMod 735491) ≠ 0 := by decide
theorem hpExp735491 : ¬ 735491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735533 : Nat.Prime 735533 := by norm_num
theorem hc1735533 : (K28Cubic.c1 : ZMod 735533) ≠ 0 := by decide
theorem hpExp735533 : ¬ 735533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735557 : Nat.Prime 735557 := by norm_num
theorem hc1735557 : (K28Cubic.c1 : ZMod 735557) ≠ 0 := by decide
theorem hpExp735557 : ¬ 735557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735571 : Nat.Prime 735571 := by norm_num
theorem hc1735571 : (K28Cubic.c1 : ZMod 735571) ≠ 0 := by decide
theorem hpExp735571 : ¬ 735571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735617 : Nat.Prime 735617 := by norm_num
theorem hc1735617 : (K28Cubic.c1 : ZMod 735617) ≠ 0 := by decide
theorem hpExp735617 : ¬ 735617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735653 : Nat.Prime 735653 := by norm_num
theorem hc1735653 : (K28Cubic.c1 : ZMod 735653) ≠ 0 := by decide
theorem hpExp735653 : ¬ 735653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735659 : Nat.Prime 735659 := by norm_num
theorem hc1735659 : (K28Cubic.c1 : ZMod 735659) ≠ 0 := by decide
theorem hpExp735659 : ¬ 735659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735689 : Nat.Prime 735689 := by norm_num
theorem hc1735689 : (K28Cubic.c1 : ZMod 735689) ≠ 0 := by decide
theorem hpExp735689 : ¬ 735689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735697 : Nat.Prime 735697 := by norm_num
theorem hc1735697 : (K28Cubic.c1 : ZMod 735697) ≠ 0 := by decide
theorem hpExp735697 : ¬ 735697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735719 : Nat.Prime 735719 := by norm_num
theorem hc1735719 : (K28Cubic.c1 : ZMod 735719) ≠ 0 := by decide
theorem hpExp735719 : ¬ 735719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735733 : Nat.Prime 735733 := by norm_num
theorem hc1735733 : (K28Cubic.c1 : ZMod 735733) ≠ 0 := by decide
theorem hpExp735733 : ¬ 735733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735739 : Nat.Prime 735739 := by norm_num
theorem hc1735739 : (K28Cubic.c1 : ZMod 735739) ≠ 0 := by decide
theorem hpExp735739 : ¬ 735739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735751 : Nat.Prime 735751 := by norm_num
theorem hc1735751 : (K28Cubic.c1 : ZMod 735751) ≠ 0 := by decide
theorem hpExp735751 : ¬ 735751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735809 : Nat.Prime 735809 := by norm_num
theorem hc1735809 : (K28Cubic.c1 : ZMod 735809) ≠ 0 := by decide
theorem hpExp735809 : ¬ 735809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735821 : Nat.Prime 735821 := by norm_num
theorem hc1735821 : (K28Cubic.c1 : ZMod 735821) ≠ 0 := by decide
theorem hpExp735821 : ¬ 735821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735829 : Nat.Prime 735829 := by norm_num
theorem hc1735829 : (K28Cubic.c1 : ZMod 735829) ≠ 0 := by decide
theorem hpExp735829 : ¬ 735829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735853 : Nat.Prime 735853 := by norm_num
theorem hc1735853 : (K28Cubic.c1 : ZMod 735853) ≠ 0 := by decide
theorem hpExp735853 : ¬ 735853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735871 : Nat.Prime 735871 := by norm_num
theorem hc1735871 : (K28Cubic.c1 : ZMod 735871) ≠ 0 := by decide
theorem hpExp735871 : ¬ 735871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735877 : Nat.Prime 735877 := by norm_num
theorem hc1735877 : (K28Cubic.c1 : ZMod 735877) ≠ 0 := by decide
theorem hpExp735877 : ¬ 735877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735883 : Nat.Prime 735883 := by norm_num
theorem hc1735883 : (K28Cubic.c1 : ZMod 735883) ≠ 0 := by decide
theorem hpExp735883 : ¬ 735883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735901 : Nat.Prime 735901 := by norm_num
theorem hc1735901 : (K28Cubic.c1 : ZMod 735901) ≠ 0 := by decide
theorem hpExp735901 : ¬ 735901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735919 : Nat.Prime 735919 := by norm_num
theorem hc1735919 : (K28Cubic.c1 : ZMod 735919) ≠ 0 := by decide
theorem hpExp735919 : ¬ 735919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735937 : Nat.Prime 735937 := by norm_num
theorem hc1735937 : (K28Cubic.c1 : ZMod 735937) ≠ 0 := by decide
theorem hpExp735937 : ¬ 735937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735949 : Nat.Prime 735949 := by norm_num
theorem hc1735949 : (K28Cubic.c1 : ZMod 735949) ≠ 0 := by decide
theorem hpExp735949 : ¬ 735949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735979 : Nat.Prime 735979 := by norm_num
theorem hc1735979 : (K28Cubic.c1 : ZMod 735979) ≠ 0 := by decide
theorem hpExp735979 : ¬ 735979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735983 : Nat.Prime 735983 := by norm_num
theorem hc1735983 : (K28Cubic.c1 : ZMod 735983) ≠ 0 := by decide
theorem hpExp735983 : ¬ 735983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp735997 : Nat.Prime 735997 := by norm_num
theorem hc1735997 : (K28Cubic.c1 : ZMod 735997) ≠ 0 := by decide
theorem hpExp735997 : ¬ 735997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 735997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736039 : Nat.Prime 736039 := by norm_num
theorem hc1736039 : (K28Cubic.c1 : ZMod 736039) ≠ 0 := by decide
theorem hpExp736039 : ¬ 736039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736051 : Nat.Prime 736051 := by norm_num
theorem hc1736051 : (K28Cubic.c1 : ZMod 736051) ≠ 0 := by decide
theorem hpExp736051 : ¬ 736051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736063 : Nat.Prime 736063 := by norm_num
theorem hc1736063 : (K28Cubic.c1 : ZMod 736063) ≠ 0 := by decide
theorem hpExp736063 : ¬ 736063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736091 : Nat.Prime 736091 := by norm_num
theorem hc1736091 : (K28Cubic.c1 : ZMod 736091) ≠ 0 := by decide
theorem hpExp736091 : ¬ 736091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736093 : Nat.Prime 736093 := by norm_num
theorem hc1736093 : (K28Cubic.c1 : ZMod 736093) ≠ 0 := by decide
theorem hpExp736093 : ¬ 736093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736097 : Nat.Prime 736097 := by norm_num
theorem hc1736097 : (K28Cubic.c1 : ZMod 736097) ≠ 0 := by decide
theorem hpExp736097 : ¬ 736097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736111 : Nat.Prime 736111 := by norm_num
theorem hc1736111 : (K28Cubic.c1 : ZMod 736111) ≠ 0 := by decide
theorem hpExp736111 : ¬ 736111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736121 : Nat.Prime 736121 := by norm_num
theorem hc1736121 : (K28Cubic.c1 : ZMod 736121) ≠ 0 := by decide
theorem hpExp736121 : ¬ 736121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736181 : Nat.Prime 736181 := by norm_num
theorem hc1736181 : (K28Cubic.c1 : ZMod 736181) ≠ 0 := by decide
theorem hpExp736181 : ¬ 736181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736243 : Nat.Prime 736243 := by norm_num
theorem hc1736243 : (K28Cubic.c1 : ZMod 736243) ≠ 0 := by decide
theorem hpExp736243 : ¬ 736243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736247 : Nat.Prime 736247 := by norm_num
theorem hc1736247 : (K28Cubic.c1 : ZMod 736247) ≠ 0 := by decide
theorem hpExp736247 : ¬ 736247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736249 : Nat.Prime 736249 := by norm_num
theorem hc1736249 : (K28Cubic.c1 : ZMod 736249) ≠ 0 := by decide
theorem hpExp736249 : ¬ 736249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736277 : Nat.Prime 736277 := by norm_num
theorem hc1736277 : (K28Cubic.c1 : ZMod 736277) ≠ 0 := by decide
theorem hpExp736277 : ¬ 736277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736279 : Nat.Prime 736279 := by norm_num
theorem hc1736279 : (K28Cubic.c1 : ZMod 736279) ≠ 0 := by decide
theorem hpExp736279 : ¬ 736279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736357 : Nat.Prime 736357 := by norm_num
theorem hc1736357 : (K28Cubic.c1 : ZMod 736357) ≠ 0 := by decide
theorem hpExp736357 : ¬ 736357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736367 : Nat.Prime 736367 := by norm_num
theorem hc1736367 : (K28Cubic.c1 : ZMod 736367) ≠ 0 := by decide
theorem hpExp736367 : ¬ 736367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736369 : Nat.Prime 736369 := by norm_num
theorem hc1736369 : (K28Cubic.c1 : ZMod 736369) ≠ 0 := by decide
theorem hpExp736369 : ¬ 736369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736381 : Nat.Prime 736381 := by norm_num
theorem hc1736381 : (K28Cubic.c1 : ZMod 736381) ≠ 0 := by decide
theorem hpExp736381 : ¬ 736381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736387 : Nat.Prime 736387 := by norm_num
theorem hc1736387 : (K28Cubic.c1 : ZMod 736387) ≠ 0 := by decide
theorem hpExp736387 : ¬ 736387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736403 : Nat.Prime 736403 := by norm_num
theorem hc1736403 : (K28Cubic.c1 : ZMod 736403) ≠ 0 := by decide
theorem hpExp736403 : ¬ 736403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736409 : Nat.Prime 736409 := by norm_num
theorem hc1736409 : (K28Cubic.c1 : ZMod 736409) ≠ 0 := by decide
theorem hpExp736409 : ¬ 736409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736433 : Nat.Prime 736433 := by norm_num
theorem hc1736433 : (K28Cubic.c1 : ZMod 736433) ≠ 0 := by decide
theorem hpExp736433 : ¬ 736433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736441 : Nat.Prime 736441 := by norm_num
theorem hc1736441 : (K28Cubic.c1 : ZMod 736441) ≠ 0 := by decide
theorem hpExp736441 : ¬ 736441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736447 : Nat.Prime 736447 := by norm_num
theorem hc1736447 : (K28Cubic.c1 : ZMod 736447) ≠ 0 := by decide
theorem hpExp736447 : ¬ 736447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736511 : Nat.Prime 736511 := by norm_num
theorem hc1736511 : (K28Cubic.c1 : ZMod 736511) ≠ 0 := by decide
theorem hpExp736511 : ¬ 736511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736577 : Nat.Prime 736577 := by norm_num
theorem hc1736577 : (K28Cubic.c1 : ZMod 736577) ≠ 0 := by decide
theorem hpExp736577 : ¬ 736577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736607 : Nat.Prime 736607 := by norm_num
theorem hc1736607 : (K28Cubic.c1 : ZMod 736607) ≠ 0 := by decide
theorem hpExp736607 : ¬ 736607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736639 : Nat.Prime 736639 := by norm_num
theorem hc1736639 : (K28Cubic.c1 : ZMod 736639) ≠ 0 := by decide
theorem hpExp736639 : ¬ 736639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736657 : Nat.Prime 736657 := by norm_num
theorem hc1736657 : (K28Cubic.c1 : ZMod 736657) ≠ 0 := by decide
theorem hpExp736657 : ¬ 736657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736691 : Nat.Prime 736691 := by norm_num
theorem hc1736691 : (K28Cubic.c1 : ZMod 736691) ≠ 0 := by decide
theorem hpExp736691 : ¬ 736691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736699 : Nat.Prime 736699 := by norm_num
theorem hc1736699 : (K28Cubic.c1 : ZMod 736699) ≠ 0 := by decide
theorem hpExp736699 : ¬ 736699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736717 : Nat.Prime 736717 := by norm_num
theorem hc1736717 : (K28Cubic.c1 : ZMod 736717) ≠ 0 := by decide
theorem hpExp736717 : ¬ 736717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736721 : Nat.Prime 736721 := by norm_num
theorem hc1736721 : (K28Cubic.c1 : ZMod 736721) ≠ 0 := by decide
theorem hpExp736721 : ¬ 736721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736793 : Nat.Prime 736793 := by norm_num
theorem hc1736793 : (K28Cubic.c1 : ZMod 736793) ≠ 0 := by decide
theorem hpExp736793 : ¬ 736793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736823 : Nat.Prime 736823 := by norm_num
theorem hc1736823 : (K28Cubic.c1 : ZMod 736823) ≠ 0 := by decide
theorem hpExp736823 : ¬ 736823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736843 : Nat.Prime 736843 := by norm_num
theorem hc1736843 : (K28Cubic.c1 : ZMod 736843) ≠ 0 := by decide
theorem hpExp736843 : ¬ 736843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736847 : Nat.Prime 736847 := by norm_num
theorem hc1736847 : (K28Cubic.c1 : ZMod 736847) ≠ 0 := by decide
theorem hpExp736847 : ¬ 736847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736867 : Nat.Prime 736867 := by norm_num
theorem hc1736867 : (K28Cubic.c1 : ZMod 736867) ≠ 0 := by decide
theorem hpExp736867 : ¬ 736867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736871 : Nat.Prime 736871 := by norm_num
theorem hc1736871 : (K28Cubic.c1 : ZMod 736871) ≠ 0 := by decide
theorem hpExp736871 : ¬ 736871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736903 : Nat.Prime 736903 := by norm_num
theorem hc1736903 : (K28Cubic.c1 : ZMod 736903) ≠ 0 := by decide
theorem hpExp736903 : ¬ 736903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736921 : Nat.Prime 736921 := by norm_num
theorem hc1736921 : (K28Cubic.c1 : ZMod 736921) ≠ 0 := by decide
theorem hpExp736921 : ¬ 736921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736937 : Nat.Prime 736937 := by norm_num
theorem hc1736937 : (K28Cubic.c1 : ZMod 736937) ≠ 0 := by decide
theorem hpExp736937 : ¬ 736937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736951 : Nat.Prime 736951 := by norm_num
theorem hc1736951 : (K28Cubic.c1 : ZMod 736951) ≠ 0 := by decide
theorem hpExp736951 : ¬ 736951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736961 : Nat.Prime 736961 := by norm_num
theorem hc1736961 : (K28Cubic.c1 : ZMod 736961) ≠ 0 := by decide
theorem hpExp736961 : ¬ 736961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736973 : Nat.Prime 736973 := by norm_num
theorem hc1736973 : (K28Cubic.c1 : ZMod 736973) ≠ 0 := by decide
theorem hpExp736973 : ¬ 736973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp736993 : Nat.Prime 736993 := by norm_num
theorem hc1736993 : (K28Cubic.c1 : ZMod 736993) ≠ 0 := by decide
theorem hpExp736993 : ¬ 736993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 736993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737017 : Nat.Prime 737017 := by norm_num
theorem hc1737017 : (K28Cubic.c1 : ZMod 737017) ≠ 0 := by decide
theorem hpExp737017 : ¬ 737017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737039 : Nat.Prime 737039 := by norm_num
theorem hc1737039 : (K28Cubic.c1 : ZMod 737039) ≠ 0 := by decide
theorem hpExp737039 : ¬ 737039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737041 : Nat.Prime 737041 := by norm_num
theorem hc1737041 : (K28Cubic.c1 : ZMod 737041) ≠ 0 := by decide
theorem hpExp737041 : ¬ 737041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737047 : Nat.Prime 737047 := by norm_num
theorem hc1737047 : (K28Cubic.c1 : ZMod 737047) ≠ 0 := by decide
theorem hpExp737047 : ¬ 737047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737053 : Nat.Prime 737053 := by norm_num
theorem hc1737053 : (K28Cubic.c1 : ZMod 737053) ≠ 0 := by decide
theorem hpExp737053 : ¬ 737053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737083 : Nat.Prime 737083 := by norm_num
theorem hc1737083 : (K28Cubic.c1 : ZMod 737083) ≠ 0 := by decide
theorem hpExp737083 : ¬ 737083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737089 : Nat.Prime 737089 := by norm_num
theorem hc1737089 : (K28Cubic.c1 : ZMod 737089) ≠ 0 := by decide
theorem hpExp737089 : ¬ 737089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737119 : Nat.Prime 737119 := by norm_num
theorem hc1737119 : (K28Cubic.c1 : ZMod 737119) ≠ 0 := by decide
theorem hpExp737119 : ¬ 737119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737129 : Nat.Prime 737129 := by norm_num
theorem hc1737129 : (K28Cubic.c1 : ZMod 737129) ≠ 0 := by decide
theorem hpExp737129 : ¬ 737129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737147 : Nat.Prime 737147 := by norm_num
theorem hc1737147 : (K28Cubic.c1 : ZMod 737147) ≠ 0 := by decide
theorem hpExp737147 : ¬ 737147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737159 : Nat.Prime 737159 := by norm_num
theorem hc1737159 : (K28Cubic.c1 : ZMod 737159) ≠ 0 := by decide
theorem hpExp737159 : ¬ 737159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737179 : Nat.Prime 737179 := by norm_num
theorem hc1737179 : (K28Cubic.c1 : ZMod 737179) ≠ 0 := by decide
theorem hpExp737179 : ¬ 737179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737207 : Nat.Prime 737207 := by norm_num
theorem hc1737207 : (K28Cubic.c1 : ZMod 737207) ≠ 0 := by decide
theorem hpExp737207 : ¬ 737207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737251 : Nat.Prime 737251 := by norm_num
theorem hc1737251 : (K28Cubic.c1 : ZMod 737251) ≠ 0 := by decide
theorem hpExp737251 : ¬ 737251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737263 : Nat.Prime 737263 := by norm_num
theorem hc1737263 : (K28Cubic.c1 : ZMod 737263) ≠ 0 := by decide
theorem hpExp737263 : ¬ 737263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737279 : Nat.Prime 737279 := by norm_num
theorem hc1737279 : (K28Cubic.c1 : ZMod 737279) ≠ 0 := by decide
theorem hpExp737279 : ¬ 737279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737281 : Nat.Prime 737281 := by norm_num
theorem hc1737281 : (K28Cubic.c1 : ZMod 737281) ≠ 0 := by decide
theorem hpExp737281 : ¬ 737281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737287 : Nat.Prime 737287 := by norm_num
theorem hc1737287 : (K28Cubic.c1 : ZMod 737287) ≠ 0 := by decide
theorem hpExp737287 : ¬ 737287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737291 : Nat.Prime 737291 := by norm_num
theorem hc1737291 : (K28Cubic.c1 : ZMod 737291) ≠ 0 := by decide
theorem hpExp737291 : ¬ 737291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737293 : Nat.Prime 737293 := by norm_num
theorem hc1737293 : (K28Cubic.c1 : ZMod 737293) ≠ 0 := by decide
theorem hpExp737293 : ¬ 737293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737309 : Nat.Prime 737309 := by norm_num
theorem hc1737309 : (K28Cubic.c1 : ZMod 737309) ≠ 0 := by decide
theorem hpExp737309 : ¬ 737309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737339 : Nat.Prime 737339 := by norm_num
theorem hc1737339 : (K28Cubic.c1 : ZMod 737339) ≠ 0 := by decide
theorem hpExp737339 : ¬ 737339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737413 : Nat.Prime 737413 := by norm_num
theorem hc1737413 : (K28Cubic.c1 : ZMod 737413) ≠ 0 := by decide
theorem hpExp737413 : ¬ 737413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737423 : Nat.Prime 737423 := by norm_num
theorem hc1737423 : (K28Cubic.c1 : ZMod 737423) ≠ 0 := by decide
theorem hpExp737423 : ¬ 737423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737431 : Nat.Prime 737431 := by norm_num
theorem hc1737431 : (K28Cubic.c1 : ZMod 737431) ≠ 0 := by decide
theorem hpExp737431 : ¬ 737431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737479 : Nat.Prime 737479 := by norm_num
theorem hc1737479 : (K28Cubic.c1 : ZMod 737479) ≠ 0 := by decide
theorem hpExp737479 : ¬ 737479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737497 : Nat.Prime 737497 := by norm_num
theorem hc1737497 : (K28Cubic.c1 : ZMod 737497) ≠ 0 := by decide
theorem hpExp737497 : ¬ 737497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737501 : Nat.Prime 737501 := by norm_num
theorem hc1737501 : (K28Cubic.c1 : ZMod 737501) ≠ 0 := by decide
theorem hpExp737501 : ¬ 737501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737507 : Nat.Prime 737507 := by norm_num
theorem hc1737507 : (K28Cubic.c1 : ZMod 737507) ≠ 0 := by decide
theorem hpExp737507 : ¬ 737507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737509 : Nat.Prime 737509 := by norm_num
theorem hc1737509 : (K28Cubic.c1 : ZMod 737509) ≠ 0 := by decide
theorem hpExp737509 : ¬ 737509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737531 : Nat.Prime 737531 := by norm_num
theorem hc1737531 : (K28Cubic.c1 : ZMod 737531) ≠ 0 := by decide
theorem hpExp737531 : ¬ 737531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737533 : Nat.Prime 737533 := by norm_num
theorem hc1737533 : (K28Cubic.c1 : ZMod 737533) ≠ 0 := by decide
theorem hpExp737533 : ¬ 737533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737567 : Nat.Prime 737567 := by norm_num
theorem hc1737567 : (K28Cubic.c1 : ZMod 737567) ≠ 0 := by decide
theorem hpExp737567 : ¬ 737567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737591 : Nat.Prime 737591 := by norm_num
theorem hc1737591 : (K28Cubic.c1 : ZMod 737591) ≠ 0 := by decide
theorem hpExp737591 : ¬ 737591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737593 : Nat.Prime 737593 := by norm_num
theorem hc1737593 : (K28Cubic.c1 : ZMod 737593) ≠ 0 := by decide
theorem hpExp737593 : ¬ 737593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737617 : Nat.Prime 737617 := by norm_num
theorem hc1737617 : (K28Cubic.c1 : ZMod 737617) ≠ 0 := by decide
theorem hpExp737617 : ¬ 737617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737641 : Nat.Prime 737641 := by norm_num
theorem hc1737641 : (K28Cubic.c1 : ZMod 737641) ≠ 0 := by decide
theorem hpExp737641 : ¬ 737641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737657 : Nat.Prime 737657 := by norm_num
theorem hc1737657 : (K28Cubic.c1 : ZMod 737657) ≠ 0 := by decide
theorem hpExp737657 : ¬ 737657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp737663 : Nat.Prime 737663 := by norm_num
theorem hc1737663 : (K28Cubic.c1 : ZMod 737663) ≠ 0 := by decide
theorem hpExp737663 : ¬ 737663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 737663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block58880

/-- Raw-root certificates 58880 through 59135; original columns are stored explicitly. -/
def cert58880 : Fin 256 → RootCert := ![
  { original := ⟨58897, by norm_num⟩, p := 734207, hp := Block58880.hp734207, r := 455558, t := 558173, hrt := by decide, hc1 := Block58880.hc1734207, hpExp := Block58880.hpExp734207, ht := by decide },
  { original := ⟨58898, by norm_num⟩, p := 734221, hp := Block58880.hp734221, r := 83060, t := 308456, hrt := by decide, hc1 := Block58880.hc1734221, hpExp := Block58880.hpExp734221, ht := by decide },
  { original := ⟨58899, by norm_num⟩, p := 734221, hp := Block58880.hp734221, r := 321347, t := 605661, hrt := by decide, hc1 := Block58880.hc1734221, hpExp := Block58880.hpExp734221, ht := by decide },
  { original := ⟨58900, by norm_num⟩, p := 734221, hp := Block58880.hp734221, r := 414176, t := 554325, hrt := by decide, hc1 := Block58880.hc1734221, hpExp := Block58880.hpExp734221, ht := by decide },
  { original := ⟨58901, by norm_num⟩, p := 734233, hp := Block58880.hp734233, r := 261921, t := 188458, hrt := by decide, hc1 := Block58880.hc1734233, hpExp := Block58880.hpExp734233, ht := by decide },
  { original := ⟨58902, by norm_num⟩, p := 734273, hp := Block58880.hp734273, r := 284555, t := 29156, hrt := by decide, hc1 := Block58880.hc1734273, hpExp := Block58880.hpExp734273, ht := by decide },
  { original := ⟨58903, by norm_num⟩, p := 734273, hp := Block58880.hp734273, r := 376833, t := 468661, hrt := by decide, hc1 := Block58880.hc1734273, hpExp := Block58880.hpExp734273, ht := by decide },
  { original := ⟨58904, by norm_num⟩, p := 734273, hp := Block58880.hp734273, r := 464357, t := 236456, hrt := by decide, hc1 := Block58880.hc1734273, hpExp := Block58880.hpExp734273, ht := by decide },
  { original := ⟨58905, by norm_num⟩, p := 734291, hp := Block58880.hp734291, r := 472416, t := 671367, hrt := by decide, hc1 := Block58880.hc1734291, hpExp := Block58880.hpExp734291, ht := by decide },
  { original := ⟨58906, by norm_num⟩, p := 734291, hp := Block58880.hp734291, r := 589718, t := 643291, hrt := by decide, hc1 := Block58880.hc1734291, hpExp := Block58880.hpExp734291, ht := by decide },
  { original := ⟨58907, by norm_num⟩, p := 734291, hp := Block58880.hp734291, r := 730156, t := 153924, hrt := by decide, hc1 := Block58880.hc1734291, hpExp := Block58880.hpExp734291, ht := by decide },
  { original := ⟨58908, by norm_num⟩, p := 734303, hp := Block58880.hp734303, r := 33257, t := 523902, hrt := by decide, hc1 := Block58880.hc1734303, hpExp := Block58880.hpExp734303, ht := by decide },
  { original := ⟨58909, by norm_num⟩, p := 734303, hp := Block58880.hp734303, r := 278163, t := 450838, hrt := by decide, hc1 := Block58880.hc1734303, hpExp := Block58880.hpExp734303, ht := by decide },
  { original := ⟨58910, by norm_num⟩, p := 734303, hp := Block58880.hp734303, r := 552745, t := 493866, hrt := by decide, hc1 := Block58880.hc1734303, hpExp := Block58880.hpExp734303, ht := by decide },
  { original := ⟨58911, by norm_num⟩, p := 734329, hp := Block58880.hp734329, r := 636175, t := 139534, hrt := by decide, hc1 := Block58880.hc1734329, hpExp := Block58880.hpExp734329, ht := by decide },
  { original := ⟨58912, by norm_num⟩, p := 734347, hp := Block58880.hp734347, r := 122545, t := 204584, hrt := by decide, hc1 := Block58880.hc1734347, hpExp := Block58880.hpExp734347, ht := by decide },
  { original := ⟨58913, by norm_num⟩, p := 734347, hp := Block58880.hp734347, r := 178784, t := 246356, hrt := by decide, hc1 := Block58880.hc1734347, hpExp := Block58880.hpExp734347, ht := by decide },
  { original := ⟨58914, by norm_num⟩, p := 734347, hp := Block58880.hp734347, r := 442245, t := 283407, hrt := by decide, hc1 := Block58880.hc1734347, hpExp := Block58880.hpExp734347, ht := by decide },
  { original := ⟨58915, by norm_num⟩, p := 734381, hp := Block58880.hp734381, r := 135800, t := 705306, hrt := by decide, hc1 := Block58880.hc1734381, hpExp := Block58880.hpExp734381, ht := by decide },
  { original := ⟨58916, by norm_num⟩, p := 734401, hp := Block58880.hp734401, r := 371966, t := 62494, hrt := by decide, hc1 := Block58880.hc1734401, hpExp := Block58880.hpExp734401, ht := by decide },
  { original := ⟨58917, by norm_num⟩, p := 734411, hp := Block58880.hp734411, r := 159521, t := 297960, hrt := by decide, hc1 := Block58880.hc1734411, hpExp := Block58880.hpExp734411, ht := by decide },
  { original := ⟨58918, by norm_num⟩, p := 734411, hp := Block58880.hp734411, r := 383359, t := 48030, hrt := by decide, hc1 := Block58880.hc1734411, hpExp := Block58880.hpExp734411, ht := by decide },
  { original := ⟨58919, by norm_num⟩, p := 734411, hp := Block58880.hp734411, r := 596344, t := 388421, hrt := by decide, hc1 := Block58880.hc1734411, hpExp := Block58880.hpExp734411, ht := by decide },
  { original := ⟨58920, by norm_num⟩, p := 734431, hp := Block58880.hp734431, r := 157270, t := 128616, hrt := by decide, hc1 := Block58880.hc1734431, hpExp := Block58880.hpExp734431, ht := by decide },
  { original := ⟨58921, by norm_num⟩, p := 734443, hp := Block58880.hp734443, r := 285143, t := 87779, hrt := by decide, hc1 := Block58880.hc1734443, hpExp := Block58880.hpExp734443, ht := by decide },
  { original := ⟨58922, by norm_num⟩, p := 734471, hp := Block58880.hp734471, r := 704923, t := 677341, hrt := by decide, hc1 := Block58880.hc1734471, hpExp := Block58880.hpExp734471, ht := by decide },
  { original := ⟨58923, by norm_num⟩, p := 734477, hp := Block58880.hp734477, r := 293, t := 382375, hrt := by decide, hc1 := Block58880.hc1734477, hpExp := Block58880.hpExp734477, ht := by decide },
  { original := ⟨58924, by norm_num⟩, p := 734479, hp := Block58880.hp734479, r := 575073, t := 491300, hrt := by decide, hc1 := Block58880.hc1734479, hpExp := Block58880.hpExp734479, ht := by decide },
  { original := ⟨58925, by norm_num⟩, p := 734497, hp := Block58880.hp734497, r := 487232, t := 586169, hrt := by decide, hc1 := Block58880.hc1734497, hpExp := Block58880.hpExp734497, ht := by decide },
  { original := ⟨58926, by norm_num⟩, p := 734537, hp := Block58880.hp734537, r := 640071, t := 481543, hrt := by decide, hc1 := Block58880.hc1734537, hpExp := Block58880.hpExp734537, ht := by decide },
  { original := ⟨58927, by norm_num⟩, p := 734549, hp := Block58880.hp734549, r := 553581, t := 226076, hrt := by decide, hc1 := Block58880.hc1734549, hpExp := Block58880.hpExp734549, ht := by decide },
  { original := ⟨58928, by norm_num⟩, p := 734557, hp := Block58880.hp734557, r := 642808, t := 260498, hrt := by decide, hc1 := Block58880.hc1734557, hpExp := Block58880.hpExp734557, ht := by decide },
  { original := ⟨58929, by norm_num⟩, p := 734567, hp := Block58880.hp734567, r := 468329, t := 246680, hrt := by decide, hc1 := Block58880.hc1734567, hpExp := Block58880.hpExp734567, ht := by decide },
  { original := ⟨58930, by norm_num⟩, p := 734647, hp := Block58880.hp734647, r := 176273, t := 630873, hrt := by decide, hc1 := Block58880.hc1734647, hpExp := Block58880.hpExp734647, ht := by decide },
  { original := ⟨58931, by norm_num⟩, p := 734663, hp := Block58880.hp734663, r := 561714, t := 102156, hrt := by decide, hc1 := Block58880.hc1734663, hpExp := Block58880.hpExp734663, ht := by decide },
  { original := ⟨58932, by norm_num⟩, p := 734687, hp := Block58880.hp734687, r := 696584, t := 273878, hrt := by decide, hc1 := Block58880.hc1734687, hpExp := Block58880.hpExp734687, ht := by decide },
  { original := ⟨58933, by norm_num⟩, p := 734707, hp := Block58880.hp734707, r := 210012, t := 172995, hrt := by decide, hc1 := Block58880.hc1734707, hpExp := Block58880.hpExp734707, ht := by decide },
  { original := ⟨58934, by norm_num⟩, p := 734717, hp := Block58880.hp734717, r := 405059, t := 418707, hrt := by decide, hc1 := Block58880.hc1734717, hpExp := Block58880.hpExp734717, ht := by decide },
  { original := ⟨58935, by norm_num⟩, p := 734729, hp := Block58880.hp734729, r := 406683, t := 270463, hrt := by decide, hc1 := Block58880.hc1734729, hpExp := Block58880.hpExp734729, ht := by decide },
  { original := ⟨58936, by norm_num⟩, p := 734737, hp := Block58880.hp734737, r := 359912, t := 155823, hrt := by decide, hc1 := Block58880.hc1734737, hpExp := Block58880.hpExp734737, ht := by decide },
  { original := ⟨58937, by norm_num⟩, p := 734737, hp := Block58880.hp734737, r := 551960, t := 392475, hrt := by decide, hc1 := Block58880.hc1734737, hpExp := Block58880.hpExp734737, ht := by decide },
  { original := ⟨58938, by norm_num⟩, p := 734737, hp := Block58880.hp734737, r := 558783, t := 186439, hrt := by decide, hc1 := Block58880.hc1734737, hpExp := Block58880.hpExp734737, ht := by decide },
  { original := ⟨58939, by norm_num⟩, p := 734743, hp := Block58880.hp734743, r := 111493, t := 400324, hrt := by decide, hc1 := Block58880.hc1734743, hpExp := Block58880.hpExp734743, ht := by decide },
  { original := ⟨58940, by norm_num⟩, p := 734771, hp := Block58880.hp734771, r := 656314, t := 618117, hrt := by decide, hc1 := Block58880.hc1734771, hpExp := Block58880.hpExp734771, ht := by decide },
  { original := ⟨58941, by norm_num⟩, p := 734803, hp := Block58880.hp734803, r := 178070, t := 719484, hrt := by decide, hc1 := Block58880.hc1734803, hpExp := Block58880.hpExp734803, ht := by decide },
  { original := ⟨58942, by norm_num⟩, p := 734803, hp := Block58880.hp734803, r := 608551, t := 594126, hrt := by decide, hc1 := Block58880.hc1734803, hpExp := Block58880.hpExp734803, ht := by decide },
  { original := ⟨58943, by norm_num⟩, p := 734803, hp := Block58880.hp734803, r := 696830, t := 155996, hrt := by decide, hc1 := Block58880.hc1734803, hpExp := Block58880.hpExp734803, ht := by decide },
  { original := ⟨58944, by norm_num⟩, p := 734807, hp := Block58880.hp734807, r := 346366, t := 295482, hrt := by decide, hc1 := Block58880.hc1734807, hpExp := Block58880.hpExp734807, ht := by decide },
  { original := ⟨58945, by norm_num⟩, p := 734813, hp := Block58880.hp734813, r := 66909, t := 450335, hrt := by decide, hc1 := Block58880.hc1734813, hpExp := Block58880.hpExp734813, ht := by decide },
  { original := ⟨58946, by norm_num⟩, p := 734837, hp := Block58880.hp734837, r := 611103, t := 124489, hrt := by decide, hc1 := Block58880.hc1734837, hpExp := Block58880.hpExp734837, ht := by decide },
  { original := ⟨58947, by norm_num⟩, p := 734849, hp := Block58880.hp734849, r := 36346, t := 158392, hrt := by decide, hc1 := Block58880.hc1734849, hpExp := Block58880.hpExp734849, ht := by decide },
  { original := ⟨58948, by norm_num⟩, p := 734869, hp := Block58880.hp734869, r := 530605, t := 591903, hrt := by decide, hc1 := Block58880.hc1734869, hpExp := Block58880.hpExp734869, ht := by decide },
  { original := ⟨58949, by norm_num⟩, p := 734897, hp := Block58880.hp734897, r := 68597, t := 427924, hrt := by decide, hc1 := Block58880.hc1734897, hpExp := Block58880.hpExp734897, ht := by decide },
  { original := ⟨58950, by norm_num⟩, p := 734897, hp := Block58880.hp734897, r := 356267, t := 177494, hrt := by decide, hc1 := Block58880.hc1734897, hpExp := Block58880.hpExp734897, ht := by decide },
  { original := ⟨58951, by norm_num⟩, p := 734897, hp := Block58880.hp734897, r := 409720, t := 129479, hrt := by decide, hc1 := Block58880.hc1734897, hpExp := Block58880.hpExp734897, ht := by decide },
  { original := ⟨58952, by norm_num⟩, p := 734911, hp := Block58880.hp734911, r := 191214, t := 263674, hrt := by decide, hc1 := Block58880.hc1734911, hpExp := Block58880.hpExp734911, ht := by decide },
  { original := ⟨58953, by norm_num⟩, p := 734933, hp := Block58880.hp734933, r := 117125, t := 686143, hrt := by decide, hc1 := Block58880.hc1734933, hpExp := Block58880.hpExp734933, ht := by decide },
  { original := ⟨58954, by norm_num⟩, p := 734971, hp := Block58880.hp734971, r := 145966, t := 330777, hrt := by decide, hc1 := Block58880.hc1734971, hpExp := Block58880.hpExp734971, ht := by decide },
  { original := ⟨58955, by norm_num⟩, p := 734971, hp := Block58880.hp734971, r := 323181, t := 306661, hrt := by decide, hc1 := Block58880.hc1734971, hpExp := Block58880.hpExp734971, ht := by decide },
  { original := ⟨58956, by norm_num⟩, p := 734971, hp := Block58880.hp734971, r := 567255, t := 97533, hrt := by decide, hc1 := Block58880.hc1734971, hpExp := Block58880.hpExp734971, ht := by decide },
  { original := ⟨58957, by norm_num⟩, p := 735001, hp := Block58880.hp735001, r := 361016, t := 268399, hrt := by decide, hc1 := Block58880.hc1735001, hpExp := Block58880.hpExp735001, ht := by decide },
  { original := ⟨58958, by norm_num⟩, p := 735061, hp := Block58880.hp735061, r := 243068, t := 39730, hrt := by decide, hc1 := Block58880.hc1735061, hpExp := Block58880.hpExp735061, ht := by decide },
  { original := ⟨58959, by norm_num⟩, p := 735067, hp := Block58880.hp735067, r := 676905, t := 307139, hrt := by decide, hc1 := Block58880.hc1735067, hpExp := Block58880.hpExp735067, ht := by decide },
  { original := ⟨58960, by norm_num⟩, p := 735107, hp := Block58880.hp735107, r := 281427, t := 333620, hrt := by decide, hc1 := Block58880.hc1735107, hpExp := Block58880.hpExp735107, ht := by decide },
  { original := ⟨58961, by norm_num⟩, p := 735143, hp := Block58880.hp735143, r := 1806, t := 578095, hrt := by decide, hc1 := Block58880.hc1735143, hpExp := Block58880.hpExp735143, ht := by decide },
  { original := ⟨58962, by norm_num⟩, p := 735157, hp := Block58880.hp735157, r := 181184, t := 384103, hrt := by decide, hc1 := Block58880.hc1735157, hpExp := Block58880.hpExp735157, ht := by decide },
  { original := ⟨58963, by norm_num⟩, p := 735169, hp := Block58880.hp735169, r := 270145, t := 115359, hrt := by decide, hc1 := Block58880.hc1735169, hpExp := Block58880.hpExp735169, ht := by decide },
  { original := ⟨58964, by norm_num⟩, p := 735169, hp := Block58880.hp735169, r := 352961, t := 732492, hrt := by decide, hc1 := Block58880.hc1735169, hpExp := Block58880.hpExp735169, ht := by decide },
  { original := ⟨58965, by norm_num⟩, p := 735169, hp := Block58880.hp735169, r := 397157, t := 622487, hrt := by decide, hc1 := Block58880.hc1735169, hpExp := Block58880.hpExp735169, ht := by decide },
  { original := ⟨58966, by norm_num⟩, p := 735181, hp := Block58880.hp735181, r := 611578, t := 671222, hrt := by decide, hc1 := Block58880.hc1735181, hpExp := Block58880.hpExp735181, ht := by decide },
  { original := ⟨58967, by norm_num⟩, p := 735193, hp := Block58880.hp735193, r := 607878, t := 100790, hrt := by decide, hc1 := Block58880.hc1735193, hpExp := Block58880.hpExp735193, ht := by decide },
  { original := ⟨58968, by norm_num⟩, p := 735209, hp := Block58880.hp735209, r := 377551, t := 489265, hrt := by decide, hc1 := Block58880.hc1735209, hpExp := Block58880.hpExp735209, ht := by decide },
  { original := ⟨58969, by norm_num⟩, p := 735211, hp := Block58880.hp735211, r := 64487, t := 70283, hrt := by decide, hc1 := Block58880.hc1735211, hpExp := Block58880.hpExp735211, ht := by decide },
  { original := ⟨58970, by norm_num⟩, p := 735211, hp := Block58880.hp735211, r := 125870, t := 53381, hrt := by decide, hc1 := Block58880.hc1735211, hpExp := Block58880.hpExp735211, ht := by decide },
  { original := ⟨58971, by norm_num⟩, p := 735211, hp := Block58880.hp735211, r := 341733, t := 611547, hrt := by decide, hc1 := Block58880.hc1735211, hpExp := Block58880.hpExp735211, ht := by decide },
  { original := ⟨58972, by norm_num⟩, p := 735247, hp := Block58880.hp735247, r := 144214, t := 45582, hrt := by decide, hc1 := Block58880.hc1735247, hpExp := Block58880.hpExp735247, ht := by decide },
  { original := ⟨58973, by norm_num⟩, p := 735271, hp := Block58880.hp735271, r := 442658, t := 710637, hrt := by decide, hc1 := Block58880.hc1735271, hpExp := Block58880.hpExp735271, ht := by decide },
  { original := ⟨58974, by norm_num⟩, p := 735271, hp := Block58880.hp735271, r := 661938, t := 26799, hrt := by decide, hc1 := Block58880.hc1735271, hpExp := Block58880.hpExp735271, ht := by decide },
  { original := ⟨58975, by norm_num⟩, p := 735271, hp := Block58880.hp735271, r := 691145, t := 733106, hrt := by decide, hc1 := Block58880.hc1735271, hpExp := Block58880.hpExp735271, ht := by decide },
  { original := ⟨58976, by norm_num⟩, p := 735283, hp := Block58880.hp735283, r := 37353, t := 399468, hrt := by decide, hc1 := Block58880.hc1735283, hpExp := Block58880.hpExp735283, ht := by decide },
  { original := ⟨58977, by norm_num⟩, p := 735283, hp := Block58880.hp735283, r := 79041, t := 248969, hrt := by decide, hc1 := Block58880.hc1735283, hpExp := Block58880.hpExp735283, ht := by decide },
  { original := ⟨58978, by norm_num⟩, p := 735283, hp := Block58880.hp735283, r := 522939, t := 86846, hrt := by decide, hc1 := Block58880.hc1735283, hpExp := Block58880.hpExp735283, ht := by decide },
  { original := ⟨58979, by norm_num⟩, p := 735337, hp := Block58880.hp735337, r := 520310, t := 306047, hrt := by decide, hc1 := Block58880.hc1735337, hpExp := Block58880.hpExp735337, ht := by decide },
  { original := ⟨58980, by norm_num⟩, p := 735341, hp := Block58880.hp735341, r := 410438, t := 320259, hrt := by decide, hc1 := Block58880.hc1735341, hpExp := Block58880.hpExp735341, ht := by decide },
  { original := ⟨58981, by norm_num⟩, p := 735359, hp := Block58880.hp735359, r := 159292, t := 303377, hrt := by decide, hc1 := Block58880.hc1735359, hpExp := Block58880.hpExp735359, ht := by decide },
  { original := ⟨58982, by norm_num⟩, p := 735367, hp := Block58880.hp735367, r := 209382, t := 358797, hrt := by decide, hc1 := Block58880.hc1735367, hpExp := Block58880.hpExp735367, ht := by decide },
  { original := ⟨58983, by norm_num⟩, p := 735373, hp := Block58880.hp735373, r := 116219, t := 302468, hrt := by decide, hc1 := Block58880.hc1735373, hpExp := Block58880.hpExp735373, ht := by decide },
  { original := ⟨58984, by norm_num⟩, p := 735391, hp := Block58880.hp735391, r := 526437, t := 120808, hrt := by decide, hc1 := Block58880.hc1735391, hpExp := Block58880.hpExp735391, ht := by decide },
  { original := ⟨58985, by norm_num⟩, p := 735419, hp := Block58880.hp735419, r := 481413, t := 70671, hrt := by decide, hc1 := Block58880.hc1735419, hpExp := Block58880.hpExp735419, ht := by decide },
  { original := ⟨58986, by norm_num⟩, p := 735421, hp := Block58880.hp735421, r := 463276, t := 440930, hrt := by decide, hc1 := Block58880.hc1735421, hpExp := Block58880.hpExp735421, ht := by decide },
  { original := ⟨58987, by norm_num⟩, p := 735421, hp := Block58880.hp735421, r := 485041, t := 431423, hrt := by decide, hc1 := Block58880.hc1735421, hpExp := Block58880.hpExp735421, ht := by decide },
  { original := ⟨58988, by norm_num⟩, p := 735421, hp := Block58880.hp735421, r := 714295, t := 598489, hrt := by decide, hc1 := Block58880.hc1735421, hpExp := Block58880.hpExp735421, ht := by decide },
  { original := ⟨58989, by norm_num⟩, p := 735431, hp := Block58880.hp735431, r := 320106, t := 377962, hrt := by decide, hc1 := Block58880.hc1735431, hpExp := Block58880.hpExp735431, ht := by decide },
  { original := ⟨58990, by norm_num⟩, p := 735431, hp := Block58880.hp735431, r := 436182, t := 317599, hrt := by decide, hc1 := Block58880.hc1735431, hpExp := Block58880.hpExp735431, ht := by decide },
  { original := ⟨58991, by norm_num⟩, p := 735431, hp := Block58880.hp735431, r := 692645, t := 39870, hrt := by decide, hc1 := Block58880.hc1735431, hpExp := Block58880.hpExp735431, ht := by decide },
  { original := ⟨58992, by norm_num⟩, p := 735439, hp := Block58880.hp735439, r := 659123, t := 460567, hrt := by decide, hc1 := Block58880.hc1735439, hpExp := Block58880.hpExp735439, ht := by decide },
  { original := ⟨58993, by norm_num⟩, p := 735443, hp := Block58880.hp735443, r := 157674, t := 578365, hrt := by decide, hc1 := Block58880.hc1735443, hpExp := Block58880.hpExp735443, ht := by decide },
  { original := ⟨58994, by norm_num⟩, p := 735467, hp := Block58880.hp735467, r := 229911, t := 670252, hrt := by decide, hc1 := Block58880.hc1735467, hpExp := Block58880.hpExp735467, ht := by decide },
  { original := ⟨58995, by norm_num⟩, p := 735491, hp := Block58880.hp735491, r := 428029, t := 343245, hrt := by decide, hc1 := Block58880.hc1735491, hpExp := Block58880.hpExp735491, ht := by decide },
  { original := ⟨58996, by norm_num⟩, p := 735491, hp := Block58880.hp735491, r := 552004, t := 99953, hrt := by decide, hc1 := Block58880.hc1735491, hpExp := Block58880.hpExp735491, ht := by decide },
  { original := ⟨58997, by norm_num⟩, p := 735491, hp := Block58880.hp735491, r := 570079, t := 292293, hrt := by decide, hc1 := Block58880.hc1735491, hpExp := Block58880.hpExp735491, ht := by decide },
  { original := ⟨58998, by norm_num⟩, p := 735533, hp := Block58880.hp735533, r := 685394, t := 370688, hrt := by decide, hc1 := Block58880.hc1735533, hpExp := Block58880.hpExp735533, ht := by decide },
  { original := ⟨58999, by norm_num⟩, p := 735557, hp := Block58880.hp735557, r := 539935, t := 77088, hrt := by decide, hc1 := Block58880.hc1735557, hpExp := Block58880.hpExp735557, ht := by decide },
  { original := ⟨59000, by norm_num⟩, p := 735571, hp := Block58880.hp735571, r := 550262, t := 527321, hrt := by decide, hc1 := Block58880.hc1735571, hpExp := Block58880.hpExp735571, ht := by decide },
  { original := ⟨59001, by norm_num⟩, p := 735617, hp := Block58880.hp735617, r := 580918, t := 234763, hrt := by decide, hc1 := Block58880.hc1735617, hpExp := Block58880.hpExp735617, ht := by decide },
  { original := ⟨59002, by norm_num⟩, p := 735653, hp := Block58880.hp735653, r := 413932, t := 136515, hrt := by decide, hc1 := Block58880.hc1735653, hpExp := Block58880.hpExp735653, ht := by decide },
  { original := ⟨59003, by norm_num⟩, p := 735653, hp := Block58880.hp735653, r := 510180, t := 202828, hrt := by decide, hc1 := Block58880.hc1735653, hpExp := Block58880.hpExp735653, ht := by decide },
  { original := ⟨59004, by norm_num⟩, p := 735653, hp := Block58880.hp735653, r := 647474, t := 396310, hrt := by decide, hc1 := Block58880.hc1735653, hpExp := Block58880.hpExp735653, ht := by decide },
  { original := ⟨59005, by norm_num⟩, p := 735659, hp := Block58880.hp735659, r := 110194, t := 482816, hrt := by decide, hc1 := Block58880.hc1735659, hpExp := Block58880.hpExp735659, ht := by decide },
  { original := ⟨59006, by norm_num⟩, p := 735659, hp := Block58880.hp735659, r := 335287, t := 293463, hrt := by decide, hc1 := Block58880.hc1735659, hpExp := Block58880.hpExp735659, ht := by decide },
  { original := ⟨59007, by norm_num⟩, p := 735659, hp := Block58880.hp735659, r := 379884, t := 695039, hrt := by decide, hc1 := Block58880.hc1735659, hpExp := Block58880.hpExp735659, ht := by decide },
  { original := ⟨59008, by norm_num⟩, p := 735689, hp := Block58880.hp735689, r := 698263, t := 349621, hrt := by decide, hc1 := Block58880.hc1735689, hpExp := Block58880.hpExp735689, ht := by decide },
  { original := ⟨59009, by norm_num⟩, p := 735697, hp := Block58880.hp735697, r := 26304, t := 185696, hrt := by decide, hc1 := Block58880.hc1735697, hpExp := Block58880.hpExp735697, ht := by decide },
  { original := ⟨59010, by norm_num⟩, p := 735719, hp := Block58880.hp735719, r := 67240, t := 613238, hrt := by decide, hc1 := Block58880.hc1735719, hpExp := Block58880.hpExp735719, ht := by decide },
  { original := ⟨59011, by norm_num⟩, p := 735733, hp := Block58880.hp735733, r := 225602, t := 630866, hrt := by decide, hc1 := Block58880.hc1735733, hpExp := Block58880.hpExp735733, ht := by decide },
  { original := ⟨59012, by norm_num⟩, p := 735733, hp := Block58880.hp735733, r := 509617, t := 551620, hrt := by decide, hc1 := Block58880.hc1735733, hpExp := Block58880.hpExp735733, ht := by decide },
  { original := ⟨59013, by norm_num⟩, p := 735733, hp := Block58880.hp735733, r := 689924, t := 288980, hrt := by decide, hc1 := Block58880.hc1735733, hpExp := Block58880.hpExp735733, ht := by decide },
  { original := ⟨59014, by norm_num⟩, p := 735739, hp := Block58880.hp735739, r := 322754, t := 47869, hrt := by decide, hc1 := Block58880.hc1735739, hpExp := Block58880.hpExp735739, ht := by decide },
  { original := ⟨59015, by norm_num⟩, p := 735751, hp := Block58880.hp735751, r := 134257, t := 636066, hrt := by decide, hc1 := Block58880.hc1735751, hpExp := Block58880.hpExp735751, ht := by decide },
  { original := ⟨59016, by norm_num⟩, p := 735809, hp := Block58880.hp735809, r := 724288, t := 414127, hrt := by decide, hc1 := Block58880.hc1735809, hpExp := Block58880.hpExp735809, ht := by decide },
  { original := ⟨59017, by norm_num⟩, p := 735821, hp := Block58880.hp735821, r := 100914, t := 322656, hrt := by decide, hc1 := Block58880.hc1735821, hpExp := Block58880.hpExp735821, ht := by decide },
  { original := ⟨59018, by norm_num⟩, p := 735821, hp := Block58880.hp735821, r := 603324, t := 36330, hrt := by decide, hc1 := Block58880.hc1735821, hpExp := Block58880.hpExp735821, ht := by decide },
  { original := ⟨59019, by norm_num⟩, p := 735821, hp := Block58880.hp735821, r := 611530, t := 376835, hrt := by decide, hc1 := Block58880.hc1735821, hpExp := Block58880.hpExp735821, ht := by decide },
  { original := ⟨59020, by norm_num⟩, p := 735829, hp := Block58880.hp735829, r := 626520, t := 114985, hrt := by decide, hc1 := Block58880.hc1735829, hpExp := Block58880.hpExp735829, ht := by decide },
  { original := ⟨59021, by norm_num⟩, p := 735853, hp := Block58880.hp735853, r := 722665, t := 526246, hrt := by decide, hc1 := Block58880.hc1735853, hpExp := Block58880.hpExp735853, ht := by decide },
  { original := ⟨59022, by norm_num⟩, p := 735871, hp := Block58880.hp735871, r := 490762, t := 571103, hrt := by decide, hc1 := Block58880.hc1735871, hpExp := Block58880.hpExp735871, ht := by decide },
  { original := ⟨59023, by norm_num⟩, p := 735871, hp := Block58880.hp735871, r := 607429, t := 273492, hrt := by decide, hc1 := Block58880.hc1735871, hpExp := Block58880.hpExp735871, ht := by decide },
  { original := ⟨59024, by norm_num⟩, p := 735871, hp := Block58880.hp735871, r := 653930, t := 627147, hrt := by decide, hc1 := Block58880.hc1735871, hpExp := Block58880.hpExp735871, ht := by decide },
  { original := ⟨59025, by norm_num⟩, p := 735877, hp := Block58880.hp735877, r := 116108, t := 511537, hrt := by decide, hc1 := Block58880.hc1735877, hpExp := Block58880.hpExp735877, ht := by decide },
  { original := ⟨59026, by norm_num⟩, p := 735883, hp := Block58880.hp735883, r := 139506, t := 621679, hrt := by decide, hc1 := Block58880.hc1735883, hpExp := Block58880.hpExp735883, ht := by decide },
  { original := ⟨59027, by norm_num⟩, p := 735883, hp := Block58880.hp735883, r := 579797, t := 659072, hrt := by decide, hc1 := Block58880.hc1735883, hpExp := Block58880.hpExp735883, ht := by decide },
  { original := ⟨59028, by norm_num⟩, p := 735883, hp := Block58880.hp735883, r := 682756, t := 191015, hrt := by decide, hc1 := Block58880.hc1735883, hpExp := Block58880.hpExp735883, ht := by decide },
  { original := ⟨59029, by norm_num⟩, p := 735901, hp := Block58880.hp735901, r := 268689, t := 679289, hrt := by decide, hc1 := Block58880.hc1735901, hpExp := Block58880.hpExp735901, ht := by decide },
  { original := ⟨59030, by norm_num⟩, p := 735919, hp := Block58880.hp735919, r := 560733, t := 247771, hrt := by decide, hc1 := Block58880.hc1735919, hpExp := Block58880.hpExp735919, ht := by decide },
  { original := ⟨59031, by norm_num⟩, p := 735937, hp := Block58880.hp735937, r := 48247, t := 172122, hrt := by decide, hc1 := Block58880.hc1735937, hpExp := Block58880.hpExp735937, ht := by decide },
  { original := ⟨59032, by norm_num⟩, p := 735937, hp := Block58880.hp735937, r := 526566, t := 231667, hrt := by decide, hc1 := Block58880.hc1735937, hpExp := Block58880.hpExp735937, ht := by decide },
  { original := ⟨59033, by norm_num⟩, p := 735937, hp := Block58880.hp735937, r := 733958, t := 332148, hrt := by decide, hc1 := Block58880.hc1735937, hpExp := Block58880.hpExp735937, ht := by decide },
  { original := ⟨59034, by norm_num⟩, p := 735949, hp := Block58880.hp735949, r := 338311, t := 461840, hrt := by decide, hc1 := Block58880.hc1735949, hpExp := Block58880.hpExp735949, ht := by decide },
  { original := ⟨59035, by norm_num⟩, p := 735979, hp := Block58880.hp735979, r := 616809, t := 426288, hrt := by decide, hc1 := Block58880.hc1735979, hpExp := Block58880.hpExp735979, ht := by decide },
  { original := ⟨59036, by norm_num⟩, p := 735983, hp := Block58880.hp735983, r := 165291, t := 363305, hrt := by decide, hc1 := Block58880.hc1735983, hpExp := Block58880.hpExp735983, ht := by decide },
  { original := ⟨59037, by norm_num⟩, p := 735997, hp := Block58880.hp735997, r := 168492, t := 666369, hrt := by decide, hc1 := Block58880.hc1735997, hpExp := Block58880.hpExp735997, ht := by decide },
  { original := ⟨59038, by norm_num⟩, p := 736039, hp := Block58880.hp736039, r := 154479, t := 140553, hrt := by decide, hc1 := Block58880.hc1736039, hpExp := Block58880.hpExp736039, ht := by decide },
  { original := ⟨59039, by norm_num⟩, p := 736051, hp := Block58880.hp736051, r := 668431, t := 102830, hrt := by decide, hc1 := Block58880.hc1736051, hpExp := Block58880.hpExp736051, ht := by decide },
  { original := ⟨59040, by norm_num⟩, p := 736063, hp := Block58880.hp736063, r := 36674, t := 96777, hrt := by decide, hc1 := Block58880.hc1736063, hpExp := Block58880.hpExp736063, ht := by decide },
  { original := ⟨59041, by norm_num⟩, p := 736091, hp := Block58880.hp736091, r := 595714, t := 218602, hrt := by decide, hc1 := Block58880.hc1736091, hpExp := Block58880.hpExp736091, ht := by decide },
  { original := ⟨59042, by norm_num⟩, p := 736093, hp := Block58880.hp736093, r := 353396, t := 627164, hrt := by decide, hc1 := Block58880.hc1736093, hpExp := Block58880.hpExp736093, ht := by decide },
  { original := ⟨59043, by norm_num⟩, p := 736097, hp := Block58880.hp736097, r := 42098, t := 620832, hrt := by decide, hc1 := Block58880.hc1736097, hpExp := Block58880.hpExp736097, ht := by decide },
  { original := ⟨59044, by norm_num⟩, p := 736111, hp := Block58880.hp736111, r := 314219, t := 390652, hrt := by decide, hc1 := Block58880.hc1736111, hpExp := Block58880.hpExp736111, ht := by decide },
  { original := ⟨59045, by norm_num⟩, p := 736121, hp := Block58880.hp736121, r := 130431, t := 619348, hrt := by decide, hc1 := Block58880.hc1736121, hpExp := Block58880.hpExp736121, ht := by decide },
  { original := ⟨59046, by norm_num⟩, p := 736121, hp := Block58880.hp736121, r := 474504, t := 281874, hrt := by decide, hc1 := Block58880.hc1736121, hpExp := Block58880.hpExp736121, ht := by decide },
  { original := ⟨59047, by norm_num⟩, p := 736121, hp := Block58880.hp736121, r := 734806, t := 571020, hrt := by decide, hc1 := Block58880.hc1736121, hpExp := Block58880.hpExp736121, ht := by decide },
  { original := ⟨59048, by norm_num⟩, p := 736181, hp := Block58880.hp736181, r := 61961, t := 584938, hrt := by decide, hc1 := Block58880.hc1736181, hpExp := Block58880.hpExp736181, ht := by decide },
  { original := ⟨59049, by norm_num⟩, p := 736243, hp := Block58880.hp736243, r := 282243, t := 329939, hrt := by decide, hc1 := Block58880.hc1736243, hpExp := Block58880.hpExp736243, ht := by decide },
  { original := ⟨59050, by norm_num⟩, p := 736247, hp := Block58880.hp736247, r := 91936, t := 653177, hrt := by decide, hc1 := Block58880.hc1736247, hpExp := Block58880.hpExp736247, ht := by decide },
  { original := ⟨59051, by norm_num⟩, p := 736247, hp := Block58880.hp736247, r := 221181, t := 222204, hrt := by decide, hc1 := Block58880.hc1736247, hpExp := Block58880.hpExp736247, ht := by decide },
  { original := ⟨59052, by norm_num⟩, p := 736247, hp := Block58880.hp736247, r := 332273, t := 597113, hrt := by decide, hc1 := Block58880.hc1736247, hpExp := Block58880.hpExp736247, ht := by decide },
  { original := ⟨59053, by norm_num⟩, p := 736249, hp := Block58880.hp736249, r := 274147, t := 102810, hrt := by decide, hc1 := Block58880.hc1736249, hpExp := Block58880.hpExp736249, ht := by decide },
  { original := ⟨59054, by norm_num⟩, p := 736277, hp := Block58880.hp736277, r := 315216, t := 394884, hrt := by decide, hc1 := Block58880.hc1736277, hpExp := Block58880.hpExp736277, ht := by decide },
  { original := ⟨59055, by norm_num⟩, p := 736279, hp := Block58880.hp736279, r := 576250, t := 337682, hrt := by decide, hc1 := Block58880.hc1736279, hpExp := Block58880.hpExp736279, ht := by decide },
  { original := ⟨59056, by norm_num⟩, p := 736357, hp := Block58880.hp736357, r := 508277, t := 227161, hrt := by decide, hc1 := Block58880.hc1736357, hpExp := Block58880.hpExp736357, ht := by decide },
  { original := ⟨59057, by norm_num⟩, p := 736357, hp := Block58880.hp736357, r := 601498, t := 407736, hrt := by decide, hc1 := Block58880.hc1736357, hpExp := Block58880.hpExp736357, ht := by decide },
  { original := ⟨59058, by norm_num⟩, p := 736357, hp := Block58880.hp736357, r := 635871, t := 101460, hrt := by decide, hc1 := Block58880.hc1736357, hpExp := Block58880.hpExp736357, ht := by decide },
  { original := ⟨59059, by norm_num⟩, p := 736367, hp := Block58880.hp736367, r := 106432, t := 536417, hrt := by decide, hc1 := Block58880.hc1736367, hpExp := Block58880.hpExp736367, ht := by decide },
  { original := ⟨59060, by norm_num⟩, p := 736367, hp := Block58880.hp736367, r := 247208, t := 353120, hrt := by decide, hc1 := Block58880.hc1736367, hpExp := Block58880.hpExp736367, ht := by decide },
  { original := ⟨59061, by norm_num⟩, p := 736367, hp := Block58880.hp736367, r := 247713, t := 583197, hrt := by decide, hc1 := Block58880.hc1736367, hpExp := Block58880.hpExp736367, ht := by decide },
  { original := ⟨59062, by norm_num⟩, p := 736369, hp := Block58880.hp736369, r := 544421, t := 322053, hrt := by decide, hc1 := Block58880.hc1736369, hpExp := Block58880.hpExp736369, ht := by decide },
  { original := ⟨59063, by norm_num⟩, p := 736381, hp := Block58880.hp736381, r := 438489, t := 462410, hrt := by decide, hc1 := Block58880.hc1736381, hpExp := Block58880.hpExp736381, ht := by decide },
  { original := ⟨59064, by norm_num⟩, p := 736387, hp := Block58880.hp736387, r := 516395, t := 575001, hrt := by decide, hc1 := Block58880.hc1736387, hpExp := Block58880.hpExp736387, ht := by decide },
  { original := ⟨59065, by norm_num⟩, p := 736403, hp := Block58880.hp736403, r := 509938, t := 315738, hrt := by decide, hc1 := Block58880.hc1736403, hpExp := Block58880.hpExp736403, ht := by decide },
  { original := ⟨59066, by norm_num⟩, p := 736409, hp := Block58880.hp736409, r := 613222, t := 493307, hrt := by decide, hc1 := Block58880.hc1736409, hpExp := Block58880.hpExp736409, ht := by decide },
  { original := ⟨59067, by norm_num⟩, p := 736433, hp := Block58880.hp736433, r := 177157, t := 74651, hrt := by decide, hc1 := Block58880.hc1736433, hpExp := Block58880.hpExp736433, ht := by decide },
  { original := ⟨59068, by norm_num⟩, p := 736441, hp := Block58880.hp736441, r := 135743, t := 112663, hrt := by decide, hc1 := Block58880.hc1736441, hpExp := Block58880.hpExp736441, ht := by decide },
  { original := ⟨59069, by norm_num⟩, p := 736447, hp := Block58880.hp736447, r := 318157, t := 66786, hrt := by decide, hc1 := Block58880.hc1736447, hpExp := Block58880.hpExp736447, ht := by decide },
  { original := ⟨59070, by norm_num⟩, p := 736511, hp := Block58880.hp736511, r := 300843, t := 167663, hrt := by decide, hc1 := Block58880.hc1736511, hpExp := Block58880.hpExp736511, ht := by decide },
  { original := ⟨59071, by norm_num⟩, p := 736577, hp := Block58880.hp736577, r := 696259, t := 539429, hrt := by decide, hc1 := Block58880.hc1736577, hpExp := Block58880.hpExp736577, ht := by decide },
  { original := ⟨59072, by norm_num⟩, p := 736607, hp := Block58880.hp736607, r := 307354, t := 11938, hrt := by decide, hc1 := Block58880.hc1736607, hpExp := Block58880.hpExp736607, ht := by decide },
  { original := ⟨59073, by norm_num⟩, p := 736639, hp := Block58880.hp736639, r := 184420, t := 323210, hrt := by decide, hc1 := Block58880.hc1736639, hpExp := Block58880.hpExp736639, ht := by decide },
  { original := ⟨59074, by norm_num⟩, p := 736639, hp := Block58880.hp736639, r := 390591, t := 381346, hrt := by decide, hc1 := Block58880.hc1736639, hpExp := Block58880.hpExp736639, ht := by decide },
  { original := ⟨59075, by norm_num⟩, p := 736639, hp := Block58880.hp736639, r := 421344, t := 32083, hrt := by decide, hc1 := Block58880.hc1736639, hpExp := Block58880.hpExp736639, ht := by decide },
  { original := ⟨59076, by norm_num⟩, p := 736657, hp := Block58880.hp736657, r := 710481, t := 161838, hrt := by decide, hc1 := Block58880.hc1736657, hpExp := Block58880.hpExp736657, ht := by decide },
  { original := ⟨59077, by norm_num⟩, p := 736691, hp := Block58880.hp736691, r := 160480, t := 604819, hrt := by decide, hc1 := Block58880.hc1736691, hpExp := Block58880.hpExp736691, ht := by decide },
  { original := ⟨59078, by norm_num⟩, p := 736691, hp := Block58880.hp736691, r := 599124, t := 679222, hrt := by decide, hc1 := Block58880.hc1736691, hpExp := Block58880.hpExp736691, ht := by decide },
  { original := ⟨59079, by norm_num⟩, p := 736691, hp := Block58880.hp736691, r := 709908, t := 189341, hrt := by decide, hc1 := Block58880.hc1736691, hpExp := Block58880.hpExp736691, ht := by decide },
  { original := ⟨59080, by norm_num⟩, p := 736699, hp := Block58880.hp736699, r := 22944, t := 487927, hrt := by decide, hc1 := Block58880.hc1736699, hpExp := Block58880.hpExp736699, ht := by decide },
  { original := ⟨59081, by norm_num⟩, p := 736699, hp := Block58880.hp736699, r := 287808, t := 509584, hrt := by decide, hc1 := Block58880.hc1736699, hpExp := Block58880.hpExp736699, ht := by decide },
  { original := ⟨59082, by norm_num⟩, p := 736699, hp := Block58880.hp736699, r := 360535, t := 475887, hrt := by decide, hc1 := Block58880.hc1736699, hpExp := Block58880.hpExp736699, ht := by decide },
  { original := ⟨59083, by norm_num⟩, p := 736717, hp := Block58880.hp736717, r := 503636, t := 331543, hrt := by decide, hc1 := Block58880.hc1736717, hpExp := Block58880.hpExp736717, ht := by decide },
  { original := ⟨59084, by norm_num⟩, p := 736721, hp := Block58880.hp736721, r := 581525, t := 429675, hrt := by decide, hc1 := Block58880.hc1736721, hpExp := Block58880.hpExp736721, ht := by decide },
  { original := ⟨59085, by norm_num⟩, p := 736793, hp := Block58880.hp736793, r := 443207, t := 539819, hrt := by decide, hc1 := Block58880.hc1736793, hpExp := Block58880.hpExp736793, ht := by decide },
  { original := ⟨59086, by norm_num⟩, p := 736793, hp := Block58880.hp736793, r := 497505, t := 649403, hrt := by decide, hc1 := Block58880.hc1736793, hpExp := Block58880.hpExp736793, ht := by decide },
  { original := ⟨59087, by norm_num⟩, p := 736793, hp := Block58880.hp736793, r := 589486, t := 284364, hrt := by decide, hc1 := Block58880.hc1736793, hpExp := Block58880.hpExp736793, ht := by decide },
  { original := ⟨59088, by norm_num⟩, p := 736823, hp := Block58880.hp736823, r := 48223, t := 156832, hrt := by decide, hc1 := Block58880.hc1736823, hpExp := Block58880.hpExp736823, ht := by decide },
  { original := ⟨59089, by norm_num⟩, p := 736843, hp := Block58880.hp736843, r := 201080, t := 13599, hrt := by decide, hc1 := Block58880.hc1736843, hpExp := Block58880.hpExp736843, ht := by decide },
  { original := ⟨59090, by norm_num⟩, p := 736847, hp := Block58880.hp736847, r := 262061, t := 622661, hrt := by decide, hc1 := Block58880.hc1736847, hpExp := Block58880.hpExp736847, ht := by decide },
  { original := ⟨59091, by norm_num⟩, p := 736867, hp := Block58880.hp736867, r := 576607, t := 156095, hrt := by decide, hc1 := Block58880.hc1736867, hpExp := Block58880.hpExp736867, ht := by decide },
  { original := ⟨59092, by norm_num⟩, p := 736871, hp := Block58880.hp736871, r := 479251, t := 427096, hrt := by decide, hc1 := Block58880.hc1736871, hpExp := Block58880.hpExp736871, ht := by decide },
  { original := ⟨59093, by norm_num⟩, p := 736903, hp := Block58880.hp736903, r := 96323, t := 610199, hrt := by decide, hc1 := Block58880.hc1736903, hpExp := Block58880.hpExp736903, ht := by decide },
  { original := ⟨59094, by norm_num⟩, p := 736903, hp := Block58880.hp736903, r := 197448, t := 398726, hrt := by decide, hc1 := Block58880.hc1736903, hpExp := Block58880.hpExp736903, ht := by decide },
  { original := ⟨59095, by norm_num⟩, p := 736903, hp := Block58880.hp736903, r := 210019, t := 464881, hrt := by decide, hc1 := Block58880.hc1736903, hpExp := Block58880.hpExp736903, ht := by decide },
  { original := ⟨59096, by norm_num⟩, p := 736921, hp := Block58880.hp736921, r := 85092, t := 466875, hrt := by decide, hc1 := Block58880.hc1736921, hpExp := Block58880.hpExp736921, ht := by decide },
  { original := ⟨59097, by norm_num⟩, p := 736937, hp := Block58880.hp736937, r := 417351, t := 651942, hrt := by decide, hc1 := Block58880.hc1736937, hpExp := Block58880.hpExp736937, ht := by decide },
  { original := ⟨59098, by norm_num⟩, p := 736951, hp := Block58880.hp736951, r := 518551, t := 345004, hrt := by decide, hc1 := Block58880.hc1736951, hpExp := Block58880.hpExp736951, ht := by decide },
  { original := ⟨59099, by norm_num⟩, p := 736961, hp := Block58880.hp736961, r := 114634, t := 270762, hrt := by decide, hc1 := Block58880.hc1736961, hpExp := Block58880.hpExp736961, ht := by decide },
  { original := ⟨59100, by norm_num⟩, p := 736973, hp := Block58880.hp736973, r := 622573, t := 702845, hrt := by decide, hc1 := Block58880.hc1736973, hpExp := Block58880.hpExp736973, ht := by decide },
  { original := ⟨59101, by norm_num⟩, p := 736993, hp := Block58880.hp736993, r := 94835, t := 17082, hrt := by decide, hc1 := Block58880.hc1736993, hpExp := Block58880.hpExp736993, ht := by decide },
  { original := ⟨59102, by norm_num⟩, p := 736993, hp := Block58880.hp736993, r := 342073, t := 341565, hrt := by decide, hc1 := Block58880.hc1736993, hpExp := Block58880.hpExp736993, ht := by decide },
  { original := ⟨59103, by norm_num⟩, p := 736993, hp := Block58880.hp736993, r := 377800, t := 378346, hrt := by decide, hc1 := Block58880.hc1736993, hpExp := Block58880.hpExp736993, ht := by decide },
  { original := ⟨59104, by norm_num⟩, p := 737017, hp := Block58880.hp737017, r := 123771, t := 42086, hrt := by decide, hc1 := Block58880.hc1737017, hpExp := Block58880.hpExp737017, ht := by decide },
  { original := ⟨59105, by norm_num⟩, p := 737039, hp := Block58880.hp737039, r := 465079, t := 250101, hrt := by decide, hc1 := Block58880.hc1737039, hpExp := Block58880.hpExp737039, ht := by decide },
  { original := ⟨59106, by norm_num⟩, p := 737041, hp := Block58880.hp737041, r := 454254, t := 155759, hrt := by decide, hc1 := Block58880.hc1737041, hpExp := Block58880.hpExp737041, ht := by decide },
  { original := ⟨59107, by norm_num⟩, p := 737047, hp := Block58880.hp737047, r := 33296, t := 579367, hrt := by decide, hc1 := Block58880.hc1737047, hpExp := Block58880.hpExp737047, ht := by decide },
  { original := ⟨59108, by norm_num⟩, p := 737053, hp := Block58880.hp737053, r := 51976, t := 426888, hrt := by decide, hc1 := Block58880.hc1737053, hpExp := Block58880.hpExp737053, ht := by decide },
  { original := ⟨59109, by norm_num⟩, p := 737053, hp := Block58880.hp737053, r := 436351, t := 51086, hrt := by decide, hc1 := Block58880.hc1737053, hpExp := Block58880.hpExp737053, ht := by decide },
  { original := ⟨59110, by norm_num⟩, p := 737053, hp := Block58880.hp737053, r := 590653, t := 259079, hrt := by decide, hc1 := Block58880.hc1737053, hpExp := Block58880.hpExp737053, ht := by decide },
  { original := ⟨59111, by norm_num⟩, p := 737083, hp := Block58880.hp737083, r := 533514, t := 466031, hrt := by decide, hc1 := Block58880.hc1737083, hpExp := Block58880.hpExp737083, ht := by decide },
  { original := ⟨59112, by norm_num⟩, p := 737089, hp := Block58880.hp737089, r := 512464, t := 311866, hrt := by decide, hc1 := Block58880.hc1737089, hpExp := Block58880.hpExp737089, ht := by decide },
  { original := ⟨59113, by norm_num⟩, p := 737119, hp := Block58880.hp737119, r := 478510, t := 674724, hrt := by decide, hc1 := Block58880.hc1737119, hpExp := Block58880.hpExp737119, ht := by decide },
  { original := ⟨59114, by norm_num⟩, p := 737129, hp := Block58880.hp737129, r := 227470, t := 643571, hrt := by decide, hc1 := Block58880.hc1737129, hpExp := Block58880.hpExp737129, ht := by decide },
  { original := ⟨59115, by norm_num⟩, p := 737147, hp := Block58880.hp737147, r := 729131, t := 321583, hrt := by decide, hc1 := Block58880.hc1737147, hpExp := Block58880.hpExp737147, ht := by decide },
  { original := ⟨59116, by norm_num⟩, p := 737159, hp := Block58880.hp737159, r := 41104, t := 95904, hrt := by decide, hc1 := Block58880.hc1737159, hpExp := Block58880.hpExp737159, ht := by decide },
  { original := ⟨59117, by norm_num⟩, p := 737179, hp := Block58880.hp737179, r := 893, t := 725457, hrt := by decide, hc1 := Block58880.hc1737179, hpExp := Block58880.hpExp737179, ht := by decide },
  { original := ⟨59118, by norm_num⟩, p := 737179, hp := Block58880.hp737179, r := 213900, t := 675998, hrt := by decide, hc1 := Block58880.hc1737179, hpExp := Block58880.hpExp737179, ht := by decide },
  { original := ⟨59119, by norm_num⟩, p := 737179, hp := Block58880.hp737179, r := 537031, t := 72903, hrt := by decide, hc1 := Block58880.hc1737179, hpExp := Block58880.hpExp737179, ht := by decide },
  { original := ⟨59120, by norm_num⟩, p := 737207, hp := Block58880.hp737207, r := 501247, t := 581729, hrt := by decide, hc1 := Block58880.hc1737207, hpExp := Block58880.hpExp737207, ht := by decide },
  { original := ⟨59121, by norm_num⟩, p := 737251, hp := Block58880.hp737251, r := 499651, t := 565238, hrt := by decide, hc1 := Block58880.hc1737251, hpExp := Block58880.hpExp737251, ht := by decide },
  { original := ⟨59122, by norm_num⟩, p := 737263, hp := Block58880.hp737263, r := 706510, t := 704105, hrt := by decide, hc1 := Block58880.hc1737263, hpExp := Block58880.hpExp737263, ht := by decide },
  { original := ⟨59123, by norm_num⟩, p := 737279, hp := Block58880.hp737279, r := 317791, t := 320609, hrt := by decide, hc1 := Block58880.hc1737279, hpExp := Block58880.hpExp737279, ht := by decide },
  { original := ⟨59124, by norm_num⟩, p := 737281, hp := Block58880.hp737281, r := 94167, t := 589010, hrt := by decide, hc1 := Block58880.hc1737281, hpExp := Block58880.hpExp737281, ht := by decide },
  { original := ⟨59125, by norm_num⟩, p := 737287, hp := Block58880.hp737287, r := 716339, t := 177007, hrt := by decide, hc1 := Block58880.hc1737287, hpExp := Block58880.hpExp737287, ht := by decide },
  { original := ⟨59126, by norm_num⟩, p := 737291, hp := Block58880.hp737291, r := 379840, t := 47872, hrt := by decide, hc1 := Block58880.hc1737291, hpExp := Block58880.hpExp737291, ht := by decide },
  { original := ⟨59127, by norm_num⟩, p := 737293, hp := Block58880.hp737293, r := 23243, t := 145023, hrt := by decide, hc1 := Block58880.hc1737293, hpExp := Block58880.hpExp737293, ht := by decide },
  { original := ⟨59128, by norm_num⟩, p := 737293, hp := Block58880.hp737293, r := 38207, t := 85704, hrt := by decide, hc1 := Block58880.hc1737293, hpExp := Block58880.hpExp737293, ht := by decide },
  { original := ⟨59129, by norm_num⟩, p := 737293, hp := Block58880.hp737293, r := 654305, t := 506566, hrt := by decide, hc1 := Block58880.hc1737293, hpExp := Block58880.hpExp737293, ht := by decide },
  { original := ⟨59130, by norm_num⟩, p := 737309, hp := Block58880.hp737309, r := 460532, t := 467352, hrt := by decide, hc1 := Block58880.hc1737309, hpExp := Block58880.hpExp737309, ht := by decide },
  { original := ⟨59131, by norm_num⟩, p := 737339, hp := Block58880.hp737339, r := 256592, t := 187822, hrt := by decide, hc1 := Block58880.hc1737339, hpExp := Block58880.hpExp737339, ht := by decide },
  { original := ⟨59132, by norm_num⟩, p := 737413, hp := Block58880.hp737413, r := 503911, t := 329736, hrt := by decide, hc1 := Block58880.hc1737413, hpExp := Block58880.hpExp737413, ht := by decide },
  { original := ⟨59133, by norm_num⟩, p := 737423, hp := Block58880.hp737423, r := 49000, t := 132017, hrt := by decide, hc1 := Block58880.hc1737423, hpExp := Block58880.hpExp737423, ht := by decide },
  { original := ⟨59134, by norm_num⟩, p := 737423, hp := Block58880.hp737423, r := 189992, t := 381516, hrt := by decide, hc1 := Block58880.hc1737423, hpExp := Block58880.hpExp737423, ht := by decide },
  { original := ⟨59135, by norm_num⟩, p := 737423, hp := Block58880.hp737423, r := 645859, t := 223890, hrt := by decide, hc1 := Block58880.hc1737423, hpExp := Block58880.hpExp737423, ht := by decide },
  { original := ⟨59136, by norm_num⟩, p := 737431, hp := Block58880.hp737431, r := 491242, t := 119687, hrt := by decide, hc1 := Block58880.hc1737431, hpExp := Block58880.hpExp737431, ht := by decide },
  { original := ⟨59137, by norm_num⟩, p := 737479, hp := Block58880.hp737479, r := 107611, t := 377571, hrt := by decide, hc1 := Block58880.hc1737479, hpExp := Block58880.hpExp737479, ht := by decide },
  { original := ⟨59138, by norm_num⟩, p := 737497, hp := Block58880.hp737497, r := 616203, t := 637165, hrt := by decide, hc1 := Block58880.hc1737497, hpExp := Block58880.hpExp737497, ht := by decide },
  { original := ⟨59139, by norm_num⟩, p := 737501, hp := Block58880.hp737501, r := 655294, t := 120180, hrt := by decide, hc1 := Block58880.hc1737501, hpExp := Block58880.hpExp737501, ht := by decide },
  { original := ⟨59140, by norm_num⟩, p := 737507, hp := Block58880.hp737507, r := 168105, t := 290838, hrt := by decide, hc1 := Block58880.hc1737507, hpExp := Block58880.hpExp737507, ht := by decide },
  { original := ⟨59141, by norm_num⟩, p := 737509, hp := Block58880.hp737509, r := 534800, t := 303741, hrt := by decide, hc1 := Block58880.hc1737509, hpExp := Block58880.hpExp737509, ht := by decide },
  { original := ⟨59142, by norm_num⟩, p := 737531, hp := Block58880.hp737531, r := 279628, t := 234790, hrt := by decide, hc1 := Block58880.hc1737531, hpExp := Block58880.hpExp737531, ht := by decide },
  { original := ⟨59143, by norm_num⟩, p := 737533, hp := Block58880.hp737533, r := 595033, t := 77850, hrt := by decide, hc1 := Block58880.hc1737533, hpExp := Block58880.hpExp737533, ht := by decide },
  { original := ⟨59144, by norm_num⟩, p := 737567, hp := Block58880.hp737567, r := 32187, t := 655951, hrt := by decide, hc1 := Block58880.hc1737567, hpExp := Block58880.hpExp737567, ht := by decide },
  { original := ⟨59145, by norm_num⟩, p := 737591, hp := Block58880.hp737591, r := 60917, t := 104184, hrt := by decide, hc1 := Block58880.hc1737591, hpExp := Block58880.hpExp737591, ht := by decide },
  { original := ⟨59146, by norm_num⟩, p := 737593, hp := Block58880.hp737593, r := 626410, t := 736445, hrt := by decide, hc1 := Block58880.hc1737593, hpExp := Block58880.hpExp737593, ht := by decide },
  { original := ⟨59147, by norm_num⟩, p := 737617, hp := Block58880.hp737617, r := 646329, t := 91338, hrt := by decide, hc1 := Block58880.hc1737617, hpExp := Block58880.hpExp737617, ht := by decide },
  { original := ⟨59148, by norm_num⟩, p := 737641, hp := Block58880.hp737641, r := 237976, t := 582494, hrt := by decide, hc1 := Block58880.hc1737641, hpExp := Block58880.hpExp737641, ht := by decide },
  { original := ⟨59149, by norm_num⟩, p := 737657, hp := Block58880.hp737657, r := 520740, t := 514528, hrt := by decide, hc1 := Block58880.hc1737657, hpExp := Block58880.hpExp737657, ht := by decide },
  { original := ⟨59150, by norm_num⟩, p := 737663, hp := Block58880.hp737663, r := 255277, t := 9277, hrt := by decide, hc1 := Block58880.hc1737663, hpExp := Block58880.hpExp737663, ht := by decide },
  { original := ⟨59151, by norm_num⟩, p := 737663, hp := Block58880.hp737663, r := 391933, t := 607377, hrt := by decide, hc1 := Block58880.hc1737663, hpExp := Block58880.hpExp737663, ht := by decide },
  { original := ⟨59152, by norm_num⟩, p := 737663, hp := Block58880.hp737663, r := 398610, t := 121009, hrt := by decide, hc1 := Block58880.hc1737663, hpExp := Block58880.hpExp737663, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime58880 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert58880 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert58880_original : CertSeq 58880 cert58880 := by intro i; fin_cases i <;> rfl

theorem cert58880_rawRoot (i : Fin 256) : rawEval (cert58880 i).p (cert58880 i).r = 0 := by
  exact cert_rawRoot (cert58880 i)

@[simp] theorem prime58880_absNorm (i : Fin 256) :
    (prime58880 i).asIdeal.absNorm = (cert58880 i).p := by
  simp [prime58880]

@[simp] theorem prime58880_inertiaDeg (i : Fin 256) :
    (prime58880 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime58880]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert58880_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert58880_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime58880_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime58880_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
