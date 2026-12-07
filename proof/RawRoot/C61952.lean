import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block61952
theorem hp776233 : Nat.Prime 776233 := by norm_num
theorem hc1776233 : (K28Cubic.c1 : ZMod 776233) ≠ 0 := by decide
theorem hpExp776233 : ¬ 776233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776249 : Nat.Prime 776249 := by norm_num
theorem hc1776249 : (K28Cubic.c1 : ZMod 776249) ≠ 0 := by decide
theorem hpExp776249 : ¬ 776249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776257 : Nat.Prime 776257 := by norm_num
theorem hc1776257 : (K28Cubic.c1 : ZMod 776257) ≠ 0 := by decide
theorem hpExp776257 : ¬ 776257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776287 : Nat.Prime 776287 := by norm_num
theorem hc1776287 : (K28Cubic.c1 : ZMod 776287) ≠ 0 := by decide
theorem hpExp776287 : ¬ 776287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776327 : Nat.Prime 776327 := by norm_num
theorem hc1776327 : (K28Cubic.c1 : ZMod 776327) ≠ 0 := by decide
theorem hpExp776327 : ¬ 776327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776357 : Nat.Prime 776357 := by norm_num
theorem hc1776357 : (K28Cubic.c1 : ZMod 776357) ≠ 0 := by decide
theorem hpExp776357 : ¬ 776357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776389 : Nat.Prime 776389 := by norm_num
theorem hc1776389 : (K28Cubic.c1 : ZMod 776389) ≠ 0 := by decide
theorem hpExp776389 : ¬ 776389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776429 : Nat.Prime 776429 := by norm_num
theorem hc1776429 : (K28Cubic.c1 : ZMod 776429) ≠ 0 := by decide
theorem hpExp776429 : ¬ 776429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776449 : Nat.Prime 776449 := by norm_num
theorem hc1776449 : (K28Cubic.c1 : ZMod 776449) ≠ 0 := by decide
theorem hpExp776449 : ¬ 776449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776467 : Nat.Prime 776467 := by norm_num
theorem hc1776467 : (K28Cubic.c1 : ZMod 776467) ≠ 0 := by decide
theorem hpExp776467 : ¬ 776467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776471 : Nat.Prime 776471 := by norm_num
theorem hc1776471 : (K28Cubic.c1 : ZMod 776471) ≠ 0 := by decide
theorem hpExp776471 : ¬ 776471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776483 : Nat.Prime 776483 := by norm_num
theorem hc1776483 : (K28Cubic.c1 : ZMod 776483) ≠ 0 := by decide
theorem hpExp776483 : ¬ 776483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776497 : Nat.Prime 776497 := by norm_num
theorem hc1776497 : (K28Cubic.c1 : ZMod 776497) ≠ 0 := by decide
theorem hpExp776497 : ¬ 776497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776513 : Nat.Prime 776513 := by norm_num
theorem hc1776513 : (K28Cubic.c1 : ZMod 776513) ≠ 0 := by decide
theorem hpExp776513 : ¬ 776513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776521 : Nat.Prime 776521 := by norm_num
theorem hc1776521 : (K28Cubic.c1 : ZMod 776521) ≠ 0 := by decide
theorem hpExp776521 : ¬ 776521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776551 : Nat.Prime 776551 := by norm_num
theorem hc1776551 : (K28Cubic.c1 : ZMod 776551) ≠ 0 := by decide
theorem hpExp776551 : ¬ 776551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776561 : Nat.Prime 776561 := by norm_num
theorem hc1776561 : (K28Cubic.c1 : ZMod 776561) ≠ 0 := by decide
theorem hpExp776561 : ¬ 776561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776563 : Nat.Prime 776563 := by norm_num
theorem hc1776563 : (K28Cubic.c1 : ZMod 776563) ≠ 0 := by decide
theorem hpExp776563 : ¬ 776563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776627 : Nat.Prime 776627 := by norm_num
theorem hc1776627 : (K28Cubic.c1 : ZMod 776627) ≠ 0 := by decide
theorem hpExp776627 : ¬ 776627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776683 : Nat.Prime 776683 := by norm_num
theorem hc1776683 : (K28Cubic.c1 : ZMod 776683) ≠ 0 := by decide
theorem hpExp776683 : ¬ 776683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776693 : Nat.Prime 776693 := by norm_num
theorem hc1776693 : (K28Cubic.c1 : ZMod 776693) ≠ 0 := by decide
theorem hpExp776693 : ¬ 776693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776719 : Nat.Prime 776719 := by norm_num
theorem hc1776719 : (K28Cubic.c1 : ZMod 776719) ≠ 0 := by decide
theorem hpExp776719 : ¬ 776719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776753 : Nat.Prime 776753 := by norm_num
theorem hc1776753 : (K28Cubic.c1 : ZMod 776753) ≠ 0 := by decide
theorem hpExp776753 : ¬ 776753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776759 : Nat.Prime 776759 := by norm_num
theorem hc1776759 : (K28Cubic.c1 : ZMod 776759) ≠ 0 := by decide
theorem hpExp776759 : ¬ 776759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776813 : Nat.Prime 776813 := by norm_num
theorem hc1776813 : (K28Cubic.c1 : ZMod 776813) ≠ 0 := by decide
theorem hpExp776813 : ¬ 776813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776819 : Nat.Prime 776819 := by norm_num
theorem hc1776819 : (K28Cubic.c1 : ZMod 776819) ≠ 0 := by decide
theorem hpExp776819 : ¬ 776819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776851 : Nat.Prime 776851 := by norm_num
theorem hc1776851 : (K28Cubic.c1 : ZMod 776851) ≠ 0 := by decide
theorem hpExp776851 : ¬ 776851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776861 : Nat.Prime 776861 := by norm_num
theorem hc1776861 : (K28Cubic.c1 : ZMod 776861) ≠ 0 := by decide
theorem hpExp776861 : ¬ 776861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776869 : Nat.Prime 776869 := by norm_num
theorem hc1776869 : (K28Cubic.c1 : ZMod 776869) ≠ 0 := by decide
theorem hpExp776869 : ¬ 776869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776879 : Nat.Prime 776879 := by norm_num
theorem hc1776879 : (K28Cubic.c1 : ZMod 776879) ≠ 0 := by decide
theorem hpExp776879 : ¬ 776879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776887 : Nat.Prime 776887 := by norm_num
theorem hc1776887 : (K28Cubic.c1 : ZMod 776887) ≠ 0 := by decide
theorem hpExp776887 : ¬ 776887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776899 : Nat.Prime 776899 := by norm_num
theorem hc1776899 : (K28Cubic.c1 : ZMod 776899) ≠ 0 := by decide
theorem hpExp776899 : ¬ 776899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776921 : Nat.Prime 776921 := by norm_num
theorem hc1776921 : (K28Cubic.c1 : ZMod 776921) ≠ 0 := by decide
theorem hpExp776921 : ¬ 776921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776947 : Nat.Prime 776947 := by norm_num
theorem hc1776947 : (K28Cubic.c1 : ZMod 776947) ≠ 0 := by decide
theorem hpExp776947 : ¬ 776947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776969 : Nat.Prime 776969 := by norm_num
theorem hc1776969 : (K28Cubic.c1 : ZMod 776969) ≠ 0 := by decide
theorem hpExp776969 : ¬ 776969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776977 : Nat.Prime 776977 := by norm_num
theorem hc1776977 : (K28Cubic.c1 : ZMod 776977) ≠ 0 := by decide
theorem hpExp776977 : ¬ 776977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776983 : Nat.Prime 776983 := by norm_num
theorem hc1776983 : (K28Cubic.c1 : ZMod 776983) ≠ 0 := by decide
theorem hpExp776983 : ¬ 776983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777011 : Nat.Prime 777011 := by norm_num
theorem hc1777011 : (K28Cubic.c1 : ZMod 777011) ≠ 0 := by decide
theorem hpExp777011 : ¬ 777011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777031 : Nat.Prime 777031 := by norm_num
theorem hc1777031 : (K28Cubic.c1 : ZMod 777031) ≠ 0 := by decide
theorem hpExp777031 : ¬ 777031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777071 : Nat.Prime 777071 := by norm_num
theorem hc1777071 : (K28Cubic.c1 : ZMod 777071) ≠ 0 := by decide
theorem hpExp777071 : ¬ 777071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777097 : Nat.Prime 777097 := by norm_num
theorem hc1777097 : (K28Cubic.c1 : ZMod 777097) ≠ 0 := by decide
theorem hpExp777097 : ¬ 777097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777103 : Nat.Prime 777103 := by norm_num
theorem hc1777103 : (K28Cubic.c1 : ZMod 777103) ≠ 0 := by decide
theorem hpExp777103 : ¬ 777103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777137 : Nat.Prime 777137 := by norm_num
theorem hc1777137 : (K28Cubic.c1 : ZMod 777137) ≠ 0 := by decide
theorem hpExp777137 : ¬ 777137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777143 : Nat.Prime 777143 := by norm_num
theorem hc1777143 : (K28Cubic.c1 : ZMod 777143) ≠ 0 := by decide
theorem hpExp777143 : ¬ 777143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777167 : Nat.Prime 777167 := by norm_num
theorem hc1777167 : (K28Cubic.c1 : ZMod 777167) ≠ 0 := by decide
theorem hpExp777167 : ¬ 777167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777173 : Nat.Prime 777173 := by norm_num
theorem hc1777173 : (K28Cubic.c1 : ZMod 777173) ≠ 0 := by decide
theorem hpExp777173 : ¬ 777173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777181 : Nat.Prime 777181 := by norm_num
theorem hc1777181 : (K28Cubic.c1 : ZMod 777181) ≠ 0 := by decide
theorem hpExp777181 : ¬ 777181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777187 : Nat.Prime 777187 := by norm_num
theorem hc1777187 : (K28Cubic.c1 : ZMod 777187) ≠ 0 := by decide
theorem hpExp777187 : ¬ 777187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777191 : Nat.Prime 777191 := by norm_num
theorem hc1777191 : (K28Cubic.c1 : ZMod 777191) ≠ 0 := by decide
theorem hpExp777191 : ¬ 777191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777199 : Nat.Prime 777199 := by norm_num
theorem hc1777199 : (K28Cubic.c1 : ZMod 777199) ≠ 0 := by decide
theorem hpExp777199 : ¬ 777199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777221 : Nat.Prime 777221 := by norm_num
theorem hc1777221 : (K28Cubic.c1 : ZMod 777221) ≠ 0 := by decide
theorem hpExp777221 : ¬ 777221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777247 : Nat.Prime 777247 := by norm_num
theorem hc1777247 : (K28Cubic.c1 : ZMod 777247) ≠ 0 := by decide
theorem hpExp777247 : ¬ 777247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777269 : Nat.Prime 777269 := by norm_num
theorem hc1777269 : (K28Cubic.c1 : ZMod 777269) ≠ 0 := by decide
theorem hpExp777269 : ¬ 777269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777277 : Nat.Prime 777277 := by norm_num
theorem hc1777277 : (K28Cubic.c1 : ZMod 777277) ≠ 0 := by decide
theorem hpExp777277 : ¬ 777277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777317 : Nat.Prime 777317 := by norm_num
theorem hc1777317 : (K28Cubic.c1 : ZMod 777317) ≠ 0 := by decide
theorem hpExp777317 : ¬ 777317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777349 : Nat.Prime 777349 := by norm_num
theorem hc1777349 : (K28Cubic.c1 : ZMod 777349) ≠ 0 := by decide
theorem hpExp777349 : ¬ 777349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777373 : Nat.Prime 777373 := by norm_num
theorem hc1777373 : (K28Cubic.c1 : ZMod 777373) ≠ 0 := by decide
theorem hpExp777373 : ¬ 777373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777383 : Nat.Prime 777383 := by norm_num
theorem hc1777383 : (K28Cubic.c1 : ZMod 777383) ≠ 0 := by decide
theorem hpExp777383 : ¬ 777383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777389 : Nat.Prime 777389 := by norm_num
theorem hc1777389 : (K28Cubic.c1 : ZMod 777389) ≠ 0 := by decide
theorem hpExp777389 : ¬ 777389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777391 : Nat.Prime 777391 := by norm_num
theorem hc1777391 : (K28Cubic.c1 : ZMod 777391) ≠ 0 := by decide
theorem hpExp777391 : ¬ 777391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777419 : Nat.Prime 777419 := by norm_num
theorem hc1777419 : (K28Cubic.c1 : ZMod 777419) ≠ 0 := by decide
theorem hpExp777419 : ¬ 777419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777421 : Nat.Prime 777421 := by norm_num
theorem hc1777421 : (K28Cubic.c1 : ZMod 777421) ≠ 0 := by decide
theorem hpExp777421 : ¬ 777421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777431 : Nat.Prime 777431 := by norm_num
theorem hc1777431 : (K28Cubic.c1 : ZMod 777431) ≠ 0 := by decide
theorem hpExp777431 : ¬ 777431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777433 : Nat.Prime 777433 := by norm_num
theorem hc1777433 : (K28Cubic.c1 : ZMod 777433) ≠ 0 := by decide
theorem hpExp777433 : ¬ 777433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777437 : Nat.Prime 777437 := by norm_num
theorem hc1777437 : (K28Cubic.c1 : ZMod 777437) ≠ 0 := by decide
theorem hpExp777437 : ¬ 777437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777451 : Nat.Prime 777451 := by norm_num
theorem hc1777451 : (K28Cubic.c1 : ZMod 777451) ≠ 0 := by decide
theorem hpExp777451 : ¬ 777451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777551 : Nat.Prime 777551 := by norm_num
theorem hc1777551 : (K28Cubic.c1 : ZMod 777551) ≠ 0 := by decide
theorem hpExp777551 : ¬ 777551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777571 : Nat.Prime 777571 := by norm_num
theorem hc1777571 : (K28Cubic.c1 : ZMod 777571) ≠ 0 := by decide
theorem hpExp777571 : ¬ 777571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777589 : Nat.Prime 777589 := by norm_num
theorem hc1777589 : (K28Cubic.c1 : ZMod 777589) ≠ 0 := by decide
theorem hpExp777589 : ¬ 777589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777617 : Nat.Prime 777617 := by norm_num
theorem hc1777617 : (K28Cubic.c1 : ZMod 777617) ≠ 0 := by decide
theorem hpExp777617 : ¬ 777617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777619 : Nat.Prime 777619 := by norm_num
theorem hc1777619 : (K28Cubic.c1 : ZMod 777619) ≠ 0 := by decide
theorem hpExp777619 : ¬ 777619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777641 : Nat.Prime 777641 := by norm_num
theorem hc1777641 : (K28Cubic.c1 : ZMod 777641) ≠ 0 := by decide
theorem hpExp777641 : ¬ 777641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777671 : Nat.Prime 777671 := by norm_num
theorem hc1777671 : (K28Cubic.c1 : ZMod 777671) ≠ 0 := by decide
theorem hpExp777671 : ¬ 777671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777677 : Nat.Prime 777677 := by norm_num
theorem hc1777677 : (K28Cubic.c1 : ZMod 777677) ≠ 0 := by decide
theorem hpExp777677 : ¬ 777677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777683 : Nat.Prime 777683 := by norm_num
theorem hc1777683 : (K28Cubic.c1 : ZMod 777683) ≠ 0 := by decide
theorem hpExp777683 : ¬ 777683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777737 : Nat.Prime 777737 := by norm_num
theorem hc1777737 : (K28Cubic.c1 : ZMod 777737) ≠ 0 := by decide
theorem hpExp777737 : ¬ 777737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777743 : Nat.Prime 777743 := by norm_num
theorem hc1777743 : (K28Cubic.c1 : ZMod 777743) ≠ 0 := by decide
theorem hpExp777743 : ¬ 777743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777761 : Nat.Prime 777761 := by norm_num
theorem hc1777761 : (K28Cubic.c1 : ZMod 777761) ≠ 0 := by decide
theorem hpExp777761 : ¬ 777761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777781 : Nat.Prime 777781 := by norm_num
theorem hc1777781 : (K28Cubic.c1 : ZMod 777781) ≠ 0 := by decide
theorem hpExp777781 : ¬ 777781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777787 : Nat.Prime 777787 := by norm_num
theorem hc1777787 : (K28Cubic.c1 : ZMod 777787) ≠ 0 := by decide
theorem hpExp777787 : ¬ 777787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777817 : Nat.Prime 777817 := by norm_num
theorem hc1777817 : (K28Cubic.c1 : ZMod 777817) ≠ 0 := by decide
theorem hpExp777817 : ¬ 777817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777839 : Nat.Prime 777839 := by norm_num
theorem hc1777839 : (K28Cubic.c1 : ZMod 777839) ≠ 0 := by decide
theorem hpExp777839 : ¬ 777839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777857 : Nat.Prime 777857 := by norm_num
theorem hc1777857 : (K28Cubic.c1 : ZMod 777857) ≠ 0 := by decide
theorem hpExp777857 : ¬ 777857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777859 : Nat.Prime 777859 := by norm_num
theorem hc1777859 : (K28Cubic.c1 : ZMod 777859) ≠ 0 := by decide
theorem hpExp777859 : ¬ 777859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777863 : Nat.Prime 777863 := by norm_num
theorem hc1777863 : (K28Cubic.c1 : ZMod 777863) ≠ 0 := by decide
theorem hpExp777863 : ¬ 777863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777911 : Nat.Prime 777911 := by norm_num
theorem hc1777911 : (K28Cubic.c1 : ZMod 777911) ≠ 0 := by decide
theorem hpExp777911 : ¬ 777911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777919 : Nat.Prime 777919 := by norm_num
theorem hc1777919 : (K28Cubic.c1 : ZMod 777919) ≠ 0 := by decide
theorem hpExp777919 : ¬ 777919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777979 : Nat.Prime 777979 := by norm_num
theorem hc1777979 : (K28Cubic.c1 : ZMod 777979) ≠ 0 := by decide
theorem hpExp777979 : ¬ 777979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp777989 : Nat.Prime 777989 := by norm_num
theorem hc1777989 : (K28Cubic.c1 : ZMod 777989) ≠ 0 := by decide
theorem hpExp777989 : ¬ 777989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 777989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778013 : Nat.Prime 778013 := by norm_num
theorem hc1778013 : (K28Cubic.c1 : ZMod 778013) ≠ 0 := by decide
theorem hpExp778013 : ¬ 778013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778027 : Nat.Prime 778027 := by norm_num
theorem hc1778027 : (K28Cubic.c1 : ZMod 778027) ≠ 0 := by decide
theorem hpExp778027 : ¬ 778027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778049 : Nat.Prime 778049 := by norm_num
theorem hc1778049 : (K28Cubic.c1 : ZMod 778049) ≠ 0 := by decide
theorem hpExp778049 : ¬ 778049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778051 : Nat.Prime 778051 := by norm_num
theorem hc1778051 : (K28Cubic.c1 : ZMod 778051) ≠ 0 := by decide
theorem hpExp778051 : ¬ 778051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778061 : Nat.Prime 778061 := by norm_num
theorem hc1778061 : (K28Cubic.c1 : ZMod 778061) ≠ 0 := by decide
theorem hpExp778061 : ¬ 778061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778079 : Nat.Prime 778079 := by norm_num
theorem hc1778079 : (K28Cubic.c1 : ZMod 778079) ≠ 0 := by decide
theorem hpExp778079 : ¬ 778079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778081 : Nat.Prime 778081 := by norm_num
theorem hc1778081 : (K28Cubic.c1 : ZMod 778081) ≠ 0 := by decide
theorem hpExp778081 : ¬ 778081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778091 : Nat.Prime 778091 := by norm_num
theorem hc1778091 : (K28Cubic.c1 : ZMod 778091) ≠ 0 := by decide
theorem hpExp778091 : ¬ 778091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778109 : Nat.Prime 778109 := by norm_num
theorem hc1778109 : (K28Cubic.c1 : ZMod 778109) ≠ 0 := by decide
theorem hpExp778109 : ¬ 778109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778153 : Nat.Prime 778153 := by norm_num
theorem hc1778153 : (K28Cubic.c1 : ZMod 778153) ≠ 0 := by decide
theorem hpExp778153 : ¬ 778153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778187 : Nat.Prime 778187 := by norm_num
theorem hc1778187 : (K28Cubic.c1 : ZMod 778187) ≠ 0 := by decide
theorem hpExp778187 : ¬ 778187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778201 : Nat.Prime 778201 := by norm_num
theorem hc1778201 : (K28Cubic.c1 : ZMod 778201) ≠ 0 := by decide
theorem hpExp778201 : ¬ 778201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778237 : Nat.Prime 778237 := by norm_num
theorem hc1778237 : (K28Cubic.c1 : ZMod 778237) ≠ 0 := by decide
theorem hpExp778237 : ¬ 778237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778247 : Nat.Prime 778247 := by norm_num
theorem hc1778247 : (K28Cubic.c1 : ZMod 778247) ≠ 0 := by decide
theorem hpExp778247 : ¬ 778247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778313 : Nat.Prime 778313 := by norm_num
theorem hc1778313 : (K28Cubic.c1 : ZMod 778313) ≠ 0 := by decide
theorem hpExp778313 : ¬ 778313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778319 : Nat.Prime 778319 := by norm_num
theorem hc1778319 : (K28Cubic.c1 : ZMod 778319) ≠ 0 := by decide
theorem hpExp778319 : ¬ 778319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778333 : Nat.Prime 778333 := by norm_num
theorem hc1778333 : (K28Cubic.c1 : ZMod 778333) ≠ 0 := by decide
theorem hpExp778333 : ¬ 778333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778357 : Nat.Prime 778357 := by norm_num
theorem hc1778357 : (K28Cubic.c1 : ZMod 778357) ≠ 0 := by decide
theorem hpExp778357 : ¬ 778357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778361 : Nat.Prime 778361 := by norm_num
theorem hc1778361 : (K28Cubic.c1 : ZMod 778361) ≠ 0 := by decide
theorem hpExp778361 : ¬ 778361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778363 : Nat.Prime 778363 := by norm_num
theorem hc1778363 : (K28Cubic.c1 : ZMod 778363) ≠ 0 := by decide
theorem hpExp778363 : ¬ 778363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778391 : Nat.Prime 778391 := by norm_num
theorem hc1778391 : (K28Cubic.c1 : ZMod 778391) ≠ 0 := by decide
theorem hpExp778391 : ¬ 778391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778417 : Nat.Prime 778417 := by norm_num
theorem hc1778417 : (K28Cubic.c1 : ZMod 778417) ≠ 0 := by decide
theorem hpExp778417 : ¬ 778417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778439 : Nat.Prime 778439 := by norm_num
theorem hc1778439 : (K28Cubic.c1 : ZMod 778439) ≠ 0 := by decide
theorem hpExp778439 : ¬ 778439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778469 : Nat.Prime 778469 := by norm_num
theorem hc1778469 : (K28Cubic.c1 : ZMod 778469) ≠ 0 := by decide
theorem hpExp778469 : ¬ 778469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778507 : Nat.Prime 778507 := by norm_num
theorem hc1778507 : (K28Cubic.c1 : ZMod 778507) ≠ 0 := by decide
theorem hpExp778507 : ¬ 778507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778511 : Nat.Prime 778511 := by norm_num
theorem hc1778511 : (K28Cubic.c1 : ZMod 778511) ≠ 0 := by decide
theorem hpExp778511 : ¬ 778511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778513 : Nat.Prime 778513 := by norm_num
theorem hc1778513 : (K28Cubic.c1 : ZMod 778513) ≠ 0 := by decide
theorem hpExp778513 : ¬ 778513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778537 : Nat.Prime 778537 := by norm_num
theorem hc1778537 : (K28Cubic.c1 : ZMod 778537) ≠ 0 := by decide
theorem hpExp778537 : ¬ 778537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778541 : Nat.Prime 778541 := by norm_num
theorem hc1778541 : (K28Cubic.c1 : ZMod 778541) ≠ 0 := by decide
theorem hpExp778541 : ¬ 778541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778553 : Nat.Prime 778553 := by norm_num
theorem hc1778553 : (K28Cubic.c1 : ZMod 778553) ≠ 0 := by decide
theorem hpExp778553 : ¬ 778553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778567 : Nat.Prime 778567 := by norm_num
theorem hc1778567 : (K28Cubic.c1 : ZMod 778567) ≠ 0 := by decide
theorem hpExp778567 : ¬ 778567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778579 : Nat.Prime 778579 := by norm_num
theorem hc1778579 : (K28Cubic.c1 : ZMod 778579) ≠ 0 := by decide
theorem hpExp778579 : ¬ 778579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778597 : Nat.Prime 778597 := by norm_num
theorem hc1778597 : (K28Cubic.c1 : ZMod 778597) ≠ 0 := by decide
theorem hpExp778597 : ¬ 778597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778643 : Nat.Prime 778643 := by norm_num
theorem hc1778643 : (K28Cubic.c1 : ZMod 778643) ≠ 0 := by decide
theorem hpExp778643 : ¬ 778643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778663 : Nat.Prime 778663 := by norm_num
theorem hc1778663 : (K28Cubic.c1 : ZMod 778663) ≠ 0 := by decide
theorem hpExp778663 : ¬ 778663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778693 : Nat.Prime 778693 := by norm_num
theorem hc1778693 : (K28Cubic.c1 : ZMod 778693) ≠ 0 := by decide
theorem hpExp778693 : ¬ 778693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778697 : Nat.Prime 778697 := by norm_num
theorem hc1778697 : (K28Cubic.c1 : ZMod 778697) ≠ 0 := by decide
theorem hpExp778697 : ¬ 778697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778709 : Nat.Prime 778709 := by norm_num
theorem hc1778709 : (K28Cubic.c1 : ZMod 778709) ≠ 0 := by decide
theorem hpExp778709 : ¬ 778709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778717 : Nat.Prime 778717 := by norm_num
theorem hc1778717 : (K28Cubic.c1 : ZMod 778717) ≠ 0 := by decide
theorem hpExp778717 : ¬ 778717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778733 : Nat.Prime 778733 := by norm_num
theorem hc1778733 : (K28Cubic.c1 : ZMod 778733) ≠ 0 := by decide
theorem hpExp778733 : ¬ 778733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778763 : Nat.Prime 778763 := by norm_num
theorem hc1778763 : (K28Cubic.c1 : ZMod 778763) ≠ 0 := by decide
theorem hpExp778763 : ¬ 778763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778769 : Nat.Prime 778769 := by norm_num
theorem hc1778769 : (K28Cubic.c1 : ZMod 778769) ≠ 0 := by decide
theorem hpExp778769 : ¬ 778769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778777 : Nat.Prime 778777 := by norm_num
theorem hc1778777 : (K28Cubic.c1 : ZMod 778777) ≠ 0 := by decide
theorem hpExp778777 : ¬ 778777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778793 : Nat.Prime 778793 := by norm_num
theorem hc1778793 : (K28Cubic.c1 : ZMod 778793) ≠ 0 := by decide
theorem hpExp778793 : ¬ 778793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778847 : Nat.Prime 778847 := by norm_num
theorem hc1778847 : (K28Cubic.c1 : ZMod 778847) ≠ 0 := by decide
theorem hpExp778847 : ¬ 778847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778871 : Nat.Prime 778871 := by norm_num
theorem hc1778871 : (K28Cubic.c1 : ZMod 778871) ≠ 0 := by decide
theorem hpExp778871 : ¬ 778871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778879 : Nat.Prime 778879 := by norm_num
theorem hc1778879 : (K28Cubic.c1 : ZMod 778879) ≠ 0 := by decide
theorem hpExp778879 : ¬ 778879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778907 : Nat.Prime 778907 := by norm_num
theorem hc1778907 : (K28Cubic.c1 : ZMod 778907) ≠ 0 := by decide
theorem hpExp778907 : ¬ 778907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778951 : Nat.Prime 778951 := by norm_num
theorem hc1778951 : (K28Cubic.c1 : ZMod 778951) ≠ 0 := by decide
theorem hpExp778951 : ¬ 778951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778963 : Nat.Prime 778963 := by norm_num
theorem hc1778963 : (K28Cubic.c1 : ZMod 778963) ≠ 0 := by decide
theorem hpExp778963 : ¬ 778963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp778979 : Nat.Prime 778979 := by norm_num
theorem hc1778979 : (K28Cubic.c1 : ZMod 778979) ≠ 0 := by decide
theorem hpExp778979 : ¬ 778979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 778979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779003 : Nat.Prime 779003 := by norm_num
theorem hc1779003 : (K28Cubic.c1 : ZMod 779003) ≠ 0 := by decide
theorem hpExp779003 : ¬ 779003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779021 : Nat.Prime 779021 := by norm_num
theorem hc1779021 : (K28Cubic.c1 : ZMod 779021) ≠ 0 := by decide
theorem hpExp779021 : ¬ 779021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779039 : Nat.Prime 779039 := by norm_num
theorem hc1779039 : (K28Cubic.c1 : ZMod 779039) ≠ 0 := by decide
theorem hpExp779039 : ¬ 779039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779063 : Nat.Prime 779063 := by norm_num
theorem hc1779063 : (K28Cubic.c1 : ZMod 779063) ≠ 0 := by decide
theorem hpExp779063 : ¬ 779063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779069 : Nat.Prime 779069 := by norm_num
theorem hc1779069 : (K28Cubic.c1 : ZMod 779069) ≠ 0 := by decide
theorem hpExp779069 : ¬ 779069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779101 : Nat.Prime 779101 := by norm_num
theorem hc1779101 : (K28Cubic.c1 : ZMod 779101) ≠ 0 := by decide
theorem hpExp779101 : ¬ 779101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779137 : Nat.Prime 779137 := by norm_num
theorem hc1779137 : (K28Cubic.c1 : ZMod 779137) ≠ 0 := by decide
theorem hpExp779137 : ¬ 779137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779189 : Nat.Prime 779189 := by norm_num
theorem hc1779189 : (K28Cubic.c1 : ZMod 779189) ≠ 0 := by decide
theorem hpExp779189 : ¬ 779189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779221 : Nat.Prime 779221 := by norm_num
theorem hc1779221 : (K28Cubic.c1 : ZMod 779221) ≠ 0 := by decide
theorem hpExp779221 : ¬ 779221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779239 : Nat.Prime 779239 := by norm_num
theorem hc1779239 : (K28Cubic.c1 : ZMod 779239) ≠ 0 := by decide
theorem hpExp779239 : ¬ 779239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779327 : Nat.Prime 779327 := by norm_num
theorem hc1779327 : (K28Cubic.c1 : ZMod 779327) ≠ 0 := by decide
theorem hpExp779327 : ¬ 779327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779329 : Nat.Prime 779329 := by norm_num
theorem hc1779329 : (K28Cubic.c1 : ZMod 779329) ≠ 0 := by decide
theorem hpExp779329 : ¬ 779329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779341 : Nat.Prime 779341 := by norm_num
theorem hc1779341 : (K28Cubic.c1 : ZMod 779341) ≠ 0 := by decide
theorem hpExp779341 : ¬ 779341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779347 : Nat.Prime 779347 := by norm_num
theorem hc1779347 : (K28Cubic.c1 : ZMod 779347) ≠ 0 := by decide
theorem hpExp779347 : ¬ 779347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779351 : Nat.Prime 779351 := by norm_num
theorem hc1779351 : (K28Cubic.c1 : ZMod 779351) ≠ 0 := by decide
theorem hpExp779351 : ¬ 779351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779377 : Nat.Prime 779377 := by norm_num
theorem hc1779377 : (K28Cubic.c1 : ZMod 779377) ≠ 0 := by decide
theorem hpExp779377 : ¬ 779377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779413 : Nat.Prime 779413 := by norm_num
theorem hc1779413 : (K28Cubic.c1 : ZMod 779413) ≠ 0 := by decide
theorem hpExp779413 : ¬ 779413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779477 : Nat.Prime 779477 := by norm_num
theorem hc1779477 : (K28Cubic.c1 : ZMod 779477) ≠ 0 := by decide
theorem hpExp779477 : ¬ 779477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779507 : Nat.Prime 779507 := by norm_num
theorem hc1779507 : (K28Cubic.c1 : ZMod 779507) ≠ 0 := by decide
theorem hpExp779507 : ¬ 779507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779521 : Nat.Prime 779521 := by norm_num
theorem hc1779521 : (K28Cubic.c1 : ZMod 779521) ≠ 0 := by decide
theorem hpExp779521 : ¬ 779521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779561 : Nat.Prime 779561 := by norm_num
theorem hc1779561 : (K28Cubic.c1 : ZMod 779561) ≠ 0 := by decide
theorem hpExp779561 : ¬ 779561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779563 : Nat.Prime 779563 := by norm_num
theorem hc1779563 : (K28Cubic.c1 : ZMod 779563) ≠ 0 := by decide
theorem hpExp779563 : ¬ 779563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779573 : Nat.Prime 779573 := by norm_num
theorem hc1779573 : (K28Cubic.c1 : ZMod 779573) ≠ 0 := by decide
theorem hpExp779573 : ¬ 779573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779579 : Nat.Prime 779579 := by norm_num
theorem hc1779579 : (K28Cubic.c1 : ZMod 779579) ≠ 0 := by decide
theorem hpExp779579 : ¬ 779579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block61952

/-- Raw-root certificates 61952 through 62207; original columns are stored explicitly. -/
def cert61952 : Fin 256 → RootCert := ![
  { original := ⟨61969, by norm_num⟩, p := 776233, hp := Block61952.hp776233, r := 326278, t := 345070, hrt := by decide, hc1 := Block61952.hc1776233, hpExp := Block61952.hpExp776233, ht := by decide },
  { original := ⟨61970, by norm_num⟩, p := 776233, hp := Block61952.hp776233, r := 359755, t := 331125, hrt := by decide, hc1 := Block61952.hc1776233, hpExp := Block61952.hpExp776233, ht := by decide },
  { original := ⟨61971, by norm_num⟩, p := 776233, hp := Block61952.hp776233, r := 384704, t := 100038, hrt := by decide, hc1 := Block61952.hc1776233, hpExp := Block61952.hpExp776233, ht := by decide },
  { original := ⟨61972, by norm_num⟩, p := 776249, hp := Block61952.hp776249, r := 527280, t := 639594, hrt := by decide, hc1 := Block61952.hc1776249, hpExp := Block61952.hpExp776249, ht := by decide },
  { original := ⟨61973, by norm_num⟩, p := 776257, hp := Block61952.hp776257, r := 659550, t := 528824, hrt := by decide, hc1 := Block61952.hc1776257, hpExp := Block61952.hpExp776257, ht := by decide },
  { original := ⟨61974, by norm_num⟩, p := 776287, hp := Block61952.hp776287, r := 192446, t := 359738, hrt := by decide, hc1 := Block61952.hc1776287, hpExp := Block61952.hpExp776287, ht := by decide },
  { original := ⟨61975, by norm_num⟩, p := 776327, hp := Block61952.hp776327, r := 342453, t := 270422, hrt := by decide, hc1 := Block61952.hc1776327, hpExp := Block61952.hpExp776327, ht := by decide },
  { original := ⟨61976, by norm_num⟩, p := 776357, hp := Block61952.hp776357, r := 688252, t := 288685, hrt := by decide, hc1 := Block61952.hc1776357, hpExp := Block61952.hpExp776357, ht := by decide },
  { original := ⟨61977, by norm_num⟩, p := 776389, hp := Block61952.hp776389, r := 592105, t := 593364, hrt := by decide, hc1 := Block61952.hc1776389, hpExp := Block61952.hpExp776389, ht := by decide },
  { original := ⟨61978, by norm_num⟩, p := 776429, hp := Block61952.hp776429, r := 769496, t := 340067, hrt := by decide, hc1 := Block61952.hc1776429, hpExp := Block61952.hpExp776429, ht := by decide },
  { original := ⟨61979, by norm_num⟩, p := 776449, hp := Block61952.hp776449, r := 69710, t := 739000, hrt := by decide, hc1 := Block61952.hc1776449, hpExp := Block61952.hpExp776449, ht := by decide },
  { original := ⟨61980, by norm_num⟩, p := 776449, hp := Block61952.hp776449, r := 558070, t := 249658, hrt := by decide, hc1 := Block61952.hc1776449, hpExp := Block61952.hpExp776449, ht := by decide },
  { original := ⟨61981, by norm_num⟩, p := 776449, hp := Block61952.hp776449, r := 634040, t := 564240, hrt := by decide, hc1 := Block61952.hc1776449, hpExp := Block61952.hpExp776449, ht := by decide },
  { original := ⟨61982, by norm_num⟩, p := 776467, hp := Block61952.hp776467, r := 51344, t := 14999, hrt := by decide, hc1 := Block61952.hc1776467, hpExp := Block61952.hpExp776467, ht := by decide },
  { original := ⟨61983, by norm_num⟩, p := 776467, hp := Block61952.hp776467, r := 80340, t := 94230, hrt := by decide, hc1 := Block61952.hc1776467, hpExp := Block61952.hpExp776467, ht := by decide },
  { original := ⟨61984, by norm_num⟩, p := 776467, hp := Block61952.hp776467, r := 262132, t := 667238, hrt := by decide, hc1 := Block61952.hc1776467, hpExp := Block61952.hpExp776467, ht := by decide },
  { original := ⟨61985, by norm_num⟩, p := 776471, hp := Block61952.hp776471, r := 111422, t := 624162, hrt := by decide, hc1 := Block61952.hc1776471, hpExp := Block61952.hpExp776471, ht := by decide },
  { original := ⟨61986, by norm_num⟩, p := 776483, hp := Block61952.hp776483, r := 74335, t := 212574, hrt := by decide, hc1 := Block61952.hc1776483, hpExp := Block61952.hpExp776483, ht := by decide },
  { original := ⟨61987, by norm_num⟩, p := 776497, hp := Block61952.hp776497, r := 653743, t := 86613, hrt := by decide, hc1 := Block61952.hc1776497, hpExp := Block61952.hpExp776497, ht := by decide },
  { original := ⟨61988, by norm_num⟩, p := 776513, hp := Block61952.hp776513, r := 182322, t := 458893, hrt := by decide, hc1 := Block61952.hc1776513, hpExp := Block61952.hpExp776513, ht := by decide },
  { original := ⟨61989, by norm_num⟩, p := 776513, hp := Block61952.hp776513, r := 337737, t := 728550, hrt := by decide, hc1 := Block61952.hc1776513, hpExp := Block61952.hpExp776513, ht := by decide },
  { original := ⟨61990, by norm_num⟩, p := 776513, hp := Block61952.hp776513, r := 540829, t := 365583, hrt := by decide, hc1 := Block61952.hc1776513, hpExp := Block61952.hpExp776513, ht := by decide },
  { original := ⟨61991, by norm_num⟩, p := 776521, hp := Block61952.hp776521, r := 110593, t := 728701, hrt := by decide, hc1 := Block61952.hc1776521, hpExp := Block61952.hpExp776521, ht := by decide },
  { original := ⟨61992, by norm_num⟩, p := 776521, hp := Block61952.hp776521, r := 403549, t := 91394, hrt := by decide, hc1 := Block61952.hc1776521, hpExp := Block61952.hpExp776521, ht := by decide },
  { original := ⟨61993, by norm_num⟩, p := 776521, hp := Block61952.hp776521, r := 683007, t := 732947, hrt := by decide, hc1 := Block61952.hc1776521, hpExp := Block61952.hpExp776521, ht := by decide },
  { original := ⟨61994, by norm_num⟩, p := 776551, hp := Block61952.hp776551, r := 96975, t := 610080, hrt := by decide, hc1 := Block61952.hc1776551, hpExp := Block61952.hpExp776551, ht := by decide },
  { original := ⟨61995, by norm_num⟩, p := 776561, hp := Block61952.hp776561, r := 183461, t := 370465, hrt := by decide, hc1 := Block61952.hc1776561, hpExp := Block61952.hpExp776561, ht := by decide },
  { original := ⟨61996, by norm_num⟩, p := 776563, hp := Block61952.hp776563, r := 484178, t := 361025, hrt := by decide, hc1 := Block61952.hc1776563, hpExp := Block61952.hpExp776563, ht := by decide },
  { original := ⟨61997, by norm_num⟩, p := 776627, hp := Block61952.hp776627, r := 300440, t := 305549, hrt := by decide, hc1 := Block61952.hc1776627, hpExp := Block61952.hpExp776627, ht := by decide },
  { original := ⟨61998, by norm_num⟩, p := 776683, hp := Block61952.hp776683, r := 500174, t := 341526, hrt := by decide, hc1 := Block61952.hc1776683, hpExp := Block61952.hpExp776683, ht := by decide },
  { original := ⟨61999, by norm_num⟩, p := 776693, hp := Block61952.hp776693, r := 50165, t := 452763, hrt := by decide, hc1 := Block61952.hc1776693, hpExp := Block61952.hpExp776693, ht := by decide },
  { original := ⟨62000, by norm_num⟩, p := 776693, hp := Block61952.hp776693, r := 272945, t := 513502, hrt := by decide, hc1 := Block61952.hc1776693, hpExp := Block61952.hpExp776693, ht := by decide },
  { original := ⟨62001, by norm_num⟩, p := 776693, hp := Block61952.hp776693, r := 423737, t := 587121, hrt := by decide, hc1 := Block61952.hc1776693, hpExp := Block61952.hpExp776693, ht := by decide },
  { original := ⟨62002, by norm_num⟩, p := 776719, hp := Block61952.hp776719, r := 527033, t := 756286, hrt := by decide, hc1 := Block61952.hc1776719, hpExp := Block61952.hpExp776719, ht := by decide },
  { original := ⟨62003, by norm_num⟩, p := 776753, hp := Block61952.hp776753, r := 655208, t := 369453, hrt := by decide, hc1 := Block61952.hc1776753, hpExp := Block61952.hpExp776753, ht := by decide },
  { original := ⟨62004, by norm_num⟩, p := 776759, hp := Block61952.hp776759, r := 141223, t := 275695, hrt := by decide, hc1 := Block61952.hc1776759, hpExp := Block61952.hpExp776759, ht := by decide },
  { original := ⟨62005, by norm_num⟩, p := 776759, hp := Block61952.hp776759, r := 173351, t := 139190, hrt := by decide, hc1 := Block61952.hc1776759, hpExp := Block61952.hpExp776759, ht := by decide },
  { original := ⟨62006, by norm_num⟩, p := 776759, hp := Block61952.hp776759, r := 668936, t := 361874, hrt := by decide, hc1 := Block61952.hc1776759, hpExp := Block61952.hpExp776759, ht := by decide },
  { original := ⟨62007, by norm_num⟩, p := 776813, hp := Block61952.hp776813, r := 407255, t := 689023, hrt := by decide, hc1 := Block61952.hc1776813, hpExp := Block61952.hpExp776813, ht := by decide },
  { original := ⟨62008, by norm_num⟩, p := 776819, hp := Block61952.hp776819, r := 496485, t := 350794, hrt := by decide, hc1 := Block61952.hc1776819, hpExp := Block61952.hpExp776819, ht := by decide },
  { original := ⟨62009, by norm_num⟩, p := 776851, hp := Block61952.hp776851, r := 123877, t := 73210, hrt := by decide, hc1 := Block61952.hc1776851, hpExp := Block61952.hpExp776851, ht := by decide },
  { original := ⟨62010, by norm_num⟩, p := 776851, hp := Block61952.hp776851, r := 323619, t := 224724, hrt := by decide, hc1 := Block61952.hc1776851, hpExp := Block61952.hpExp776851, ht := by decide },
  { original := ⟨62011, by norm_num⟩, p := 776851, hp := Block61952.hp776851, r := 580943, t := 478917, hrt := by decide, hc1 := Block61952.hc1776851, hpExp := Block61952.hpExp776851, ht := by decide },
  { original := ⟨62012, by norm_num⟩, p := 776861, hp := Block61952.hp776861, r := 515623, t := 479678, hrt := by decide, hc1 := Block61952.hc1776861, hpExp := Block61952.hpExp776861, ht := by decide },
  { original := ⟨62013, by norm_num⟩, p := 776869, hp := Block61952.hp776869, r := 145299, t := 764609, hrt := by decide, hc1 := Block61952.hc1776869, hpExp := Block61952.hpExp776869, ht := by decide },
  { original := ⟨62014, by norm_num⟩, p := 776869, hp := Block61952.hp776869, r := 277702, t := 207544, hrt := by decide, hc1 := Block61952.hc1776869, hpExp := Block61952.hpExp776869, ht := by decide },
  { original := ⟨62015, by norm_num⟩, p := 776869, hp := Block61952.hp776869, r := 531701, t := 581585, hrt := by decide, hc1 := Block61952.hc1776869, hpExp := Block61952.hpExp776869, ht := by decide },
  { original := ⟨62016, by norm_num⟩, p := 776879, hp := Block61952.hp776879, r := 702537, t := 648795, hrt := by decide, hc1 := Block61952.hc1776879, hpExp := Block61952.hpExp776879, ht := by decide },
  { original := ⟨62017, by norm_num⟩, p := 776887, hp := Block61952.hp776887, r := 65211, t := 511634, hrt := by decide, hc1 := Block61952.hc1776887, hpExp := Block61952.hpExp776887, ht := by decide },
  { original := ⟨62018, by norm_num⟩, p := 776899, hp := Block61952.hp776899, r := 455208, t := 284690, hrt := by decide, hc1 := Block61952.hc1776899, hpExp := Block61952.hpExp776899, ht := by decide },
  { original := ⟨62019, by norm_num⟩, p := 776921, hp := Block61952.hp776921, r := 497454, t := 416018, hrt := by decide, hc1 := Block61952.hc1776921, hpExp := Block61952.hpExp776921, ht := by decide },
  { original := ⟨62020, by norm_num⟩, p := 776947, hp := Block61952.hp776947, r := 686388, t := 775423, hrt := by decide, hc1 := Block61952.hc1776947, hpExp := Block61952.hpExp776947, ht := by decide },
  { original := ⟨62021, by norm_num⟩, p := 776969, hp := Block61952.hp776969, r := 470185, t := 285979, hrt := by decide, hc1 := Block61952.hc1776969, hpExp := Block61952.hpExp776969, ht := by decide },
  { original := ⟨62022, by norm_num⟩, p := 776969, hp := Block61952.hp776969, r := 507450, t := 313830, hrt := by decide, hc1 := Block61952.hc1776969, hpExp := Block61952.hpExp776969, ht := by decide },
  { original := ⟨62023, by norm_num⟩, p := 776969, hp := Block61952.hp776969, r := 715314, t := 177160, hrt := by decide, hc1 := Block61952.hc1776969, hpExp := Block61952.hpExp776969, ht := by decide },
  { original := ⟨62024, by norm_num⟩, p := 776977, hp := Block61952.hp776977, r := 199850, t := 369109, hrt := by decide, hc1 := Block61952.hc1776977, hpExp := Block61952.hpExp776977, ht := by decide },
  { original := ⟨62025, by norm_num⟩, p := 776977, hp := Block61952.hp776977, r := 447736, t := 105407, hrt := by decide, hc1 := Block61952.hc1776977, hpExp := Block61952.hpExp776977, ht := by decide },
  { original := ⟨62026, by norm_num⟩, p := 776977, hp := Block61952.hp776977, r := 613714, t := 302461, hrt := by decide, hc1 := Block61952.hc1776977, hpExp := Block61952.hpExp776977, ht := by decide },
  { original := ⟨62027, by norm_num⟩, p := 776983, hp := Block61952.hp776983, r := 202682, t := 560904, hrt := by decide, hc1 := Block61952.hc1776983, hpExp := Block61952.hpExp776983, ht := by decide },
  { original := ⟨62028, by norm_num⟩, p := 777011, hp := Block61952.hp777011, r := 708355, t := 580734, hrt := by decide, hc1 := Block61952.hc1777011, hpExp := Block61952.hpExp777011, ht := by decide },
  { original := ⟨62029, by norm_num⟩, p := 777031, hp := Block61952.hp777031, r := 501419, t := 419045, hrt := by decide, hc1 := Block61952.hc1777031, hpExp := Block61952.hpExp777031, ht := by decide },
  { original := ⟨62030, by norm_num⟩, p := 777071, hp := Block61952.hp777071, r := 158644, t := 381258, hrt := by decide, hc1 := Block61952.hc1777071, hpExp := Block61952.hpExp777071, ht := by decide },
  { original := ⟨62031, by norm_num⟩, p := 777097, hp := Block61952.hp777097, r := 281634, t := 64205, hrt := by decide, hc1 := Block61952.hc1777097, hpExp := Block61952.hpExp777097, ht := by decide },
  { original := ⟨62032, by norm_num⟩, p := 777103, hp := Block61952.hp777103, r := 712140, t := 478256, hrt := by decide, hc1 := Block61952.hc1777103, hpExp := Block61952.hpExp777103, ht := by decide },
  { original := ⟨62033, by norm_num⟩, p := 777137, hp := Block61952.hp777137, r := 47792, t := 178295, hrt := by decide, hc1 := Block61952.hc1777137, hpExp := Block61952.hpExp777137, ht := by decide },
  { original := ⟨62034, by norm_num⟩, p := 777137, hp := Block61952.hp777137, r := 305182, t := 571889, hrt := by decide, hc1 := Block61952.hc1777137, hpExp := Block61952.hpExp777137, ht := by decide },
  { original := ⟨62035, by norm_num⟩, p := 777137, hp := Block61952.hp777137, r := 647032, t := 26953, hrt := by decide, hc1 := Block61952.hc1777137, hpExp := Block61952.hpExp777137, ht := by decide },
  { original := ⟨62036, by norm_num⟩, p := 777143, hp := Block61952.hp777143, r := 173790, t := 273218, hrt := by decide, hc1 := Block61952.hc1777143, hpExp := Block61952.hpExp777143, ht := by decide },
  { original := ⟨62037, by norm_num⟩, p := 777143, hp := Block61952.hp777143, r := 551122, t := 433370, hrt := by decide, hc1 := Block61952.hc1777143, hpExp := Block61952.hpExp777143, ht := by decide },
  { original := ⟨62038, by norm_num⟩, p := 777143, hp := Block61952.hp777143, r := 730451, t := 70555, hrt := by decide, hc1 := Block61952.hc1777143, hpExp := Block61952.hpExp777143, ht := by decide },
  { original := ⟨62039, by norm_num⟩, p := 777167, hp := Block61952.hp777167, r := 9969, t := 485202, hrt := by decide, hc1 := Block61952.hc1777167, hpExp := Block61952.hpExp777167, ht := by decide },
  { original := ⟨62040, by norm_num⟩, p := 777173, hp := Block61952.hp777173, r := 740421, t := 37672, hrt := by decide, hc1 := Block61952.hc1777173, hpExp := Block61952.hpExp777173, ht := by decide },
  { original := ⟨62041, by norm_num⟩, p := 777181, hp := Block61952.hp777181, r := 169067, t := 693685, hrt := by decide, hc1 := Block61952.hc1777181, hpExp := Block61952.hpExp777181, ht := by decide },
  { original := ⟨62042, by norm_num⟩, p := 777187, hp := Block61952.hp777187, r := 78350, t := 137661, hrt := by decide, hc1 := Block61952.hc1777187, hpExp := Block61952.hpExp777187, ht := by decide },
  { original := ⟨62043, by norm_num⟩, p := 777187, hp := Block61952.hp777187, r := 206571, t := 163866, hrt := by decide, hc1 := Block61952.hc1777187, hpExp := Block61952.hpExp777187, ht := by decide },
  { original := ⟨62044, by norm_num⟩, p := 777187, hp := Block61952.hp777187, r := 241213, t := 475660, hrt := by decide, hc1 := Block61952.hc1777187, hpExp := Block61952.hpExp777187, ht := by decide },
  { original := ⟨62045, by norm_num⟩, p := 777191, hp := Block61952.hp777191, r := 214997, t := 754333, hrt := by decide, hc1 := Block61952.hc1777191, hpExp := Block61952.hpExp777191, ht := by decide },
  { original := ⟨62046, by norm_num⟩, p := 777191, hp := Block61952.hp777191, r := 364392, t := 182108, hrt := by decide, hc1 := Block61952.hc1777191, hpExp := Block61952.hpExp777191, ht := by decide },
  { original := ⟨62047, by norm_num⟩, p := 777191, hp := Block61952.hp777191, r := 748057, t := 617941, hrt := by decide, hc1 := Block61952.hc1777191, hpExp := Block61952.hpExp777191, ht := by decide },
  { original := ⟨62048, by norm_num⟩, p := 777199, hp := Block61952.hp777199, r := 698324, t := 514687, hrt := by decide, hc1 := Block61952.hc1777199, hpExp := Block61952.hpExp777199, ht := by decide },
  { original := ⟨62049, by norm_num⟩, p := 777221, hp := Block61952.hp777221, r := 472703, t := 518273, hrt := by decide, hc1 := Block61952.hc1777221, hpExp := Block61952.hpExp777221, ht := by decide },
  { original := ⟨62050, by norm_num⟩, p := 777247, hp := Block61952.hp777247, r := 569336, t := 17920, hrt := by decide, hc1 := Block61952.hc1777247, hpExp := Block61952.hpExp777247, ht := by decide },
  { original := ⟨62051, by norm_num⟩, p := 777269, hp := Block61952.hp777269, r := 180215, t := 571106, hrt := by decide, hc1 := Block61952.hc1777269, hpExp := Block61952.hpExp777269, ht := by decide },
  { original := ⟨62052, by norm_num⟩, p := 777269, hp := Block61952.hp777269, r := 328664, t := 567959, hrt := by decide, hc1 := Block61952.hc1777269, hpExp := Block61952.hpExp777269, ht := by decide },
  { original := ⟨62053, by norm_num⟩, p := 777269, hp := Block61952.hp777269, r := 630726, t := 415473, hrt := by decide, hc1 := Block61952.hc1777269, hpExp := Block61952.hpExp777269, ht := by decide },
  { original := ⟨62054, by norm_num⟩, p := 777277, hp := Block61952.hp777277, r := 624013, t := 50707, hrt := by decide, hc1 := Block61952.hc1777277, hpExp := Block61952.hpExp777277, ht := by decide },
  { original := ⟨62055, by norm_num⟩, p := 777317, hp := Block61952.hp777317, r := 151646, t := 616053, hrt := by decide, hc1 := Block61952.hc1777317, hpExp := Block61952.hpExp777317, ht := by decide },
  { original := ⟨62056, by norm_num⟩, p := 777349, hp := Block61952.hp777349, r := 764358, t := 223632, hrt := by decide, hc1 := Block61952.hc1777349, hpExp := Block61952.hpExp777349, ht := by decide },
  { original := ⟨62057, by norm_num⟩, p := 777373, hp := Block61952.hp777373, r := 620934, t := 467108, hrt := by decide, hc1 := Block61952.hc1777373, hpExp := Block61952.hpExp777373, ht := by decide },
  { original := ⟨62058, by norm_num⟩, p := 777383, hp := Block61952.hp777383, r := 75968, t := 192593, hrt := by decide, hc1 := Block61952.hc1777383, hpExp := Block61952.hpExp777383, ht := by decide },
  { original := ⟨62059, by norm_num⟩, p := 777389, hp := Block61952.hp777389, r := 51117, t := 51135, hrt := by decide, hc1 := Block61952.hc1777389, hpExp := Block61952.hpExp777389, ht := by decide },
  { original := ⟨62060, by norm_num⟩, p := 777389, hp := Block61952.hp777389, r := 53802, t := 73503, hrt := by decide, hc1 := Block61952.hc1777389, hpExp := Block61952.hpExp777389, ht := by decide },
  { original := ⟨62061, by norm_num⟩, p := 777389, hp := Block61952.hp777389, r := 211749, t := 652751, hrt := by decide, hc1 := Block61952.hc1777389, hpExp := Block61952.hpExp777389, ht := by decide },
  { original := ⟨62062, by norm_num⟩, p := 777391, hp := Block61952.hp777391, r := 173951, t := 696993, hrt := by decide, hc1 := Block61952.hc1777391, hpExp := Block61952.hpExp777391, ht := by decide },
  { original := ⟨62063, by norm_num⟩, p := 777391, hp := Block61952.hp777391, r := 532182, t := 484377, hrt := by decide, hc1 := Block61952.hc1777391, hpExp := Block61952.hpExp777391, ht := by decide },
  { original := ⟨62064, by norm_num⟩, p := 777391, hp := Block61952.hp777391, r := 723484, t := 373412, hrt := by decide, hc1 := Block61952.hc1777391, hpExp := Block61952.hpExp777391, ht := by decide },
  { original := ⟨62065, by norm_num⟩, p := 777419, hp := Block61952.hp777419, r := 53659, t := 593324, hrt := by decide, hc1 := Block61952.hc1777419, hpExp := Block61952.hpExp777419, ht := by decide },
  { original := ⟨62066, by norm_num⟩, p := 777421, hp := Block61952.hp777421, r := 310307, t := 430230, hrt := by decide, hc1 := Block61952.hc1777421, hpExp := Block61952.hpExp777421, ht := by decide },
  { original := ⟨62067, by norm_num⟩, p := 777421, hp := Block61952.hp777421, r := 664853, t := 632200, hrt := by decide, hc1 := Block61952.hc1777421, hpExp := Block61952.hpExp777421, ht := by decide },
  { original := ⟨62068, by norm_num⟩, p := 777421, hp := Block61952.hp777421, r := 728546, t := 492412, hrt := by decide, hc1 := Block61952.hc1777421, hpExp := Block61952.hpExp777421, ht := by decide },
  { original := ⟨62069, by norm_num⟩, p := 777431, hp := Block61952.hp777431, r := 399525, t := 36108, hrt := by decide, hc1 := Block61952.hc1777431, hpExp := Block61952.hpExp777431, ht := by decide },
  { original := ⟨62070, by norm_num⟩, p := 777431, hp := Block61952.hp777431, r := 685421, t := 612755, hrt := by decide, hc1 := Block61952.hc1777431, hpExp := Block61952.hpExp777431, ht := by decide },
  { original := ⟨62071, by norm_num⟩, p := 777431, hp := Block61952.hp777431, r := 721729, t := 128568, hrt := by decide, hc1 := Block61952.hc1777431, hpExp := Block61952.hpExp777431, ht := by decide },
  { original := ⟨62072, by norm_num⟩, p := 777433, hp := Block61952.hp777433, r := 536264, t := 464905, hrt := by decide, hc1 := Block61952.hc1777433, hpExp := Block61952.hpExp777433, ht := by decide },
  { original := ⟨62073, by norm_num⟩, p := 777437, hp := Block61952.hp777437, r := 292413, t := 308841, hrt := by decide, hc1 := Block61952.hc1777437, hpExp := Block61952.hpExp777437, ht := by decide },
  { original := ⟨62074, by norm_num⟩, p := 777451, hp := Block61952.hp777451, r := 3774, t := 339166, hrt := by decide, hc1 := Block61952.hc1777451, hpExp := Block61952.hpExp777451, ht := by decide },
  { original := ⟨62075, by norm_num⟩, p := 777551, hp := Block61952.hp777551, r := 403033, t := 130764, hrt := by decide, hc1 := Block61952.hc1777551, hpExp := Block61952.hpExp777551, ht := by decide },
  { original := ⟨62076, by norm_num⟩, p := 777571, hp := Block61952.hp777571, r := 358409, t := 458468, hrt := by decide, hc1 := Block61952.hc1777571, hpExp := Block61952.hpExp777571, ht := by decide },
  { original := ⟨62077, by norm_num⟩, p := 777589, hp := Block61952.hp777589, r := 372258, t := 460513, hrt := by decide, hc1 := Block61952.hc1777589, hpExp := Block61952.hpExp777589, ht := by decide },
  { original := ⟨62078, by norm_num⟩, p := 777617, hp := Block61952.hp777617, r := 736047, t := 291631, hrt := by decide, hc1 := Block61952.hc1777617, hpExp := Block61952.hpExp777617, ht := by decide },
  { original := ⟨62079, by norm_num⟩, p := 777619, hp := Block61952.hp777619, r := 674159, t := 398772, hrt := by decide, hc1 := Block61952.hc1777619, hpExp := Block61952.hpExp777619, ht := by decide },
  { original := ⟨62080, by norm_num⟩, p := 777641, hp := Block61952.hp777641, r := 71618, t := 199968, hrt := by decide, hc1 := Block61952.hc1777641, hpExp := Block61952.hpExp777641, ht := by decide },
  { original := ⟨62081, by norm_num⟩, p := 777641, hp := Block61952.hp777641, r := 503456, t := 95938, hrt := by decide, hc1 := Block61952.hc1777641, hpExp := Block61952.hpExp777641, ht := by decide },
  { original := ⟨62082, by norm_num⟩, p := 777641, hp := Block61952.hp777641, r := 555528, t := 481735, hrt := by decide, hc1 := Block61952.hc1777641, hpExp := Block61952.hpExp777641, ht := by decide },
  { original := ⟨62083, by norm_num⟩, p := 777671, hp := Block61952.hp777671, r := 603153, t := 117120, hrt := by decide, hc1 := Block61952.hc1777671, hpExp := Block61952.hpExp777671, ht := by decide },
  { original := ⟨62084, by norm_num⟩, p := 777677, hp := Block61952.hp777677, r := 593571, t := 225721, hrt := by decide, hc1 := Block61952.hc1777677, hpExp := Block61952.hpExp777677, ht := by decide },
  { original := ⟨62085, by norm_num⟩, p := 777683, hp := Block61952.hp777683, r := 6786, t := 731984, hrt := by decide, hc1 := Block61952.hc1777683, hpExp := Block61952.hpExp777683, ht := by decide },
  { original := ⟨62086, by norm_num⟩, p := 777683, hp := Block61952.hp777683, r := 138533, t := 84050, hrt := by decide, hc1 := Block61952.hc1777683, hpExp := Block61952.hpExp777683, ht := by decide },
  { original := ⟨62087, by norm_num⟩, p := 777683, hp := Block61952.hp777683, r := 668375, t := 739332, hrt := by decide, hc1 := Block61952.hc1777683, hpExp := Block61952.hpExp777683, ht := by decide },
  { original := ⟨62088, by norm_num⟩, p := 777737, hp := Block61952.hp777737, r := 402365, t := 416096, hrt := by decide, hc1 := Block61952.hc1777737, hpExp := Block61952.hpExp777737, ht := by decide },
  { original := ⟨62089, by norm_num⟩, p := 777737, hp := Block61952.hp777737, r := 617535, t := 52727, hrt := by decide, hc1 := Block61952.hc1777737, hpExp := Block61952.hpExp777737, ht := by decide },
  { original := ⟨62090, by norm_num⟩, p := 777737, hp := Block61952.hp777737, r := 760645, t := 308914, hrt := by decide, hc1 := Block61952.hc1777737, hpExp := Block61952.hpExp777737, ht := by decide },
  { original := ⟨62091, by norm_num⟩, p := 777743, hp := Block61952.hp777743, r := 163689, t := 599794, hrt := by decide, hc1 := Block61952.hc1777743, hpExp := Block61952.hpExp777743, ht := by decide },
  { original := ⟨62092, by norm_num⟩, p := 777743, hp := Block61952.hp777743, r := 423005, t := 416835, hrt := by decide, hc1 := Block61952.hc1777743, hpExp := Block61952.hpExp777743, ht := by decide },
  { original := ⟨62093, by norm_num⟩, p := 777743, hp := Block61952.hp777743, r := 450042, t := 538857, hrt := by decide, hc1 := Block61952.hc1777743, hpExp := Block61952.hpExp777743, ht := by decide },
  { original := ⟨62094, by norm_num⟩, p := 777761, hp := Block61952.hp777761, r := 695991, t := 175460, hrt := by decide, hc1 := Block61952.hc1777761, hpExp := Block61952.hpExp777761, ht := by decide },
  { original := ⟨62095, by norm_num⟩, p := 777781, hp := Block61952.hp777781, r := 69794, t := 16864, hrt := by decide, hc1 := Block61952.hc1777781, hpExp := Block61952.hpExp777781, ht := by decide },
  { original := ⟨62096, by norm_num⟩, p := 777787, hp := Block61952.hp777787, r := 555514, t := 189888, hrt := by decide, hc1 := Block61952.hc1777787, hpExp := Block61952.hpExp777787, ht := by decide },
  { original := ⟨62097, by norm_num⟩, p := 777817, hp := Block61952.hp777817, r := 255353, t := 630814, hrt := by decide, hc1 := Block61952.hc1777817, hpExp := Block61952.hpExp777817, ht := by decide },
  { original := ⟨62098, by norm_num⟩, p := 777817, hp := Block61952.hp777817, r := 430264, t := 254226, hrt := by decide, hc1 := Block61952.hc1777817, hpExp := Block61952.hpExp777817, ht := by decide },
  { original := ⟨62099, by norm_num⟩, p := 777817, hp := Block61952.hp777817, r := 700938, t := 670594, hrt := by decide, hc1 := Block61952.hc1777817, hpExp := Block61952.hpExp777817, ht := by decide },
  { original := ⟨62100, by norm_num⟩, p := 777839, hp := Block61952.hp777839, r := 681166, t := 754330, hrt := by decide, hc1 := Block61952.hc1777839, hpExp := Block61952.hpExp777839, ht := by decide },
  { original := ⟨62101, by norm_num⟩, p := 777857, hp := Block61952.hp777857, r := 99641, t := 180822, hrt := by decide, hc1 := Block61952.hc1777857, hpExp := Block61952.hpExp777857, ht := by decide },
  { original := ⟨62102, by norm_num⟩, p := 777857, hp := Block61952.hp777857, r := 141432, t := 521290, hrt := by decide, hc1 := Block61952.hc1777857, hpExp := Block61952.hpExp777857, ht := by decide },
  { original := ⟨62103, by norm_num⟩, p := 777857, hp := Block61952.hp777857, r := 299791, t := 75745, hrt := by decide, hc1 := Block61952.hc1777857, hpExp := Block61952.hpExp777857, ht := by decide },
  { original := ⟨62104, by norm_num⟩, p := 777859, hp := Block61952.hp777859, r := 65179, t := 561939, hrt := by decide, hc1 := Block61952.hc1777859, hpExp := Block61952.hpExp777859, ht := by decide },
  { original := ⟨62105, by norm_num⟩, p := 777863, hp := Block61952.hp777863, r := 460689, t := 522019, hrt := by decide, hc1 := Block61952.hc1777863, hpExp := Block61952.hpExp777863, ht := by decide },
  { original := ⟨62106, by norm_num⟩, p := 777911, hp := Block61952.hp777911, r := 144624, t := 197148, hrt := by decide, hc1 := Block61952.hc1777911, hpExp := Block61952.hpExp777911, ht := by decide },
  { original := ⟨62107, by norm_num⟩, p := 777911, hp := Block61952.hp777911, r := 435565, t := 149801, hrt := by decide, hc1 := Block61952.hc1777911, hpExp := Block61952.hpExp777911, ht := by decide },
  { original := ⟨62108, by norm_num⟩, p := 777911, hp := Block61952.hp777911, r := 654149, t := 430962, hrt := by decide, hc1 := Block61952.hc1777911, hpExp := Block61952.hpExp777911, ht := by decide },
  { original := ⟨62109, by norm_num⟩, p := 777919, hp := Block61952.hp777919, r := 497381, t := 650034, hrt := by decide, hc1 := Block61952.hc1777919, hpExp := Block61952.hpExp777919, ht := by decide },
  { original := ⟨62110, by norm_num⟩, p := 777979, hp := Block61952.hp777979, r := 363519, t := 538408, hrt := by decide, hc1 := Block61952.hc1777979, hpExp := Block61952.hpExp777979, ht := by decide },
  { original := ⟨62111, by norm_num⟩, p := 777979, hp := Block61952.hp777979, r := 464942, t := 477448, hrt := by decide, hc1 := Block61952.hc1777979, hpExp := Block61952.hpExp777979, ht := by decide },
  { original := ⟨62112, by norm_num⟩, p := 777979, hp := Block61952.hp777979, r := 616428, t := 540102, hrt := by decide, hc1 := Block61952.hc1777979, hpExp := Block61952.hpExp777979, ht := by decide },
  { original := ⟨62113, by norm_num⟩, p := 777989, hp := Block61952.hp777989, r := 372215, t := 499020, hrt := by decide, hc1 := Block61952.hc1777989, hpExp := Block61952.hpExp777989, ht := by decide },
  { original := ⟨62114, by norm_num⟩, p := 777989, hp := Block61952.hp777989, r := 384648, t := 251638, hrt := by decide, hc1 := Block61952.hc1777989, hpExp := Block61952.hpExp777989, ht := by decide },
  { original := ⟨62115, by norm_num⟩, p := 777989, hp := Block61952.hp777989, r := 497171, t := 27331, hrt := by decide, hc1 := Block61952.hc1777989, hpExp := Block61952.hpExp777989, ht := by decide },
  { original := ⟨62116, by norm_num⟩, p := 778013, hp := Block61952.hp778013, r := 79958, t := 514969, hrt := by decide, hc1 := Block61952.hc1778013, hpExp := Block61952.hpExp778013, ht := by decide },
  { original := ⟨62117, by norm_num⟩, p := 778027, hp := Block61952.hp778027, r := 383438, t := 675943, hrt := by decide, hc1 := Block61952.hc1778027, hpExp := Block61952.hpExp778027, ht := by decide },
  { original := ⟨62118, by norm_num⟩, p := 778049, hp := Block61952.hp778049, r := 207434, t := 267064, hrt := by decide, hc1 := Block61952.hc1778049, hpExp := Block61952.hpExp778049, ht := by decide },
  { original := ⟨62119, by norm_num⟩, p := 778049, hp := Block61952.hp778049, r := 235957, t := 189057, hrt := by decide, hc1 := Block61952.hc1778049, hpExp := Block61952.hpExp778049, ht := by decide },
  { original := ⟨62120, by norm_num⟩, p := 778049, hp := Block61952.hp778049, r := 362987, t := 321928, hrt := by decide, hc1 := Block61952.hc1778049, hpExp := Block61952.hpExp778049, ht := by decide },
  { original := ⟨62121, by norm_num⟩, p := 778051, hp := Block61952.hp778051, r := 239495, t := 6099, hrt := by decide, hc1 := Block61952.hc1778051, hpExp := Block61952.hpExp778051, ht := by decide },
  { original := ⟨62122, by norm_num⟩, p := 778061, hp := Block61952.hp778061, r := 31652, t := 683065, hrt := by decide, hc1 := Block61952.hc1778061, hpExp := Block61952.hpExp778061, ht := by decide },
  { original := ⟨62123, by norm_num⟩, p := 778079, hp := Block61952.hp778079, r := 694242, t := 560466, hrt := by decide, hc1 := Block61952.hc1778079, hpExp := Block61952.hpExp778079, ht := by decide },
  { original := ⟨62124, by norm_num⟩, p := 778081, hp := Block61952.hp778081, r := 573161, t := 7616, hrt := by decide, hc1 := Block61952.hc1778081, hpExp := Block61952.hpExp778081, ht := by decide },
  { original := ⟨62125, by norm_num⟩, p := 778091, hp := Block61952.hp778091, r := 257255, t := 173849, hrt := by decide, hc1 := Block61952.hc1778091, hpExp := Block61952.hpExp778091, ht := by decide },
  { original := ⟨62126, by norm_num⟩, p := 778109, hp := Block61952.hp778109, r := 138651, t := 301016, hrt := by decide, hc1 := Block61952.hc1778109, hpExp := Block61952.hpExp778109, ht := by decide },
  { original := ⟨62127, by norm_num⟩, p := 778153, hp := Block61952.hp778153, r := 708034, t := 757325, hrt := by decide, hc1 := Block61952.hc1778153, hpExp := Block61952.hpExp778153, ht := by decide },
  { original := ⟨62128, by norm_num⟩, p := 778187, hp := Block61952.hp778187, r := 555266, t := 204871, hrt := by decide, hc1 := Block61952.hc1778187, hpExp := Block61952.hpExp778187, ht := by decide },
  { original := ⟨62129, by norm_num⟩, p := 778201, hp := Block61952.hp778201, r := 40258, t := 21986, hrt := by decide, hc1 := Block61952.hc1778201, hpExp := Block61952.hpExp778201, ht := by decide },
  { original := ⟨62130, by norm_num⟩, p := 778201, hp := Block61952.hp778201, r := 148392, t := 33090, hrt := by decide, hc1 := Block61952.hc1778201, hpExp := Block61952.hpExp778201, ht := by decide },
  { original := ⟨62131, by norm_num⟩, p := 778201, hp := Block61952.hp778201, r := 613252, t := 723125, hrt := by decide, hc1 := Block61952.hc1778201, hpExp := Block61952.hpExp778201, ht := by decide },
  { original := ⟨62132, by norm_num⟩, p := 778237, hp := Block61952.hp778237, r := 273981, t := 693822, hrt := by decide, hc1 := Block61952.hc1778237, hpExp := Block61952.hpExp778237, ht := by decide },
  { original := ⟨62133, by norm_num⟩, p := 778247, hp := Block61952.hp778247, r := 428006, t := 488220, hrt := by decide, hc1 := Block61952.hc1778247, hpExp := Block61952.hpExp778247, ht := by decide },
  { original := ⟨62134, by norm_num⟩, p := 778313, hp := Block61952.hp778313, r := 397336, t := 642322, hrt := by decide, hc1 := Block61952.hc1778313, hpExp := Block61952.hpExp778313, ht := by decide },
  { original := ⟨62135, by norm_num⟩, p := 778319, hp := Block61952.hp778319, r := 688516, t := 389286, hrt := by decide, hc1 := Block61952.hc1778319, hpExp := Block61952.hpExp778319, ht := by decide },
  { original := ⟨62136, by norm_num⟩, p := 778333, hp := Block61952.hp778333, r := 424370, t := 440700, hrt := by decide, hc1 := Block61952.hc1778333, hpExp := Block61952.hpExp778333, ht := by decide },
  { original := ⟨62137, by norm_num⟩, p := 778357, hp := Block61952.hp778357, r := 262470, t := 462426, hrt := by decide, hc1 := Block61952.hc1778357, hpExp := Block61952.hpExp778357, ht := by decide },
  { original := ⟨62138, by norm_num⟩, p := 778361, hp := Block61952.hp778361, r := 84570, t := 287613, hrt := by decide, hc1 := Block61952.hc1778361, hpExp := Block61952.hpExp778361, ht := by decide },
  { original := ⟨62139, by norm_num⟩, p := 778363, hp := Block61952.hp778363, r := 284761, t := 719728, hrt := by decide, hc1 := Block61952.hc1778363, hpExp := Block61952.hpExp778363, ht := by decide },
  { original := ⟨62140, by norm_num⟩, p := 778391, hp := Block61952.hp778391, r := 751495, t := 575162, hrt := by decide, hc1 := Block61952.hc1778391, hpExp := Block61952.hpExp778391, ht := by decide },
  { original := ⟨62141, by norm_num⟩, p := 778417, hp := Block61952.hp778417, r := 31917, t := 644657, hrt := by decide, hc1 := Block61952.hc1778417, hpExp := Block61952.hpExp778417, ht := by decide },
  { original := ⟨62142, by norm_num⟩, p := 778417, hp := Block61952.hp778417, r := 554537, t := 461320, hrt := by decide, hc1 := Block61952.hc1778417, hpExp := Block61952.hpExp778417, ht := by decide },
  { original := ⟨62143, by norm_num⟩, p := 778417, hp := Block61952.hp778417, r := 619255, t := 450857, hrt := by decide, hc1 := Block61952.hc1778417, hpExp := Block61952.hpExp778417, ht := by decide },
  { original := ⟨62144, by norm_num⟩, p := 778439, hp := Block61952.hp778439, r := 303975, t := 167264, hrt := by decide, hc1 := Block61952.hc1778439, hpExp := Block61952.hpExp778439, ht := by decide },
  { original := ⟨62145, by norm_num⟩, p := 778469, hp := Block61952.hp778469, r := 281751, t := 43577, hrt := by decide, hc1 := Block61952.hc1778469, hpExp := Block61952.hpExp778469, ht := by decide },
  { original := ⟨62146, by norm_num⟩, p := 778469, hp := Block61952.hp778469, r := 435903, t := 492008, hrt := by decide, hc1 := Block61952.hc1778469, hpExp := Block61952.hpExp778469, ht := by decide },
  { original := ⟨62147, by norm_num⟩, p := 778469, hp := Block61952.hp778469, r := 761250, t := 242884, hrt := by decide, hc1 := Block61952.hc1778469, hpExp := Block61952.hpExp778469, ht := by decide },
  { original := ⟨62148, by norm_num⟩, p := 778507, hp := Block61952.hp778507, r := 232128, t := 282543, hrt := by decide, hc1 := Block61952.hc1778507, hpExp := Block61952.hpExp778507, ht := by decide },
  { original := ⟨62149, by norm_num⟩, p := 778511, hp := Block61952.hp778511, r := 349578, t := 427700, hrt := by decide, hc1 := Block61952.hc1778511, hpExp := Block61952.hpExp778511, ht := by decide },
  { original := ⟨62150, by norm_num⟩, p := 778511, hp := Block61952.hp778511, r := 434804, t := 365572, hrt := by decide, hc1 := Block61952.hc1778511, hpExp := Block61952.hpExp778511, ht := by decide },
  { original := ⟨62151, by norm_num⟩, p := 778511, hp := Block61952.hp778511, r := 537534, t := 763750, hrt := by decide, hc1 := Block61952.hc1778511, hpExp := Block61952.hpExp778511, ht := by decide },
  { original := ⟨62152, by norm_num⟩, p := 778513, hp := Block61952.hp778513, r := 54557, t := 172467, hrt := by decide, hc1 := Block61952.hc1778513, hpExp := Block61952.hpExp778513, ht := by decide },
  { original := ⟨62153, by norm_num⟩, p := 778513, hp := Block61952.hp778513, r := 294276, t := 206902, hrt := by decide, hc1 := Block61952.hc1778513, hpExp := Block61952.hpExp778513, ht := by decide },
  { original := ⟨62154, by norm_num⟩, p := 778513, hp := Block61952.hp778513, r := 330426, t := 399144, hrt := by decide, hc1 := Block61952.hc1778513, hpExp := Block61952.hpExp778513, ht := by decide },
  { original := ⟨62155, by norm_num⟩, p := 778537, hp := Block61952.hp778537, r := 359201, t := 652400, hrt := by decide, hc1 := Block61952.hc1778537, hpExp := Block61952.hpExp778537, ht := by decide },
  { original := ⟨62156, by norm_num⟩, p := 778541, hp := Block61952.hp778541, r := 62872, t := 285781, hrt := by decide, hc1 := Block61952.hc1778541, hpExp := Block61952.hpExp778541, ht := by decide },
  { original := ⟨62157, by norm_num⟩, p := 778553, hp := Block61952.hp778553, r := 209573, t := 593107, hrt := by decide, hc1 := Block61952.hc1778553, hpExp := Block61952.hpExp778553, ht := by decide },
  { original := ⟨62158, by norm_num⟩, p := 778567, hp := Block61952.hp778567, r := 339847, t := 731183, hrt := by decide, hc1 := Block61952.hc1778567, hpExp := Block61952.hpExp778567, ht := by decide },
  { original := ⟨62159, by norm_num⟩, p := 778579, hp := Block61952.hp778579, r := 62467, t := 751772, hrt := by decide, hc1 := Block61952.hc1778579, hpExp := Block61952.hpExp778579, ht := by decide },
  { original := ⟨62160, by norm_num⟩, p := 778579, hp := Block61952.hp778579, r := 223137, t := 282022, hrt := by decide, hc1 := Block61952.hc1778579, hpExp := Block61952.hpExp778579, ht := by decide },
  { original := ⟨62161, by norm_num⟩, p := 778579, hp := Block61952.hp778579, r := 381183, t := 523364, hrt := by decide, hc1 := Block61952.hc1778579, hpExp := Block61952.hpExp778579, ht := by decide },
  { original := ⟨62162, by norm_num⟩, p := 778597, hp := Block61952.hp778597, r := 737293, t := 405001, hrt := by decide, hc1 := Block61952.hc1778597, hpExp := Block61952.hpExp778597, ht := by decide },
  { original := ⟨62163, by norm_num⟩, p := 778643, hp := Block61952.hp778643, r := 746581, t := 497331, hrt := by decide, hc1 := Block61952.hc1778643, hpExp := Block61952.hpExp778643, ht := by decide },
  { original := ⟨62164, by norm_num⟩, p := 778663, hp := Block61952.hp778663, r := 360553, t := 427689, hrt := by decide, hc1 := Block61952.hc1778663, hpExp := Block61952.hpExp778663, ht := by decide },
  { original := ⟨62165, by norm_num⟩, p := 778693, hp := Block61952.hp778693, r := 244508, t := 384871, hrt := by decide, hc1 := Block61952.hc1778693, hpExp := Block61952.hpExp778693, ht := by decide },
  { original := ⟨62166, by norm_num⟩, p := 778697, hp := Block61952.hp778697, r := 115029, t := 452371, hrt := by decide, hc1 := Block61952.hc1778697, hpExp := Block61952.hpExp778697, ht := by decide },
  { original := ⟨62167, by norm_num⟩, p := 778709, hp := Block61952.hp778709, r := 54000, t := 545312, hrt := by decide, hc1 := Block61952.hc1778709, hpExp := Block61952.hpExp778709, ht := by decide },
  { original := ⟨62168, by norm_num⟩, p := 778717, hp := Block61952.hp778717, r := 125507, t := 135573, hrt := by decide, hc1 := Block61952.hc1778717, hpExp := Block61952.hpExp778717, ht := by decide },
  { original := ⟨62169, by norm_num⟩, p := 778717, hp := Block61952.hp778717, r := 273708, t := 717105, hrt := by decide, hc1 := Block61952.hc1778717, hpExp := Block61952.hpExp778717, ht := by decide },
  { original := ⟨62170, by norm_num⟩, p := 778717, hp := Block61952.hp778717, r := 393104, t := 704756, hrt := by decide, hc1 := Block61952.hc1778717, hpExp := Block61952.hpExp778717, ht := by decide },
  { original := ⟨62171, by norm_num⟩, p := 778733, hp := Block61952.hp778733, r := 746025, t := 385528, hrt := by decide, hc1 := Block61952.hc1778733, hpExp := Block61952.hpExp778733, ht := by decide },
  { original := ⟨62172, by norm_num⟩, p := 778763, hp := Block61952.hp778763, r := 159319, t := 48347, hrt := by decide, hc1 := Block61952.hc1778763, hpExp := Block61952.hpExp778763, ht := by decide },
  { original := ⟨62173, by norm_num⟩, p := 778763, hp := Block61952.hp778763, r := 287347, t := 167183, hrt := by decide, hc1 := Block61952.hc1778763, hpExp := Block61952.hpExp778763, ht := by decide },
  { original := ⟨62174, by norm_num⟩, p := 778763, hp := Block61952.hp778763, r := 765147, t := 563233, hrt := by decide, hc1 := Block61952.hc1778763, hpExp := Block61952.hpExp778763, ht := by decide },
  { original := ⟨62175, by norm_num⟩, p := 778769, hp := Block61952.hp778769, r := 112440, t := 725694, hrt := by decide, hc1 := Block61952.hc1778769, hpExp := Block61952.hpExp778769, ht := by decide },
  { original := ⟨62176, by norm_num⟩, p := 778777, hp := Block61952.hp778777, r := 383375, t := 710186, hrt := by decide, hc1 := Block61952.hc1778777, hpExp := Block61952.hpExp778777, ht := by decide },
  { original := ⟨62177, by norm_num⟩, p := 778793, hp := Block61952.hp778793, r := 59057, t := 552966, hrt := by decide, hc1 := Block61952.hc1778793, hpExp := Block61952.hpExp778793, ht := by decide },
  { original := ⟨62178, by norm_num⟩, p := 778793, hp := Block61952.hp778793, r := 142717, t := 287580, hrt := by decide, hc1 := Block61952.hc1778793, hpExp := Block61952.hpExp778793, ht := by decide },
  { original := ⟨62179, by norm_num⟩, p := 778793, hp := Block61952.hp778793, r := 479700, t := 717040, hrt := by decide, hc1 := Block61952.hc1778793, hpExp := Block61952.hpExp778793, ht := by decide },
  { original := ⟨62180, by norm_num⟩, p := 778847, hp := Block61952.hp778847, r := 226770, t := 2129, hrt := by decide, hc1 := Block61952.hc1778847, hpExp := Block61952.hpExp778847, ht := by decide },
  { original := ⟨62181, by norm_num⟩, p := 778847, hp := Block61952.hp778847, r := 343340, t := 756030, hrt := by decide, hc1 := Block61952.hc1778847, hpExp := Block61952.hpExp778847, ht := by decide },
  { original := ⟨62182, by norm_num⟩, p := 778847, hp := Block61952.hp778847, r := 373831, t := 20688, hrt := by decide, hc1 := Block61952.hc1778847, hpExp := Block61952.hpExp778847, ht := by decide },
  { original := ⟨62183, by norm_num⟩, p := 778871, hp := Block61952.hp778871, r := 739931, t := 659364, hrt := by decide, hc1 := Block61952.hc1778871, hpExp := Block61952.hpExp778871, ht := by decide },
  { original := ⟨62184, by norm_num⟩, p := 778879, hp := Block61952.hp778879, r := 574131, t := 111897, hrt := by decide, hc1 := Block61952.hc1778879, hpExp := Block61952.hpExp778879, ht := by decide },
  { original := ⟨62185, by norm_num⟩, p := 778907, hp := Block61952.hp778907, r := 625031, t := 458233, hrt := by decide, hc1 := Block61952.hc1778907, hpExp := Block61952.hpExp778907, ht := by decide },
  { original := ⟨62186, by norm_num⟩, p := 778951, hp := Block61952.hp778951, r := 665477, t := 234935, hrt := by decide, hc1 := Block61952.hc1778951, hpExp := Block61952.hpExp778951, ht := by decide },
  { original := ⟨62187, by norm_num⟩, p := 778963, hp := Block61952.hp778963, r := 9523, t := 254206, hrt := by decide, hc1 := Block61952.hc1778963, hpExp := Block61952.hpExp778963, ht := by decide },
  { original := ⟨62188, by norm_num⟩, p := 778963, hp := Block61952.hp778963, r := 375524, t := 757628, hrt := by decide, hc1 := Block61952.hc1778963, hpExp := Block61952.hpExp778963, ht := by decide },
  { original := ⟨62189, by norm_num⟩, p := 778963, hp := Block61952.hp778963, r := 535024, t := 546092, hrt := by decide, hc1 := Block61952.hc1778963, hpExp := Block61952.hpExp778963, ht := by decide },
  { original := ⟨62190, by norm_num⟩, p := 778979, hp := Block61952.hp778979, r := 389575, t := 472438, hrt := by decide, hc1 := Block61952.hc1778979, hpExp := Block61952.hpExp778979, ht := by decide },
  { original := ⟨62191, by norm_num⟩, p := 779003, hp := Block61952.hp779003, r := 210540, t := 299776, hrt := by decide, hc1 := Block61952.hc1779003, hpExp := Block61952.hpExp779003, ht := by decide },
  { original := ⟨62192, by norm_num⟩, p := 779021, hp := Block61952.hp779021, r := 106599, t := 84942, hrt := by decide, hc1 := Block61952.hc1779021, hpExp := Block61952.hpExp779021, ht := by decide },
  { original := ⟨62193, by norm_num⟩, p := 779039, hp := Block61952.hp779039, r := 586317, t := 767466, hrt := by decide, hc1 := Block61952.hc1779039, hpExp := Block61952.hpExp779039, ht := by decide },
  { original := ⟨62194, by norm_num⟩, p := 779063, hp := Block61952.hp779063, r := 63058, t := 339876, hrt := by decide, hc1 := Block61952.hc1779063, hpExp := Block61952.hpExp779063, ht := by decide },
  { original := ⟨62195, by norm_num⟩, p := 779069, hp := Block61952.hp779069, r := 749369, t := 591686, hrt := by decide, hc1 := Block61952.hc1779069, hpExp := Block61952.hpExp779069, ht := by decide },
  { original := ⟨62196, by norm_num⟩, p := 779101, hp := Block61952.hp779101, r := 89657, t := 756136, hrt := by decide, hc1 := Block61952.hc1779101, hpExp := Block61952.hpExp779101, ht := by decide },
  { original := ⟨62197, by norm_num⟩, p := 779101, hp := Block61952.hp779101, r := 181945, t := 325080, hrt := by decide, hc1 := Block61952.hc1779101, hpExp := Block61952.hpExp779101, ht := by decide },
  { original := ⟨62198, by norm_num⟩, p := 779101, hp := Block61952.hp779101, r := 696826, t := 476986, hrt := by decide, hc1 := Block61952.hc1779101, hpExp := Block61952.hpExp779101, ht := by decide },
  { original := ⟨62199, by norm_num⟩, p := 779137, hp := Block61952.hp779137, r := 466589, t := 329852, hrt := by decide, hc1 := Block61952.hc1779137, hpExp := Block61952.hpExp779137, ht := by decide },
  { original := ⟨62200, by norm_num⟩, p := 779189, hp := Block61952.hp779189, r := 702705, t := 312592, hrt := by decide, hc1 := Block61952.hc1779189, hpExp := Block61952.hpExp779189, ht := by decide },
  { original := ⟨62201, by norm_num⟩, p := 779221, hp := Block61952.hp779221, r := 443130, t := 362874, hrt := by decide, hc1 := Block61952.hc1779221, hpExp := Block61952.hpExp779221, ht := by decide },
  { original := ⟨62202, by norm_num⟩, p := 779239, hp := Block61952.hp779239, r := 599992, t := 12254, hrt := by decide, hc1 := Block61952.hc1779239, hpExp := Block61952.hpExp779239, ht := by decide },
  { original := ⟨62203, by norm_num⟩, p := 779327, hp := Block61952.hp779327, r := 32140, t := 703222, hrt := by decide, hc1 := Block61952.hc1779327, hpExp := Block61952.hpExp779327, ht := by decide },
  { original := ⟨62204, by norm_num⟩, p := 779329, hp := Block61952.hp779329, r := 28834, t := 683210, hrt := by decide, hc1 := Block61952.hc1779329, hpExp := Block61952.hpExp779329, ht := by decide },
  { original := ⟨62205, by norm_num⟩, p := 779329, hp := Block61952.hp779329, r := 132321, t := 526785, hrt := by decide, hc1 := Block61952.hc1779329, hpExp := Block61952.hpExp779329, ht := by decide },
  { original := ⟨62206, by norm_num⟩, p := 779329, hp := Block61952.hp779329, r := 476271, t := 348663, hrt := by decide, hc1 := Block61952.hc1779329, hpExp := Block61952.hpExp779329, ht := by decide },
  { original := ⟨62207, by norm_num⟩, p := 779341, hp := Block61952.hp779341, r := 121704, t := 232562, hrt := by decide, hc1 := Block61952.hc1779341, hpExp := Block61952.hpExp779341, ht := by decide },
  { original := ⟨62208, by norm_num⟩, p := 779347, hp := Block61952.hp779347, r := 91840, t := 639706, hrt := by decide, hc1 := Block61952.hc1779347, hpExp := Block61952.hpExp779347, ht := by decide },
  { original := ⟨62209, by norm_num⟩, p := 779351, hp := Block61952.hp779351, r := 173919, t := 439372, hrt := by decide, hc1 := Block61952.hc1779351, hpExp := Block61952.hpExp779351, ht := by decide },
  { original := ⟨62210, by norm_num⟩, p := 779351, hp := Block61952.hp779351, r := 516763, t := 566129, hrt := by decide, hc1 := Block61952.hc1779351, hpExp := Block61952.hpExp779351, ht := by decide },
  { original := ⟨62211, by norm_num⟩, p := 779351, hp := Block61952.hp779351, r := 545598, t := 553201, hrt := by decide, hc1 := Block61952.hc1779351, hpExp := Block61952.hpExp779351, ht := by decide },
  { original := ⟨62212, by norm_num⟩, p := 779377, hp := Block61952.hp779377, r := 294613, t := 435918, hrt := by decide, hc1 := Block61952.hc1779377, hpExp := Block61952.hpExp779377, ht := by decide },
  { original := ⟨62213, by norm_num⟩, p := 779413, hp := Block61952.hp779413, r := 542343, t := 278052, hrt := by decide, hc1 := Block61952.hc1779413, hpExp := Block61952.hpExp779413, ht := by decide },
  { original := ⟨62214, by norm_num⟩, p := 779477, hp := Block61952.hp779477, r := 218704, t := 145701, hrt := by decide, hc1 := Block61952.hc1779477, hpExp := Block61952.hpExp779477, ht := by decide },
  { original := ⟨62215, by norm_num⟩, p := 779507, hp := Block61952.hp779507, r := 376258, t := 7501, hrt := by decide, hc1 := Block61952.hc1779507, hpExp := Block61952.hpExp779507, ht := by decide },
  { original := ⟨62216, by norm_num⟩, p := 779521, hp := Block61952.hp779521, r := 290439, t := 243970, hrt := by decide, hc1 := Block61952.hc1779521, hpExp := Block61952.hpExp779521, ht := by decide },
  { original := ⟨62217, by norm_num⟩, p := 779561, hp := Block61952.hp779561, r := 234707, t := 592739, hrt := by decide, hc1 := Block61952.hc1779561, hpExp := Block61952.hpExp779561, ht := by decide },
  { original := ⟨62218, by norm_num⟩, p := 779561, hp := Block61952.hp779561, r := 348552, t := 675958, hrt := by decide, hc1 := Block61952.hc1779561, hpExp := Block61952.hpExp779561, ht := by decide },
  { original := ⟨62219, by norm_num⟩, p := 779561, hp := Block61952.hp779561, r := 610908, t := 290425, hrt := by decide, hc1 := Block61952.hc1779561, hpExp := Block61952.hpExp779561, ht := by decide },
  { original := ⟨62220, by norm_num⟩, p := 779563, hp := Block61952.hp779563, r := 513940, t := 222487, hrt := by decide, hc1 := Block61952.hc1779563, hpExp := Block61952.hpExp779563, ht := by decide },
  { original := ⟨62221, by norm_num⟩, p := 779573, hp := Block61952.hp779573, r := 93884, t := 339654, hrt := by decide, hc1 := Block61952.hc1779573, hpExp := Block61952.hpExp779573, ht := by decide },
  { original := ⟨62222, by norm_num⟩, p := 779579, hp := Block61952.hp779579, r := 63351, t := 48711, hrt := by decide, hc1 := Block61952.hc1779579, hpExp := Block61952.hpExp779579, ht := by decide },
  { original := ⟨62223, by norm_num⟩, p := 779579, hp := Block61952.hp779579, r := 150938, t := 138331, hrt := by decide, hc1 := Block61952.hc1779579, hpExp := Block61952.hpExp779579, ht := by decide },
  { original := ⟨62224, by norm_num⟩, p := 779579, hp := Block61952.hp779579, r := 499172, t := 592537, hrt := by decide, hc1 := Block61952.hc1779579, hpExp := Block61952.hpExp779579, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime61952 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert61952 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert61952_original : CertSeq 61952 cert61952 := by intro i; fin_cases i <;> rfl

theorem cert61952_rawRoot (i : Fin 256) : rawEval (cert61952 i).p (cert61952 i).r = 0 := by
  exact cert_rawRoot (cert61952 i)

@[simp] theorem prime61952_absNorm (i : Fin 256) :
    (prime61952 i).asIdeal.absNorm = (cert61952 i).p := by
  simp [prime61952]

@[simp] theorem prime61952_inertiaDeg (i : Fin 256) :
    (prime61952 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime61952]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert61952_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert61952_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime61952_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime61952_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
