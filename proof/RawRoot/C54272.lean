import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block54272
theorem hp672271 : Nat.Prime 672271 := by norm_num
theorem hc1672271 : (K28Cubic.c1 : ZMod 672271) ≠ 0 := by decide
theorem hpExp672271 : ¬ 672271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672293 : Nat.Prime 672293 := by norm_num
theorem hc1672293 : (K28Cubic.c1 : ZMod 672293) ≠ 0 := by decide
theorem hpExp672293 : ¬ 672293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672311 : Nat.Prime 672311 := by norm_num
theorem hc1672311 : (K28Cubic.c1 : ZMod 672311) ≠ 0 := by decide
theorem hpExp672311 : ¬ 672311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672317 : Nat.Prime 672317 := by norm_num
theorem hc1672317 : (K28Cubic.c1 : ZMod 672317) ≠ 0 := by decide
theorem hpExp672317 : ¬ 672317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672341 : Nat.Prime 672341 := by norm_num
theorem hc1672341 : (K28Cubic.c1 : ZMod 672341) ≠ 0 := by decide
theorem hpExp672341 : ¬ 672341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672349 : Nat.Prime 672349 := by norm_num
theorem hc1672349 : (K28Cubic.c1 : ZMod 672349) ≠ 0 := by decide
theorem hpExp672349 : ¬ 672349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672379 : Nat.Prime 672379 := by norm_num
theorem hc1672379 : (K28Cubic.c1 : ZMod 672379) ≠ 0 := by decide
theorem hpExp672379 : ¬ 672379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672439 : Nat.Prime 672439 := by norm_num
theorem hc1672439 : (K28Cubic.c1 : ZMod 672439) ≠ 0 := by decide
theorem hpExp672439 : ¬ 672439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672443 : Nat.Prime 672443 := by norm_num
theorem hc1672443 : (K28Cubic.c1 : ZMod 672443) ≠ 0 := by decide
theorem hpExp672443 : ¬ 672443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672473 : Nat.Prime 672473 := by norm_num
theorem hc1672473 : (K28Cubic.c1 : ZMod 672473) ≠ 0 := by decide
theorem hpExp672473 : ¬ 672473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672493 : Nat.Prime 672493 := by norm_num
theorem hc1672493 : (K28Cubic.c1 : ZMod 672493) ≠ 0 := by decide
theorem hpExp672493 : ¬ 672493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672499 : Nat.Prime 672499 := by norm_num
theorem hc1672499 : (K28Cubic.c1 : ZMod 672499) ≠ 0 := by decide
theorem hpExp672499 : ¬ 672499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672521 : Nat.Prime 672521 := by norm_num
theorem hc1672521 : (K28Cubic.c1 : ZMod 672521) ≠ 0 := by decide
theorem hpExp672521 : ¬ 672521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672557 : Nat.Prime 672557 := by norm_num
theorem hc1672557 : (K28Cubic.c1 : ZMod 672557) ≠ 0 := by decide
theorem hpExp672557 : ¬ 672557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672593 : Nat.Prime 672593 := by norm_num
theorem hc1672593 : (K28Cubic.c1 : ZMod 672593) ≠ 0 := by decide
theorem hpExp672593 : ¬ 672593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672643 : Nat.Prime 672643 := by norm_num
theorem hc1672643 : (K28Cubic.c1 : ZMod 672643) ≠ 0 := by decide
theorem hpExp672643 : ¬ 672643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672667 : Nat.Prime 672667 := by norm_num
theorem hc1672667 : (K28Cubic.c1 : ZMod 672667) ≠ 0 := by decide
theorem hpExp672667 : ¬ 672667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672703 : Nat.Prime 672703 := by norm_num
theorem hc1672703 : (K28Cubic.c1 : ZMod 672703) ≠ 0 := by decide
theorem hpExp672703 : ¬ 672703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672743 : Nat.Prime 672743 := by norm_num
theorem hc1672743 : (K28Cubic.c1 : ZMod 672743) ≠ 0 := by decide
theorem hpExp672743 : ¬ 672743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672757 : Nat.Prime 672757 := by norm_num
theorem hc1672757 : (K28Cubic.c1 : ZMod 672757) ≠ 0 := by decide
theorem hpExp672757 : ¬ 672757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672767 : Nat.Prime 672767 := by norm_num
theorem hc1672767 : (K28Cubic.c1 : ZMod 672767) ≠ 0 := by decide
theorem hpExp672767 : ¬ 672767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672779 : Nat.Prime 672779 := by norm_num
theorem hc1672779 : (K28Cubic.c1 : ZMod 672779) ≠ 0 := by decide
theorem hpExp672779 : ¬ 672779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672781 : Nat.Prime 672781 := by norm_num
theorem hc1672781 : (K28Cubic.c1 : ZMod 672781) ≠ 0 := by decide
theorem hpExp672781 : ¬ 672781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672803 : Nat.Prime 672803 := by norm_num
theorem hc1672803 : (K28Cubic.c1 : ZMod 672803) ≠ 0 := by decide
theorem hpExp672803 : ¬ 672803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672827 : Nat.Prime 672827 := by norm_num
theorem hc1672827 : (K28Cubic.c1 : ZMod 672827) ≠ 0 := by decide
theorem hpExp672827 : ¬ 672827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672863 : Nat.Prime 672863 := by norm_num
theorem hc1672863 : (K28Cubic.c1 : ZMod 672863) ≠ 0 := by decide
theorem hpExp672863 : ¬ 672863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672871 : Nat.Prime 672871 := by norm_num
theorem hc1672871 : (K28Cubic.c1 : ZMod 672871) ≠ 0 := by decide
theorem hpExp672871 : ¬ 672871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672883 : Nat.Prime 672883 := by norm_num
theorem hc1672883 : (K28Cubic.c1 : ZMod 672883) ≠ 0 := by decide
theorem hpExp672883 : ¬ 672883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672901 : Nat.Prime 672901 := by norm_num
theorem hc1672901 : (K28Cubic.c1 : ZMod 672901) ≠ 0 := by decide
theorem hpExp672901 : ¬ 672901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672913 : Nat.Prime 672913 := by norm_num
theorem hc1672913 : (K28Cubic.c1 : ZMod 672913) ≠ 0 := by decide
theorem hpExp672913 : ¬ 672913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672943 : Nat.Prime 672943 := by norm_num
theorem hc1672943 : (K28Cubic.c1 : ZMod 672943) ≠ 0 := by decide
theorem hpExp672943 : ¬ 672943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672967 : Nat.Prime 672967 := by norm_num
theorem hc1672967 : (K28Cubic.c1 : ZMod 672967) ≠ 0 := by decide
theorem hpExp672967 : ¬ 672967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672977 : Nat.Prime 672977 := by norm_num
theorem hc1672977 : (K28Cubic.c1 : ZMod 672977) ≠ 0 := by decide
theorem hpExp672977 : ¬ 672977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp672983 : Nat.Prime 672983 := by norm_num
theorem hc1672983 : (K28Cubic.c1 : ZMod 672983) ≠ 0 := by decide
theorem hpExp672983 : ¬ 672983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 672983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673063 : Nat.Prime 673063 := by norm_num
theorem hc1673063 : (K28Cubic.c1 : ZMod 673063) ≠ 0 := by decide
theorem hpExp673063 : ¬ 673063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673069 : Nat.Prime 673069 := by norm_num
theorem hc1673069 : (K28Cubic.c1 : ZMod 673069) ≠ 0 := by decide
theorem hpExp673069 : ¬ 673069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673073 : Nat.Prime 673073 := by norm_num
theorem hc1673073 : (K28Cubic.c1 : ZMod 673073) ≠ 0 := by decide
theorem hpExp673073 : ¬ 673073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673093 : Nat.Prime 673093 := by norm_num
theorem hc1673093 : (K28Cubic.c1 : ZMod 673093) ≠ 0 := by decide
theorem hpExp673093 : ¬ 673093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673109 : Nat.Prime 673109 := by norm_num
theorem hc1673109 : (K28Cubic.c1 : ZMod 673109) ≠ 0 := by decide
theorem hpExp673109 : ¬ 673109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673117 : Nat.Prime 673117 := by norm_num
theorem hc1673117 : (K28Cubic.c1 : ZMod 673117) ≠ 0 := by decide
theorem hpExp673117 : ¬ 673117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673121 : Nat.Prime 673121 := by norm_num
theorem hc1673121 : (K28Cubic.c1 : ZMod 673121) ≠ 0 := by decide
theorem hpExp673121 : ¬ 673121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673129 : Nat.Prime 673129 := by norm_num
theorem hc1673129 : (K28Cubic.c1 : ZMod 673129) ≠ 0 := by decide
theorem hpExp673129 : ¬ 673129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673193 : Nat.Prime 673193 := by norm_num
theorem hc1673193 : (K28Cubic.c1 : ZMod 673193) ≠ 0 := by decide
theorem hpExp673193 : ¬ 673193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673201 : Nat.Prime 673201 := by norm_num
theorem hc1673201 : (K28Cubic.c1 : ZMod 673201) ≠ 0 := by decide
theorem hpExp673201 : ¬ 673201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673207 : Nat.Prime 673207 := by norm_num
theorem hc1673207 : (K28Cubic.c1 : ZMod 673207) ≠ 0 := by decide
theorem hpExp673207 : ¬ 673207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673223 : Nat.Prime 673223 := by norm_num
theorem hc1673223 : (K28Cubic.c1 : ZMod 673223) ≠ 0 := by decide
theorem hpExp673223 : ¬ 673223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673241 : Nat.Prime 673241 := by norm_num
theorem hc1673241 : (K28Cubic.c1 : ZMod 673241) ≠ 0 := by decide
theorem hpExp673241 : ¬ 673241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673247 : Nat.Prime 673247 := by norm_num
theorem hc1673247 : (K28Cubic.c1 : ZMod 673247) ≠ 0 := by decide
theorem hpExp673247 : ¬ 673247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673271 : Nat.Prime 673271 := by norm_num
theorem hc1673271 : (K28Cubic.c1 : ZMod 673271) ≠ 0 := by decide
theorem hpExp673271 : ¬ 673271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673273 : Nat.Prime 673273 := by norm_num
theorem hc1673273 : (K28Cubic.c1 : ZMod 673273) ≠ 0 := by decide
theorem hpExp673273 : ¬ 673273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673297 : Nat.Prime 673297 := by norm_num
theorem hc1673297 : (K28Cubic.c1 : ZMod 673297) ≠ 0 := by decide
theorem hpExp673297 : ¬ 673297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673313 : Nat.Prime 673313 := by norm_num
theorem hc1673313 : (K28Cubic.c1 : ZMod 673313) ≠ 0 := by decide
theorem hpExp673313 : ¬ 673313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673327 : Nat.Prime 673327 := by norm_num
theorem hc1673327 : (K28Cubic.c1 : ZMod 673327) ≠ 0 := by decide
theorem hpExp673327 : ¬ 673327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673339 : Nat.Prime 673339 := by norm_num
theorem hc1673339 : (K28Cubic.c1 : ZMod 673339) ≠ 0 := by decide
theorem hpExp673339 : ¬ 673339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673381 : Nat.Prime 673381 := by norm_num
theorem hc1673381 : (K28Cubic.c1 : ZMod 673381) ≠ 0 := by decide
theorem hpExp673381 : ¬ 673381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673397 : Nat.Prime 673397 := by norm_num
theorem hc1673397 : (K28Cubic.c1 : ZMod 673397) ≠ 0 := by decide
theorem hpExp673397 : ¬ 673397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673399 : Nat.Prime 673399 := by norm_num
theorem hc1673399 : (K28Cubic.c1 : ZMod 673399) ≠ 0 := by decide
theorem hpExp673399 : ¬ 673399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673403 : Nat.Prime 673403 := by norm_num
theorem hc1673403 : (K28Cubic.c1 : ZMod 673403) ≠ 0 := by decide
theorem hpExp673403 : ¬ 673403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673411 : Nat.Prime 673411 := by norm_num
theorem hc1673411 : (K28Cubic.c1 : ZMod 673411) ≠ 0 := by decide
theorem hpExp673411 : ¬ 673411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673427 : Nat.Prime 673427 := by norm_num
theorem hc1673427 : (K28Cubic.c1 : ZMod 673427) ≠ 0 := by decide
theorem hpExp673427 : ¬ 673427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673429 : Nat.Prime 673429 := by norm_num
theorem hc1673429 : (K28Cubic.c1 : ZMod 673429) ≠ 0 := by decide
theorem hpExp673429 : ¬ 673429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673441 : Nat.Prime 673441 := by norm_num
theorem hc1673441 : (K28Cubic.c1 : ZMod 673441) ≠ 0 := by decide
theorem hpExp673441 : ¬ 673441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673457 : Nat.Prime 673457 := by norm_num
theorem hc1673457 : (K28Cubic.c1 : ZMod 673457) ≠ 0 := by decide
theorem hpExp673457 : ¬ 673457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673459 : Nat.Prime 673459 := by norm_num
theorem hc1673459 : (K28Cubic.c1 : ZMod 673459) ≠ 0 := by decide
theorem hpExp673459 : ¬ 673459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673499 : Nat.Prime 673499 := by norm_num
theorem hc1673499 : (K28Cubic.c1 : ZMod 673499) ≠ 0 := by decide
theorem hpExp673499 : ¬ 673499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673513 : Nat.Prime 673513 := by norm_num
theorem hc1673513 : (K28Cubic.c1 : ZMod 673513) ≠ 0 := by decide
theorem hpExp673513 : ¬ 673513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673529 : Nat.Prime 673529 := by norm_num
theorem hc1673529 : (K28Cubic.c1 : ZMod 673529) ≠ 0 := by decide
theorem hpExp673529 : ¬ 673529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673567 : Nat.Prime 673567 := by norm_num
theorem hc1673567 : (K28Cubic.c1 : ZMod 673567) ≠ 0 := by decide
theorem hpExp673567 : ¬ 673567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673573 : Nat.Prime 673573 := by norm_num
theorem hc1673573 : (K28Cubic.c1 : ZMod 673573) ≠ 0 := by decide
theorem hpExp673573 : ¬ 673573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673579 : Nat.Prime 673579 := by norm_num
theorem hc1673579 : (K28Cubic.c1 : ZMod 673579) ≠ 0 := by decide
theorem hpExp673579 : ¬ 673579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673609 : Nat.Prime 673609 := by norm_num
theorem hc1673609 : (K28Cubic.c1 : ZMod 673609) ≠ 0 := by decide
theorem hpExp673609 : ¬ 673609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673613 : Nat.Prime 673613 := by norm_num
theorem hc1673613 : (K28Cubic.c1 : ZMod 673613) ≠ 0 := by decide
theorem hpExp673613 : ¬ 673613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673619 : Nat.Prime 673619 := by norm_num
theorem hc1673619 : (K28Cubic.c1 : ZMod 673619) ≠ 0 := by decide
theorem hpExp673619 : ¬ 673619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673637 : Nat.Prime 673637 := by norm_num
theorem hc1673637 : (K28Cubic.c1 : ZMod 673637) ≠ 0 := by decide
theorem hpExp673637 : ¬ 673637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673639 : Nat.Prime 673639 := by norm_num
theorem hc1673639 : (K28Cubic.c1 : ZMod 673639) ≠ 0 := by decide
theorem hpExp673639 : ¬ 673639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673643 : Nat.Prime 673643 := by norm_num
theorem hc1673643 : (K28Cubic.c1 : ZMod 673643) ≠ 0 := by decide
theorem hpExp673643 : ¬ 673643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673649 : Nat.Prime 673649 := by norm_num
theorem hc1673649 : (K28Cubic.c1 : ZMod 673649) ≠ 0 := by decide
theorem hpExp673649 : ¬ 673649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673669 : Nat.Prime 673669 := by norm_num
theorem hc1673669 : (K28Cubic.c1 : ZMod 673669) ≠ 0 := by decide
theorem hpExp673669 : ¬ 673669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673747 : Nat.Prime 673747 := by norm_num
theorem hc1673747 : (K28Cubic.c1 : ZMod 673747) ≠ 0 := by decide
theorem hpExp673747 : ¬ 673747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673787 : Nat.Prime 673787 := by norm_num
theorem hc1673787 : (K28Cubic.c1 : ZMod 673787) ≠ 0 := by decide
theorem hpExp673787 : ¬ 673787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673793 : Nat.Prime 673793 := by norm_num
theorem hc1673793 : (K28Cubic.c1 : ZMod 673793) ≠ 0 := by decide
theorem hpExp673793 : ¬ 673793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673811 : Nat.Prime 673811 := by norm_num
theorem hc1673811 : (K28Cubic.c1 : ZMod 673811) ≠ 0 := by decide
theorem hpExp673811 : ¬ 673811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673837 : Nat.Prime 673837 := by norm_num
theorem hc1673837 : (K28Cubic.c1 : ZMod 673837) ≠ 0 := by decide
theorem hpExp673837 : ¬ 673837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673879 : Nat.Prime 673879 := by norm_num
theorem hc1673879 : (K28Cubic.c1 : ZMod 673879) ≠ 0 := by decide
theorem hpExp673879 : ¬ 673879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673891 : Nat.Prime 673891 := by norm_num
theorem hc1673891 : (K28Cubic.c1 : ZMod 673891) ≠ 0 := by decide
theorem hpExp673891 : ¬ 673891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673921 : Nat.Prime 673921 := by norm_num
theorem hc1673921 : (K28Cubic.c1 : ZMod 673921) ≠ 0 := by decide
theorem hpExp673921 : ¬ 673921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673943 : Nat.Prime 673943 := by norm_num
theorem hc1673943 : (K28Cubic.c1 : ZMod 673943) ≠ 0 := by decide
theorem hpExp673943 : ¬ 673943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673951 : Nat.Prime 673951 := by norm_num
theorem hc1673951 : (K28Cubic.c1 : ZMod 673951) ≠ 0 := by decide
theorem hpExp673951 : ¬ 673951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp673991 : Nat.Prime 673991 := by norm_num
theorem hc1673991 : (K28Cubic.c1 : ZMod 673991) ≠ 0 := by decide
theorem hpExp673991 : ¬ 673991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 673991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674017 : Nat.Prime 674017 := by norm_num
theorem hc1674017 : (K28Cubic.c1 : ZMod 674017) ≠ 0 := by decide
theorem hpExp674017 : ¬ 674017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674057 : Nat.Prime 674057 := by norm_num
theorem hc1674057 : (K28Cubic.c1 : ZMod 674057) ≠ 0 := by decide
theorem hpExp674057 : ¬ 674057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674059 : Nat.Prime 674059 := by norm_num
theorem hc1674059 : (K28Cubic.c1 : ZMod 674059) ≠ 0 := by decide
theorem hpExp674059 : ¬ 674059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674071 : Nat.Prime 674071 := by norm_num
theorem hc1674071 : (K28Cubic.c1 : ZMod 674071) ≠ 0 := by decide
theorem hpExp674071 : ¬ 674071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674117 : Nat.Prime 674117 := by norm_num
theorem hc1674117 : (K28Cubic.c1 : ZMod 674117) ≠ 0 := by decide
theorem hpExp674117 : ¬ 674117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674131 : Nat.Prime 674131 := by norm_num
theorem hc1674131 : (K28Cubic.c1 : ZMod 674131) ≠ 0 := by decide
theorem hpExp674131 : ¬ 674131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674161 : Nat.Prime 674161 := by norm_num
theorem hc1674161 : (K28Cubic.c1 : ZMod 674161) ≠ 0 := by decide
theorem hpExp674161 : ¬ 674161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674173 : Nat.Prime 674173 := by norm_num
theorem hc1674173 : (K28Cubic.c1 : ZMod 674173) ≠ 0 := by decide
theorem hpExp674173 : ¬ 674173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674183 : Nat.Prime 674183 := by norm_num
theorem hc1674183 : (K28Cubic.c1 : ZMod 674183) ≠ 0 := by decide
theorem hpExp674183 : ¬ 674183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674231 : Nat.Prime 674231 := by norm_num
theorem hc1674231 : (K28Cubic.c1 : ZMod 674231) ≠ 0 := by decide
theorem hpExp674231 : ¬ 674231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674239 : Nat.Prime 674239 := by norm_num
theorem hc1674239 : (K28Cubic.c1 : ZMod 674239) ≠ 0 := by decide
theorem hpExp674239 : ¬ 674239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674249 : Nat.Prime 674249 := by norm_num
theorem hc1674249 : (K28Cubic.c1 : ZMod 674249) ≠ 0 := by decide
theorem hpExp674249 : ¬ 674249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674263 : Nat.Prime 674263 := by norm_num
theorem hc1674263 : (K28Cubic.c1 : ZMod 674263) ≠ 0 := by decide
theorem hpExp674263 : ¬ 674263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674269 : Nat.Prime 674269 := by norm_num
theorem hc1674269 : (K28Cubic.c1 : ZMod 674269) ≠ 0 := by decide
theorem hpExp674269 : ¬ 674269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674321 : Nat.Prime 674321 := by norm_num
theorem hc1674321 : (K28Cubic.c1 : ZMod 674321) ≠ 0 := by decide
theorem hpExp674321 : ¬ 674321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674357 : Nat.Prime 674357 := by norm_num
theorem hc1674357 : (K28Cubic.c1 : ZMod 674357) ≠ 0 := by decide
theorem hpExp674357 : ¬ 674357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674363 : Nat.Prime 674363 := by norm_num
theorem hc1674363 : (K28Cubic.c1 : ZMod 674363) ≠ 0 := by decide
theorem hpExp674363 : ¬ 674363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674371 : Nat.Prime 674371 := by norm_num
theorem hc1674371 : (K28Cubic.c1 : ZMod 674371) ≠ 0 := by decide
theorem hpExp674371 : ¬ 674371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674419 : Nat.Prime 674419 := by norm_num
theorem hc1674419 : (K28Cubic.c1 : ZMod 674419) ≠ 0 := by decide
theorem hpExp674419 : ¬ 674419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674461 : Nat.Prime 674461 := by norm_num
theorem hc1674461 : (K28Cubic.c1 : ZMod 674461) ≠ 0 := by decide
theorem hpExp674461 : ¬ 674461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674483 : Nat.Prime 674483 := by norm_num
theorem hc1674483 : (K28Cubic.c1 : ZMod 674483) ≠ 0 := by decide
theorem hpExp674483 : ¬ 674483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674533 : Nat.Prime 674533 := by norm_num
theorem hc1674533 : (K28Cubic.c1 : ZMod 674533) ≠ 0 := by decide
theorem hpExp674533 : ¬ 674533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674537 : Nat.Prime 674537 := by norm_num
theorem hc1674537 : (K28Cubic.c1 : ZMod 674537) ≠ 0 := by decide
theorem hpExp674537 : ¬ 674537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674551 : Nat.Prime 674551 := by norm_num
theorem hc1674551 : (K28Cubic.c1 : ZMod 674551) ≠ 0 := by decide
theorem hpExp674551 : ¬ 674551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674647 : Nat.Prime 674647 := by norm_num
theorem hc1674647 : (K28Cubic.c1 : ZMod 674647) ≠ 0 := by decide
theorem hpExp674647 : ¬ 674647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674669 : Nat.Prime 674669 := by norm_num
theorem hc1674669 : (K28Cubic.c1 : ZMod 674669) ≠ 0 := by decide
theorem hpExp674669 : ¬ 674669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674677 : Nat.Prime 674677 := by norm_num
theorem hc1674677 : (K28Cubic.c1 : ZMod 674677) ≠ 0 := by decide
theorem hpExp674677 : ¬ 674677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674683 : Nat.Prime 674683 := by norm_num
theorem hc1674683 : (K28Cubic.c1 : ZMod 674683) ≠ 0 := by decide
theorem hpExp674683 : ¬ 674683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674693 : Nat.Prime 674693 := by norm_num
theorem hc1674693 : (K28Cubic.c1 : ZMod 674693) ≠ 0 := by decide
theorem hpExp674693 : ¬ 674693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674711 : Nat.Prime 674711 := by norm_num
theorem hc1674711 : (K28Cubic.c1 : ZMod 674711) ≠ 0 := by decide
theorem hpExp674711 : ¬ 674711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674717 : Nat.Prime 674717 := by norm_num
theorem hc1674717 : (K28Cubic.c1 : ZMod 674717) ≠ 0 := by decide
theorem hpExp674717 : ¬ 674717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674731 : Nat.Prime 674731 := by norm_num
theorem hc1674731 : (K28Cubic.c1 : ZMod 674731) ≠ 0 := by decide
theorem hpExp674731 : ¬ 674731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674741 : Nat.Prime 674741 := by norm_num
theorem hc1674741 : (K28Cubic.c1 : ZMod 674741) ≠ 0 := by decide
theorem hpExp674741 : ¬ 674741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674759 : Nat.Prime 674759 := by norm_num
theorem hc1674759 : (K28Cubic.c1 : ZMod 674759) ≠ 0 := by decide
theorem hpExp674759 : ¬ 674759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674761 : Nat.Prime 674761 := by norm_num
theorem hc1674761 : (K28Cubic.c1 : ZMod 674761) ≠ 0 := by decide
theorem hpExp674761 : ¬ 674761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674813 : Nat.Prime 674813 := by norm_num
theorem hc1674813 : (K28Cubic.c1 : ZMod 674813) ≠ 0 := by decide
theorem hpExp674813 : ¬ 674813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674827 : Nat.Prime 674827 := by norm_num
theorem hc1674827 : (K28Cubic.c1 : ZMod 674827) ≠ 0 := by decide
theorem hpExp674827 : ¬ 674827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674831 : Nat.Prime 674831 := by norm_num
theorem hc1674831 : (K28Cubic.c1 : ZMod 674831) ≠ 0 := by decide
theorem hpExp674831 : ¬ 674831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674833 : Nat.Prime 674833 := by norm_num
theorem hc1674833 : (K28Cubic.c1 : ZMod 674833) ≠ 0 := by decide
theorem hpExp674833 : ¬ 674833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674837 : Nat.Prime 674837 := by norm_num
theorem hc1674837 : (K28Cubic.c1 : ZMod 674837) ≠ 0 := by decide
theorem hpExp674837 : ¬ 674837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674857 : Nat.Prime 674857 := by norm_num
theorem hc1674857 : (K28Cubic.c1 : ZMod 674857) ≠ 0 := by decide
theorem hpExp674857 : ¬ 674857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674867 : Nat.Prime 674867 := by norm_num
theorem hc1674867 : (K28Cubic.c1 : ZMod 674867) ≠ 0 := by decide
theorem hpExp674867 : ¬ 674867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674879 : Nat.Prime 674879 := by norm_num
theorem hc1674879 : (K28Cubic.c1 : ZMod 674879) ≠ 0 := by decide
theorem hpExp674879 : ¬ 674879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674929 : Nat.Prime 674929 := by norm_num
theorem hc1674929 : (K28Cubic.c1 : ZMod 674929) ≠ 0 := by decide
theorem hpExp674929 : ¬ 674929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674941 : Nat.Prime 674941 := by norm_num
theorem hc1674941 : (K28Cubic.c1 : ZMod 674941) ≠ 0 := by decide
theorem hpExp674941 : ¬ 674941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674977 : Nat.Prime 674977 := by norm_num
theorem hc1674977 : (K28Cubic.c1 : ZMod 674977) ≠ 0 := by decide
theorem hpExp674977 : ¬ 674977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp674987 : Nat.Prime 674987 := by norm_num
theorem hc1674987 : (K28Cubic.c1 : ZMod 674987) ≠ 0 := by decide
theorem hpExp674987 : ¬ 674987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 674987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675029 : Nat.Prime 675029 := by norm_num
theorem hc1675029 : (K28Cubic.c1 : ZMod 675029) ≠ 0 := by decide
theorem hpExp675029 : ¬ 675029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675067 : Nat.Prime 675067 := by norm_num
theorem hc1675067 : (K28Cubic.c1 : ZMod 675067) ≠ 0 := by decide
theorem hpExp675067 : ¬ 675067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675071 : Nat.Prime 675071 := by norm_num
theorem hc1675071 : (K28Cubic.c1 : ZMod 675071) ≠ 0 := by decide
theorem hpExp675071 : ¬ 675071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675079 : Nat.Prime 675079 := by norm_num
theorem hc1675079 : (K28Cubic.c1 : ZMod 675079) ≠ 0 := by decide
theorem hpExp675079 : ¬ 675079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675083 : Nat.Prime 675083 := by norm_num
theorem hc1675083 : (K28Cubic.c1 : ZMod 675083) ≠ 0 := by decide
theorem hpExp675083 : ¬ 675083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675097 : Nat.Prime 675097 := by norm_num
theorem hc1675097 : (K28Cubic.c1 : ZMod 675097) ≠ 0 := by decide
theorem hpExp675097 : ¬ 675097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675131 : Nat.Prime 675131 := by norm_num
theorem hc1675131 : (K28Cubic.c1 : ZMod 675131) ≠ 0 := by decide
theorem hpExp675131 : ¬ 675131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675239 : Nat.Prime 675239 := by norm_num
theorem hc1675239 : (K28Cubic.c1 : ZMod 675239) ≠ 0 := by decide
theorem hpExp675239 : ¬ 675239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675247 : Nat.Prime 675247 := by norm_num
theorem hc1675247 : (K28Cubic.c1 : ZMod 675247) ≠ 0 := by decide
theorem hpExp675247 : ¬ 675247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675253 : Nat.Prime 675253 := by norm_num
theorem hc1675253 : (K28Cubic.c1 : ZMod 675253) ≠ 0 := by decide
theorem hpExp675253 : ¬ 675253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675299 : Nat.Prime 675299 := by norm_num
theorem hc1675299 : (K28Cubic.c1 : ZMod 675299) ≠ 0 := by decide
theorem hpExp675299 : ¬ 675299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675313 : Nat.Prime 675313 := by norm_num
theorem hc1675313 : (K28Cubic.c1 : ZMod 675313) ≠ 0 := by decide
theorem hpExp675313 : ¬ 675313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675319 : Nat.Prime 675319 := by norm_num
theorem hc1675319 : (K28Cubic.c1 : ZMod 675319) ≠ 0 := by decide
theorem hpExp675319 : ¬ 675319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675341 : Nat.Prime 675341 := by norm_num
theorem hc1675341 : (K28Cubic.c1 : ZMod 675341) ≠ 0 := by decide
theorem hpExp675341 : ¬ 675341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675347 : Nat.Prime 675347 := by norm_num
theorem hc1675347 : (K28Cubic.c1 : ZMod 675347) ≠ 0 := by decide
theorem hpExp675347 : ¬ 675347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675407 : Nat.Prime 675407 := by norm_num
theorem hc1675407 : (K28Cubic.c1 : ZMod 675407) ≠ 0 := by decide
theorem hpExp675407 : ¬ 675407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675413 : Nat.Prime 675413 := by norm_num
theorem hc1675413 : (K28Cubic.c1 : ZMod 675413) ≠ 0 := by decide
theorem hpExp675413 : ¬ 675413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675419 : Nat.Prime 675419 := by norm_num
theorem hc1675419 : (K28Cubic.c1 : ZMod 675419) ≠ 0 := by decide
theorem hpExp675419 : ¬ 675419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675457 : Nat.Prime 675457 := by norm_num
theorem hc1675457 : (K28Cubic.c1 : ZMod 675457) ≠ 0 := by decide
theorem hpExp675457 : ¬ 675457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675463 : Nat.Prime 675463 := by norm_num
theorem hc1675463 : (K28Cubic.c1 : ZMod 675463) ≠ 0 := by decide
theorem hpExp675463 : ¬ 675463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675481 : Nat.Prime 675481 := by norm_num
theorem hc1675481 : (K28Cubic.c1 : ZMod 675481) ≠ 0 := by decide
theorem hpExp675481 : ¬ 675481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675511 : Nat.Prime 675511 := by norm_num
theorem hc1675511 : (K28Cubic.c1 : ZMod 675511) ≠ 0 := by decide
theorem hpExp675511 : ¬ 675511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675539 : Nat.Prime 675539 := by norm_num
theorem hc1675539 : (K28Cubic.c1 : ZMod 675539) ≠ 0 := by decide
theorem hpExp675539 : ¬ 675539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675551 : Nat.Prime 675551 := by norm_num
theorem hc1675551 : (K28Cubic.c1 : ZMod 675551) ≠ 0 := by decide
theorem hpExp675551 : ¬ 675551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675569 : Nat.Prime 675569 := by norm_num
theorem hc1675569 : (K28Cubic.c1 : ZMod 675569) ≠ 0 := by decide
theorem hpExp675569 : ¬ 675569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675581 : Nat.Prime 675581 := by norm_num
theorem hc1675581 : (K28Cubic.c1 : ZMod 675581) ≠ 0 := by decide
theorem hpExp675581 : ¬ 675581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675593 : Nat.Prime 675593 := by norm_num
theorem hc1675593 : (K28Cubic.c1 : ZMod 675593) ≠ 0 := by decide
theorem hpExp675593 : ¬ 675593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675601 : Nat.Prime 675601 := by norm_num
theorem hc1675601 : (K28Cubic.c1 : ZMod 675601) ≠ 0 := by decide
theorem hpExp675601 : ¬ 675601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675607 : Nat.Prime 675607 := by norm_num
theorem hc1675607 : (K28Cubic.c1 : ZMod 675607) ≠ 0 := by decide
theorem hpExp675607 : ¬ 675607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675611 : Nat.Prime 675611 := by norm_num
theorem hc1675611 : (K28Cubic.c1 : ZMod 675611) ≠ 0 := by decide
theorem hpExp675611 : ¬ 675611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675617 : Nat.Prime 675617 := by norm_num
theorem hc1675617 : (K28Cubic.c1 : ZMod 675617) ≠ 0 := by decide
theorem hpExp675617 : ¬ 675617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675643 : Nat.Prime 675643 := by norm_num
theorem hc1675643 : (K28Cubic.c1 : ZMod 675643) ≠ 0 := by decide
theorem hpExp675643 : ¬ 675643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675713 : Nat.Prime 675713 := by norm_num
theorem hc1675713 : (K28Cubic.c1 : ZMod 675713) ≠ 0 := by decide
theorem hpExp675713 : ¬ 675713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675739 : Nat.Prime 675739 := by norm_num
theorem hc1675739 : (K28Cubic.c1 : ZMod 675739) ≠ 0 := by decide
theorem hpExp675739 : ¬ 675739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675751 : Nat.Prime 675751 := by norm_num
theorem hc1675751 : (K28Cubic.c1 : ZMod 675751) ≠ 0 := by decide
theorem hpExp675751 : ¬ 675751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675781 : Nat.Prime 675781 := by norm_num
theorem hc1675781 : (K28Cubic.c1 : ZMod 675781) ≠ 0 := by decide
theorem hpExp675781 : ¬ 675781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675823 : Nat.Prime 675823 := by norm_num
theorem hc1675823 : (K28Cubic.c1 : ZMod 675823) ≠ 0 := by decide
theorem hpExp675823 : ¬ 675823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block54272

/-- Raw-root certificates 54272 through 54527; original columns are stored explicitly. -/
def cert54272 : Fin 256 → RootCert := ![
  { original := ⟨54289, by norm_num⟩, p := 672271, hp := Block54272.hp672271, r := 354956, t := 459299, hrt := by decide, hc1 := Block54272.hc1672271, hpExp := Block54272.hpExp672271, ht := by decide },
  { original := ⟨54290, by norm_num⟩, p := 672293, hp := Block54272.hp672293, r := 96471, t := 388224, hrt := by decide, hc1 := Block54272.hc1672293, hpExp := Block54272.hpExp672293, ht := by decide },
  { original := ⟨54291, by norm_num⟩, p := 672293, hp := Block54272.hp672293, r := 118026, t := 576339, hrt := by decide, hc1 := Block54272.hc1672293, hpExp := Block54272.hpExp672293, ht := by decide },
  { original := ⟨54292, by norm_num⟩, p := 672293, hp := Block54272.hp672293, r := 189291, t := 380023, hrt := by decide, hc1 := Block54272.hc1672293, hpExp := Block54272.hpExp672293, ht := by decide },
  { original := ⟨54293, by norm_num⟩, p := 672311, hp := Block54272.hp672311, r := 227632, t := 267759, hrt := by decide, hc1 := Block54272.hc1672311, hpExp := Block54272.hpExp672311, ht := by decide },
  { original := ⟨54294, by norm_num⟩, p := 672317, hp := Block54272.hp672317, r := 194544, t := 614561, hrt := by decide, hc1 := Block54272.hc1672317, hpExp := Block54272.hpExp672317, ht := by decide },
  { original := ⟨54295, by norm_num⟩, p := 672341, hp := Block54272.hp672341, r := 434234, t := 297495, hrt := by decide, hc1 := Block54272.hc1672341, hpExp := Block54272.hpExp672341, ht := by decide },
  { original := ⟨54296, by norm_num⟩, p := 672349, hp := Block54272.hp672349, r := 394637, t := 77123, hrt := by decide, hc1 := Block54272.hc1672349, hpExp := Block54272.hpExp672349, ht := by decide },
  { original := ⟨54297, by norm_num⟩, p := 672379, hp := Block54272.hp672379, r := 68904, t := 187708, hrt := by decide, hc1 := Block54272.hc1672379, hpExp := Block54272.hpExp672379, ht := by decide },
  { original := ⟨54298, by norm_num⟩, p := 672439, hp := Block54272.hp672439, r := 275661, t := 63329, hrt := by decide, hc1 := Block54272.hc1672439, hpExp := Block54272.hpExp672439, ht := by decide },
  { original := ⟨54299, by norm_num⟩, p := 672443, hp := Block54272.hp672443, r := 667175, t := 575587, hrt := by decide, hc1 := Block54272.hc1672443, hpExp := Block54272.hpExp672443, ht := by decide },
  { original := ⟨54300, by norm_num⟩, p := 672473, hp := Block54272.hp672473, r := 294653, t := 623006, hrt := by decide, hc1 := Block54272.hc1672473, hpExp := Block54272.hpExp672473, ht := by decide },
  { original := ⟨54301, by norm_num⟩, p := 672493, hp := Block54272.hp672493, r := 23262, t := 529686, hrt := by decide, hc1 := Block54272.hc1672493, hpExp := Block54272.hpExp672493, ht := by decide },
  { original := ⟨54302, by norm_num⟩, p := 672493, hp := Block54272.hp672493, r := 97911, t := 625339, hrt := by decide, hc1 := Block54272.hc1672493, hpExp := Block54272.hpExp672493, ht := by decide },
  { original := ⟨54303, by norm_num⟩, p := 672493, hp := Block54272.hp672493, r := 620123, t := 189961, hrt := by decide, hc1 := Block54272.hc1672493, hpExp := Block54272.hpExp672493, ht := by decide },
  { original := ⟨54304, by norm_num⟩, p := 672499, hp := Block54272.hp672499, r := 383296, t := 592093, hrt := by decide, hc1 := Block54272.hc1672499, hpExp := Block54272.hpExp672499, ht := by decide },
  { original := ⟨54305, by norm_num⟩, p := 672521, hp := Block54272.hp672521, r := 149928, t := 636410, hrt := by decide, hc1 := Block54272.hc1672521, hpExp := Block54272.hpExp672521, ht := by decide },
  { original := ⟨54306, by norm_num⟩, p := 672521, hp := Block54272.hp672521, r := 152736, t := 45864, hrt := by decide, hc1 := Block54272.hc1672521, hpExp := Block54272.hpExp672521, ht := by decide },
  { original := ⟨54307, by norm_num⟩, p := 672521, hp := Block54272.hp672521, r := 625152, t := 662768, hrt := by decide, hc1 := Block54272.hc1672521, hpExp := Block54272.hpExp672521, ht := by decide },
  { original := ⟨54308, by norm_num⟩, p := 672557, hp := Block54272.hp672557, r := 123571, t := 313586, hrt := by decide, hc1 := Block54272.hc1672557, hpExp := Block54272.hpExp672557, ht := by decide },
  { original := ⟨54309, by norm_num⟩, p := 672557, hp := Block54272.hp672557, r := 137960, t := 628784, hrt := by decide, hc1 := Block54272.hc1672557, hpExp := Block54272.hpExp672557, ht := by decide },
  { original := ⟨54310, by norm_num⟩, p := 672557, hp := Block54272.hp672557, r := 290255, t := 402744, hrt := by decide, hc1 := Block54272.hc1672557, hpExp := Block54272.hpExp672557, ht := by decide },
  { original := ⟨54311, by norm_num⟩, p := 672593, hp := Block54272.hp672593, r := 72082, t := 441939, hrt := by decide, hc1 := Block54272.hc1672593, hpExp := Block54272.hpExp672593, ht := by decide },
  { original := ⟨54312, by norm_num⟩, p := 672643, hp := Block54272.hp672643, r := 515955, t := 487678, hrt := by decide, hc1 := Block54272.hc1672643, hpExp := Block54272.hpExp672643, ht := by decide },
  { original := ⟨54313, by norm_num⟩, p := 672667, hp := Block54272.hp672667, r := 537018, t := 474259, hrt := by decide, hc1 := Block54272.hc1672667, hpExp := Block54272.hpExp672667, ht := by decide },
  { original := ⟨54314, by norm_num⟩, p := 672703, hp := Block54272.hp672703, r := 229971, t := 231475, hrt := by decide, hc1 := Block54272.hc1672703, hpExp := Block54272.hpExp672703, ht := by decide },
  { original := ⟨54315, by norm_num⟩, p := 672743, hp := Block54272.hp672743, r := 114768, t := 498929, hrt := by decide, hc1 := Block54272.hc1672743, hpExp := Block54272.hpExp672743, ht := by decide },
  { original := ⟨54316, by norm_num⟩, p := 672757, hp := Block54272.hp672757, r := 360100, t := 478620, hrt := by decide, hc1 := Block54272.hc1672757, hpExp := Block54272.hpExp672757, ht := by decide },
  { original := ⟨54317, by norm_num⟩, p := 672757, hp := Block54272.hp672757, r := 460743, t := 514563, hrt := by decide, hc1 := Block54272.hc1672757, hpExp := Block54272.hpExp672757, ht := by decide },
  { original := ⟨54318, by norm_num⟩, p := 672757, hp := Block54272.hp672757, r := 603134, t := 352331, hrt := by decide, hc1 := Block54272.hc1672757, hpExp := Block54272.hpExp672757, ht := by decide },
  { original := ⟨54319, by norm_num⟩, p := 672767, hp := Block54272.hp672767, r := 380327, t := 297949, hrt := by decide, hc1 := Block54272.hc1672767, hpExp := Block54272.hpExp672767, ht := by decide },
  { original := ⟨54320, by norm_num⟩, p := 672779, hp := Block54272.hp672779, r := 24963, t := 665508, hrt := by decide, hc1 := Block54272.hc1672779, hpExp := Block54272.hpExp672779, ht := by decide },
  { original := ⟨54321, by norm_num⟩, p := 672781, hp := Block54272.hp672781, r := 415282, t := 103721, hrt := by decide, hc1 := Block54272.hc1672781, hpExp := Block54272.hpExp672781, ht := by decide },
  { original := ⟨54322, by norm_num⟩, p := 672803, hp := Block54272.hp672803, r := 267301, t := 584744, hrt := by decide, hc1 := Block54272.hc1672803, hpExp := Block54272.hpExp672803, ht := by decide },
  { original := ⟨54323, by norm_num⟩, p := 672803, hp := Block54272.hp672803, r := 401285, t := 68998, hrt := by decide, hc1 := Block54272.hc1672803, hpExp := Block54272.hpExp672803, ht := by decide },
  { original := ⟨54324, by norm_num⟩, p := 672803, hp := Block54272.hp672803, r := 512366, t := 19061, hrt := by decide, hc1 := Block54272.hc1672803, hpExp := Block54272.hpExp672803, ht := by decide },
  { original := ⟨54325, by norm_num⟩, p := 672827, hp := Block54272.hp672827, r := 485759, t := 104352, hrt := by decide, hc1 := Block54272.hc1672827, hpExp := Block54272.hpExp672827, ht := by decide },
  { original := ⟨54326, by norm_num⟩, p := 672863, hp := Block54272.hp672863, r := 63664, t := 433455, hrt := by decide, hc1 := Block54272.hc1672863, hpExp := Block54272.hpExp672863, ht := by decide },
  { original := ⟨54327, by norm_num⟩, p := 672863, hp := Block54272.hp672863, r := 136108, t := 223779, hrt := by decide, hc1 := Block54272.hc1672863, hpExp := Block54272.hpExp672863, ht := by decide },
  { original := ⟨54328, by norm_num⟩, p := 672863, hp := Block54272.hp672863, r := 167167, t := 15629, hrt := by decide, hc1 := Block54272.hc1672863, hpExp := Block54272.hpExp672863, ht := by decide },
  { original := ⟨54329, by norm_num⟩, p := 672871, hp := Block54272.hp672871, r := 17709, t := 1385, hrt := by decide, hc1 := Block54272.hc1672871, hpExp := Block54272.hpExp672871, ht := by decide },
  { original := ⟨54330, by norm_num⟩, p := 672883, hp := Block54272.hp672883, r := 652176, t := 641357, hrt := by decide, hc1 := Block54272.hc1672883, hpExp := Block54272.hpExp672883, ht := by decide },
  { original := ⟨54331, by norm_num⟩, p := 672901, hp := Block54272.hp672901, r := 143520, t := 148178, hrt := by decide, hc1 := Block54272.hc1672901, hpExp := Block54272.hpExp672901, ht := by decide },
  { original := ⟨54332, by norm_num⟩, p := 672913, hp := Block54272.hp672913, r := 264292, t := 594245, hrt := by decide, hc1 := Block54272.hc1672913, hpExp := Block54272.hpExp672913, ht := by decide },
  { original := ⟨54333, by norm_num⟩, p := 672943, hp := Block54272.hp672943, r := 20216, t := 7875, hrt := by decide, hc1 := Block54272.hc1672943, hpExp := Block54272.hpExp672943, ht := by decide },
  { original := ⟨54334, by norm_num⟩, p := 672967, hp := Block54272.hp672967, r := 234859, t := 569551, hrt := by decide, hc1 := Block54272.hc1672967, hpExp := Block54272.hpExp672967, ht := by decide },
  { original := ⟨54335, by norm_num⟩, p := 672977, hp := Block54272.hp672977, r := 364746, t := 163079, hrt := by decide, hc1 := Block54272.hc1672977, hpExp := Block54272.hpExp672977, ht := by decide },
  { original := ⟨54336, by norm_num⟩, p := 672977, hp := Block54272.hp672977, r := 500407, t := 380309, hrt := by decide, hc1 := Block54272.hc1672977, hpExp := Block54272.hpExp672977, ht := by decide },
  { original := ⟨54337, by norm_num⟩, p := 672977, hp := Block54272.hp672977, r := 554309, t := 129589, hrt := by decide, hc1 := Block54272.hc1672977, hpExp := Block54272.hpExp672977, ht := by decide },
  { original := ⟨54338, by norm_num⟩, p := 672983, hp := Block54272.hp672983, r := 145427, t := 429553, hrt := by decide, hc1 := Block54272.hc1672983, hpExp := Block54272.hpExp672983, ht := by decide },
  { original := ⟨54339, by norm_num⟩, p := 672983, hp := Block54272.hp672983, r := 391177, t := 605257, hrt := by decide, hc1 := Block54272.hc1672983, hpExp := Block54272.hpExp672983, ht := by decide },
  { original := ⟨54340, by norm_num⟩, p := 672983, hp := Block54272.hp672983, r := 491768, t := 311156, hrt := by decide, hc1 := Block54272.hc1672983, hpExp := Block54272.hpExp672983, ht := by decide },
  { original := ⟨54341, by norm_num⟩, p := 673063, hp := Block54272.hp673063, r := 99110, t := 604001, hrt := by decide, hc1 := Block54272.hc1673063, hpExp := Block54272.hpExp673063, ht := by decide },
  { original := ⟨54342, by norm_num⟩, p := 673069, hp := Block54272.hp673069, r := 480400, t := 63697, hrt := by decide, hc1 := Block54272.hc1673069, hpExp := Block54272.hpExp673069, ht := by decide },
  { original := ⟨54343, by norm_num⟩, p := 673073, hp := Block54272.hp673073, r := 644362, t := 129703, hrt := by decide, hc1 := Block54272.hc1673073, hpExp := Block54272.hpExp673073, ht := by decide },
  { original := ⟨54344, by norm_num⟩, p := 673093, hp := Block54272.hp673093, r := 482216, t := 519891, hrt := by decide, hc1 := Block54272.hc1673093, hpExp := Block54272.hpExp673093, ht := by decide },
  { original := ⟨54345, by norm_num⟩, p := 673109, hp := Block54272.hp673109, r := 648680, t := 129443, hrt := by decide, hc1 := Block54272.hc1673109, hpExp := Block54272.hpExp673109, ht := by decide },
  { original := ⟨54346, by norm_num⟩, p := 673117, hp := Block54272.hp673117, r := 280557, t := 258418, hrt := by decide, hc1 := Block54272.hc1673117, hpExp := Block54272.hpExp673117, ht := by decide },
  { original := ⟨54347, by norm_num⟩, p := 673117, hp := Block54272.hp673117, r := 507470, t := 278470, hrt := by decide, hc1 := Block54272.hc1673117, hpExp := Block54272.hpExp673117, ht := by decide },
  { original := ⟨54348, by norm_num⟩, p := 673117, hp := Block54272.hp673117, r := 532930, t := 136229, hrt := by decide, hc1 := Block54272.hc1673117, hpExp := Block54272.hpExp673117, ht := by decide },
  { original := ⟨54349, by norm_num⟩, p := 673121, hp := Block54272.hp673121, r := 17472, t := 571333, hrt := by decide, hc1 := Block54272.hc1673121, hpExp := Block54272.hpExp673121, ht := by decide },
  { original := ⟨54350, by norm_num⟩, p := 673129, hp := Block54272.hp673129, r := 10522, t := 126737, hrt := by decide, hc1 := Block54272.hc1673129, hpExp := Block54272.hpExp673129, ht := by decide },
  { original := ⟨54351, by norm_num⟩, p := 673193, hp := Block54272.hp673193, r := 658034, t := 524579, hrt := by decide, hc1 := Block54272.hc1673193, hpExp := Block54272.hpExp673193, ht := by decide },
  { original := ⟨54352, by norm_num⟩, p := 673201, hp := Block54272.hp673201, r := 53538, t := 57753, hrt := by decide, hc1 := Block54272.hc1673201, hpExp := Block54272.hpExp673201, ht := by decide },
  { original := ⟨54353, by norm_num⟩, p := 673201, hp := Block54272.hp673201, r := 294754, t := 341871, hrt := by decide, hc1 := Block54272.hc1673201, hpExp := Block54272.hpExp673201, ht := by decide },
  { original := ⟨54354, by norm_num⟩, p := 673201, hp := Block54272.hp673201, r := 643416, t := 273577, hrt := by decide, hc1 := Block54272.hc1673201, hpExp := Block54272.hpExp673201, ht := by decide },
  { original := ⟨54355, by norm_num⟩, p := 673207, hp := Block54272.hp673207, r := 303185, t := 671887, hrt := by decide, hc1 := Block54272.hc1673207, hpExp := Block54272.hpExp673207, ht := by decide },
  { original := ⟨54356, by norm_num⟩, p := 673223, hp := Block54272.hp673223, r := 524655, t := 156578, hrt := by decide, hc1 := Block54272.hc1673223, hpExp := Block54272.hpExp673223, ht := by decide },
  { original := ⟨54357, by norm_num⟩, p := 673241, hp := Block54272.hp673241, r := 251589, t := 638547, hrt := by decide, hc1 := Block54272.hc1673241, hpExp := Block54272.hpExp673241, ht := by decide },
  { original := ⟨54358, by norm_num⟩, p := 673241, hp := Block54272.hp673241, r := 338547, t := 363797, hrt := by decide, hc1 := Block54272.hc1673241, hpExp := Block54272.hpExp673241, ht := by decide },
  { original := ⟨54359, by norm_num⟩, p := 673241, hp := Block54272.hp673241, r := 623519, t := 344138, hrt := by decide, hc1 := Block54272.hc1673241, hpExp := Block54272.hpExp673241, ht := by decide },
  { original := ⟨54360, by norm_num⟩, p := 673247, hp := Block54272.hp673247, r := 13581, t := 275476, hrt := by decide, hc1 := Block54272.hc1673247, hpExp := Block54272.hpExp673247, ht := by decide },
  { original := ⟨54361, by norm_num⟩, p := 673247, hp := Block54272.hp673247, r := 340147, t := 268404, hrt := by decide, hc1 := Block54272.hc1673247, hpExp := Block54272.hpExp673247, ht := by decide },
  { original := ⟨54362, by norm_num⟩, p := 673247, hp := Block54272.hp673247, r := 455857, t := 129367, hrt := by decide, hc1 := Block54272.hc1673247, hpExp := Block54272.hpExp673247, ht := by decide },
  { original := ⟨54363, by norm_num⟩, p := 673271, hp := Block54272.hp673271, r := 175033, t := 1208, hrt := by decide, hc1 := Block54272.hc1673271, hpExp := Block54272.hpExp673271, ht := by decide },
  { original := ⟨54364, by norm_num⟩, p := 673273, hp := Block54272.hp673273, r := 259140, t := 128868, hrt := by decide, hc1 := Block54272.hc1673273, hpExp := Block54272.hpExp673273, ht := by decide },
  { original := ⟨54365, by norm_num⟩, p := 673297, hp := Block54272.hp673297, r := 330618, t := 231239, hrt := by decide, hc1 := Block54272.hc1673297, hpExp := Block54272.hpExp673297, ht := by decide },
  { original := ⟨54366, by norm_num⟩, p := 673313, hp := Block54272.hp673313, r := 365936, t := 380186, hrt := by decide, hc1 := Block54272.hc1673313, hpExp := Block54272.hpExp673313, ht := by decide },
  { original := ⟨54367, by norm_num⟩, p := 673313, hp := Block54272.hp673313, r := 417772, t := 403018, hrt := by decide, hc1 := Block54272.hc1673313, hpExp := Block54272.hpExp673313, ht := by decide },
  { original := ⟨54368, by norm_num⟩, p := 673313, hp := Block54272.hp673313, r := 507331, t := 563422, hrt := by decide, hc1 := Block54272.hc1673313, hpExp := Block54272.hpExp673313, ht := by decide },
  { original := ⟨54369, by norm_num⟩, p := 673327, hp := Block54272.hp673327, r := 331381, t := 288136, hrt := by decide, hc1 := Block54272.hc1673327, hpExp := Block54272.hpExp673327, ht := by decide },
  { original := ⟨54370, by norm_num⟩, p := 673327, hp := Block54272.hp673327, r := 390362, t := 668401, hrt := by decide, hc1 := Block54272.hc1673327, hpExp := Block54272.hpExp673327, ht := by decide },
  { original := ⟨54371, by norm_num⟩, p := 673327, hp := Block54272.hp673327, r := 517515, t := 390117, hrt := by decide, hc1 := Block54272.hc1673327, hpExp := Block54272.hpExp673327, ht := by decide },
  { original := ⟨54372, by norm_num⟩, p := 673339, hp := Block54272.hp673339, r := 54139, t := 652498, hrt := by decide, hc1 := Block54272.hc1673339, hpExp := Block54272.hpExp673339, ht := by decide },
  { original := ⟨54373, by norm_num⟩, p := 673381, hp := Block54272.hp673381, r := 119228, t := 441174, hrt := by decide, hc1 := Block54272.hc1673381, hpExp := Block54272.hpExp673381, ht := by decide },
  { original := ⟨54374, by norm_num⟩, p := 673397, hp := Block54272.hp673397, r := 370212, t := 51058, hrt := by decide, hc1 := Block54272.hc1673397, hpExp := Block54272.hpExp673397, ht := by decide },
  { original := ⟨54375, by norm_num⟩, p := 673399, hp := Block54272.hp673399, r := 572478, t := 318948, hrt := by decide, hc1 := Block54272.hc1673399, hpExp := Block54272.hpExp673399, ht := by decide },
  { original := ⟨54376, by norm_num⟩, p := 673403, hp := Block54272.hp673403, r := 227123, t := 300814, hrt := by decide, hc1 := Block54272.hc1673403, hpExp := Block54272.hpExp673403, ht := by decide },
  { original := ⟨54377, by norm_num⟩, p := 673403, hp := Block54272.hp673403, r := 296376, t := 127172, hrt := by decide, hc1 := Block54272.hc1673403, hpExp := Block54272.hpExp673403, ht := by decide },
  { original := ⟨54378, by norm_num⟩, p := 673403, hp := Block54272.hp673403, r := 631998, t := 245417, hrt := by decide, hc1 := Block54272.hc1673403, hpExp := Block54272.hpExp673403, ht := by decide },
  { original := ⟨54379, by norm_num⟩, p := 673411, hp := Block54272.hp673411, r := 107916, t := 268718, hrt := by decide, hc1 := Block54272.hc1673411, hpExp := Block54272.hpExp673411, ht := by decide },
  { original := ⟨54380, by norm_num⟩, p := 673427, hp := Block54272.hp673427, r := 494130, t := 89634, hrt := by decide, hc1 := Block54272.hc1673427, hpExp := Block54272.hpExp673427, ht := by decide },
  { original := ⟨54381, by norm_num⟩, p := 673429, hp := Block54272.hp673429, r := 262358, t := 650091, hrt := by decide, hc1 := Block54272.hc1673429, hpExp := Block54272.hpExp673429, ht := by decide },
  { original := ⟨54382, by norm_num⟩, p := 673441, hp := Block54272.hp673441, r := 413229, t := 123895, hrt := by decide, hc1 := Block54272.hc1673441, hpExp := Block54272.hpExp673441, ht := by decide },
  { original := ⟨54383, by norm_num⟩, p := 673457, hp := Block54272.hp673457, r := 466498, t := 345937, hrt := by decide, hc1 := Block54272.hc1673457, hpExp := Block54272.hpExp673457, ht := by decide },
  { original := ⟨54384, by norm_num⟩, p := 673459, hp := Block54272.hp673459, r := 312735, t := 538375, hrt := by decide, hc1 := Block54272.hc1673459, hpExp := Block54272.hpExp673459, ht := by decide },
  { original := ⟨54385, by norm_num⟩, p := 673499, hp := Block54272.hp673499, r := 12528, t := 43407, hrt := by decide, hc1 := Block54272.hc1673499, hpExp := Block54272.hpExp673499, ht := by decide },
  { original := ⟨54386, by norm_num⟩, p := 673499, hp := Block54272.hp673499, r := 347972, t := 653124, hrt := by decide, hc1 := Block54272.hc1673499, hpExp := Block54272.hpExp673499, ht := by decide },
  { original := ⟨54387, by norm_num⟩, p := 673499, hp := Block54272.hp673499, r := 622995, t := 650467, hrt := by decide, hc1 := Block54272.hc1673499, hpExp := Block54272.hpExp673499, ht := by decide },
  { original := ⟨54388, by norm_num⟩, p := 673513, hp := Block54272.hp673513, r := 99977, t := 508182, hrt := by decide, hc1 := Block54272.hc1673513, hpExp := Block54272.hpExp673513, ht := by decide },
  { original := ⟨54389, by norm_num⟩, p := 673529, hp := Block54272.hp673529, r := 24499, t := 287538, hrt := by decide, hc1 := Block54272.hc1673529, hpExp := Block54272.hpExp673529, ht := by decide },
  { original := ⟨54390, by norm_num⟩, p := 673567, hp := Block54272.hp673567, r := 509913, t := 22173, hrt := by decide, hc1 := Block54272.hc1673567, hpExp := Block54272.hpExp673567, ht := by decide },
  { original := ⟨54391, by norm_num⟩, p := 673573, hp := Block54272.hp673573, r := 612109, t := 58565, hrt := by decide, hc1 := Block54272.hc1673573, hpExp := Block54272.hpExp673573, ht := by decide },
  { original := ⟨54392, by norm_num⟩, p := 673579, hp := Block54272.hp673579, r := 531115, t := 639254, hrt := by decide, hc1 := Block54272.hc1673579, hpExp := Block54272.hpExp673579, ht := by decide },
  { original := ⟨54393, by norm_num⟩, p := 673609, hp := Block54272.hp673609, r := 661275, t := 293333, hrt := by decide, hc1 := Block54272.hc1673609, hpExp := Block54272.hpExp673609, ht := by decide },
  { original := ⟨54394, by norm_num⟩, p := 673613, hp := Block54272.hp673613, r := 89078, t := 607792, hrt := by decide, hc1 := Block54272.hc1673613, hpExp := Block54272.hpExp673613, ht := by decide },
  { original := ⟨54395, by norm_num⟩, p := 673613, hp := Block54272.hp673613, r := 223380, t := 671770, hrt := by decide, hc1 := Block54272.hc1673613, hpExp := Block54272.hpExp673613, ht := by decide },
  { original := ⟨54396, by norm_num⟩, p := 673613, hp := Block54272.hp673613, r := 522925, t := 67664, hrt := by decide, hc1 := Block54272.hc1673613, hpExp := Block54272.hpExp673613, ht := by decide },
  { original := ⟨54397, by norm_num⟩, p := 673619, hp := Block54272.hp673619, r := 152916, t := 584083, hrt := by decide, hc1 := Block54272.hc1673619, hpExp := Block54272.hpExp673619, ht := by decide },
  { original := ⟨54398, by norm_num⟩, p := 673619, hp := Block54272.hp673619, r := 499098, t := 347777, hrt := by decide, hc1 := Block54272.hc1673619, hpExp := Block54272.hpExp673619, ht := by decide },
  { original := ⟨54399, by norm_num⟩, p := 673619, hp := Block54272.hp673619, r := 644317, t := 415378, hrt := by decide, hc1 := Block54272.hc1673619, hpExp := Block54272.hpExp673619, ht := by decide },
  { original := ⟨54400, by norm_num⟩, p := 673637, hp := Block54272.hp673637, r := 55850, t := 313006, hrt := by decide, hc1 := Block54272.hc1673637, hpExp := Block54272.hpExp673637, ht := by decide },
  { original := ⟨54401, by norm_num⟩, p := 673637, hp := Block54272.hp673637, r := 334851, t := 453231, hrt := by decide, hc1 := Block54272.hc1673637, hpExp := Block54272.hpExp673637, ht := by decide },
  { original := ⟨54402, by norm_num⟩, p := 673637, hp := Block54272.hp673637, r := 533594, t := 581037, hrt := by decide, hc1 := Block54272.hc1673637, hpExp := Block54272.hpExp673637, ht := by decide },
  { original := ⟨54403, by norm_num⟩, p := 673639, hp := Block54272.hp673639, r := 350, t := 282369, hrt := by decide, hc1 := Block54272.hc1673639, hpExp := Block54272.hpExp673639, ht := by decide },
  { original := ⟨54404, by norm_num⟩, p := 673639, hp := Block54272.hp673639, r := 345677, t := 666526, hrt := by decide, hc1 := Block54272.hc1673639, hpExp := Block54272.hpExp673639, ht := by decide },
  { original := ⟨54405, by norm_num⟩, p := 673639, hp := Block54272.hp673639, r := 463130, t := 398383, hrt := by decide, hc1 := Block54272.hc1673639, hpExp := Block54272.hpExp673639, ht := by decide },
  { original := ⟨54406, by norm_num⟩, p := 673643, hp := Block54272.hp673643, r := 307193, t := 252083, hrt := by decide, hc1 := Block54272.hc1673643, hpExp := Block54272.hpExp673643, ht := by decide },
  { original := ⟨54407, by norm_num⟩, p := 673649, hp := Block54272.hp673649, r := 171776, t := 248632, hrt := by decide, hc1 := Block54272.hc1673649, hpExp := Block54272.hpExp673649, ht := by decide },
  { original := ⟨54408, by norm_num⟩, p := 673669, hp := Block54272.hp673669, r := 523411, t := 388005, hrt := by decide, hc1 := Block54272.hc1673669, hpExp := Block54272.hpExp673669, ht := by decide },
  { original := ⟨54409, by norm_num⟩, p := 673747, hp := Block54272.hp673747, r := 583494, t := 177985, hrt := by decide, hc1 := Block54272.hc1673747, hpExp := Block54272.hpExp673747, ht := by decide },
  { original := ⟨54410, by norm_num⟩, p := 673787, hp := Block54272.hp673787, r := 115285, t := 134291, hrt := by decide, hc1 := Block54272.hc1673787, hpExp := Block54272.hpExp673787, ht := by decide },
  { original := ⟨54411, by norm_num⟩, p := 673787, hp := Block54272.hp673787, r := 539534, t := 30863, hrt := by decide, hc1 := Block54272.hc1673787, hpExp := Block54272.hpExp673787, ht := by decide },
  { original := ⟨54412, by norm_num⟩, p := 673787, hp := Block54272.hp673787, r := 569389, t := 508633, hrt := by decide, hc1 := Block54272.hc1673787, hpExp := Block54272.hpExp673787, ht := by decide },
  { original := ⟨54413, by norm_num⟩, p := 673793, hp := Block54272.hp673793, r := 529183, t := 467465, hrt := by decide, hc1 := Block54272.hc1673793, hpExp := Block54272.hpExp673793, ht := by decide },
  { original := ⟨54414, by norm_num⟩, p := 673811, hp := Block54272.hp673811, r := 194764, t := 14097, hrt := by decide, hc1 := Block54272.hc1673811, hpExp := Block54272.hpExp673811, ht := by decide },
  { original := ⟨54415, by norm_num⟩, p := 673811, hp := Block54272.hp673811, r := 302509, t := 401000, hrt := by decide, hc1 := Block54272.hc1673811, hpExp := Block54272.hpExp673811, ht := by decide },
  { original := ⟨54416, by norm_num⟩, p := 673811, hp := Block54272.hp673811, r := 399245, t := 258714, hrt := by decide, hc1 := Block54272.hc1673811, hpExp := Block54272.hpExp673811, ht := by decide },
  { original := ⟨54417, by norm_num⟩, p := 673837, hp := Block54272.hp673837, r := 387924, t := 279021, hrt := by decide, hc1 := Block54272.hc1673837, hpExp := Block54272.hpExp673837, ht := by decide },
  { original := ⟨54418, by norm_num⟩, p := 673879, hp := Block54272.hp673879, r := 504005, t := 513956, hrt := by decide, hc1 := Block54272.hc1673879, hpExp := Block54272.hpExp673879, ht := by decide },
  { original := ⟨54419, by norm_num⟩, p := 673891, hp := Block54272.hp673891, r := 651558, t := 85351, hrt := by decide, hc1 := Block54272.hc1673891, hpExp := Block54272.hpExp673891, ht := by decide },
  { original := ⟨54420, by norm_num⟩, p := 673921, hp := Block54272.hp673921, r := 510308, t := 437782, hrt := by decide, hc1 := Block54272.hc1673921, hpExp := Block54272.hpExp673921, ht := by decide },
  { original := ⟨54421, by norm_num⟩, p := 673943, hp := Block54272.hp673943, r := 622211, t := 564237, hrt := by decide, hc1 := Block54272.hc1673943, hpExp := Block54272.hpExp673943, ht := by decide },
  { original := ⟨54422, by norm_num⟩, p := 673951, hp := Block54272.hp673951, r := 595093, t := 398550, hrt := by decide, hc1 := Block54272.hc1673951, hpExp := Block54272.hpExp673951, ht := by decide },
  { original := ⟨54423, by norm_num⟩, p := 673991, hp := Block54272.hp673991, r := 616941, t := 341502, hrt := by decide, hc1 := Block54272.hc1673991, hpExp := Block54272.hpExp673991, ht := by decide },
  { original := ⟨54424, by norm_num⟩, p := 674017, hp := Block54272.hp674017, r := 35358, t := 482868, hrt := by decide, hc1 := Block54272.hc1674017, hpExp := Block54272.hpExp674017, ht := by decide },
  { original := ⟨54425, by norm_num⟩, p := 674057, hp := Block54272.hp674057, r := 115455, t := 545798, hrt := by decide, hc1 := Block54272.hc1674057, hpExp := Block54272.hpExp674057, ht := by decide },
  { original := ⟨54426, by norm_num⟩, p := 674059, hp := Block54272.hp674059, r := 201626, t := 237336, hrt := by decide, hc1 := Block54272.hc1674059, hpExp := Block54272.hpExp674059, ht := by decide },
  { original := ⟨54427, by norm_num⟩, p := 674071, hp := Block54272.hp674071, r := 487494, t := 662414, hrt := by decide, hc1 := Block54272.hc1674071, hpExp := Block54272.hpExp674071, ht := by decide },
  { original := ⟨54428, by norm_num⟩, p := 674117, hp := Block54272.hp674117, r := 518862, t := 561253, hrt := by decide, hc1 := Block54272.hc1674117, hpExp := Block54272.hpExp674117, ht := by decide },
  { original := ⟨54429, by norm_num⟩, p := 674131, hp := Block54272.hp674131, r := 335259, t := 39386, hrt := by decide, hc1 := Block54272.hc1674131, hpExp := Block54272.hpExp674131, ht := by decide },
  { original := ⟨54430, by norm_num⟩, p := 674161, hp := Block54272.hp674161, r := 167367, t := 388643, hrt := by decide, hc1 := Block54272.hc1674161, hpExp := Block54272.hpExp674161, ht := by decide },
  { original := ⟨54431, by norm_num⟩, p := 674173, hp := Block54272.hp674173, r := 478173, t := 631135, hrt := by decide, hc1 := Block54272.hc1674173, hpExp := Block54272.hpExp674173, ht := by decide },
  { original := ⟨54432, by norm_num⟩, p := 674183, hp := Block54272.hp674183, r := 405313, t := 63264, hrt := by decide, hc1 := Block54272.hc1674183, hpExp := Block54272.hpExp674183, ht := by decide },
  { original := ⟨54433, by norm_num⟩, p := 674231, hp := Block54272.hp674231, r := 357885, t := 559467, hrt := by decide, hc1 := Block54272.hc1674231, hpExp := Block54272.hpExp674231, ht := by decide },
  { original := ⟨54434, by norm_num⟩, p := 674239, hp := Block54272.hp674239, r := 649567, t := 559857, hrt := by decide, hc1 := Block54272.hc1674239, hpExp := Block54272.hpExp674239, ht := by decide },
  { original := ⟨54435, by norm_num⟩, p := 674249, hp := Block54272.hp674249, r := 322682, t := 337654, hrt := by decide, hc1 := Block54272.hc1674249, hpExp := Block54272.hpExp674249, ht := by decide },
  { original := ⟨54436, by norm_num⟩, p := 674263, hp := Block54272.hp674263, r := 90527, t := 76804, hrt := by decide, hc1 := Block54272.hc1674263, hpExp := Block54272.hpExp674263, ht := by decide },
  { original := ⟨54437, by norm_num⟩, p := 674269, hp := Block54272.hp674269, r := 61848, t := 10485, hrt := by decide, hc1 := Block54272.hc1674269, hpExp := Block54272.hpExp674269, ht := by decide },
  { original := ⟨54438, by norm_num⟩, p := 674269, hp := Block54272.hp674269, r := 73020, t := 635529, hrt := by decide, hc1 := Block54272.hc1674269, hpExp := Block54272.hpExp674269, ht := by decide },
  { original := ⟨54439, by norm_num⟩, p := 674269, hp := Block54272.hp674269, r := 102127, t := 28255, hrt := by decide, hc1 := Block54272.hc1674269, hpExp := Block54272.hpExp674269, ht := by decide },
  { original := ⟨54440, by norm_num⟩, p := 674321, hp := Block54272.hp674321, r := 97633, t := 377012, hrt := by decide, hc1 := Block54272.hc1674321, hpExp := Block54272.hpExp674321, ht := by decide },
  { original := ⟨54441, by norm_num⟩, p := 674321, hp := Block54272.hp674321, r := 295900, t := 390346, hrt := by decide, hc1 := Block54272.hc1674321, hpExp := Block54272.hpExp674321, ht := by decide },
  { original := ⟨54442, by norm_num⟩, p := 674321, hp := Block54272.hp674321, r := 490119, t := 581284, hrt := by decide, hc1 := Block54272.hc1674321, hpExp := Block54272.hpExp674321, ht := by decide },
  { original := ⟨54443, by norm_num⟩, p := 674357, hp := Block54272.hp674357, r := 123853, t := 473308, hrt := by decide, hc1 := Block54272.hc1674357, hpExp := Block54272.hpExp674357, ht := by decide },
  { original := ⟨54444, by norm_num⟩, p := 674363, hp := Block54272.hp674363, r := 241006, t := 672124, hrt := by decide, hc1 := Block54272.hc1674363, hpExp := Block54272.hpExp674363, ht := by decide },
  { original := ⟨54445, by norm_num⟩, p := 674371, hp := Block54272.hp674371, r := 315635, t := 617741, hrt := by decide, hc1 := Block54272.hc1674371, hpExp := Block54272.hpExp674371, ht := by decide },
  { original := ⟨54446, by norm_num⟩, p := 674371, hp := Block54272.hp674371, r := 450521, t := 513842, hrt := by decide, hc1 := Block54272.hc1674371, hpExp := Block54272.hpExp674371, ht := by decide },
  { original := ⟨54447, by norm_num⟩, p := 674371, hp := Block54272.hp674371, r := 523085, t := 217159, hrt := by decide, hc1 := Block54272.hc1674371, hpExp := Block54272.hpExp674371, ht := by decide },
  { original := ⟨54448, by norm_num⟩, p := 674419, hp := Block54272.hp674419, r := 336414, t := 30644, hrt := by decide, hc1 := Block54272.hc1674419, hpExp := Block54272.hpExp674419, ht := by decide },
  { original := ⟨54449, by norm_num⟩, p := 674461, hp := Block54272.hp674461, r := 104977, t := 365051, hrt := by decide, hc1 := Block54272.hc1674461, hpExp := Block54272.hpExp674461, ht := by decide },
  { original := ⟨54450, by norm_num⟩, p := 674483, hp := Block54272.hp674483, r := 105990, t := 139425, hrt := by decide, hc1 := Block54272.hc1674483, hpExp := Block54272.hpExp674483, ht := by decide },
  { original := ⟨54451, by norm_num⟩, p := 674483, hp := Block54272.hp674483, r := 195272, t := 133950, hrt := by decide, hc1 := Block54272.hc1674483, hpExp := Block54272.hpExp674483, ht := by decide },
  { original := ⟨54452, by norm_num⟩, p := 674483, hp := Block54272.hp674483, r := 351484, t := 401108, hrt := by decide, hc1 := Block54272.hc1674483, hpExp := Block54272.hpExp674483, ht := by decide },
  { original := ⟨54453, by norm_num⟩, p := 674533, hp := Block54272.hp674533, r := 119298, t := 237672, hrt := by decide, hc1 := Block54272.hc1674533, hpExp := Block54272.hpExp674533, ht := by decide },
  { original := ⟨54454, by norm_num⟩, p := 674533, hp := Block54272.hp674533, r := 286532, t := 448292, hrt := by decide, hc1 := Block54272.hc1674533, hpExp := Block54272.hpExp674533, ht := by decide },
  { original := ⟨54455, by norm_num⟩, p := 674533, hp := Block54272.hp674533, r := 349101, t := 663102, hrt := by decide, hc1 := Block54272.hc1674533, hpExp := Block54272.hpExp674533, ht := by decide },
  { original := ⟨54456, by norm_num⟩, p := 674537, hp := Block54272.hp674537, r := 178981, t := 392652, hrt := by decide, hc1 := Block54272.hc1674537, hpExp := Block54272.hpExp674537, ht := by decide },
  { original := ⟨54457, by norm_num⟩, p := 674537, hp := Block54272.hp674537, r := 232310, t := 389022, hrt := by decide, hc1 := Block54272.hc1674537, hpExp := Block54272.hpExp674537, ht := by decide },
  { original := ⟨54458, by norm_num⟩, p := 674537, hp := Block54272.hp674537, r := 621313, t := 567400, hrt := by decide, hc1 := Block54272.hc1674537, hpExp := Block54272.hpExp674537, ht := by decide },
  { original := ⟨54459, by norm_num⟩, p := 674551, hp := Block54272.hp674551, r := 189901, t := 433704, hrt := by decide, hc1 := Block54272.hc1674551, hpExp := Block54272.hpExp674551, ht := by decide },
  { original := ⟨54460, by norm_num⟩, p := 674647, hp := Block54272.hp674647, r := 232654, t := 182583, hrt := by decide, hc1 := Block54272.hc1674647, hpExp := Block54272.hpExp674647, ht := by decide },
  { original := ⟨54461, by norm_num⟩, p := 674647, hp := Block54272.hp674647, r := 248193, t := 544269, hrt := by decide, hc1 := Block54272.hc1674647, hpExp := Block54272.hpExp674647, ht := by decide },
  { original := ⟨54462, by norm_num⟩, p := 674647, hp := Block54272.hp674647, r := 438563, t := 622442, hrt := by decide, hc1 := Block54272.hc1674647, hpExp := Block54272.hpExp674647, ht := by decide },
  { original := ⟨54463, by norm_num⟩, p := 674669, hp := Block54272.hp674669, r := 629245, t := 1383, hrt := by decide, hc1 := Block54272.hc1674669, hpExp := Block54272.hpExp674669, ht := by decide },
  { original := ⟨54464, by norm_num⟩, p := 674677, hp := Block54272.hp674677, r := 493771, t := 552819, hrt := by decide, hc1 := Block54272.hc1674677, hpExp := Block54272.hpExp674677, ht := by decide },
  { original := ⟨54465, by norm_num⟩, p := 674683, hp := Block54272.hp674683, r := 2076, t := 30739, hrt := by decide, hc1 := Block54272.hc1674683, hpExp := Block54272.hpExp674683, ht := by decide },
  { original := ⟨54466, by norm_num⟩, p := 674693, hp := Block54272.hp674693, r := 85731, t := 171418, hrt := by decide, hc1 := Block54272.hc1674693, hpExp := Block54272.hpExp674693, ht := by decide },
  { original := ⟨54467, by norm_num⟩, p := 674711, hp := Block54272.hp674711, r := 538357, t := 529305, hrt := by decide, hc1 := Block54272.hc1674711, hpExp := Block54272.hpExp674711, ht := by decide },
  { original := ⟨54468, by norm_num⟩, p := 674717, hp := Block54272.hp674717, r := 63981, t := 491771, hrt := by decide, hc1 := Block54272.hc1674717, hpExp := Block54272.hpExp674717, ht := by decide },
  { original := ⟨54469, by norm_num⟩, p := 674717, hp := Block54272.hp674717, r := 398491, t := 9231, hrt := by decide, hc1 := Block54272.hc1674717, hpExp := Block54272.hpExp674717, ht := by decide },
  { original := ⟨54470, by norm_num⟩, p := 674717, hp := Block54272.hp674717, r := 541942, t := 173715, hrt := by decide, hc1 := Block54272.hc1674717, hpExp := Block54272.hpExp674717, ht := by decide },
  { original := ⟨54471, by norm_num⟩, p := 674731, hp := Block54272.hp674731, r := 18189, t := 237523, hrt := by decide, hc1 := Block54272.hc1674731, hpExp := Block54272.hpExp674731, ht := by decide },
  { original := ⟨54472, by norm_num⟩, p := 674731, hp := Block54272.hp674731, r := 141989, t := 622078, hrt := by decide, hc1 := Block54272.hc1674731, hpExp := Block54272.hpExp674731, ht := by decide },
  { original := ⟨54473, by norm_num⟩, p := 674731, hp := Block54272.hp674731, r := 576669, t := 489861, hrt := by decide, hc1 := Block54272.hc1674731, hpExp := Block54272.hpExp674731, ht := by decide },
  { original := ⟨54474, by norm_num⟩, p := 674741, hp := Block54272.hp674741, r := 250757, t := 51939, hrt := by decide, hc1 := Block54272.hc1674741, hpExp := Block54272.hpExp674741, ht := by decide },
  { original := ⟨54475, by norm_num⟩, p := 674759, hp := Block54272.hp674759, r := 60826, t := 300897, hrt := by decide, hc1 := Block54272.hc1674759, hpExp := Block54272.hpExp674759, ht := by decide },
  { original := ⟨54476, by norm_num⟩, p := 674759, hp := Block54272.hp674759, r := 190956, t := 331285, hrt := by decide, hc1 := Block54272.hc1674759, hpExp := Block54272.hpExp674759, ht := by decide },
  { original := ⟨54477, by norm_num⟩, p := 674759, hp := Block54272.hp674759, r := 230869, t := 42577, hrt := by decide, hc1 := Block54272.hc1674759, hpExp := Block54272.hpExp674759, ht := by decide },
  { original := ⟨54478, by norm_num⟩, p := 674761, hp := Block54272.hp674761, r := 160252, t := 311974, hrt := by decide, hc1 := Block54272.hc1674761, hpExp := Block54272.hpExp674761, ht := by decide },
  { original := ⟨54479, by norm_num⟩, p := 674813, hp := Block54272.hp674813, r := 161902, t := 319460, hrt := by decide, hc1 := Block54272.hc1674813, hpExp := Block54272.hpExp674813, ht := by decide },
  { original := ⟨54480, by norm_num⟩, p := 674827, hp := Block54272.hp674827, r := 420718, t := 120198, hrt := by decide, hc1 := Block54272.hc1674827, hpExp := Block54272.hpExp674827, ht := by decide },
  { original := ⟨54481, by norm_num⟩, p := 674831, hp := Block54272.hp674831, r := 645845, t := 59566, hrt := by decide, hc1 := Block54272.hc1674831, hpExp := Block54272.hpExp674831, ht := by decide },
  { original := ⟨54482, by norm_num⟩, p := 674833, hp := Block54272.hp674833, r := 241719, t := 231234, hrt := by decide, hc1 := Block54272.hc1674833, hpExp := Block54272.hpExp674833, ht := by decide },
  { original := ⟨54483, by norm_num⟩, p := 674833, hp := Block54272.hp674833, r := 267374, t := 134124, hrt := by decide, hc1 := Block54272.hc1674833, hpExp := Block54272.hpExp674833, ht := by decide },
  { original := ⟨54484, by norm_num⟩, p := 674833, hp := Block54272.hp674833, r := 516284, t := 309475, hrt := by decide, hc1 := Block54272.hc1674833, hpExp := Block54272.hpExp674833, ht := by decide },
  { original := ⟨54485, by norm_num⟩, p := 674837, hp := Block54272.hp674837, r := 35199, t := 623017, hrt := by decide, hc1 := Block54272.hc1674837, hpExp := Block54272.hpExp674837, ht := by decide },
  { original := ⟨54486, by norm_num⟩, p := 674837, hp := Block54272.hp674837, r := 95611, t := 316279, hrt := by decide, hc1 := Block54272.hc1674837, hpExp := Block54272.hpExp674837, ht := by decide },
  { original := ⟨54487, by norm_num⟩, p := 674837, hp := Block54272.hp674837, r := 156799, t := 410378, hrt := by decide, hc1 := Block54272.hc1674837, hpExp := Block54272.hpExp674837, ht := by decide },
  { original := ⟨54488, by norm_num⟩, p := 674857, hp := Block54272.hp674857, r := 283036, t := 276988, hrt := by decide, hc1 := Block54272.hc1674857, hpExp := Block54272.hpExp674857, ht := by decide },
  { original := ⟨54489, by norm_num⟩, p := 674867, hp := Block54272.hp674867, r := 190964, t := 282721, hrt := by decide, hc1 := Block54272.hc1674867, hpExp := Block54272.hpExp674867, ht := by decide },
  { original := ⟨54490, by norm_num⟩, p := 674879, hp := Block54272.hp674879, r := 562266, t := 617106, hrt := by decide, hc1 := Block54272.hc1674879, hpExp := Block54272.hpExp674879, ht := by decide },
  { original := ⟨54491, by norm_num⟩, p := 674929, hp := Block54272.hp674929, r := 304650, t := 251870, hrt := by decide, hc1 := Block54272.hc1674929, hpExp := Block54272.hpExp674929, ht := by decide },
  { original := ⟨54492, by norm_num⟩, p := 674941, hp := Block54272.hp674941, r := 569873, t := 229461, hrt := by decide, hc1 := Block54272.hc1674941, hpExp := Block54272.hpExp674941, ht := by decide },
  { original := ⟨54493, by norm_num⟩, p := 674977, hp := Block54272.hp674977, r := 587052, t := 648044, hrt := by decide, hc1 := Block54272.hc1674977, hpExp := Block54272.hpExp674977, ht := by decide },
  { original := ⟨54494, by norm_num⟩, p := 674987, hp := Block54272.hp674987, r := 59933, t := 640964, hrt := by decide, hc1 := Block54272.hc1674987, hpExp := Block54272.hpExp674987, ht := by decide },
  { original := ⟨54495, by norm_num⟩, p := 674987, hp := Block54272.hp674987, r := 344416, t := 364741, hrt := by decide, hc1 := Block54272.hc1674987, hpExp := Block54272.hpExp674987, ht := by decide },
  { original := ⟨54496, by norm_num⟩, p := 674987, hp := Block54272.hp674987, r := 531540, t := 344269, hrt := by decide, hc1 := Block54272.hc1674987, hpExp := Block54272.hpExp674987, ht := by decide },
  { original := ⟨54497, by norm_num⟩, p := 675029, hp := Block54272.hp675029, r := 53787, t := 276041, hrt := by decide, hc1 := Block54272.hc1675029, hpExp := Block54272.hpExp675029, ht := by decide },
  { original := ⟨54498, by norm_num⟩, p := 675067, hp := Block54272.hp675067, r := 27685, t := 40965, hrt := by decide, hc1 := Block54272.hc1675067, hpExp := Block54272.hpExp675067, ht := by decide },
  { original := ⟨54499, by norm_num⟩, p := 675071, hp := Block54272.hp675071, r := 157298, t := 562988, hrt := by decide, hc1 := Block54272.hc1675071, hpExp := Block54272.hpExp675071, ht := by decide },
  { original := ⟨54500, by norm_num⟩, p := 675079, hp := Block54272.hp675079, r := 337324, t := 328981, hrt := by decide, hc1 := Block54272.hc1675079, hpExp := Block54272.hpExp675079, ht := by decide },
  { original := ⟨54501, by norm_num⟩, p := 675083, hp := Block54272.hp675083, r := 500032, t := 312476, hrt := by decide, hc1 := Block54272.hc1675083, hpExp := Block54272.hpExp675083, ht := by decide },
  { original := ⟨54502, by norm_num⟩, p := 675097, hp := Block54272.hp675097, r := 451283, t := 563541, hrt := by decide, hc1 := Block54272.hc1675097, hpExp := Block54272.hpExp675097, ht := by decide },
  { original := ⟨54503, by norm_num⟩, p := 675131, hp := Block54272.hp675131, r := 668079, t := 26431, hrt := by decide, hc1 := Block54272.hc1675131, hpExp := Block54272.hpExp675131, ht := by decide },
  { original := ⟨54504, by norm_num⟩, p := 675239, hp := Block54272.hp675239, r := 278472, t := 343640, hrt := by decide, hc1 := Block54272.hc1675239, hpExp := Block54272.hpExp675239, ht := by decide },
  { original := ⟨54505, by norm_num⟩, p := 675247, hp := Block54272.hp675247, r := 595778, t := 619044, hrt := by decide, hc1 := Block54272.hc1675247, hpExp := Block54272.hpExp675247, ht := by decide },
  { original := ⟨54506, by norm_num⟩, p := 675253, hp := Block54272.hp675253, r := 68178, t := 60983, hrt := by decide, hc1 := Block54272.hc1675253, hpExp := Block54272.hpExp675253, ht := by decide },
  { original := ⟨54507, by norm_num⟩, p := 675299, hp := Block54272.hp675299, r := 635560, t := 55738, hrt := by decide, hc1 := Block54272.hc1675299, hpExp := Block54272.hpExp675299, ht := by decide },
  { original := ⟨54508, by norm_num⟩, p := 675313, hp := Block54272.hp675313, r := 45828, t := 273179, hrt := by decide, hc1 := Block54272.hc1675313, hpExp := Block54272.hpExp675313, ht := by decide },
  { original := ⟨54509, by norm_num⟩, p := 675313, hp := Block54272.hp675313, r := 119458, t := 66764, hrt := by decide, hc1 := Block54272.hc1675313, hpExp := Block54272.hpExp675313, ht := by decide },
  { original := ⟨54510, by norm_num⟩, p := 675313, hp := Block54272.hp675313, r := 550834, t := 335370, hrt := by decide, hc1 := Block54272.hc1675313, hpExp := Block54272.hpExp675313, ht := by decide },
  { original := ⟨54511, by norm_num⟩, p := 675319, hp := Block54272.hp675319, r := 477044, t := 207786, hrt := by decide, hc1 := Block54272.hc1675319, hpExp := Block54272.hpExp675319, ht := by decide },
  { original := ⟨54512, by norm_num⟩, p := 675341, hp := Block54272.hp675341, r := 171694, t := 153363, hrt := by decide, hc1 := Block54272.hc1675341, hpExp := Block54272.hpExp675341, ht := by decide },
  { original := ⟨54513, by norm_num⟩, p := 675347, hp := Block54272.hp675347, r := 606269, t := 567788, hrt := by decide, hc1 := Block54272.hc1675347, hpExp := Block54272.hpExp675347, ht := by decide },
  { original := ⟨54514, by norm_num⟩, p := 675407, hp := Block54272.hp675407, r := 122399, t := 486935, hrt := by decide, hc1 := Block54272.hc1675407, hpExp := Block54272.hpExp675407, ht := by decide },
  { original := ⟨54515, by norm_num⟩, p := 675413, hp := Block54272.hp675413, r := 262022, t := 479884, hrt := by decide, hc1 := Block54272.hc1675413, hpExp := Block54272.hpExp675413, ht := by decide },
  { original := ⟨54516, by norm_num⟩, p := 675413, hp := Block54272.hp675413, r := 484829, t := 387307, hrt := by decide, hc1 := Block54272.hc1675413, hpExp := Block54272.hpExp675413, ht := by decide },
  { original := ⟨54517, by norm_num⟩, p := 675413, hp := Block54272.hp675413, r := 646108, t := 483635, hrt := by decide, hc1 := Block54272.hc1675413, hpExp := Block54272.hpExp675413, ht := by decide },
  { original := ⟨54518, by norm_num⟩, p := 675419, hp := Block54272.hp675419, r := 411555, t := 232889, hrt := by decide, hc1 := Block54272.hc1675419, hpExp := Block54272.hpExp675419, ht := by decide },
  { original := ⟨54519, by norm_num⟩, p := 675457, hp := Block54272.hp675457, r := 216616, t := 141606, hrt := by decide, hc1 := Block54272.hc1675457, hpExp := Block54272.hpExp675457, ht := by decide },
  { original := ⟨54520, by norm_num⟩, p := 675463, hp := Block54272.hp675463, r := 487442, t := 526633, hrt := by decide, hc1 := Block54272.hc1675463, hpExp := Block54272.hpExp675463, ht := by decide },
  { original := ⟨54521, by norm_num⟩, p := 675481, hp := Block54272.hp675481, r := 533686, t := 147435, hrt := by decide, hc1 := Block54272.hc1675481, hpExp := Block54272.hpExp675481, ht := by decide },
  { original := ⟨54522, by norm_num⟩, p := 675511, hp := Block54272.hp675511, r := 268936, t := 253401, hrt := by decide, hc1 := Block54272.hc1675511, hpExp := Block54272.hpExp675511, ht := by decide },
  { original := ⟨54523, by norm_num⟩, p := 675511, hp := Block54272.hp675511, r := 345791, t := 246309, hrt := by decide, hc1 := Block54272.hc1675511, hpExp := Block54272.hpExp675511, ht := by decide },
  { original := ⟨54524, by norm_num⟩, p := 675511, hp := Block54272.hp675511, r := 506755, t := 175801, hrt := by decide, hc1 := Block54272.hc1675511, hpExp := Block54272.hpExp675511, ht := by decide },
  { original := ⟨54525, by norm_num⟩, p := 675539, hp := Block54272.hp675539, r := 617407, t := 404167, hrt := by decide, hc1 := Block54272.hc1675539, hpExp := Block54272.hpExp675539, ht := by decide },
  { original := ⟨54526, by norm_num⟩, p := 675551, hp := Block54272.hp675551, r := 352011, t := 193153, hrt := by decide, hc1 := Block54272.hc1675551, hpExp := Block54272.hpExp675551, ht := by decide },
  { original := ⟨54527, by norm_num⟩, p := 675551, hp := Block54272.hp675551, r := 356128, t := 99507, hrt := by decide, hc1 := Block54272.hc1675551, hpExp := Block54272.hpExp675551, ht := by decide },
  { original := ⟨54528, by norm_num⟩, p := 675551, hp := Block54272.hp675551, r := 593212, t := 382891, hrt := by decide, hc1 := Block54272.hc1675551, hpExp := Block54272.hpExp675551, ht := by decide },
  { original := ⟨54529, by norm_num⟩, p := 675569, hp := Block54272.hp675569, r := 141024, t := 439558, hrt := by decide, hc1 := Block54272.hc1675569, hpExp := Block54272.hpExp675569, ht := by decide },
  { original := ⟨54530, by norm_num⟩, p := 675581, hp := Block54272.hp675581, r := 378212, t := 207697, hrt := by decide, hc1 := Block54272.hc1675581, hpExp := Block54272.hpExp675581, ht := by decide },
  { original := ⟨54531, by norm_num⟩, p := 675593, hp := Block54272.hp675593, r := 296298, t := 611046, hrt := by decide, hc1 := Block54272.hc1675593, hpExp := Block54272.hpExp675593, ht := by decide },
  { original := ⟨54532, by norm_num⟩, p := 675601, hp := Block54272.hp675601, r := 318550, t := 671976, hrt := by decide, hc1 := Block54272.hc1675601, hpExp := Block54272.hpExp675601, ht := by decide },
  { original := ⟨54533, by norm_num⟩, p := 675607, hp := Block54272.hp675607, r := 62464, t := 471841, hrt := by decide, hc1 := Block54272.hc1675607, hpExp := Block54272.hpExp675607, ht := by decide },
  { original := ⟨54534, by norm_num⟩, p := 675607, hp := Block54272.hp675607, r := 139497, t := 592277, hrt := by decide, hc1 := Block54272.hc1675607, hpExp := Block54272.hpExp675607, ht := by decide },
  { original := ⟨54535, by norm_num⟩, p := 675607, hp := Block54272.hp675607, r := 310088, t := 287096, hrt := by decide, hc1 := Block54272.hc1675607, hpExp := Block54272.hpExp675607, ht := by decide },
  { original := ⟨54536, by norm_num⟩, p := 675611, hp := Block54272.hp675611, r := 346681, t := 329699, hrt := by decide, hc1 := Block54272.hc1675611, hpExp := Block54272.hpExp675611, ht := by decide },
  { original := ⟨54537, by norm_num⟩, p := 675617, hp := Block54272.hp675617, r := 542175, t := 324537, hrt := by decide, hc1 := Block54272.hc1675617, hpExp := Block54272.hpExp675617, ht := by decide },
  { original := ⟨54538, by norm_num⟩, p := 675643, hp := Block54272.hp675643, r := 356071, t := 337766, hrt := by decide, hc1 := Block54272.hc1675643, hpExp := Block54272.hpExp675643, ht := by decide },
  { original := ⟨54539, by norm_num⟩, p := 675713, hp := Block54272.hp675713, r := 250730, t := 209794, hrt := by decide, hc1 := Block54272.hc1675713, hpExp := Block54272.hpExp675713, ht := by decide },
  { original := ⟨54540, by norm_num⟩, p := 675739, hp := Block54272.hp675739, r := 26103, t := 248572, hrt := by decide, hc1 := Block54272.hc1675739, hpExp := Block54272.hpExp675739, ht := by decide },
  { original := ⟨54541, by norm_num⟩, p := 675751, hp := Block54272.hp675751, r := 173262, t := 439368, hrt := by decide, hc1 := Block54272.hc1675751, hpExp := Block54272.hpExp675751, ht := by decide },
  { original := ⟨54542, by norm_num⟩, p := 675781, hp := Block54272.hp675781, r := 452725, t := 265410, hrt := by decide, hc1 := Block54272.hc1675781, hpExp := Block54272.hpExp675781, ht := by decide },
  { original := ⟨54543, by norm_num⟩, p := 675823, hp := Block54272.hp675823, r := 309183, t := 654837, hrt := by decide, hc1 := Block54272.hc1675823, hpExp := Block54272.hpExp675823, ht := by decide },
  { original := ⟨54544, by norm_num⟩, p := 675823, hp := Block54272.hp675823, r := 332058, t := 145041, hrt := by decide, hc1 := Block54272.hc1675823, hpExp := Block54272.hpExp675823, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime54272 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert54272 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert54272_original : CertSeq 54272 cert54272 := by intro i; fin_cases i <;> rfl

theorem cert54272_rawRoot (i : Fin 256) : rawEval (cert54272 i).p (cert54272 i).r = 0 := by
  exact cert_rawRoot (cert54272 i)

@[simp] theorem prime54272_absNorm (i : Fin 256) :
    (prime54272 i).asIdeal.absNorm = (cert54272 i).p := by
  simp [prime54272]

@[simp] theorem prime54272_inertiaDeg (i : Fin 256) :
    (prime54272 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime54272]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert54272_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert54272_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime54272_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime54272_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
