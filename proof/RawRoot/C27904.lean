import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block27904
theorem hp323801 : Nat.Prime 323801 := by norm_num
theorem hc1323801 : (K28Cubic.c1 : ZMod 323801) ≠ 0 := by decide
theorem hpExp323801 : ¬ 323801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323803 : Nat.Prime 323803 := by norm_num
theorem hc1323803 : (K28Cubic.c1 : ZMod 323803) ≠ 0 := by decide
theorem hpExp323803 : ¬ 323803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323819 : Nat.Prime 323819 := by norm_num
theorem hc1323819 : (K28Cubic.c1 : ZMod 323819) ≠ 0 := by decide
theorem hpExp323819 : ¬ 323819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323879 : Nat.Prime 323879 := by norm_num
theorem hc1323879 : (K28Cubic.c1 : ZMod 323879) ≠ 0 := by decide
theorem hpExp323879 : ¬ 323879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323903 : Nat.Prime 323903 := by norm_num
theorem hc1323903 : (K28Cubic.c1 : ZMod 323903) ≠ 0 := by decide
theorem hpExp323903 : ¬ 323903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323923 : Nat.Prime 323923 := by norm_num
theorem hc1323923 : (K28Cubic.c1 : ZMod 323923) ≠ 0 := by decide
theorem hpExp323923 : ¬ 323923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323927 : Nat.Prime 323927 := by norm_num
theorem hc1323927 : (K28Cubic.c1 : ZMod 323927) ≠ 0 := by decide
theorem hpExp323927 : ¬ 323927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323933 : Nat.Prime 323933 := by norm_num
theorem hc1323933 : (K28Cubic.c1 : ZMod 323933) ≠ 0 := by decide
theorem hpExp323933 : ¬ 323933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323951 : Nat.Prime 323951 := by norm_num
theorem hc1323951 : (K28Cubic.c1 : ZMod 323951) ≠ 0 := by decide
theorem hpExp323951 : ¬ 323951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323957 : Nat.Prime 323957 := by norm_num
theorem hc1323957 : (K28Cubic.c1 : ZMod 323957) ≠ 0 := by decide
theorem hpExp323957 : ¬ 323957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323987 : Nat.Prime 323987 := by norm_num
theorem hc1323987 : (K28Cubic.c1 : ZMod 323987) ≠ 0 := by decide
theorem hpExp323987 : ¬ 323987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324011 : Nat.Prime 324011 := by norm_num
theorem hc1324011 : (K28Cubic.c1 : ZMod 324011) ≠ 0 := by decide
theorem hpExp324011 : ¬ 324011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324053 : Nat.Prime 324053 := by norm_num
theorem hc1324053 : (K28Cubic.c1 : ZMod 324053) ≠ 0 := by decide
theorem hpExp324053 : ¬ 324053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324067 : Nat.Prime 324067 := by norm_num
theorem hc1324067 : (K28Cubic.c1 : ZMod 324067) ≠ 0 := by decide
theorem hpExp324067 : ¬ 324067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324073 : Nat.Prime 324073 := by norm_num
theorem hc1324073 : (K28Cubic.c1 : ZMod 324073) ≠ 0 := by decide
theorem hpExp324073 : ¬ 324073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324089 : Nat.Prime 324089 := by norm_num
theorem hc1324089 : (K28Cubic.c1 : ZMod 324089) ≠ 0 := by decide
theorem hpExp324089 : ¬ 324089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324097 : Nat.Prime 324097 := by norm_num
theorem hc1324097 : (K28Cubic.c1 : ZMod 324097) ≠ 0 := by decide
theorem hpExp324097 : ¬ 324097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324113 : Nat.Prime 324113 := by norm_num
theorem hc1324113 : (K28Cubic.c1 : ZMod 324113) ≠ 0 := by decide
theorem hpExp324113 : ¬ 324113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324119 : Nat.Prime 324119 := by norm_num
theorem hc1324119 : (K28Cubic.c1 : ZMod 324119) ≠ 0 := by decide
theorem hpExp324119 : ¬ 324119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324131 : Nat.Prime 324131 := by norm_num
theorem hc1324131 : (K28Cubic.c1 : ZMod 324131) ≠ 0 := by decide
theorem hpExp324131 : ¬ 324131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324143 : Nat.Prime 324143 := by norm_num
theorem hc1324143 : (K28Cubic.c1 : ZMod 324143) ≠ 0 := by decide
theorem hpExp324143 : ¬ 324143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324151 : Nat.Prime 324151 := by norm_num
theorem hc1324151 : (K28Cubic.c1 : ZMod 324151) ≠ 0 := by decide
theorem hpExp324151 : ¬ 324151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324199 : Nat.Prime 324199 := by norm_num
theorem hc1324199 : (K28Cubic.c1 : ZMod 324199) ≠ 0 := by decide
theorem hpExp324199 : ¬ 324199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324209 : Nat.Prime 324209 := by norm_num
theorem hc1324209 : (K28Cubic.c1 : ZMod 324209) ≠ 0 := by decide
theorem hpExp324209 : ¬ 324209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324217 : Nat.Prime 324217 := by norm_num
theorem hc1324217 : (K28Cubic.c1 : ZMod 324217) ≠ 0 := by decide
theorem hpExp324217 : ¬ 324217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324223 : Nat.Prime 324223 := by norm_num
theorem hc1324223 : (K28Cubic.c1 : ZMod 324223) ≠ 0 := by decide
theorem hpExp324223 : ¬ 324223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324239 : Nat.Prime 324239 := by norm_num
theorem hc1324239 : (K28Cubic.c1 : ZMod 324239) ≠ 0 := by decide
theorem hpExp324239 : ¬ 324239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324293 : Nat.Prime 324293 := by norm_num
theorem hc1324293 : (K28Cubic.c1 : ZMod 324293) ≠ 0 := by decide
theorem hpExp324293 : ¬ 324293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324319 : Nat.Prime 324319 := by norm_num
theorem hc1324319 : (K28Cubic.c1 : ZMod 324319) ≠ 0 := by decide
theorem hpExp324319 : ¬ 324319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324341 : Nat.Prime 324341 := by norm_num
theorem hc1324341 : (K28Cubic.c1 : ZMod 324341) ≠ 0 := by decide
theorem hpExp324341 : ¬ 324341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324361 : Nat.Prime 324361 := by norm_num
theorem hc1324361 : (K28Cubic.c1 : ZMod 324361) ≠ 0 := by decide
theorem hpExp324361 : ¬ 324361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324391 : Nat.Prime 324391 := by norm_num
theorem hc1324391 : (K28Cubic.c1 : ZMod 324391) ≠ 0 := by decide
theorem hpExp324391 : ¬ 324391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324403 : Nat.Prime 324403 := by norm_num
theorem hc1324403 : (K28Cubic.c1 : ZMod 324403) ≠ 0 := by decide
theorem hpExp324403 : ¬ 324403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324419 : Nat.Prime 324419 := by norm_num
theorem hc1324419 : (K28Cubic.c1 : ZMod 324419) ≠ 0 := by decide
theorem hpExp324419 : ¬ 324419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324427 : Nat.Prime 324427 := by norm_num
theorem hc1324427 : (K28Cubic.c1 : ZMod 324427) ≠ 0 := by decide
theorem hpExp324427 : ¬ 324427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324431 : Nat.Prime 324431 := by norm_num
theorem hc1324431 : (K28Cubic.c1 : ZMod 324431) ≠ 0 := by decide
theorem hpExp324431 : ¬ 324431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324437 : Nat.Prime 324437 := by norm_num
theorem hc1324437 : (K28Cubic.c1 : ZMod 324437) ≠ 0 := by decide
theorem hpExp324437 : ¬ 324437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324449 : Nat.Prime 324449 := by norm_num
theorem hc1324449 : (K28Cubic.c1 : ZMod 324449) ≠ 0 := by decide
theorem hpExp324449 : ¬ 324449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324469 : Nat.Prime 324469 := by norm_num
theorem hc1324469 : (K28Cubic.c1 : ZMod 324469) ≠ 0 := by decide
theorem hpExp324469 : ¬ 324469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324473 : Nat.Prime 324473 := by norm_num
theorem hc1324473 : (K28Cubic.c1 : ZMod 324473) ≠ 0 := by decide
theorem hpExp324473 : ¬ 324473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324491 : Nat.Prime 324491 := by norm_num
theorem hc1324491 : (K28Cubic.c1 : ZMod 324491) ≠ 0 := by decide
theorem hpExp324491 : ¬ 324491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324497 : Nat.Prime 324497 := by norm_num
theorem hc1324497 : (K28Cubic.c1 : ZMod 324497) ≠ 0 := by decide
theorem hpExp324497 : ¬ 324497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324503 : Nat.Prime 324503 := by norm_num
theorem hc1324503 : (K28Cubic.c1 : ZMod 324503) ≠ 0 := by decide
theorem hpExp324503 : ¬ 324503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324517 : Nat.Prime 324517 := by norm_num
theorem hc1324517 : (K28Cubic.c1 : ZMod 324517) ≠ 0 := by decide
theorem hpExp324517 : ¬ 324517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324523 : Nat.Prime 324523 := by norm_num
theorem hc1324523 : (K28Cubic.c1 : ZMod 324523) ≠ 0 := by decide
theorem hpExp324523 : ¬ 324523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324557 : Nat.Prime 324557 := by norm_num
theorem hc1324557 : (K28Cubic.c1 : ZMod 324557) ≠ 0 := by decide
theorem hpExp324557 : ¬ 324557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324587 : Nat.Prime 324587 := by norm_num
theorem hc1324587 : (K28Cubic.c1 : ZMod 324587) ≠ 0 := by decide
theorem hpExp324587 : ¬ 324587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324619 : Nat.Prime 324619 := by norm_num
theorem hc1324619 : (K28Cubic.c1 : ZMod 324619) ≠ 0 := by decide
theorem hpExp324619 : ¬ 324619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324641 : Nat.Prime 324641 := by norm_num
theorem hc1324641 : (K28Cubic.c1 : ZMod 324641) ≠ 0 := by decide
theorem hpExp324641 : ¬ 324641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324647 : Nat.Prime 324647 := by norm_num
theorem hc1324647 : (K28Cubic.c1 : ZMod 324647) ≠ 0 := by decide
theorem hpExp324647 : ¬ 324647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324661 : Nat.Prime 324661 := by norm_num
theorem hc1324661 : (K28Cubic.c1 : ZMod 324661) ≠ 0 := by decide
theorem hpExp324661 : ¬ 324661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324697 : Nat.Prime 324697 := by norm_num
theorem hc1324697 : (K28Cubic.c1 : ZMod 324697) ≠ 0 := by decide
theorem hpExp324697 : ¬ 324697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324707 : Nat.Prime 324707 := by norm_num
theorem hc1324707 : (K28Cubic.c1 : ZMod 324707) ≠ 0 := by decide
theorem hpExp324707 : ¬ 324707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324733 : Nat.Prime 324733 := by norm_num
theorem hc1324733 : (K28Cubic.c1 : ZMod 324733) ≠ 0 := by decide
theorem hpExp324733 : ¬ 324733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324743 : Nat.Prime 324743 := by norm_num
theorem hc1324743 : (K28Cubic.c1 : ZMod 324743) ≠ 0 := by decide
theorem hpExp324743 : ¬ 324743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324773 : Nat.Prime 324773 := by norm_num
theorem hc1324773 : (K28Cubic.c1 : ZMod 324773) ≠ 0 := by decide
theorem hpExp324773 : ¬ 324773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324791 : Nat.Prime 324791 := by norm_num
theorem hc1324791 : (K28Cubic.c1 : ZMod 324791) ≠ 0 := by decide
theorem hpExp324791 : ¬ 324791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324799 : Nat.Prime 324799 := by norm_num
theorem hc1324799 : (K28Cubic.c1 : ZMod 324799) ≠ 0 := by decide
theorem hpExp324799 : ¬ 324799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324809 : Nat.Prime 324809 := by norm_num
theorem hc1324809 : (K28Cubic.c1 : ZMod 324809) ≠ 0 := by decide
theorem hpExp324809 : ¬ 324809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324869 : Nat.Prime 324869 := by norm_num
theorem hc1324869 : (K28Cubic.c1 : ZMod 324869) ≠ 0 := by decide
theorem hpExp324869 : ¬ 324869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324871 : Nat.Prime 324871 := by norm_num
theorem hc1324871 : (K28Cubic.c1 : ZMod 324871) ≠ 0 := by decide
theorem hpExp324871 : ¬ 324871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324889 : Nat.Prime 324889 := by norm_num
theorem hc1324889 : (K28Cubic.c1 : ZMod 324889) ≠ 0 := by decide
theorem hpExp324889 : ¬ 324889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324893 : Nat.Prime 324893 := by norm_num
theorem hc1324893 : (K28Cubic.c1 : ZMod 324893) ≠ 0 := by decide
theorem hpExp324893 : ¬ 324893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324901 : Nat.Prime 324901 := by norm_num
theorem hc1324901 : (K28Cubic.c1 : ZMod 324901) ≠ 0 := by decide
theorem hpExp324901 : ¬ 324901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324931 : Nat.Prime 324931 := by norm_num
theorem hc1324931 : (K28Cubic.c1 : ZMod 324931) ≠ 0 := by decide
theorem hpExp324931 : ¬ 324931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324949 : Nat.Prime 324949 := by norm_num
theorem hc1324949 : (K28Cubic.c1 : ZMod 324949) ≠ 0 := by decide
theorem hpExp324949 : ¬ 324949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324953 : Nat.Prime 324953 := by norm_num
theorem hc1324953 : (K28Cubic.c1 : ZMod 324953) ≠ 0 := by decide
theorem hpExp324953 : ¬ 324953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324977 : Nat.Prime 324977 := by norm_num
theorem hc1324977 : (K28Cubic.c1 : ZMod 324977) ≠ 0 := by decide
theorem hpExp324977 : ¬ 324977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324983 : Nat.Prime 324983 := by norm_num
theorem hc1324983 : (K28Cubic.c1 : ZMod 324983) ≠ 0 := by decide
theorem hpExp324983 : ¬ 324983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp324991 : Nat.Prime 324991 := by norm_num
theorem hc1324991 : (K28Cubic.c1 : ZMod 324991) ≠ 0 := by decide
theorem hpExp324991 : ¬ 324991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 324991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325001 : Nat.Prime 325001 := by norm_num
theorem hc1325001 : (K28Cubic.c1 : ZMod 325001) ≠ 0 := by decide
theorem hpExp325001 : ¬ 325001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325021 : Nat.Prime 325021 := by norm_num
theorem hc1325021 : (K28Cubic.c1 : ZMod 325021) ≠ 0 := by decide
theorem hpExp325021 : ¬ 325021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325027 : Nat.Prime 325027 := by norm_num
theorem hc1325027 : (K28Cubic.c1 : ZMod 325027) ≠ 0 := by decide
theorem hpExp325027 : ¬ 325027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325043 : Nat.Prime 325043 := by norm_num
theorem hc1325043 : (K28Cubic.c1 : ZMod 325043) ≠ 0 := by decide
theorem hpExp325043 : ¬ 325043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325051 : Nat.Prime 325051 := by norm_num
theorem hc1325051 : (K28Cubic.c1 : ZMod 325051) ≠ 0 := by decide
theorem hpExp325051 : ¬ 325051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325063 : Nat.Prime 325063 := by norm_num
theorem hc1325063 : (K28Cubic.c1 : ZMod 325063) ≠ 0 := by decide
theorem hpExp325063 : ¬ 325063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325079 : Nat.Prime 325079 := by norm_num
theorem hc1325079 : (K28Cubic.c1 : ZMod 325079) ≠ 0 := by decide
theorem hpExp325079 : ¬ 325079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325081 : Nat.Prime 325081 := by norm_num
theorem hc1325081 : (K28Cubic.c1 : ZMod 325081) ≠ 0 := by decide
theorem hpExp325081 : ¬ 325081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325093 : Nat.Prime 325093 := by norm_num
theorem hc1325093 : (K28Cubic.c1 : ZMod 325093) ≠ 0 := by decide
theorem hpExp325093 : ¬ 325093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325133 : Nat.Prime 325133 := by norm_num
theorem hc1325133 : (K28Cubic.c1 : ZMod 325133) ≠ 0 := by decide
theorem hpExp325133 : ¬ 325133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325163 : Nat.Prime 325163 := by norm_num
theorem hc1325163 : (K28Cubic.c1 : ZMod 325163) ≠ 0 := by decide
theorem hpExp325163 : ¬ 325163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325181 : Nat.Prime 325181 := by norm_num
theorem hc1325181 : (K28Cubic.c1 : ZMod 325181) ≠ 0 := by decide
theorem hpExp325181 : ¬ 325181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325187 : Nat.Prime 325187 := by norm_num
theorem hc1325187 : (K28Cubic.c1 : ZMod 325187) ≠ 0 := by decide
theorem hpExp325187 : ¬ 325187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325189 : Nat.Prime 325189 := by norm_num
theorem hc1325189 : (K28Cubic.c1 : ZMod 325189) ≠ 0 := by decide
theorem hpExp325189 : ¬ 325189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325201 : Nat.Prime 325201 := by norm_num
theorem hc1325201 : (K28Cubic.c1 : ZMod 325201) ≠ 0 := by decide
theorem hpExp325201 : ¬ 325201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325229 : Nat.Prime 325229 := by norm_num
theorem hc1325229 : (K28Cubic.c1 : ZMod 325229) ≠ 0 := by decide
theorem hpExp325229 : ¬ 325229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325249 : Nat.Prime 325249 := by norm_num
theorem hc1325249 : (K28Cubic.c1 : ZMod 325249) ≠ 0 := by decide
theorem hpExp325249 : ¬ 325249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325271 : Nat.Prime 325271 := by norm_num
theorem hc1325271 : (K28Cubic.c1 : ZMod 325271) ≠ 0 := by decide
theorem hpExp325271 : ¬ 325271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325307 : Nat.Prime 325307 := by norm_num
theorem hc1325307 : (K28Cubic.c1 : ZMod 325307) ≠ 0 := by decide
theorem hpExp325307 : ¬ 325307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325309 : Nat.Prime 325309 := by norm_num
theorem hc1325309 : (K28Cubic.c1 : ZMod 325309) ≠ 0 := by decide
theorem hpExp325309 : ¬ 325309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325319 : Nat.Prime 325319 := by norm_num
theorem hc1325319 : (K28Cubic.c1 : ZMod 325319) ≠ 0 := by decide
theorem hpExp325319 : ¬ 325319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325333 : Nat.Prime 325333 := by norm_num
theorem hc1325333 : (K28Cubic.c1 : ZMod 325333) ≠ 0 := by decide
theorem hpExp325333 : ¬ 325333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325379 : Nat.Prime 325379 := by norm_num
theorem hc1325379 : (K28Cubic.c1 : ZMod 325379) ≠ 0 := by decide
theorem hpExp325379 : ¬ 325379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325421 : Nat.Prime 325421 := by norm_num
theorem hc1325421 : (K28Cubic.c1 : ZMod 325421) ≠ 0 := by decide
theorem hpExp325421 : ¬ 325421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325439 : Nat.Prime 325439 := by norm_num
theorem hc1325439 : (K28Cubic.c1 : ZMod 325439) ≠ 0 := by decide
theorem hpExp325439 : ¬ 325439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325447 : Nat.Prime 325447 := by norm_num
theorem hc1325447 : (K28Cubic.c1 : ZMod 325447) ≠ 0 := by decide
theorem hpExp325447 : ¬ 325447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325453 : Nat.Prime 325453 := by norm_num
theorem hc1325453 : (K28Cubic.c1 : ZMod 325453) ≠ 0 := by decide
theorem hpExp325453 : ¬ 325453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325459 : Nat.Prime 325459 := by norm_num
theorem hc1325459 : (K28Cubic.c1 : ZMod 325459) ≠ 0 := by decide
theorem hpExp325459 : ¬ 325459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325463 : Nat.Prime 325463 := by norm_num
theorem hc1325463 : (K28Cubic.c1 : ZMod 325463) ≠ 0 := by decide
theorem hpExp325463 : ¬ 325463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325477 : Nat.Prime 325477 := by norm_num
theorem hc1325477 : (K28Cubic.c1 : ZMod 325477) ≠ 0 := by decide
theorem hpExp325477 : ¬ 325477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325487 : Nat.Prime 325487 := by norm_num
theorem hc1325487 : (K28Cubic.c1 : ZMod 325487) ≠ 0 := by decide
theorem hpExp325487 : ¬ 325487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325513 : Nat.Prime 325513 := by norm_num
theorem hc1325513 : (K28Cubic.c1 : ZMod 325513) ≠ 0 := by decide
theorem hpExp325513 : ¬ 325513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325517 : Nat.Prime 325517 := by norm_num
theorem hc1325517 : (K28Cubic.c1 : ZMod 325517) ≠ 0 := by decide
theorem hpExp325517 : ¬ 325517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325541 : Nat.Prime 325541 := by norm_num
theorem hc1325541 : (K28Cubic.c1 : ZMod 325541) ≠ 0 := by decide
theorem hpExp325541 : ¬ 325541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325543 : Nat.Prime 325543 := by norm_num
theorem hc1325543 : (K28Cubic.c1 : ZMod 325543) ≠ 0 := by decide
theorem hpExp325543 : ¬ 325543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325571 : Nat.Prime 325571 := by norm_num
theorem hc1325571 : (K28Cubic.c1 : ZMod 325571) ≠ 0 := by decide
theorem hpExp325571 : ¬ 325571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325597 : Nat.Prime 325597 := by norm_num
theorem hc1325597 : (K28Cubic.c1 : ZMod 325597) ≠ 0 := by decide
theorem hpExp325597 : ¬ 325597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325631 : Nat.Prime 325631 := by norm_num
theorem hc1325631 : (K28Cubic.c1 : ZMod 325631) ≠ 0 := by decide
theorem hpExp325631 : ¬ 325631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325643 : Nat.Prime 325643 := by norm_num
theorem hc1325643 : (K28Cubic.c1 : ZMod 325643) ≠ 0 := by decide
theorem hpExp325643 : ¬ 325643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325667 : Nat.Prime 325667 := by norm_num
theorem hc1325667 : (K28Cubic.c1 : ZMod 325667) ≠ 0 := by decide
theorem hpExp325667 : ¬ 325667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325673 : Nat.Prime 325673 := by norm_num
theorem hc1325673 : (K28Cubic.c1 : ZMod 325673) ≠ 0 := by decide
theorem hpExp325673 : ¬ 325673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325691 : Nat.Prime 325691 := by norm_num
theorem hc1325691 : (K28Cubic.c1 : ZMod 325691) ≠ 0 := by decide
theorem hpExp325691 : ¬ 325691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325693 : Nat.Prime 325693 := by norm_num
theorem hc1325693 : (K28Cubic.c1 : ZMod 325693) ≠ 0 := by decide
theorem hpExp325693 : ¬ 325693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325697 : Nat.Prime 325697 := by norm_num
theorem hc1325697 : (K28Cubic.c1 : ZMod 325697) ≠ 0 := by decide
theorem hpExp325697 : ¬ 325697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325709 : Nat.Prime 325709 := by norm_num
theorem hc1325709 : (K28Cubic.c1 : ZMod 325709) ≠ 0 := by decide
theorem hpExp325709 : ¬ 325709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325723 : Nat.Prime 325723 := by norm_num
theorem hc1325723 : (K28Cubic.c1 : ZMod 325723) ≠ 0 := by decide
theorem hpExp325723 : ¬ 325723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325729 : Nat.Prime 325729 := by norm_num
theorem hc1325729 : (K28Cubic.c1 : ZMod 325729) ≠ 0 := by decide
theorem hpExp325729 : ¬ 325729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325747 : Nat.Prime 325747 := by norm_num
theorem hc1325747 : (K28Cubic.c1 : ZMod 325747) ≠ 0 := by decide
theorem hpExp325747 : ¬ 325747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325769 : Nat.Prime 325769 := by norm_num
theorem hc1325769 : (K28Cubic.c1 : ZMod 325769) ≠ 0 := by decide
theorem hpExp325769 : ¬ 325769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325777 : Nat.Prime 325777 := by norm_num
theorem hc1325777 : (K28Cubic.c1 : ZMod 325777) ≠ 0 := by decide
theorem hpExp325777 : ¬ 325777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325781 : Nat.Prime 325781 := by norm_num
theorem hc1325781 : (K28Cubic.c1 : ZMod 325781) ≠ 0 := by decide
theorem hpExp325781 : ¬ 325781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325783 : Nat.Prime 325783 := by norm_num
theorem hc1325783 : (K28Cubic.c1 : ZMod 325783) ≠ 0 := by decide
theorem hpExp325783 : ¬ 325783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325807 : Nat.Prime 325807 := by norm_num
theorem hc1325807 : (K28Cubic.c1 : ZMod 325807) ≠ 0 := by decide
theorem hpExp325807 : ¬ 325807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325813 : Nat.Prime 325813 := by norm_num
theorem hc1325813 : (K28Cubic.c1 : ZMod 325813) ≠ 0 := by decide
theorem hpExp325813 : ¬ 325813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325849 : Nat.Prime 325849 := by norm_num
theorem hc1325849 : (K28Cubic.c1 : ZMod 325849) ≠ 0 := by decide
theorem hpExp325849 : ¬ 325849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325883 : Nat.Prime 325883 := by norm_num
theorem hc1325883 : (K28Cubic.c1 : ZMod 325883) ≠ 0 := by decide
theorem hpExp325883 : ¬ 325883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325889 : Nat.Prime 325889 := by norm_num
theorem hc1325889 : (K28Cubic.c1 : ZMod 325889) ≠ 0 := by decide
theorem hpExp325889 : ¬ 325889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325891 : Nat.Prime 325891 := by norm_num
theorem hc1325891 : (K28Cubic.c1 : ZMod 325891) ≠ 0 := by decide
theorem hpExp325891 : ¬ 325891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325939 : Nat.Prime 325939 := by norm_num
theorem hc1325939 : (K28Cubic.c1 : ZMod 325939) ≠ 0 := by decide
theorem hpExp325939 : ¬ 325939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325943 : Nat.Prime 325943 := by norm_num
theorem hc1325943 : (K28Cubic.c1 : ZMod 325943) ≠ 0 := by decide
theorem hpExp325943 : ¬ 325943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325957 : Nat.Prime 325957 := by norm_num
theorem hc1325957 : (K28Cubic.c1 : ZMod 325957) ≠ 0 := by decide
theorem hpExp325957 : ¬ 325957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325987 : Nat.Prime 325987 := by norm_num
theorem hc1325987 : (K28Cubic.c1 : ZMod 325987) ≠ 0 := by decide
theorem hpExp325987 : ¬ 325987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325993 : Nat.Prime 325993 := by norm_num
theorem hc1325993 : (K28Cubic.c1 : ZMod 325993) ≠ 0 := by decide
theorem hpExp325993 : ¬ 325993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp325999 : Nat.Prime 325999 := by norm_num
theorem hc1325999 : (K28Cubic.c1 : ZMod 325999) ≠ 0 := by decide
theorem hpExp325999 : ¬ 325999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 325999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326023 : Nat.Prime 326023 := by norm_num
theorem hc1326023 : (K28Cubic.c1 : ZMod 326023) ≠ 0 := by decide
theorem hpExp326023 : ¬ 326023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326057 : Nat.Prime 326057 := by norm_num
theorem hc1326057 : (K28Cubic.c1 : ZMod 326057) ≠ 0 := by decide
theorem hpExp326057 : ¬ 326057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326063 : Nat.Prime 326063 := by norm_num
theorem hc1326063 : (K28Cubic.c1 : ZMod 326063) ≠ 0 := by decide
theorem hpExp326063 : ¬ 326063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326083 : Nat.Prime 326083 := by norm_num
theorem hc1326083 : (K28Cubic.c1 : ZMod 326083) ≠ 0 := by decide
theorem hpExp326083 : ¬ 326083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326087 : Nat.Prime 326087 := by norm_num
theorem hc1326087 : (K28Cubic.c1 : ZMod 326087) ≠ 0 := by decide
theorem hpExp326087 : ¬ 326087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326099 : Nat.Prime 326099 := by norm_num
theorem hc1326099 : (K28Cubic.c1 : ZMod 326099) ≠ 0 := by decide
theorem hpExp326099 : ¬ 326099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326101 : Nat.Prime 326101 := by norm_num
theorem hc1326101 : (K28Cubic.c1 : ZMod 326101) ≠ 0 := by decide
theorem hpExp326101 : ¬ 326101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326113 : Nat.Prime 326113 := by norm_num
theorem hc1326113 : (K28Cubic.c1 : ZMod 326113) ≠ 0 := by decide
theorem hpExp326113 : ¬ 326113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326119 : Nat.Prime 326119 := by norm_num
theorem hc1326119 : (K28Cubic.c1 : ZMod 326119) ≠ 0 := by decide
theorem hpExp326119 : ¬ 326119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326143 : Nat.Prime 326143 := by norm_num
theorem hc1326143 : (K28Cubic.c1 : ZMod 326143) ≠ 0 := by decide
theorem hpExp326143 : ¬ 326143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326147 : Nat.Prime 326147 := by norm_num
theorem hc1326147 : (K28Cubic.c1 : ZMod 326147) ≠ 0 := by decide
theorem hpExp326147 : ¬ 326147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326153 : Nat.Prime 326153 := by norm_num
theorem hc1326153 : (K28Cubic.c1 : ZMod 326153) ≠ 0 := by decide
theorem hpExp326153 : ¬ 326153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326171 : Nat.Prime 326171 := by norm_num
theorem hc1326171 : (K28Cubic.c1 : ZMod 326171) ≠ 0 := by decide
theorem hpExp326171 : ¬ 326171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326189 : Nat.Prime 326189 := by norm_num
theorem hc1326189 : (K28Cubic.c1 : ZMod 326189) ≠ 0 := by decide
theorem hpExp326189 : ¬ 326189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326203 : Nat.Prime 326203 := by norm_num
theorem hc1326203 : (K28Cubic.c1 : ZMod 326203) ≠ 0 := by decide
theorem hpExp326203 : ¬ 326203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326309 : Nat.Prime 326309 := by norm_num
theorem hc1326309 : (K28Cubic.c1 : ZMod 326309) ≠ 0 := by decide
theorem hpExp326309 : ¬ 326309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326323 : Nat.Prime 326323 := by norm_num
theorem hc1326323 : (K28Cubic.c1 : ZMod 326323) ≠ 0 := by decide
theorem hpExp326323 : ¬ 326323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326441 : Nat.Prime 326441 := by norm_num
theorem hc1326441 : (K28Cubic.c1 : ZMod 326441) ≠ 0 := by decide
theorem hpExp326441 : ¬ 326441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326449 : Nat.Prime 326449 := by norm_num
theorem hc1326449 : (K28Cubic.c1 : ZMod 326449) ≠ 0 := by decide
theorem hpExp326449 : ¬ 326449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326479 : Nat.Prime 326479 := by norm_num
theorem hc1326479 : (K28Cubic.c1 : ZMod 326479) ≠ 0 := by decide
theorem hpExp326479 : ¬ 326479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326497 : Nat.Prime 326497 := by norm_num
theorem hc1326497 : (K28Cubic.c1 : ZMod 326497) ≠ 0 := by decide
theorem hpExp326497 : ¬ 326497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326537 : Nat.Prime 326537 := by norm_num
theorem hc1326537 : (K28Cubic.c1 : ZMod 326537) ≠ 0 := by decide
theorem hpExp326537 : ¬ 326537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326539 : Nat.Prime 326539 := by norm_num
theorem hc1326539 : (K28Cubic.c1 : ZMod 326539) ≠ 0 := by decide
theorem hpExp326539 : ¬ 326539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326549 : Nat.Prime 326549 := by norm_num
theorem hc1326549 : (K28Cubic.c1 : ZMod 326549) ≠ 0 := by decide
theorem hpExp326549 : ¬ 326549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326561 : Nat.Prime 326561 := by norm_num
theorem hc1326561 : (K28Cubic.c1 : ZMod 326561) ≠ 0 := by decide
theorem hpExp326561 : ¬ 326561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326593 : Nat.Prime 326593 := by norm_num
theorem hc1326593 : (K28Cubic.c1 : ZMod 326593) ≠ 0 := by decide
theorem hpExp326593 : ¬ 326593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326609 : Nat.Prime 326609 := by norm_num
theorem hc1326609 : (K28Cubic.c1 : ZMod 326609) ≠ 0 := by decide
theorem hpExp326609 : ¬ 326609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326611 : Nat.Prime 326611 := by norm_num
theorem hc1326611 : (K28Cubic.c1 : ZMod 326611) ≠ 0 := by decide
theorem hpExp326611 : ¬ 326611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326633 : Nat.Prime 326633 := by norm_num
theorem hc1326633 : (K28Cubic.c1 : ZMod 326633) ≠ 0 := by decide
theorem hpExp326633 : ¬ 326633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326659 : Nat.Prime 326659 := by norm_num
theorem hc1326659 : (K28Cubic.c1 : ZMod 326659) ≠ 0 := by decide
theorem hpExp326659 : ¬ 326659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326663 : Nat.Prime 326663 := by norm_num
theorem hc1326663 : (K28Cubic.c1 : ZMod 326663) ≠ 0 := by decide
theorem hpExp326663 : ¬ 326663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326681 : Nat.Prime 326681 := by norm_num
theorem hc1326681 : (K28Cubic.c1 : ZMod 326681) ≠ 0 := by decide
theorem hpExp326681 : ¬ 326681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326687 : Nat.Prime 326687 := by norm_num
theorem hc1326687 : (K28Cubic.c1 : ZMod 326687) ≠ 0 := by decide
theorem hpExp326687 : ¬ 326687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326693 : Nat.Prime 326693 := by norm_num
theorem hc1326693 : (K28Cubic.c1 : ZMod 326693) ≠ 0 := by decide
theorem hpExp326693 : ¬ 326693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326707 : Nat.Prime 326707 := by norm_num
theorem hc1326707 : (K28Cubic.c1 : ZMod 326707) ≠ 0 := by decide
theorem hpExp326707 : ¬ 326707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326737 : Nat.Prime 326737 := by norm_num
theorem hc1326737 : (K28Cubic.c1 : ZMod 326737) ≠ 0 := by decide
theorem hpExp326737 : ¬ 326737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326741 : Nat.Prime 326741 := by norm_num
theorem hc1326741 : (K28Cubic.c1 : ZMod 326741) ≠ 0 := by decide
theorem hpExp326741 : ¬ 326741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326831 : Nat.Prime 326831 := by norm_num
theorem hc1326831 : (K28Cubic.c1 : ZMod 326831) ≠ 0 := by decide
theorem hpExp326831 : ¬ 326831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326863 : Nat.Prime 326863 := by norm_num
theorem hc1326863 : (K28Cubic.c1 : ZMod 326863) ≠ 0 := by decide
theorem hpExp326863 : ¬ 326863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326867 : Nat.Prime 326867 := by norm_num
theorem hc1326867 : (K28Cubic.c1 : ZMod 326867) ≠ 0 := by decide
theorem hpExp326867 : ¬ 326867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326869 : Nat.Prime 326869 := by norm_num
theorem hc1326869 : (K28Cubic.c1 : ZMod 326869) ≠ 0 := by decide
theorem hpExp326869 : ¬ 326869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326873 : Nat.Prime 326873 := by norm_num
theorem hc1326873 : (K28Cubic.c1 : ZMod 326873) ≠ 0 := by decide
theorem hpExp326873 : ¬ 326873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326903 : Nat.Prime 326903 := by norm_num
theorem hc1326903 : (K28Cubic.c1 : ZMod 326903) ≠ 0 := by decide
theorem hpExp326903 : ¬ 326903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326923 : Nat.Prime 326923 := by norm_num
theorem hc1326923 : (K28Cubic.c1 : ZMod 326923) ≠ 0 := by decide
theorem hpExp326923 : ¬ 326923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326939 : Nat.Prime 326939 := by norm_num
theorem hc1326939 : (K28Cubic.c1 : ZMod 326939) ≠ 0 := by decide
theorem hpExp326939 : ¬ 326939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp326941 : Nat.Prime 326941 := by norm_num
theorem hc1326941 : (K28Cubic.c1 : ZMod 326941) ≠ 0 := by decide
theorem hpExp326941 : ¬ 326941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 326941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block27904

/-- Raw-root certificates 27904 through 28159; original columns are stored explicitly. -/
def cert27904 : Fin 256 → RootCert := ![
  { original := ⟨27921, by norm_num⟩, p := 323801, hp := Block27904.hp323801, r := 242465, t := 10358, hrt := by decide, hc1 := Block27904.hc1323801, hpExp := Block27904.hpExp323801, ht := by decide },
  { original := ⟨27922, by norm_num⟩, p := 323803, hp := Block27904.hp323803, r := 304276, t := 76531, hrt := by decide, hc1 := Block27904.hc1323803, hpExp := Block27904.hpExp323803, ht := by decide },
  { original := ⟨27923, by norm_num⟩, p := 323819, hp := Block27904.hp323819, r := 13502, t := 267368, hrt := by decide, hc1 := Block27904.hc1323819, hpExp := Block27904.hpExp323819, ht := by decide },
  { original := ⟨27924, by norm_num⟩, p := 323879, hp := Block27904.hp323879, r := 129204, t := 23890, hrt := by decide, hc1 := Block27904.hc1323879, hpExp := Block27904.hpExp323879, ht := by decide },
  { original := ⟨27925, by norm_num⟩, p := 323903, hp := Block27904.hp323903, r := 97092, t := 250122, hrt := by decide, hc1 := Block27904.hc1323903, hpExp := Block27904.hpExp323903, ht := by decide },
  { original := ⟨27926, by norm_num⟩, p := 323923, hp := Block27904.hp323923, r := 14875, t := 143837, hrt := by decide, hc1 := Block27904.hc1323923, hpExp := Block27904.hpExp323923, ht := by decide },
  { original := ⟨27927, by norm_num⟩, p := 323927, hp := Block27904.hp323927, r := 150137, t := 266199, hrt := by decide, hc1 := Block27904.hc1323927, hpExp := Block27904.hpExp323927, ht := by decide },
  { original := ⟨27928, by norm_num⟩, p := 323933, hp := Block27904.hp323933, r := 15589, t := 19470, hrt := by decide, hc1 := Block27904.hc1323933, hpExp := Block27904.hpExp323933, ht := by decide },
  { original := ⟨27929, by norm_num⟩, p := 323933, hp := Block27904.hp323933, r := 52099, t := 140777, hrt := by decide, hc1 := Block27904.hc1323933, hpExp := Block27904.hpExp323933, ht := by decide },
  { original := ⟨27930, by norm_num⟩, p := 323933, hp := Block27904.hp323933, r := 89169, t := 163686, hrt := by decide, hc1 := Block27904.hc1323933, hpExp := Block27904.hpExp323933, ht := by decide },
  { original := ⟨27931, by norm_num⟩, p := 323951, hp := Block27904.hp323951, r := 13360, t := 301253, hrt := by decide, hc1 := Block27904.hc1323951, hpExp := Block27904.hpExp323951, ht := by decide },
  { original := ⟨27932, by norm_num⟩, p := 323957, hp := Block27904.hp323957, r := 102726, t := 103376, hrt := by decide, hc1 := Block27904.hc1323957, hpExp := Block27904.hpExp323957, ht := by decide },
  { original := ⟨27933, by norm_num⟩, p := 323987, hp := Block27904.hp323987, r := 209876, t := 305303, hrt := by decide, hc1 := Block27904.hc1323987, hpExp := Block27904.hpExp323987, ht := by decide },
  { original := ⟨27934, by norm_num⟩, p := 324011, hp := Block27904.hp324011, r := 266828, t := 26272, hrt := by decide, hc1 := Block27904.hc1324011, hpExp := Block27904.hpExp324011, ht := by decide },
  { original := ⟨27935, by norm_num⟩, p := 324053, hp := Block27904.hp324053, r := 160106, t := 177329, hrt := by decide, hc1 := Block27904.hc1324053, hpExp := Block27904.hpExp324053, ht := by decide },
  { original := ⟨27936, by norm_num⟩, p := 324067, hp := Block27904.hp324067, r := 105403, t := 63239, hrt := by decide, hc1 := Block27904.hc1324067, hpExp := Block27904.hpExp324067, ht := by decide },
  { original := ⟨27937, by norm_num⟩, p := 324073, hp := Block27904.hp324073, r := 181086, t := 259859, hrt := by decide, hc1 := Block27904.hc1324073, hpExp := Block27904.hpExp324073, ht := by decide },
  { original := ⟨27938, by norm_num⟩, p := 324089, hp := Block27904.hp324089, r := 69632, t := 274512, hrt := by decide, hc1 := Block27904.hc1324089, hpExp := Block27904.hpExp324089, ht := by decide },
  { original := ⟨27939, by norm_num⟩, p := 324097, hp := Block27904.hp324097, r := 285216, t := 94382, hrt := by decide, hc1 := Block27904.hc1324097, hpExp := Block27904.hpExp324097, ht := by decide },
  { original := ⟨27940, by norm_num⟩, p := 324113, hp := Block27904.hp324113, r := 247737, t := 48694, hrt := by decide, hc1 := Block27904.hc1324113, hpExp := Block27904.hpExp324113, ht := by decide },
  { original := ⟨27941, by norm_num⟩, p := 324119, hp := Block27904.hp324119, r := 49446, t := 322118, hrt := by decide, hc1 := Block27904.hc1324119, hpExp := Block27904.hpExp324119, ht := by decide },
  { original := ⟨27942, by norm_num⟩, p := 324131, hp := Block27904.hp324131, r := 153622, t := 72914, hrt := by decide, hc1 := Block27904.hc1324131, hpExp := Block27904.hpExp324131, ht := by decide },
  { original := ⟨27943, by norm_num⟩, p := 324143, hp := Block27904.hp324143, r := 44925, t := 75464, hrt := by decide, hc1 := Block27904.hc1324143, hpExp := Block27904.hpExp324143, ht := by decide },
  { original := ⟨27944, by norm_num⟩, p := 324151, hp := Block27904.hp324151, r := 315885, t := 241035, hrt := by decide, hc1 := Block27904.hc1324151, hpExp := Block27904.hpExp324151, ht := by decide },
  { original := ⟨27945, by norm_num⟩, p := 324199, hp := Block27904.hp324199, r := 157675, t := 118105, hrt := by decide, hc1 := Block27904.hc1324199, hpExp := Block27904.hpExp324199, ht := by decide },
  { original := ⟨27946, by norm_num⟩, p := 324209, hp := Block27904.hp324209, r := 134059, t := 28287, hrt := by decide, hc1 := Block27904.hc1324209, hpExp := Block27904.hpExp324209, ht := by decide },
  { original := ⟨27947, by norm_num⟩, p := 324209, hp := Block27904.hp324209, r := 242228, t := 304713, hrt := by decide, hc1 := Block27904.hc1324209, hpExp := Block27904.hpExp324209, ht := by decide },
  { original := ⟨27948, by norm_num⟩, p := 324209, hp := Block27904.hp324209, r := 289373, t := 315418, hrt := by decide, hc1 := Block27904.hc1324209, hpExp := Block27904.hpExp324209, ht := by decide },
  { original := ⟨27949, by norm_num⟩, p := 324217, hp := Block27904.hp324217, r := 188781, t := 196093, hrt := by decide, hc1 := Block27904.hc1324217, hpExp := Block27904.hpExp324217, ht := by decide },
  { original := ⟨27950, by norm_num⟩, p := 324223, hp := Block27904.hp324223, r := 210524, t := 113906, hrt := by decide, hc1 := Block27904.hc1324223, hpExp := Block27904.hpExp324223, ht := by decide },
  { original := ⟨27951, by norm_num⟩, p := 324239, hp := Block27904.hp324239, r := 321796, t := 143856, hrt := by decide, hc1 := Block27904.hc1324239, hpExp := Block27904.hpExp324239, ht := by decide },
  { original := ⟨27952, by norm_num⟩, p := 324293, hp := Block27904.hp324293, r := 208090, t := 250938, hrt := by decide, hc1 := Block27904.hc1324293, hpExp := Block27904.hpExp324293, ht := by decide },
  { original := ⟨27953, by norm_num⟩, p := 324319, hp := Block27904.hp324319, r := 55553, t := 46344, hrt := by decide, hc1 := Block27904.hc1324319, hpExp := Block27904.hpExp324319, ht := by decide },
  { original := ⟨27954, by norm_num⟩, p := 324319, hp := Block27904.hp324319, r := 89409, t := 219053, hrt := by decide, hc1 := Block27904.hc1324319, hpExp := Block27904.hpExp324319, ht := by decide },
  { original := ⟨27955, by norm_num⟩, p := 324319, hp := Block27904.hp324319, r := 168948, t := 58922, hrt := by decide, hc1 := Block27904.hc1324319, hpExp := Block27904.hpExp324319, ht := by decide },
  { original := ⟨27956, by norm_num⟩, p := 324341, hp := Block27904.hp324341, r := 177193, t := 294485, hrt := by decide, hc1 := Block27904.hc1324341, hpExp := Block27904.hpExp324341, ht := by decide },
  { original := ⟨27957, by norm_num⟩, p := 324361, hp := Block27904.hp324361, r := 87739, t := 249884, hrt := by decide, hc1 := Block27904.hc1324361, hpExp := Block27904.hpExp324361, ht := by decide },
  { original := ⟨27958, by norm_num⟩, p := 324391, hp := Block27904.hp324391, r := 143255, t := 118804, hrt := by decide, hc1 := Block27904.hc1324391, hpExp := Block27904.hpExp324391, ht := by decide },
  { original := ⟨27959, by norm_num⟩, p := 324403, hp := Block27904.hp324403, r := 45474, t := 306207, hrt := by decide, hc1 := Block27904.hc1324403, hpExp := Block27904.hpExp324403, ht := by decide },
  { original := ⟨27960, by norm_num⟩, p := 324419, hp := Block27904.hp324419, r := 288662, t := 205408, hrt := by decide, hc1 := Block27904.hc1324419, hpExp := Block27904.hpExp324419, ht := by decide },
  { original := ⟨27961, by norm_num⟩, p := 324427, hp := Block27904.hp324427, r := 90392, t := 184749, hrt := by decide, hc1 := Block27904.hc1324427, hpExp := Block27904.hpExp324427, ht := by decide },
  { original := ⟨27962, by norm_num⟩, p := 324431, hp := Block27904.hp324431, r := 180150, t := 130459, hrt := by decide, hc1 := Block27904.hc1324431, hpExp := Block27904.hpExp324431, ht := by decide },
  { original := ⟨27963, by norm_num⟩, p := 324437, hp := Block27904.hp324437, r := 199922, t := 95971, hrt := by decide, hc1 := Block27904.hc1324437, hpExp := Block27904.hpExp324437, ht := by decide },
  { original := ⟨27964, by norm_num⟩, p := 324449, hp := Block27904.hp324449, r := 200435, t := 64973, hrt := by decide, hc1 := Block27904.hc1324449, hpExp := Block27904.hpExp324449, ht := by decide },
  { original := ⟨27965, by norm_num⟩, p := 324469, hp := Block27904.hp324469, r := 252454, t := 239917, hrt := by decide, hc1 := Block27904.hc1324469, hpExp := Block27904.hpExp324469, ht := by decide },
  { original := ⟨27966, by norm_num⟩, p := 324473, hp := Block27904.hp324473, r := 167988, t := 111641, hrt := by decide, hc1 := Block27904.hc1324473, hpExp := Block27904.hpExp324473, ht := by decide },
  { original := ⟨27967, by norm_num⟩, p := 324473, hp := Block27904.hp324473, r := 180745, t := 161335, hrt := by decide, hc1 := Block27904.hc1324473, hpExp := Block27904.hpExp324473, ht := by decide },
  { original := ⟨27968, by norm_num⟩, p := 324473, hp := Block27904.hp324473, r := 232364, t := 51497, hrt := by decide, hc1 := Block27904.hc1324473, hpExp := Block27904.hpExp324473, ht := by decide },
  { original := ⟨27969, by norm_num⟩, p := 324491, hp := Block27904.hp324491, r := 105778, t := 170368, hrt := by decide, hc1 := Block27904.hc1324491, hpExp := Block27904.hpExp324491, ht := by decide },
  { original := ⟨27970, by norm_num⟩, p := 324491, hp := Block27904.hp324491, r := 154897, t := 93424, hrt := by decide, hc1 := Block27904.hc1324491, hpExp := Block27904.hpExp324491, ht := by decide },
  { original := ⟨27971, by norm_num⟩, p := 324491, hp := Block27904.hp324491, r := 249737, t := 60699, hrt := by decide, hc1 := Block27904.hc1324491, hpExp := Block27904.hpExp324491, ht := by decide },
  { original := ⟨27972, by norm_num⟩, p := 324497, hp := Block27904.hp324497, r := 250383, t := 148341, hrt := by decide, hc1 := Block27904.hc1324497, hpExp := Block27904.hpExp324497, ht := by decide },
  { original := ⟨27973, by norm_num⟩, p := 324503, hp := Block27904.hp324503, r := 284791, t := 88641, hrt := by decide, hc1 := Block27904.hc1324503, hpExp := Block27904.hpExp324503, ht := by decide },
  { original := ⟨27974, by norm_num⟩, p := 324517, hp := Block27904.hp324517, r := 182175, t := 74527, hrt := by decide, hc1 := Block27904.hc1324517, hpExp := Block27904.hpExp324517, ht := by decide },
  { original := ⟨27975, by norm_num⟩, p := 324523, hp := Block27904.hp324523, r := 173921, t := 76130, hrt := by decide, hc1 := Block27904.hc1324523, hpExp := Block27904.hpExp324523, ht := by decide },
  { original := ⟨27976, by norm_num⟩, p := 324557, hp := Block27904.hp324557, r := 131145, t := 999, hrt := by decide, hc1 := Block27904.hc1324557, hpExp := Block27904.hpExp324557, ht := by decide },
  { original := ⟨27977, by norm_num⟩, p := 324587, hp := Block27904.hp324587, r := 42872, t := 204375, hrt := by decide, hc1 := Block27904.hc1324587, hpExp := Block27904.hpExp324587, ht := by decide },
  { original := ⟨27978, by norm_num⟩, p := 324587, hp := Block27904.hp324587, r := 85290, t := 68116, hrt := by decide, hc1 := Block27904.hc1324587, hpExp := Block27904.hpExp324587, ht := by decide },
  { original := ⟨27979, by norm_num⟩, p := 324587, hp := Block27904.hp324587, r := 261369, t := 52096, hrt := by decide, hc1 := Block27904.hc1324587, hpExp := Block27904.hpExp324587, ht := by decide },
  { original := ⟨27980, by norm_num⟩, p := 324619, hp := Block27904.hp324619, r := 263746, t := 64879, hrt := by decide, hc1 := Block27904.hc1324619, hpExp := Block27904.hpExp324619, ht := by decide },
  { original := ⟨27981, by norm_num⟩, p := 324641, hp := Block27904.hp324641, r := 265370, t := 152925, hrt := by decide, hc1 := Block27904.hc1324641, hpExp := Block27904.hpExp324641, ht := by decide },
  { original := ⟨27982, by norm_num⟩, p := 324647, hp := Block27904.hp324647, r := 10648, t := 217076, hrt := by decide, hc1 := Block27904.hc1324647, hpExp := Block27904.hpExp324647, ht := by decide },
  { original := ⟨27983, by norm_num⟩, p := 324661, hp := Block27904.hp324661, r := 99647, t := 192862, hrt := by decide, hc1 := Block27904.hc1324661, hpExp := Block27904.hpExp324661, ht := by decide },
  { original := ⟨27984, by norm_num⟩, p := 324697, hp := Block27904.hp324697, r := 120084, t := 110311, hrt := by decide, hc1 := Block27904.hc1324697, hpExp := Block27904.hpExp324697, ht := by decide },
  { original := ⟨27985, by norm_num⟩, p := 324697, hp := Block27904.hp324697, r := 183064, t := 306736, hrt := by decide, hc1 := Block27904.hc1324697, hpExp := Block27904.hpExp324697, ht := by decide },
  { original := ⟨27986, by norm_num⟩, p := 324697, hp := Block27904.hp324697, r := 258783, t := 232347, hrt := by decide, hc1 := Block27904.hc1324697, hpExp := Block27904.hpExp324697, ht := by decide },
  { original := ⟨27987, by norm_num⟩, p := 324707, hp := Block27904.hp324707, r := 87088, t := 70207, hrt := by decide, hc1 := Block27904.hc1324707, hpExp := Block27904.hpExp324707, ht := by decide },
  { original := ⟨27988, by norm_num⟩, p := 324733, hp := Block27904.hp324733, r := 247786, t := 116838, hrt := by decide, hc1 := Block27904.hc1324733, hpExp := Block27904.hpExp324733, ht := by decide },
  { original := ⟨27989, by norm_num⟩, p := 324733, hp := Block27904.hp324733, r := 294577, t := 61428, hrt := by decide, hc1 := Block27904.hc1324733, hpExp := Block27904.hpExp324733, ht := by decide },
  { original := ⟨27990, by norm_num⟩, p := 324733, hp := Block27904.hp324733, r := 315087, t := 146467, hrt := by decide, hc1 := Block27904.hc1324733, hpExp := Block27904.hpExp324733, ht := by decide },
  { original := ⟨27991, by norm_num⟩, p := 324743, hp := Block27904.hp324743, r := 212770, t := 160848, hrt := by decide, hc1 := Block27904.hc1324743, hpExp := Block27904.hpExp324743, ht := by decide },
  { original := ⟨27992, by norm_num⟩, p := 324773, hp := Block27904.hp324773, r := 156648, t := 285158, hrt := by decide, hc1 := Block27904.hc1324773, hpExp := Block27904.hpExp324773, ht := by decide },
  { original := ⟨27993, by norm_num⟩, p := 324773, hp := Block27904.hp324773, r := 167415, t := 12172, hrt := by decide, hc1 := Block27904.hc1324773, hpExp := Block27904.hpExp324773, ht := by decide },
  { original := ⟨27994, by norm_num⟩, p := 324773, hp := Block27904.hp324773, r := 172139, t := 27443, hrt := by decide, hc1 := Block27904.hc1324773, hpExp := Block27904.hpExp324773, ht := by decide },
  { original := ⟨27995, by norm_num⟩, p := 324791, hp := Block27904.hp324791, r := 82931, t := 265910, hrt := by decide, hc1 := Block27904.hc1324791, hpExp := Block27904.hpExp324791, ht := by decide },
  { original := ⟨27996, by norm_num⟩, p := 324799, hp := Block27904.hp324799, r := 93262, t := 19206, hrt := by decide, hc1 := Block27904.hc1324799, hpExp := Block27904.hpExp324799, ht := by decide },
  { original := ⟨27997, by norm_num⟩, p := 324799, hp := Block27904.hp324799, r := 149151, t := 308511, hrt := by decide, hc1 := Block27904.hc1324799, hpExp := Block27904.hpExp324799, ht := by decide },
  { original := ⟨27998, by norm_num⟩, p := 324799, hp := Block27904.hp324799, r := 268106, t := 321881, hrt := by decide, hc1 := Block27904.hc1324799, hpExp := Block27904.hpExp324799, ht := by decide },
  { original := ⟨27999, by norm_num⟩, p := 324809, hp := Block27904.hp324809, r := 91610, t := 110289, hrt := by decide, hc1 := Block27904.hc1324809, hpExp := Block27904.hpExp324809, ht := by decide },
  { original := ⟨28000, by norm_num⟩, p := 324869, hp := Block27904.hp324869, r := 1505, t := 270759, hrt := by decide, hc1 := Block27904.hc1324869, hpExp := Block27904.hpExp324869, ht := by decide },
  { original := ⟨28001, by norm_num⟩, p := 324869, hp := Block27904.hp324869, r := 91847, t := 91778, hrt := by decide, hc1 := Block27904.hc1324869, hpExp := Block27904.hpExp324869, ht := by decide },
  { original := ⟨28002, by norm_num⟩, p := 324869, hp := Block27904.hp324869, r := 166363, t := 287201, hrt := by decide, hc1 := Block27904.hc1324869, hpExp := Block27904.hpExp324869, ht := by decide },
  { original := ⟨28003, by norm_num⟩, p := 324871, hp := Block27904.hp324871, r := 108962, t := 87774, hrt := by decide, hc1 := Block27904.hc1324871, hpExp := Block27904.hpExp324871, ht := by decide },
  { original := ⟨28004, by norm_num⟩, p := 324889, hp := Block27904.hp324889, r := 18081, t := 51628, hrt := by decide, hc1 := Block27904.hc1324889, hpExp := Block27904.hpExp324889, ht := by decide },
  { original := ⟨28005, by norm_num⟩, p := 324893, hp := Block27904.hp324893, r := 298668, t := 240668, hrt := by decide, hc1 := Block27904.hc1324893, hpExp := Block27904.hpExp324893, ht := by decide },
  { original := ⟨28006, by norm_num⟩, p := 324901, hp := Block27904.hp324901, r := 177724, t := 252744, hrt := by decide, hc1 := Block27904.hc1324901, hpExp := Block27904.hpExp324901, ht := by decide },
  { original := ⟨28007, by norm_num⟩, p := 324931, hp := Block27904.hp324931, r := 249683, t := 230981, hrt := by decide, hc1 := Block27904.hc1324931, hpExp := Block27904.hpExp324931, ht := by decide },
  { original := ⟨28008, by norm_num⟩, p := 324949, hp := Block27904.hp324949, r := 2199, t := 8939, hrt := by decide, hc1 := Block27904.hc1324949, hpExp := Block27904.hpExp324949, ht := by decide },
  { original := ⟨28009, by norm_num⟩, p := 324953, hp := Block27904.hp324953, r := 192495, t := 317247, hrt := by decide, hc1 := Block27904.hc1324953, hpExp := Block27904.hpExp324953, ht := by decide },
  { original := ⟨28010, by norm_num⟩, p := 324977, hp := Block27904.hp324977, r := 176995, t := 185242, hrt := by decide, hc1 := Block27904.hc1324977, hpExp := Block27904.hpExp324977, ht := by decide },
  { original := ⟨28011, by norm_num⟩, p := 324983, hp := Block27904.hp324983, r := 84750, t := 315848, hrt := by decide, hc1 := Block27904.hc1324983, hpExp := Block27904.hpExp324983, ht := by decide },
  { original := ⟨28012, by norm_num⟩, p := 324991, hp := Block27904.hp324991, r := 296947, t := 302895, hrt := by decide, hc1 := Block27904.hc1324991, hpExp := Block27904.hpExp324991, ht := by decide },
  { original := ⟨28013, by norm_num⟩, p := 325001, hp := Block27904.hp325001, r := 282936, t := 175888, hrt := by decide, hc1 := Block27904.hc1325001, hpExp := Block27904.hpExp325001, ht := by decide },
  { original := ⟨28014, by norm_num⟩, p := 325021, hp := Block27904.hp325021, r := 320142, t := 10266, hrt := by decide, hc1 := Block27904.hc1325021, hpExp := Block27904.hpExp325021, ht := by decide },
  { original := ⟨28015, by norm_num⟩, p := 325027, hp := Block27904.hp325027, r := 91288, t := 1551, hrt := by decide, hc1 := Block27904.hc1325027, hpExp := Block27904.hpExp325027, ht := by decide },
  { original := ⟨28016, by norm_num⟩, p := 325027, hp := Block27904.hp325027, r := 186752, t := 183120, hrt := by decide, hc1 := Block27904.hc1325027, hpExp := Block27904.hpExp325027, ht := by decide },
  { original := ⟨28017, by norm_num⟩, p := 325027, hp := Block27904.hp325027, r := 246856, t := 140356, hrt := by decide, hc1 := Block27904.hc1325027, hpExp := Block27904.hpExp325027, ht := by decide },
  { original := ⟨28018, by norm_num⟩, p := 325043, hp := Block27904.hp325043, r := 203563, t := 137378, hrt := by decide, hc1 := Block27904.hc1325043, hpExp := Block27904.hpExp325043, ht := by decide },
  { original := ⟨28019, by norm_num⟩, p := 325051, hp := Block27904.hp325051, r := 9179, t := 162113, hrt := by decide, hc1 := Block27904.hc1325051, hpExp := Block27904.hpExp325051, ht := by decide },
  { original := ⟨28020, by norm_num⟩, p := 325063, hp := Block27904.hp325063, r := 243769, t := 153046, hrt := by decide, hc1 := Block27904.hc1325063, hpExp := Block27904.hpExp325063, ht := by decide },
  { original := ⟨28021, by norm_num⟩, p := 325079, hp := Block27904.hp325079, r := 110370, t := 214001, hrt := by decide, hc1 := Block27904.hc1325079, hpExp := Block27904.hpExp325079, ht := by decide },
  { original := ⟨28022, by norm_num⟩, p := 325081, hp := Block27904.hp325081, r := 241619, t := 163713, hrt := by decide, hc1 := Block27904.hc1325081, hpExp := Block27904.hpExp325081, ht := by decide },
  { original := ⟨28023, by norm_num⟩, p := 325093, hp := Block27904.hp325093, r := 82041, t := 322156, hrt := by decide, hc1 := Block27904.hc1325093, hpExp := Block27904.hpExp325093, ht := by decide },
  { original := ⟨28024, by norm_num⟩, p := 325133, hp := Block27904.hp325133, r := 244426, t := 13525, hrt := by decide, hc1 := Block27904.hc1325133, hpExp := Block27904.hpExp325133, ht := by decide },
  { original := ⟨28025, by norm_num⟩, p := 325163, hp := Block27904.hp325163, r := 141483, t := 280690, hrt := by decide, hc1 := Block27904.hc1325163, hpExp := Block27904.hpExp325163, ht := by decide },
  { original := ⟨28026, by norm_num⟩, p := 325163, hp := Block27904.hp325163, r := 223863, t := 74615, hrt := by decide, hc1 := Block27904.hc1325163, hpExp := Block27904.hpExp325163, ht := by decide },
  { original := ⟨28027, by norm_num⟩, p := 325163, hp := Block27904.hp325163, r := 303657, t := 295021, hrt := by decide, hc1 := Block27904.hc1325163, hpExp := Block27904.hpExp325163, ht := by decide },
  { original := ⟨28028, by norm_num⟩, p := 325181, hp := Block27904.hp325181, r := 69039, t := 260190, hrt := by decide, hc1 := Block27904.hc1325181, hpExp := Block27904.hpExp325181, ht := by decide },
  { original := ⟨28029, by norm_num⟩, p := 325181, hp := Block27904.hp325181, r := 237237, t := 142708, hrt := by decide, hc1 := Block27904.hc1325181, hpExp := Block27904.hpExp325181, ht := by decide },
  { original := ⟨28030, by norm_num⟩, p := 325181, hp := Block27904.hp325181, r := 272250, t := 247464, hrt := by decide, hc1 := Block27904.hc1325181, hpExp := Block27904.hpExp325181, ht := by decide },
  { original := ⟨28031, by norm_num⟩, p := 325187, hp := Block27904.hp325187, r := 61260, t := 116404, hrt := by decide, hc1 := Block27904.hc1325187, hpExp := Block27904.hpExp325187, ht := by decide },
  { original := ⟨28032, by norm_num⟩, p := 325189, hp := Block27904.hp325189, r := 217406, t := 236275, hrt := by decide, hc1 := Block27904.hc1325189, hpExp := Block27904.hpExp325189, ht := by decide },
  { original := ⟨28033, by norm_num⟩, p := 325201, hp := Block27904.hp325201, r := 125282, t := 147846, hrt := by decide, hc1 := Block27904.hc1325201, hpExp := Block27904.hpExp325201, ht := by decide },
  { original := ⟨28034, by norm_num⟩, p := 325229, hp := Block27904.hp325229, r := 247566, t := 270491, hrt := by decide, hc1 := Block27904.hc1325229, hpExp := Block27904.hpExp325229, ht := by decide },
  { original := ⟨28035, by norm_num⟩, p := 325249, hp := Block27904.hp325249, r := 214463, t := 100682, hrt := by decide, hc1 := Block27904.hc1325249, hpExp := Block27904.hpExp325249, ht := by decide },
  { original := ⟨28036, by norm_num⟩, p := 325271, hp := Block27904.hp325271, r := 282152, t := 264570, hrt := by decide, hc1 := Block27904.hc1325271, hpExp := Block27904.hpExp325271, ht := by decide },
  { original := ⟨28037, by norm_num⟩, p := 325307, hp := Block27904.hp325307, r := 213627, t := 187375, hrt := by decide, hc1 := Block27904.hc1325307, hpExp := Block27904.hpExp325307, ht := by decide },
  { original := ⟨28038, by norm_num⟩, p := 325309, hp := Block27904.hp325309, r := 80970, t := 45867, hrt := by decide, hc1 := Block27904.hc1325309, hpExp := Block27904.hpExp325309, ht := by decide },
  { original := ⟨28039, by norm_num⟩, p := 325309, hp := Block27904.hp325309, r := 113016, t := 67189, hrt := by decide, hc1 := Block27904.hc1325309, hpExp := Block27904.hpExp325309, ht := by decide },
  { original := ⟨28040, by norm_num⟩, p := 325309, hp := Block27904.hp325309, r := 230009, t := 212253, hrt := by decide, hc1 := Block27904.hc1325309, hpExp := Block27904.hpExp325309, ht := by decide },
  { original := ⟨28041, by norm_num⟩, p := 325319, hp := Block27904.hp325319, r := 139188, t := 182683, hrt := by decide, hc1 := Block27904.hc1325319, hpExp := Block27904.hpExp325319, ht := by decide },
  { original := ⟨28042, by norm_num⟩, p := 325333, hp := Block27904.hp325333, r := 52644, t := 64258, hrt := by decide, hc1 := Block27904.hc1325333, hpExp := Block27904.hpExp325333, ht := by decide },
  { original := ⟨28043, by norm_num⟩, p := 325379, hp := Block27904.hp325379, r := 44653, t := 15631, hrt := by decide, hc1 := Block27904.hc1325379, hpExp := Block27904.hpExp325379, ht := by decide },
  { original := ⟨28044, by norm_num⟩, p := 325379, hp := Block27904.hp325379, r := 62725, t := 181229, hrt := by decide, hc1 := Block27904.hc1325379, hpExp := Block27904.hpExp325379, ht := by decide },
  { original := ⟨28045, by norm_num⟩, p := 325379, hp := Block27904.hp325379, r := 188627, t := 128519, hrt := by decide, hc1 := Block27904.hc1325379, hpExp := Block27904.hpExp325379, ht := by decide },
  { original := ⟨28046, by norm_num⟩, p := 325421, hp := Block27904.hp325421, r := 68116, t := 51786, hrt := by decide, hc1 := Block27904.hc1325421, hpExp := Block27904.hpExp325421, ht := by decide },
  { original := ⟨28047, by norm_num⟩, p := 325439, hp := Block27904.hp325439, r := 253807, t := 279996, hrt := by decide, hc1 := Block27904.hc1325439, hpExp := Block27904.hpExp325439, ht := by decide },
  { original := ⟨28048, by norm_num⟩, p := 325447, hp := Block27904.hp325447, r := 173828, t := 208393, hrt := by decide, hc1 := Block27904.hc1325447, hpExp := Block27904.hpExp325447, ht := by decide },
  { original := ⟨28049, by norm_num⟩, p := 325453, hp := Block27904.hp325453, r := 40556, t := 263768, hrt := by decide, hc1 := Block27904.hc1325453, hpExp := Block27904.hpExp325453, ht := by decide },
  { original := ⟨28050, by norm_num⟩, p := 325459, hp := Block27904.hp325459, r := 273958, t := 262053, hrt := by decide, hc1 := Block27904.hc1325459, hpExp := Block27904.hpExp325459, ht := by decide },
  { original := ⟨28051, by norm_num⟩, p := 325463, hp := Block27904.hp325463, r := 171235, t := 60114, hrt := by decide, hc1 := Block27904.hc1325463, hpExp := Block27904.hpExp325463, ht := by decide },
  { original := ⟨28052, by norm_num⟩, p := 325477, hp := Block27904.hp325477, r := 202022, t := 87130, hrt := by decide, hc1 := Block27904.hc1325477, hpExp := Block27904.hpExp325477, ht := by decide },
  { original := ⟨28053, by norm_num⟩, p := 325487, hp := Block27904.hp325487, r := 294876, t := 200229, hrt := by decide, hc1 := Block27904.hc1325487, hpExp := Block27904.hpExp325487, ht := by decide },
  { original := ⟨28054, by norm_num⟩, p := 325513, hp := Block27904.hp325513, r := 31372, t := 220231, hrt := by decide, hc1 := Block27904.hc1325513, hpExp := Block27904.hpExp325513, ht := by decide },
  { original := ⟨28055, by norm_num⟩, p := 325517, hp := Block27904.hp325517, r := 31285, t := 194436, hrt := by decide, hc1 := Block27904.hc1325517, hpExp := Block27904.hpExp325517, ht := by decide },
  { original := ⟨28056, by norm_num⟩, p := 325517, hp := Block27904.hp325517, r := 113056, t := 195709, hrt := by decide, hc1 := Block27904.hc1325517, hpExp := Block27904.hpExp325517, ht := by decide },
  { original := ⟨28057, by norm_num⟩, p := 325517, hp := Block27904.hp325517, r := 173772, t := 260889, hrt := by decide, hc1 := Block27904.hc1325517, hpExp := Block27904.hpExp325517, ht := by decide },
  { original := ⟨28058, by norm_num⟩, p := 325541, hp := Block27904.hp325541, r := 271563, t := 179669, hrt := by decide, hc1 := Block27904.hc1325541, hpExp := Block27904.hpExp325541, ht := by decide },
  { original := ⟨28059, by norm_num⟩, p := 325543, hp := Block27904.hp325543, r := 60483, t := 296478, hrt := by decide, hc1 := Block27904.hc1325543, hpExp := Block27904.hpExp325543, ht := by decide },
  { original := ⟨28060, by norm_num⟩, p := 325571, hp := Block27904.hp325571, r := 184928, t := 266504, hrt := by decide, hc1 := Block27904.hc1325571, hpExp := Block27904.hpExp325571, ht := by decide },
  { original := ⟨28061, by norm_num⟩, p := 325597, hp := Block27904.hp325597, r := 236388, t := 5198, hrt := by decide, hc1 := Block27904.hc1325597, hpExp := Block27904.hpExp325597, ht := by decide },
  { original := ⟨28062, by norm_num⟩, p := 325631, hp := Block27904.hp325631, r := 321486, t := 135575, hrt := by decide, hc1 := Block27904.hc1325631, hpExp := Block27904.hpExp325631, ht := by decide },
  { original := ⟨28063, by norm_num⟩, p := 325643, hp := Block27904.hp325643, r := 230279, t := 178787, hrt := by decide, hc1 := Block27904.hc1325643, hpExp := Block27904.hpExp325643, ht := by decide },
  { original := ⟨28064, by norm_num⟩, p := 325643, hp := Block27904.hp325643, r := 236687, t := 191307, hrt := by decide, hc1 := Block27904.hc1325643, hpExp := Block27904.hpExp325643, ht := by decide },
  { original := ⟨28065, by norm_num⟩, p := 325643, hp := Block27904.hp325643, r := 258763, t := 281192, hrt := by decide, hc1 := Block27904.hc1325643, hpExp := Block27904.hpExp325643, ht := by decide },
  { original := ⟨28066, by norm_num⟩, p := 325667, hp := Block27904.hp325667, r := 72054, t := 71034, hrt := by decide, hc1 := Block27904.hc1325667, hpExp := Block27904.hpExp325667, ht := by decide },
  { original := ⟨28067, by norm_num⟩, p := 325673, hp := Block27904.hp325673, r := 160794, t := 279628, hrt := by decide, hc1 := Block27904.hc1325673, hpExp := Block27904.hpExp325673, ht := by decide },
  { original := ⟨28068, by norm_num⟩, p := 325691, hp := Block27904.hp325691, r := 230123, t := 78480, hrt := by decide, hc1 := Block27904.hc1325691, hpExp := Block27904.hpExp325691, ht := by decide },
  { original := ⟨28069, by norm_num⟩, p := 325691, hp := Block27904.hp325691, r := 272753, t := 235803, hrt := by decide, hc1 := Block27904.hc1325691, hpExp := Block27904.hpExp325691, ht := by decide },
  { original := ⟨28070, by norm_num⟩, p := 325691, hp := Block27904.hp325691, r := 312194, t := 11408, hrt := by decide, hc1 := Block27904.hc1325691, hpExp := Block27904.hpExp325691, ht := by decide },
  { original := ⟨28071, by norm_num⟩, p := 325693, hp := Block27904.hp325693, r := 123823, t := 224934, hrt := by decide, hc1 := Block27904.hc1325693, hpExp := Block27904.hpExp325693, ht := by decide },
  { original := ⟨28072, by norm_num⟩, p := 325697, hp := Block27904.hp325697, r := 198055, t := 91906, hrt := by decide, hc1 := Block27904.hc1325697, hpExp := Block27904.hpExp325697, ht := by decide },
  { original := ⟨28073, by norm_num⟩, p := 325709, hp := Block27904.hp325709, r := 116289, t := 66761, hrt := by decide, hc1 := Block27904.hc1325709, hpExp := Block27904.hpExp325709, ht := by decide },
  { original := ⟨28074, by norm_num⟩, p := 325709, hp := Block27904.hp325709, r := 120213, t := 70621, hrt := by decide, hc1 := Block27904.hc1325709, hpExp := Block27904.hpExp325709, ht := by decide },
  { original := ⟨28075, by norm_num⟩, p := 325709, hp := Block27904.hp325709, r := 162578, t := 188327, hrt := by decide, hc1 := Block27904.hc1325709, hpExp := Block27904.hpExp325709, ht := by decide },
  { original := ⟨28076, by norm_num⟩, p := 325723, hp := Block27904.hp325723, r := 78950, t := 89934, hrt := by decide, hc1 := Block27904.hc1325723, hpExp := Block27904.hpExp325723, ht := by decide },
  { original := ⟨28077, by norm_num⟩, p := 325729, hp := Block27904.hp325729, r := 61679, t := 49740, hrt := by decide, hc1 := Block27904.hc1325729, hpExp := Block27904.hpExp325729, ht := by decide },
  { original := ⟨28078, by norm_num⟩, p := 325747, hp := Block27904.hp325747, r := 89528, t := 256361, hrt := by decide, hc1 := Block27904.hc1325747, hpExp := Block27904.hpExp325747, ht := by decide },
  { original := ⟨28079, by norm_num⟩, p := 325747, hp := Block27904.hp325747, r := 114761, t := 294550, hrt := by decide, hc1 := Block27904.hc1325747, hpExp := Block27904.hpExp325747, ht := by decide },
  { original := ⟨28080, by norm_num⟩, p := 325747, hp := Block27904.hp325747, r := 295568, t := 100583, hrt := by decide, hc1 := Block27904.hc1325747, hpExp := Block27904.hpExp325747, ht := by decide },
  { original := ⟨28081, by norm_num⟩, p := 325769, hp := Block27904.hp325769, r := 205304, t := 99588, hrt := by decide, hc1 := Block27904.hc1325769, hpExp := Block27904.hpExp325769, ht := by decide },
  { original := ⟨28082, by norm_num⟩, p := 325777, hp := Block27904.hp325777, r := 111134, t := 118175, hrt := by decide, hc1 := Block27904.hc1325777, hpExp := Block27904.hpExp325777, ht := by decide },
  { original := ⟨28083, by norm_num⟩, p := 325777, hp := Block27904.hp325777, r := 177815, t := 26999, hrt := by decide, hc1 := Block27904.hc1325777, hpExp := Block27904.hpExp325777, ht := by decide },
  { original := ⟨28084, by norm_num⟩, p := 325777, hp := Block27904.hp325777, r := 287879, t := 180603, hrt := by decide, hc1 := Block27904.hc1325777, hpExp := Block27904.hpExp325777, ht := by decide },
  { original := ⟨28085, by norm_num⟩, p := 325781, hp := Block27904.hp325781, r := 44605, t := 221467, hrt := by decide, hc1 := Block27904.hc1325781, hpExp := Block27904.hpExp325781, ht := by decide },
  { original := ⟨28086, by norm_num⟩, p := 325781, hp := Block27904.hp325781, r := 189953, t := 297370, hrt := by decide, hc1 := Block27904.hc1325781, hpExp := Block27904.hpExp325781, ht := by decide },
  { original := ⟨28087, by norm_num⟩, p := 325781, hp := Block27904.hp325781, r := 233291, t := 132725, hrt := by decide, hc1 := Block27904.hc1325781, hpExp := Block27904.hpExp325781, ht := by decide },
  { original := ⟨28088, by norm_num⟩, p := 325783, hp := Block27904.hp325783, r := 93544, t := 44446, hrt := by decide, hc1 := Block27904.hc1325783, hpExp := Block27904.hpExp325783, ht := by decide },
  { original := ⟨28089, by norm_num⟩, p := 325783, hp := Block27904.hp325783, r := 105398, t := 267076, hrt := by decide, hc1 := Block27904.hc1325783, hpExp := Block27904.hpExp325783, ht := by decide },
  { original := ⟨28090, by norm_num⟩, p := 325783, hp := Block27904.hp325783, r := 223008, t := 14261, hrt := by decide, hc1 := Block27904.hc1325783, hpExp := Block27904.hpExp325783, ht := by decide },
  { original := ⟨28091, by norm_num⟩, p := 325807, hp := Block27904.hp325807, r := 35911, t := 292432, hrt := by decide, hc1 := Block27904.hc1325807, hpExp := Block27904.hpExp325807, ht := by decide },
  { original := ⟨28092, by norm_num⟩, p := 325807, hp := Block27904.hp325807, r := 63035, t := 266363, hrt := by decide, hc1 := Block27904.hc1325807, hpExp := Block27904.hpExp325807, ht := by decide },
  { original := ⟨28093, by norm_num⟩, p := 325807, hp := Block27904.hp325807, r := 165778, t := 92819, hrt := by decide, hc1 := Block27904.hc1325807, hpExp := Block27904.hpExp325807, ht := by decide },
  { original := ⟨28094, by norm_num⟩, p := 325813, hp := Block27904.hp325813, r := 223165, t := 273698, hrt := by decide, hc1 := Block27904.hc1325813, hpExp := Block27904.hpExp325813, ht := by decide },
  { original := ⟨28095, by norm_num⟩, p := 325849, hp := Block27904.hp325849, r := 228037, t := 318476, hrt := by decide, hc1 := Block27904.hc1325849, hpExp := Block27904.hpExp325849, ht := by decide },
  { original := ⟨28096, by norm_num⟩, p := 325883, hp := Block27904.hp325883, r := 154889, t := 85431, hrt := by decide, hc1 := Block27904.hc1325883, hpExp := Block27904.hpExp325883, ht := by decide },
  { original := ⟨28097, by norm_num⟩, p := 325889, hp := Block27904.hp325889, r := 288376, t := 172326, hrt := by decide, hc1 := Block27904.hc1325889, hpExp := Block27904.hpExp325889, ht := by decide },
  { original := ⟨28098, by norm_num⟩, p := 325891, hp := Block27904.hp325891, r := 163382, t := 39899, hrt := by decide, hc1 := Block27904.hc1325891, hpExp := Block27904.hpExp325891, ht := by decide },
  { original := ⟨28099, by norm_num⟩, p := 325891, hp := Block27904.hp325891, r := 235518, t := 167427, hrt := by decide, hc1 := Block27904.hc1325891, hpExp := Block27904.hpExp325891, ht := by decide },
  { original := ⟨28100, by norm_num⟩, p := 325891, hp := Block27904.hp325891, r := 266859, t := 118565, hrt := by decide, hc1 := Block27904.hc1325891, hpExp := Block27904.hpExp325891, ht := by decide },
  { original := ⟨28101, by norm_num⟩, p := 325939, hp := Block27904.hp325939, r := 284, t := 7902, hrt := by decide, hc1 := Block27904.hc1325939, hpExp := Block27904.hpExp325939, ht := by decide },
  { original := ⟨28102, by norm_num⟩, p := 325943, hp := Block27904.hp325943, r := 298145, t := 149886, hrt := by decide, hc1 := Block27904.hc1325943, hpExp := Block27904.hpExp325943, ht := by decide },
  { original := ⟨28103, by norm_num⟩, p := 325957, hp := Block27904.hp325957, r := 225247, t := 239189, hrt := by decide, hc1 := Block27904.hc1325957, hpExp := Block27904.hpExp325957, ht := by decide },
  { original := ⟨28104, by norm_num⟩, p := 325987, hp := Block27904.hp325987, r := 105078, t := 186987, hrt := by decide, hc1 := Block27904.hc1325987, hpExp := Block27904.hpExp325987, ht := by decide },
  { original := ⟨28105, by norm_num⟩, p := 325993, hp := Block27904.hp325993, r := 68077, t := 162117, hrt := by decide, hc1 := Block27904.hc1325993, hpExp := Block27904.hpExp325993, ht := by decide },
  { original := ⟨28106, by norm_num⟩, p := 325999, hp := Block27904.hp325999, r := 44300, t := 186748, hrt := by decide, hc1 := Block27904.hc1325999, hpExp := Block27904.hpExp325999, ht := by decide },
  { original := ⟨28107, by norm_num⟩, p := 326023, hp := Block27904.hp326023, r := 272306, t := 297386, hrt := by decide, hc1 := Block27904.hc1326023, hpExp := Block27904.hpExp326023, ht := by decide },
  { original := ⟨28108, by norm_num⟩, p := 326057, hp := Block27904.hp326057, r := 253323, t := 151212, hrt := by decide, hc1 := Block27904.hc1326057, hpExp := Block27904.hpExp326057, ht := by decide },
  { original := ⟨28109, by norm_num⟩, p := 326063, hp := Block27904.hp326063, r := 43526, t := 112966, hrt := by decide, hc1 := Block27904.hc1326063, hpExp := Block27904.hpExp326063, ht := by decide },
  { original := ⟨28110, by norm_num⟩, p := 326083, hp := Block27904.hp326083, r := 136962, t := 91504, hrt := by decide, hc1 := Block27904.hc1326083, hpExp := Block27904.hpExp326083, ht := by decide },
  { original := ⟨28111, by norm_num⟩, p := 326087, hp := Block27904.hp326087, r := 21619, t := 320206, hrt := by decide, hc1 := Block27904.hc1326087, hpExp := Block27904.hpExp326087, ht := by decide },
  { original := ⟨28112, by norm_num⟩, p := 326087, hp := Block27904.hp326087, r := 180774, t := 322256, hrt := by decide, hc1 := Block27904.hc1326087, hpExp := Block27904.hpExp326087, ht := by decide },
  { original := ⟨28113, by norm_num⟩, p := 326087, hp := Block27904.hp326087, r := 310414, t := 9712, hrt := by decide, hc1 := Block27904.hc1326087, hpExp := Block27904.hpExp326087, ht := by decide },
  { original := ⟨28114, by norm_num⟩, p := 326099, hp := Block27904.hp326099, r := 44763, t := 236113, hrt := by decide, hc1 := Block27904.hc1326099, hpExp := Block27904.hpExp326099, ht := by decide },
  { original := ⟨28115, by norm_num⟩, p := 326099, hp := Block27904.hp326099, r := 168862, t := 153413, hrt := by decide, hc1 := Block27904.hc1326099, hpExp := Block27904.hpExp326099, ht := by decide },
  { original := ⟨28116, by norm_num⟩, p := 326099, hp := Block27904.hp326099, r := 199539, t := 262672, hrt := by decide, hc1 := Block27904.hc1326099, hpExp := Block27904.hpExp326099, ht := by decide },
  { original := ⟨28117, by norm_num⟩, p := 326101, hp := Block27904.hp326101, r := 128731, t := 307579, hrt := by decide, hc1 := Block27904.hc1326101, hpExp := Block27904.hpExp326101, ht := by decide },
  { original := ⟨28118, by norm_num⟩, p := 326101, hp := Block27904.hp326101, r := 179968, t := 259976, hrt := by decide, hc1 := Block27904.hc1326101, hpExp := Block27904.hpExp326101, ht := by decide },
  { original := ⟨28119, by norm_num⟩, p := 326101, hp := Block27904.hp326101, r := 291854, t := 84647, hrt := by decide, hc1 := Block27904.hc1326101, hpExp := Block27904.hpExp326101, ht := by decide },
  { original := ⟨28120, by norm_num⟩, p := 326113, hp := Block27904.hp326113, r := 144325, t := 312726, hrt := by decide, hc1 := Block27904.hc1326113, hpExp := Block27904.hpExp326113, ht := by decide },
  { original := ⟨28121, by norm_num⟩, p := 326119, hp := Block27904.hp326119, r := 179116, t := 104938, hrt := by decide, hc1 := Block27904.hc1326119, hpExp := Block27904.hpExp326119, ht := by decide },
  { original := ⟨28122, by norm_num⟩, p := 326143, hp := Block27904.hp326143, r := 78378, t := 10067, hrt := by decide, hc1 := Block27904.hc1326143, hpExp := Block27904.hpExp326143, ht := by decide },
  { original := ⟨28123, by norm_num⟩, p := 326143, hp := Block27904.hp326143, r := 233863, t := 228726, hrt := by decide, hc1 := Block27904.hc1326143, hpExp := Block27904.hpExp326143, ht := by decide },
  { original := ⟨28124, by norm_num⟩, p := 326143, hp := Block27904.hp326143, r := 280408, t := 87350, hrt := by decide, hc1 := Block27904.hc1326143, hpExp := Block27904.hpExp326143, ht := by decide },
  { original := ⟨28125, by norm_num⟩, p := 326147, hp := Block27904.hp326147, r := 264494, t := 8273, hrt := by decide, hc1 := Block27904.hc1326147, hpExp := Block27904.hpExp326147, ht := by decide },
  { original := ⟨28126, by norm_num⟩, p := 326153, hp := Block27904.hp326153, r := 54140, t := 143551, hrt := by decide, hc1 := Block27904.hc1326153, hpExp := Block27904.hpExp326153, ht := by decide },
  { original := ⟨28127, by norm_num⟩, p := 326171, hp := Block27904.hp326171, r := 131950, t := 197659, hrt := by decide, hc1 := Block27904.hc1326171, hpExp := Block27904.hpExp326171, ht := by decide },
  { original := ⟨28128, by norm_num⟩, p := 326189, hp := Block27904.hp326189, r := 281988, t := 110702, hrt := by decide, hc1 := Block27904.hc1326189, hpExp := Block27904.hpExp326189, ht := by decide },
  { original := ⟨28129, by norm_num⟩, p := 326203, hp := Block27904.hp326203, r := 194687, t := 244362, hrt := by decide, hc1 := Block27904.hc1326203, hpExp := Block27904.hpExp326203, ht := by decide },
  { original := ⟨28130, by norm_num⟩, p := 326309, hp := Block27904.hp326309, r := 13753, t := 64465, hrt := by decide, hc1 := Block27904.hc1326309, hpExp := Block27904.hpExp326309, ht := by decide },
  { original := ⟨28131, by norm_num⟩, p := 326323, hp := Block27904.hp326323, r := 179867, t := 43765, hrt := by decide, hc1 := Block27904.hc1326323, hpExp := Block27904.hpExp326323, ht := by decide },
  { original := ⟨28132, by norm_num⟩, p := 326441, hp := Block27904.hp326441, r := 168408, t := 192059, hrt := by decide, hc1 := Block27904.hc1326441, hpExp := Block27904.hpExp326441, ht := by decide },
  { original := ⟨28133, by norm_num⟩, p := 326449, hp := Block27904.hp326449, r := 7259, t := 260996, hrt := by decide, hc1 := Block27904.hc1326449, hpExp := Block27904.hpExp326449, ht := by decide },
  { original := ⟨28134, by norm_num⟩, p := 326479, hp := Block27904.hp326479, r := 73888, t := 73381, hrt := by decide, hc1 := Block27904.hc1326479, hpExp := Block27904.hpExp326479, ht := by decide },
  { original := ⟨28135, by norm_num⟩, p := 326497, hp := Block27904.hp326497, r := 254251, t := 220612, hrt := by decide, hc1 := Block27904.hc1326497, hpExp := Block27904.hpExp326497, ht := by decide },
  { original := ⟨28136, by norm_num⟩, p := 326537, hp := Block27904.hp326537, r := 95979, t := 324926, hrt := by decide, hc1 := Block27904.hc1326537, hpExp := Block27904.hpExp326537, ht := by decide },
  { original := ⟨28137, by norm_num⟩, p := 326537, hp := Block27904.hp326537, r := 215693, t := 81669, hrt := by decide, hc1 := Block27904.hc1326537, hpExp := Block27904.hpExp326537, ht := by decide },
  { original := ⟨28138, by norm_num⟩, p := 326537, hp := Block27904.hp326537, r := 322665, t := 246479, hrt := by decide, hc1 := Block27904.hc1326537, hpExp := Block27904.hpExp326537, ht := by decide },
  { original := ⟨28139, by norm_num⟩, p := 326539, hp := Block27904.hp326539, r := 250683, t := 224692, hrt := by decide, hc1 := Block27904.hc1326539, hpExp := Block27904.hpExp326539, ht := by decide },
  { original := ⟨28140, by norm_num⟩, p := 326549, hp := Block27904.hp326549, r := 162500, t := 235434, hrt := by decide, hc1 := Block27904.hc1326549, hpExp := Block27904.hpExp326549, ht := by decide },
  { original := ⟨28141, by norm_num⟩, p := 326561, hp := Block27904.hp326561, r := 300687, t := 179118, hrt := by decide, hc1 := Block27904.hc1326561, hpExp := Block27904.hpExp326561, ht := by decide },
  { original := ⟨28142, by norm_num⟩, p := 326593, hp := Block27904.hp326593, r := 1784, t := 149439, hrt := by decide, hc1 := Block27904.hc1326593, hpExp := Block27904.hpExp326593, ht := by decide },
  { original := ⟨28143, by norm_num⟩, p := 326593, hp := Block27904.hp326593, r := 294345, t := 27183, hrt := by decide, hc1 := Block27904.hc1326593, hpExp := Block27904.hpExp326593, ht := by decide },
  { original := ⟨28144, by norm_num⟩, p := 326593, hp := Block27904.hp326593, r := 312625, t := 149971, hrt := by decide, hc1 := Block27904.hc1326593, hpExp := Block27904.hpExp326593, ht := by decide },
  { original := ⟨28145, by norm_num⟩, p := 326609, hp := Block27904.hp326609, r := 136865, t := 230602, hrt := by decide, hc1 := Block27904.hc1326609, hpExp := Block27904.hpExp326609, ht := by decide },
  { original := ⟨28146, by norm_num⟩, p := 326609, hp := Block27904.hp326609, r := 249822, t := 186486, hrt := by decide, hc1 := Block27904.hc1326609, hpExp := Block27904.hpExp326609, ht := by decide },
  { original := ⟨28147, by norm_num⟩, p := 326609, hp := Block27904.hp326609, r := 282743, t := 236130, hrt := by decide, hc1 := Block27904.hc1326609, hpExp := Block27904.hpExp326609, ht := by decide },
  { original := ⟨28148, by norm_num⟩, p := 326611, hp := Block27904.hp326611, r := 19784, t := 86054, hrt := by decide, hc1 := Block27904.hc1326611, hpExp := Block27904.hpExp326611, ht := by decide },
  { original := ⟨28149, by norm_num⟩, p := 326633, hp := Block27904.hp326633, r := 107238, t := 285435, hrt := by decide, hc1 := Block27904.hc1326633, hpExp := Block27904.hpExp326633, ht := by decide },
  { original := ⟨28150, by norm_num⟩, p := 326659, hp := Block27904.hp326659, r := 255023, t := 306467, hrt := by decide, hc1 := Block27904.hc1326659, hpExp := Block27904.hpExp326659, ht := by decide },
  { original := ⟨28151, by norm_num⟩, p := 326663, hp := Block27904.hp326663, r := 138817, t := 182944, hrt := by decide, hc1 := Block27904.hc1326663, hpExp := Block27904.hpExp326663, ht := by decide },
  { original := ⟨28152, by norm_num⟩, p := 326663, hp := Block27904.hp326663, r := 207114, t := 251482, hrt := by decide, hc1 := Block27904.hc1326663, hpExp := Block27904.hpExp326663, ht := by decide },
  { original := ⟨28153, by norm_num⟩, p := 326663, hp := Block27904.hp326663, r := 276976, t := 218900, hrt := by decide, hc1 := Block27904.hc1326663, hpExp := Block27904.hpExp326663, ht := by decide },
  { original := ⟨28154, by norm_num⟩, p := 326681, hp := Block27904.hp326681, r := 7300, t := 82121, hrt := by decide, hc1 := Block27904.hc1326681, hpExp := Block27904.hpExp326681, ht := by decide },
  { original := ⟨28155, by norm_num⟩, p := 326687, hp := Block27904.hp326687, r := 141323, t := 258237, hrt := by decide, hc1 := Block27904.hc1326687, hpExp := Block27904.hpExp326687, ht := by decide },
  { original := ⟨28156, by norm_num⟩, p := 326693, hp := Block27904.hp326693, r := 154554, t := 823, hrt := by decide, hc1 := Block27904.hc1326693, hpExp := Block27904.hpExp326693, ht := by decide },
  { original := ⟨28157, by norm_num⟩, p := 326707, hp := Block27904.hp326707, r := 233597, t := 270573, hrt := by decide, hc1 := Block27904.hc1326707, hpExp := Block27904.hpExp326707, ht := by decide },
  { original := ⟨28158, by norm_num⟩, p := 326737, hp := Block27904.hp326737, r := 261352, t := 131215, hrt := by decide, hc1 := Block27904.hc1326737, hpExp := Block27904.hpExp326737, ht := by decide },
  { original := ⟨28159, by norm_num⟩, p := 326741, hp := Block27904.hp326741, r := 175110, t := 82969, hrt := by decide, hc1 := Block27904.hc1326741, hpExp := Block27904.hpExp326741, ht := by decide },
  { original := ⟨28160, by norm_num⟩, p := 326831, hp := Block27904.hp326831, r := 40690, t := 121341, hrt := by decide, hc1 := Block27904.hc1326831, hpExp := Block27904.hpExp326831, ht := by decide },
  { original := ⟨28161, by norm_num⟩, p := 326831, hp := Block27904.hp326831, r := 194737, t := 58611, hrt := by decide, hc1 := Block27904.hc1326831, hpExp := Block27904.hpExp326831, ht := by decide },
  { original := ⟨28162, by norm_num⟩, p := 326831, hp := Block27904.hp326831, r := 283112, t := 146879, hrt := by decide, hc1 := Block27904.hc1326831, hpExp := Block27904.hpExp326831, ht := by decide },
  { original := ⟨28163, by norm_num⟩, p := 326863, hp := Block27904.hp326863, r := 134659, t := 13743, hrt := by decide, hc1 := Block27904.hc1326863, hpExp := Block27904.hpExp326863, ht := by decide },
  { original := ⟨28164, by norm_num⟩, p := 326867, hp := Block27904.hp326867, r := 169330, t := 317109, hrt := by decide, hc1 := Block27904.hc1326867, hpExp := Block27904.hpExp326867, ht := by decide },
  { original := ⟨28165, by norm_num⟩, p := 326869, hp := Block27904.hp326869, r := 71846, t := 114269, hrt := by decide, hc1 := Block27904.hc1326869, hpExp := Block27904.hpExp326869, ht := by decide },
  { original := ⟨28166, by norm_num⟩, p := 326869, hp := Block27904.hp326869, r := 182453, t := 68382, hrt := by decide, hc1 := Block27904.hc1326869, hpExp := Block27904.hpExp326869, ht := by decide },
  { original := ⟨28167, by norm_num⟩, p := 326869, hp := Block27904.hp326869, r := 320791, t := 144218, hrt := by decide, hc1 := Block27904.hc1326869, hpExp := Block27904.hpExp326869, ht := by decide },
  { original := ⟨28168, by norm_num⟩, p := 326873, hp := Block27904.hp326873, r := 136343, t := 161880, hrt := by decide, hc1 := Block27904.hc1326873, hpExp := Block27904.hpExp326873, ht := by decide },
  { original := ⟨28169, by norm_num⟩, p := 326903, hp := Block27904.hp326903, r := 253909, t := 284661, hrt := by decide, hc1 := Block27904.hc1326903, hpExp := Block27904.hpExp326903, ht := by decide },
  { original := ⟨28170, by norm_num⟩, p := 326923, hp := Block27904.hp326923, r := 317468, t := 287128, hrt := by decide, hc1 := Block27904.hc1326923, hpExp := Block27904.hpExp326923, ht := by decide },
  { original := ⟨28171, by norm_num⟩, p := 326939, hp := Block27904.hp326939, r := 22373, t := 89712, hrt := by decide, hc1 := Block27904.hc1326939, hpExp := Block27904.hpExp326939, ht := by decide },
  { original := ⟨28172, by norm_num⟩, p := 326939, hp := Block27904.hp326939, r := 294782, t := 316327, hrt := by decide, hc1 := Block27904.hc1326939, hpExp := Block27904.hpExp326939, ht := by decide },
  { original := ⟨28173, by norm_num⟩, p := 326939, hp := Block27904.hp326939, r := 311392, t := 247839, hrt := by decide, hc1 := Block27904.hc1326939, hpExp := Block27904.hpExp326939, ht := by decide },
  { original := ⟨28174, by norm_num⟩, p := 326941, hp := Block27904.hp326941, r := 125304, t := 138592, hrt := by decide, hc1 := Block27904.hc1326941, hpExp := Block27904.hpExp326941, ht := by decide },
  { original := ⟨28175, by norm_num⟩, p := 326941, hp := Block27904.hp326941, r := 238761, t := 194813, hrt := by decide, hc1 := Block27904.hc1326941, hpExp := Block27904.hpExp326941, ht := by decide },
  { original := ⟨28176, by norm_num⟩, p := 326941, hp := Block27904.hp326941, r := 301221, t := 320477, hrt := by decide, hc1 := Block27904.hc1326941, hpExp := Block27904.hpExp326941, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime27904 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert27904 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert27904_original : CertSeq 27904 cert27904 := by intro i; fin_cases i <;> rfl

theorem cert27904_rawRoot (i : Fin 256) : rawEval (cert27904 i).p (cert27904 i).r = 0 := by
  exact cert_rawRoot (cert27904 i)

@[simp] theorem prime27904_absNorm (i : Fin 256) :
    (prime27904 i).asIdeal.absNorm = (cert27904 i).p := by
  simp [prime27904]

@[simp] theorem prime27904_inertiaDeg (i : Fin 256) :
    (prime27904 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime27904]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert27904_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert27904_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime27904_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime27904_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
