import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block36864
theorem hp439961 : Nat.Prime 439961 := by norm_num
theorem hc1439961 : (K28Cubic.c1 : ZMod 439961) ≠ 0 := by decide
theorem hpExp439961 : ¬ 439961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439973 : Nat.Prime 439973 := by norm_num
theorem hc1439973 : (K28Cubic.c1 : ZMod 439973) ≠ 0 := by decide
theorem hpExp439973 : ¬ 439973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439981 : Nat.Prime 439981 := by norm_num
theorem hc1439981 : (K28Cubic.c1 : ZMod 439981) ≠ 0 := by decide
theorem hpExp439981 : ¬ 439981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439991 : Nat.Prime 439991 := by norm_num
theorem hc1439991 : (K28Cubic.c1 : ZMod 439991) ≠ 0 := by decide
theorem hpExp439991 : ¬ 439991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440023 : Nat.Prime 440023 := by norm_num
theorem hc1440023 : (K28Cubic.c1 : ZMod 440023) ≠ 0 := by decide
theorem hpExp440023 : ¬ 440023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440039 : Nat.Prime 440039 := by norm_num
theorem hc1440039 : (K28Cubic.c1 : ZMod 440039) ≠ 0 := by decide
theorem hpExp440039 : ¬ 440039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440159 : Nat.Prime 440159 := by norm_num
theorem hc1440159 : (K28Cubic.c1 : ZMod 440159) ≠ 0 := by decide
theorem hpExp440159 : ¬ 440159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440177 : Nat.Prime 440177 := by norm_num
theorem hc1440177 : (K28Cubic.c1 : ZMod 440177) ≠ 0 := by decide
theorem hpExp440177 : ¬ 440177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440203 : Nat.Prime 440203 := by norm_num
theorem hc1440203 : (K28Cubic.c1 : ZMod 440203) ≠ 0 := by decide
theorem hpExp440203 : ¬ 440203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440221 : Nat.Prime 440221 := by norm_num
theorem hc1440221 : (K28Cubic.c1 : ZMod 440221) ≠ 0 := by decide
theorem hpExp440221 : ¬ 440221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440227 : Nat.Prime 440227 := by norm_num
theorem hc1440227 : (K28Cubic.c1 : ZMod 440227) ≠ 0 := by decide
theorem hpExp440227 : ¬ 440227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440269 : Nat.Prime 440269 := by norm_num
theorem hc1440269 : (K28Cubic.c1 : ZMod 440269) ≠ 0 := by decide
theorem hpExp440269 : ¬ 440269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440281 : Nat.Prime 440281 := by norm_num
theorem hc1440281 : (K28Cubic.c1 : ZMod 440281) ≠ 0 := by decide
theorem hpExp440281 : ¬ 440281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440303 : Nat.Prime 440303 := by norm_num
theorem hc1440303 : (K28Cubic.c1 : ZMod 440303) ≠ 0 := by decide
theorem hpExp440303 : ¬ 440303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440329 : Nat.Prime 440329 := by norm_num
theorem hc1440329 : (K28Cubic.c1 : ZMod 440329) ≠ 0 := by decide
theorem hpExp440329 : ¬ 440329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440347 : Nat.Prime 440347 := by norm_num
theorem hc1440347 : (K28Cubic.c1 : ZMod 440347) ≠ 0 := by decide
theorem hpExp440347 : ¬ 440347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440383 : Nat.Prime 440383 := by norm_num
theorem hc1440383 : (K28Cubic.c1 : ZMod 440383) ≠ 0 := by decide
theorem hpExp440383 : ¬ 440383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440389 : Nat.Prime 440389 := by norm_num
theorem hc1440389 : (K28Cubic.c1 : ZMod 440389) ≠ 0 := by decide
theorem hpExp440389 : ¬ 440389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440399 : Nat.Prime 440399 := by norm_num
theorem hc1440399 : (K28Cubic.c1 : ZMod 440399) ≠ 0 := by decide
theorem hpExp440399 : ¬ 440399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440431 : Nat.Prime 440431 := by norm_num
theorem hc1440431 : (K28Cubic.c1 : ZMod 440431) ≠ 0 := by decide
theorem hpExp440431 : ¬ 440431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440443 : Nat.Prime 440443 := by norm_num
theorem hc1440443 : (K28Cubic.c1 : ZMod 440443) ≠ 0 := by decide
theorem hpExp440443 : ¬ 440443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440471 : Nat.Prime 440471 := by norm_num
theorem hc1440471 : (K28Cubic.c1 : ZMod 440471) ≠ 0 := by decide
theorem hpExp440471 : ¬ 440471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440507 : Nat.Prime 440507 := by norm_num
theorem hc1440507 : (K28Cubic.c1 : ZMod 440507) ≠ 0 := by decide
theorem hpExp440507 : ¬ 440507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440509 : Nat.Prime 440509 := by norm_num
theorem hc1440509 : (K28Cubic.c1 : ZMod 440509) ≠ 0 := by decide
theorem hpExp440509 : ¬ 440509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440543 : Nat.Prime 440543 := by norm_num
theorem hc1440543 : (K28Cubic.c1 : ZMod 440543) ≠ 0 := by decide
theorem hpExp440543 : ¬ 440543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440569 : Nat.Prime 440569 := by norm_num
theorem hc1440569 : (K28Cubic.c1 : ZMod 440569) ≠ 0 := by decide
theorem hpExp440569 : ¬ 440569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440581 : Nat.Prime 440581 := by norm_num
theorem hc1440581 : (K28Cubic.c1 : ZMod 440581) ≠ 0 := by decide
theorem hpExp440581 : ¬ 440581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440641 : Nat.Prime 440641 := by norm_num
theorem hc1440641 : (K28Cubic.c1 : ZMod 440641) ≠ 0 := by decide
theorem hpExp440641 : ¬ 440641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440651 : Nat.Prime 440651 := by norm_num
theorem hc1440651 : (K28Cubic.c1 : ZMod 440651) ≠ 0 := by decide
theorem hpExp440651 : ¬ 440651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440653 : Nat.Prime 440653 := by norm_num
theorem hc1440653 : (K28Cubic.c1 : ZMod 440653) ≠ 0 := by decide
theorem hpExp440653 : ¬ 440653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440677 : Nat.Prime 440677 := by norm_num
theorem hc1440677 : (K28Cubic.c1 : ZMod 440677) ≠ 0 := by decide
theorem hpExp440677 : ¬ 440677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440681 : Nat.Prime 440681 := by norm_num
theorem hc1440681 : (K28Cubic.c1 : ZMod 440681) ≠ 0 := by decide
theorem hpExp440681 : ¬ 440681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440711 : Nat.Prime 440711 := by norm_num
theorem hc1440711 : (K28Cubic.c1 : ZMod 440711) ≠ 0 := by decide
theorem hpExp440711 : ¬ 440711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440761 : Nat.Prime 440761 := by norm_num
theorem hc1440761 : (K28Cubic.c1 : ZMod 440761) ≠ 0 := by decide
theorem hpExp440761 : ¬ 440761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440773 : Nat.Prime 440773 := by norm_num
theorem hc1440773 : (K28Cubic.c1 : ZMod 440773) ≠ 0 := by decide
theorem hpExp440773 : ¬ 440773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440807 : Nat.Prime 440807 := by norm_num
theorem hc1440807 : (K28Cubic.c1 : ZMod 440807) ≠ 0 := by decide
theorem hpExp440807 : ¬ 440807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440831 : Nat.Prime 440831 := by norm_num
theorem hc1440831 : (K28Cubic.c1 : ZMod 440831) ≠ 0 := by decide
theorem hpExp440831 : ¬ 440831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440849 : Nat.Prime 440849 := by norm_num
theorem hc1440849 : (K28Cubic.c1 : ZMod 440849) ≠ 0 := by decide
theorem hpExp440849 : ¬ 440849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440911 : Nat.Prime 440911 := by norm_num
theorem hc1440911 : (K28Cubic.c1 : ZMod 440911) ≠ 0 := by decide
theorem hpExp440911 : ¬ 440911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440939 : Nat.Prime 440939 := by norm_num
theorem hc1440939 : (K28Cubic.c1 : ZMod 440939) ≠ 0 := by decide
theorem hpExp440939 : ¬ 440939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440941 : Nat.Prime 440941 := by norm_num
theorem hc1440941 : (K28Cubic.c1 : ZMod 440941) ≠ 0 := by decide
theorem hpExp440941 : ¬ 440941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440953 : Nat.Prime 440953 := by norm_num
theorem hc1440953 : (K28Cubic.c1 : ZMod 440953) ≠ 0 := by decide
theorem hpExp440953 : ¬ 440953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440959 : Nat.Prime 440959 := by norm_num
theorem hc1440959 : (K28Cubic.c1 : ZMod 440959) ≠ 0 := by decide
theorem hpExp440959 : ¬ 440959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440983 : Nat.Prime 440983 := by norm_num
theorem hc1440983 : (K28Cubic.c1 : ZMod 440983) ≠ 0 := by decide
theorem hpExp440983 : ¬ 440983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp440989 : Nat.Prime 440989 := by norm_num
theorem hc1440989 : (K28Cubic.c1 : ZMod 440989) ≠ 0 := by decide
theorem hpExp440989 : ¬ 440989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 440989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441011 : Nat.Prime 441011 := by norm_num
theorem hc1441011 : (K28Cubic.c1 : ZMod 441011) ≠ 0 := by decide
theorem hpExp441011 : ¬ 441011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441041 : Nat.Prime 441041 := by norm_num
theorem hc1441041 : (K28Cubic.c1 : ZMod 441041) ≠ 0 := by decide
theorem hpExp441041 : ¬ 441041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441043 : Nat.Prime 441043 := by norm_num
theorem hc1441043 : (K28Cubic.c1 : ZMod 441043) ≠ 0 := by decide
theorem hpExp441043 : ¬ 441043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441053 : Nat.Prime 441053 := by norm_num
theorem hc1441053 : (K28Cubic.c1 : ZMod 441053) ≠ 0 := by decide
theorem hpExp441053 : ¬ 441053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441073 : Nat.Prime 441073 := by norm_num
theorem hc1441073 : (K28Cubic.c1 : ZMod 441073) ≠ 0 := by decide
theorem hpExp441073 : ¬ 441073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441101 : Nat.Prime 441101 := by norm_num
theorem hc1441101 : (K28Cubic.c1 : ZMod 441101) ≠ 0 := by decide
theorem hpExp441101 : ¬ 441101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441109 : Nat.Prime 441109 := by norm_num
theorem hc1441109 : (K28Cubic.c1 : ZMod 441109) ≠ 0 := by decide
theorem hpExp441109 : ¬ 441109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441121 : Nat.Prime 441121 := by norm_num
theorem hc1441121 : (K28Cubic.c1 : ZMod 441121) ≠ 0 := by decide
theorem hpExp441121 : ¬ 441121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441127 : Nat.Prime 441127 := by norm_num
theorem hc1441127 : (K28Cubic.c1 : ZMod 441127) ≠ 0 := by decide
theorem hpExp441127 : ¬ 441127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441179 : Nat.Prime 441179 := by norm_num
theorem hc1441179 : (K28Cubic.c1 : ZMod 441179) ≠ 0 := by decide
theorem hpExp441179 : ¬ 441179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441187 : Nat.Prime 441187 := by norm_num
theorem hc1441187 : (K28Cubic.c1 : ZMod 441187) ≠ 0 := by decide
theorem hpExp441187 : ¬ 441187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441193 : Nat.Prime 441193 := by norm_num
theorem hc1441193 : (K28Cubic.c1 : ZMod 441193) ≠ 0 := by decide
theorem hpExp441193 : ¬ 441193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441281 : Nat.Prime 441281 := by norm_num
theorem hc1441281 : (K28Cubic.c1 : ZMod 441281) ≠ 0 := by decide
theorem hpExp441281 : ¬ 441281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441307 : Nat.Prime 441307 := by norm_num
theorem hc1441307 : (K28Cubic.c1 : ZMod 441307) ≠ 0 := by decide
theorem hpExp441307 : ¬ 441307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441349 : Nat.Prime 441349 := by norm_num
theorem hc1441349 : (K28Cubic.c1 : ZMod 441349) ≠ 0 := by decide
theorem hpExp441349 : ¬ 441349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441359 : Nat.Prime 441359 := by norm_num
theorem hc1441359 : (K28Cubic.c1 : ZMod 441359) ≠ 0 := by decide
theorem hpExp441359 : ¬ 441359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441361 : Nat.Prime 441361 := by norm_num
theorem hc1441361 : (K28Cubic.c1 : ZMod 441361) ≠ 0 := by decide
theorem hpExp441361 : ¬ 441361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441403 : Nat.Prime 441403 := by norm_num
theorem hc1441403 : (K28Cubic.c1 : ZMod 441403) ≠ 0 := by decide
theorem hpExp441403 : ¬ 441403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441443 : Nat.Prime 441443 := by norm_num
theorem hc1441443 : (K28Cubic.c1 : ZMod 441443) ≠ 0 := by decide
theorem hpExp441443 : ¬ 441443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441449 : Nat.Prime 441449 := by norm_num
theorem hc1441449 : (K28Cubic.c1 : ZMod 441449) ≠ 0 := by decide
theorem hpExp441449 : ¬ 441449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441461 : Nat.Prime 441461 := by norm_num
theorem hc1441461 : (K28Cubic.c1 : ZMod 441461) ≠ 0 := by decide
theorem hpExp441461 : ¬ 441461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441499 : Nat.Prime 441499 := by norm_num
theorem hc1441499 : (K28Cubic.c1 : ZMod 441499) ≠ 0 := by decide
theorem hpExp441499 : ¬ 441499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441517 : Nat.Prime 441517 := by norm_num
theorem hc1441517 : (K28Cubic.c1 : ZMod 441517) ≠ 0 := by decide
theorem hpExp441517 : ¬ 441517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441527 : Nat.Prime 441527 := by norm_num
theorem hc1441527 : (K28Cubic.c1 : ZMod 441527) ≠ 0 := by decide
theorem hpExp441527 : ¬ 441527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441547 : Nat.Prime 441547 := by norm_num
theorem hc1441547 : (K28Cubic.c1 : ZMod 441547) ≠ 0 := by decide
theorem hpExp441547 : ¬ 441547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441557 : Nat.Prime 441557 := by norm_num
theorem hc1441557 : (K28Cubic.c1 : ZMod 441557) ≠ 0 := by decide
theorem hpExp441557 : ¬ 441557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441569 : Nat.Prime 441569 := by norm_num
theorem hc1441569 : (K28Cubic.c1 : ZMod 441569) ≠ 0 := by decide
theorem hpExp441569 : ¬ 441569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441587 : Nat.Prime 441587 := by norm_num
theorem hc1441587 : (K28Cubic.c1 : ZMod 441587) ≠ 0 := by decide
theorem hpExp441587 : ¬ 441587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441613 : Nat.Prime 441613 := by norm_num
theorem hc1441613 : (K28Cubic.c1 : ZMod 441613) ≠ 0 := by decide
theorem hpExp441613 : ¬ 441613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441619 : Nat.Prime 441619 := by norm_num
theorem hc1441619 : (K28Cubic.c1 : ZMod 441619) ≠ 0 := by decide
theorem hpExp441619 : ¬ 441619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441631 : Nat.Prime 441631 := by norm_num
theorem hc1441631 : (K28Cubic.c1 : ZMod 441631) ≠ 0 := by decide
theorem hpExp441631 : ¬ 441631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441647 : Nat.Prime 441647 := by norm_num
theorem hc1441647 : (K28Cubic.c1 : ZMod 441647) ≠ 0 := by decide
theorem hpExp441647 : ¬ 441647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441667 : Nat.Prime 441667 := by norm_num
theorem hc1441667 : (K28Cubic.c1 : ZMod 441667) ≠ 0 := by decide
theorem hpExp441667 : ¬ 441667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441703 : Nat.Prime 441703 := by norm_num
theorem hc1441703 : (K28Cubic.c1 : ZMod 441703) ≠ 0 := by decide
theorem hpExp441703 : ¬ 441703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441751 : Nat.Prime 441751 := by norm_num
theorem hc1441751 : (K28Cubic.c1 : ZMod 441751) ≠ 0 := by decide
theorem hpExp441751 : ¬ 441751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441787 : Nat.Prime 441787 := by norm_num
theorem hc1441787 : (K28Cubic.c1 : ZMod 441787) ≠ 0 := by decide
theorem hpExp441787 : ¬ 441787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441799 : Nat.Prime 441799 := by norm_num
theorem hc1441799 : (K28Cubic.c1 : ZMod 441799) ≠ 0 := by decide
theorem hpExp441799 : ¬ 441799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441811 : Nat.Prime 441811 := by norm_num
theorem hc1441811 : (K28Cubic.c1 : ZMod 441811) ≠ 0 := by decide
theorem hpExp441811 : ¬ 441811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441829 : Nat.Prime 441829 := by norm_num
theorem hc1441829 : (K28Cubic.c1 : ZMod 441829) ≠ 0 := by decide
theorem hpExp441829 : ¬ 441829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441841 : Nat.Prime 441841 := by norm_num
theorem hc1441841 : (K28Cubic.c1 : ZMod 441841) ≠ 0 := by decide
theorem hpExp441841 : ¬ 441841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441887 : Nat.Prime 441887 := by norm_num
theorem hc1441887 : (K28Cubic.c1 : ZMod 441887) ≠ 0 := by decide
theorem hpExp441887 : ¬ 441887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441907 : Nat.Prime 441907 := by norm_num
theorem hc1441907 : (K28Cubic.c1 : ZMod 441907) ≠ 0 := by decide
theorem hpExp441907 : ¬ 441907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441913 : Nat.Prime 441913 := by norm_num
theorem hc1441913 : (K28Cubic.c1 : ZMod 441913) ≠ 0 := by decide
theorem hpExp441913 : ¬ 441913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441937 : Nat.Prime 441937 := by norm_num
theorem hc1441937 : (K28Cubic.c1 : ZMod 441937) ≠ 0 := by decide
theorem hpExp441937 : ¬ 441937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441953 : Nat.Prime 441953 := by norm_num
theorem hc1441953 : (K28Cubic.c1 : ZMod 441953) ≠ 0 := by decide
theorem hpExp441953 : ¬ 441953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp441971 : Nat.Prime 441971 := by norm_num
theorem hc1441971 : (K28Cubic.c1 : ZMod 441971) ≠ 0 := by decide
theorem hpExp441971 : ¬ 441971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 441971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442003 : Nat.Prime 442003 := by norm_num
theorem hc1442003 : (K28Cubic.c1 : ZMod 442003) ≠ 0 := by decide
theorem hpExp442003 : ¬ 442003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442007 : Nat.Prime 442007 := by norm_num
theorem hc1442007 : (K28Cubic.c1 : ZMod 442007) ≠ 0 := by decide
theorem hpExp442007 : ¬ 442007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442027 : Nat.Prime 442027 := by norm_num
theorem hc1442027 : (K28Cubic.c1 : ZMod 442027) ≠ 0 := by decide
theorem hpExp442027 : ¬ 442027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442031 : Nat.Prime 442031 := by norm_num
theorem hc1442031 : (K28Cubic.c1 : ZMod 442031) ≠ 0 := by decide
theorem hpExp442031 : ¬ 442031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442033 : Nat.Prime 442033 := by norm_num
theorem hc1442033 : (K28Cubic.c1 : ZMod 442033) ≠ 0 := by decide
theorem hpExp442033 : ¬ 442033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442069 : Nat.Prime 442069 := by norm_num
theorem hc1442069 : (K28Cubic.c1 : ZMod 442069) ≠ 0 := by decide
theorem hpExp442069 : ¬ 442069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442109 : Nat.Prime 442109 := by norm_num
theorem hc1442109 : (K28Cubic.c1 : ZMod 442109) ≠ 0 := by decide
theorem hpExp442109 : ¬ 442109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442121 : Nat.Prime 442121 := by norm_num
theorem hc1442121 : (K28Cubic.c1 : ZMod 442121) ≠ 0 := by decide
theorem hpExp442121 : ¬ 442121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442139 : Nat.Prime 442139 := by norm_num
theorem hc1442139 : (K28Cubic.c1 : ZMod 442139) ≠ 0 := by decide
theorem hpExp442139 : ¬ 442139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442147 : Nat.Prime 442147 := by norm_num
theorem hc1442147 : (K28Cubic.c1 : ZMod 442147) ≠ 0 := by decide
theorem hpExp442147 : ¬ 442147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442157 : Nat.Prime 442157 := by norm_num
theorem hc1442157 : (K28Cubic.c1 : ZMod 442157) ≠ 0 := by decide
theorem hpExp442157 : ¬ 442157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442171 : Nat.Prime 442171 := by norm_num
theorem hc1442171 : (K28Cubic.c1 : ZMod 442171) ≠ 0 := by decide
theorem hpExp442171 : ¬ 442171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442181 : Nat.Prime 442181 := by norm_num
theorem hc1442181 : (K28Cubic.c1 : ZMod 442181) ≠ 0 := by decide
theorem hpExp442181 : ¬ 442181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442193 : Nat.Prime 442193 := by norm_num
theorem hc1442193 : (K28Cubic.c1 : ZMod 442193) ≠ 0 := by decide
theorem hpExp442193 : ¬ 442193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442207 : Nat.Prime 442207 := by norm_num
theorem hc1442207 : (K28Cubic.c1 : ZMod 442207) ≠ 0 := by decide
theorem hpExp442207 : ¬ 442207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442217 : Nat.Prime 442217 := by norm_num
theorem hc1442217 : (K28Cubic.c1 : ZMod 442217) ≠ 0 := by decide
theorem hpExp442217 : ¬ 442217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442229 : Nat.Prime 442229 := by norm_num
theorem hc1442229 : (K28Cubic.c1 : ZMod 442229) ≠ 0 := by decide
theorem hpExp442229 : ¬ 442229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442237 : Nat.Prime 442237 := by norm_num
theorem hc1442237 : (K28Cubic.c1 : ZMod 442237) ≠ 0 := by decide
theorem hpExp442237 : ¬ 442237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442271 : Nat.Prime 442271 := by norm_num
theorem hc1442271 : (K28Cubic.c1 : ZMod 442271) ≠ 0 := by decide
theorem hpExp442271 : ¬ 442271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442319 : Nat.Prime 442319 := by norm_num
theorem hc1442319 : (K28Cubic.c1 : ZMod 442319) ≠ 0 := by decide
theorem hpExp442319 : ¬ 442319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442327 : Nat.Prime 442327 := by norm_num
theorem hc1442327 : (K28Cubic.c1 : ZMod 442327) ≠ 0 := by decide
theorem hpExp442327 : ¬ 442327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442363 : Nat.Prime 442363 := by norm_num
theorem hc1442363 : (K28Cubic.c1 : ZMod 442363) ≠ 0 := by decide
theorem hpExp442363 : ¬ 442363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442367 : Nat.Prime 442367 := by norm_num
theorem hc1442367 : (K28Cubic.c1 : ZMod 442367) ≠ 0 := by decide
theorem hpExp442367 : ¬ 442367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442399 : Nat.Prime 442399 := by norm_num
theorem hc1442399 : (K28Cubic.c1 : ZMod 442399) ≠ 0 := by decide
theorem hpExp442399 : ¬ 442399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442439 : Nat.Prime 442439 := by norm_num
theorem hc1442439 : (K28Cubic.c1 : ZMod 442439) ≠ 0 := by decide
theorem hpExp442439 : ¬ 442439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442469 : Nat.Prime 442469 := by norm_num
theorem hc1442469 : (K28Cubic.c1 : ZMod 442469) ≠ 0 := by decide
theorem hpExp442469 : ¬ 442469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442487 : Nat.Prime 442487 := by norm_num
theorem hc1442487 : (K28Cubic.c1 : ZMod 442487) ≠ 0 := by decide
theorem hpExp442487 : ¬ 442487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442489 : Nat.Prime 442489 := by norm_num
theorem hc1442489 : (K28Cubic.c1 : ZMod 442489) ≠ 0 := by decide
theorem hpExp442489 : ¬ 442489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442499 : Nat.Prime 442499 := by norm_num
theorem hc1442499 : (K28Cubic.c1 : ZMod 442499) ≠ 0 := by decide
theorem hpExp442499 : ¬ 442499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442501 : Nat.Prime 442501 := by norm_num
theorem hc1442501 : (K28Cubic.c1 : ZMod 442501) ≠ 0 := by decide
theorem hpExp442501 : ¬ 442501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442517 : Nat.Prime 442517 := by norm_num
theorem hc1442517 : (K28Cubic.c1 : ZMod 442517) ≠ 0 := by decide
theorem hpExp442517 : ¬ 442517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442531 : Nat.Prime 442531 := by norm_num
theorem hc1442531 : (K28Cubic.c1 : ZMod 442531) ≠ 0 := by decide
theorem hpExp442531 : ¬ 442531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442571 : Nat.Prime 442571 := by norm_num
theorem hc1442571 : (K28Cubic.c1 : ZMod 442571) ≠ 0 := by decide
theorem hpExp442571 : ¬ 442571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442577 : Nat.Prime 442577 := by norm_num
theorem hc1442577 : (K28Cubic.c1 : ZMod 442577) ≠ 0 := by decide
theorem hpExp442577 : ¬ 442577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442601 : Nat.Prime 442601 := by norm_num
theorem hc1442601 : (K28Cubic.c1 : ZMod 442601) ≠ 0 := by decide
theorem hpExp442601 : ¬ 442601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442609 : Nat.Prime 442609 := by norm_num
theorem hc1442609 : (K28Cubic.c1 : ZMod 442609) ≠ 0 := by decide
theorem hpExp442609 : ¬ 442609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442619 : Nat.Prime 442619 := by norm_num
theorem hc1442619 : (K28Cubic.c1 : ZMod 442619) ≠ 0 := by decide
theorem hpExp442619 : ¬ 442619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442633 : Nat.Prime 442633 := by norm_num
theorem hc1442633 : (K28Cubic.c1 : ZMod 442633) ≠ 0 := by decide
theorem hpExp442633 : ¬ 442633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442691 : Nat.Prime 442691 := by norm_num
theorem hc1442691 : (K28Cubic.c1 : ZMod 442691) ≠ 0 := by decide
theorem hpExp442691 : ¬ 442691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442699 : Nat.Prime 442699 := by norm_num
theorem hc1442699 : (K28Cubic.c1 : ZMod 442699) ≠ 0 := by decide
theorem hpExp442699 : ¬ 442699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442703 : Nat.Prime 442703 := by norm_num
theorem hc1442703 : (K28Cubic.c1 : ZMod 442703) ≠ 0 := by decide
theorem hpExp442703 : ¬ 442703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442747 : Nat.Prime 442747 := by norm_num
theorem hc1442747 : (K28Cubic.c1 : ZMod 442747) ≠ 0 := by decide
theorem hpExp442747 : ¬ 442747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442753 : Nat.Prime 442753 := by norm_num
theorem hc1442753 : (K28Cubic.c1 : ZMod 442753) ≠ 0 := by decide
theorem hpExp442753 : ¬ 442753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442763 : Nat.Prime 442763 := by norm_num
theorem hc1442763 : (K28Cubic.c1 : ZMod 442763) ≠ 0 := by decide
theorem hpExp442763 : ¬ 442763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442769 : Nat.Prime 442769 := by norm_num
theorem hc1442769 : (K28Cubic.c1 : ZMod 442769) ≠ 0 := by decide
theorem hpExp442769 : ¬ 442769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442777 : Nat.Prime 442777 := by norm_num
theorem hc1442777 : (K28Cubic.c1 : ZMod 442777) ≠ 0 := by decide
theorem hpExp442777 : ¬ 442777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442789 : Nat.Prime 442789 := by norm_num
theorem hc1442789 : (K28Cubic.c1 : ZMod 442789) ≠ 0 := by decide
theorem hpExp442789 : ¬ 442789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442807 : Nat.Prime 442807 := by norm_num
theorem hc1442807 : (K28Cubic.c1 : ZMod 442807) ≠ 0 := by decide
theorem hpExp442807 : ¬ 442807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442817 : Nat.Prime 442817 := by norm_num
theorem hc1442817 : (K28Cubic.c1 : ZMod 442817) ≠ 0 := by decide
theorem hpExp442817 : ¬ 442817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442823 : Nat.Prime 442823 := by norm_num
theorem hc1442823 : (K28Cubic.c1 : ZMod 442823) ≠ 0 := by decide
theorem hpExp442823 : ¬ 442823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442829 : Nat.Prime 442829 := by norm_num
theorem hc1442829 : (K28Cubic.c1 : ZMod 442829) ≠ 0 := by decide
theorem hpExp442829 : ¬ 442829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442831 : Nat.Prime 442831 := by norm_num
theorem hc1442831 : (K28Cubic.c1 : ZMod 442831) ≠ 0 := by decide
theorem hpExp442831 : ¬ 442831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442837 : Nat.Prime 442837 := by norm_num
theorem hc1442837 : (K28Cubic.c1 : ZMod 442837) ≠ 0 := by decide
theorem hpExp442837 : ¬ 442837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442843 : Nat.Prime 442843 := by norm_num
theorem hc1442843 : (K28Cubic.c1 : ZMod 442843) ≠ 0 := by decide
theorem hpExp442843 : ¬ 442843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442861 : Nat.Prime 442861 := by norm_num
theorem hc1442861 : (K28Cubic.c1 : ZMod 442861) ≠ 0 := by decide
theorem hpExp442861 : ¬ 442861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442879 : Nat.Prime 442879 := by norm_num
theorem hc1442879 : (K28Cubic.c1 : ZMod 442879) ≠ 0 := by decide
theorem hpExp442879 : ¬ 442879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442903 : Nat.Prime 442903 := by norm_num
theorem hc1442903 : (K28Cubic.c1 : ZMod 442903) ≠ 0 := by decide
theorem hpExp442903 : ¬ 442903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442961 : Nat.Prime 442961 := by norm_num
theorem hc1442961 : (K28Cubic.c1 : ZMod 442961) ≠ 0 := by decide
theorem hpExp442961 : ¬ 442961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442973 : Nat.Prime 442973 := by norm_num
theorem hc1442973 : (K28Cubic.c1 : ZMod 442973) ≠ 0 := by decide
theorem hpExp442973 : ¬ 442973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442979 : Nat.Prime 442979 := by norm_num
theorem hc1442979 : (K28Cubic.c1 : ZMod 442979) ≠ 0 := by decide
theorem hpExp442979 : ¬ 442979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp442987 : Nat.Prime 442987 := by norm_num
theorem hc1442987 : (K28Cubic.c1 : ZMod 442987) ≠ 0 := by decide
theorem hpExp442987 : ¬ 442987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 442987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443011 : Nat.Prime 443011 := by norm_num
theorem hc1443011 : (K28Cubic.c1 : ZMod 443011) ≠ 0 := by decide
theorem hpExp443011 : ¬ 443011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443017 : Nat.Prime 443017 := by norm_num
theorem hc1443017 : (K28Cubic.c1 : ZMod 443017) ≠ 0 := by decide
theorem hpExp443017 : ¬ 443017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443039 : Nat.Prime 443039 := by norm_num
theorem hc1443039 : (K28Cubic.c1 : ZMod 443039) ≠ 0 := by decide
theorem hpExp443039 : ¬ 443039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443041 : Nat.Prime 443041 := by norm_num
theorem hc1443041 : (K28Cubic.c1 : ZMod 443041) ≠ 0 := by decide
theorem hpExp443041 : ¬ 443041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443057 : Nat.Prime 443057 := by norm_num
theorem hc1443057 : (K28Cubic.c1 : ZMod 443057) ≠ 0 := by decide
theorem hpExp443057 : ¬ 443057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443077 : Nat.Prime 443077 := by norm_num
theorem hc1443077 : (K28Cubic.c1 : ZMod 443077) ≠ 0 := by decide
theorem hpExp443077 : ¬ 443077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443089 : Nat.Prime 443089 := by norm_num
theorem hc1443089 : (K28Cubic.c1 : ZMod 443089) ≠ 0 := by decide
theorem hpExp443089 : ¬ 443089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443117 : Nat.Prime 443117 := by norm_num
theorem hc1443117 : (K28Cubic.c1 : ZMod 443117) ≠ 0 := by decide
theorem hpExp443117 : ¬ 443117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443129 : Nat.Prime 443129 := by norm_num
theorem hc1443129 : (K28Cubic.c1 : ZMod 443129) ≠ 0 := by decide
theorem hpExp443129 : ¬ 443129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443147 : Nat.Prime 443147 := by norm_num
theorem hc1443147 : (K28Cubic.c1 : ZMod 443147) ≠ 0 := by decide
theorem hpExp443147 : ¬ 443147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443159 : Nat.Prime 443159 := by norm_num
theorem hc1443159 : (K28Cubic.c1 : ZMod 443159) ≠ 0 := by decide
theorem hpExp443159 : ¬ 443159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443167 : Nat.Prime 443167 := by norm_num
theorem hc1443167 : (K28Cubic.c1 : ZMod 443167) ≠ 0 := by decide
theorem hpExp443167 : ¬ 443167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443171 : Nat.Prime 443171 := by norm_num
theorem hc1443171 : (K28Cubic.c1 : ZMod 443171) ≠ 0 := by decide
theorem hpExp443171 : ¬ 443171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443203 : Nat.Prime 443203 := by norm_num
theorem hc1443203 : (K28Cubic.c1 : ZMod 443203) ≠ 0 := by decide
theorem hpExp443203 : ¬ 443203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443231 : Nat.Prime 443231 := by norm_num
theorem hc1443231 : (K28Cubic.c1 : ZMod 443231) ≠ 0 := by decide
theorem hpExp443231 : ¬ 443231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443243 : Nat.Prime 443243 := by norm_num
theorem hc1443243 : (K28Cubic.c1 : ZMod 443243) ≠ 0 := by decide
theorem hpExp443243 : ¬ 443243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443249 : Nat.Prime 443249 := by norm_num
theorem hc1443249 : (K28Cubic.c1 : ZMod 443249) ≠ 0 := by decide
theorem hpExp443249 : ¬ 443249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443263 : Nat.Prime 443263 := by norm_num
theorem hc1443263 : (K28Cubic.c1 : ZMod 443263) ≠ 0 := by decide
theorem hpExp443263 : ¬ 443263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443273 : Nat.Prime 443273 := by norm_num
theorem hc1443273 : (K28Cubic.c1 : ZMod 443273) ≠ 0 := by decide
theorem hpExp443273 : ¬ 443273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443291 : Nat.Prime 443291 := by norm_num
theorem hc1443291 : (K28Cubic.c1 : ZMod 443291) ≠ 0 := by decide
theorem hpExp443291 : ¬ 443291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp443293 : Nat.Prime 443293 := by norm_num
theorem hc1443293 : (K28Cubic.c1 : ZMod 443293) ≠ 0 := by decide
theorem hpExp443293 : ¬ 443293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 443293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block36864

/-- Raw-root certificates 36864 through 37119; original columns are stored explicitly. -/
def cert36864 : Fin 256 → RootCert := ![
  { original := ⟨36881, by norm_num⟩, p := 439961, hp := Block36864.hp439961, r := 331250, t := 71588, hrt := by decide, hc1 := Block36864.hc1439961, hpExp := Block36864.hpExp439961, ht := by decide },
  { original := ⟨36882, by norm_num⟩, p := 439973, hp := Block36864.hp439973, r := 62775, t := 377524, hrt := by decide, hc1 := Block36864.hc1439973, hpExp := Block36864.hpExp439973, ht := by decide },
  { original := ⟨36883, by norm_num⟩, p := 439973, hp := Block36864.hp439973, r := 110123, t := 77000, hrt := by decide, hc1 := Block36864.hc1439973, hpExp := Block36864.hpExp439973, ht := by decide },
  { original := ⟨36884, by norm_num⟩, p := 439973, hp := Block36864.hp439973, r := 383005, t := 425422, hrt := by decide, hc1 := Block36864.hc1439973, hpExp := Block36864.hpExp439973, ht := by decide },
  { original := ⟨36885, by norm_num⟩, p := 439981, hp := Block36864.hp439981, r := 125632, t := 435830, hrt := by decide, hc1 := Block36864.hc1439981, hpExp := Block36864.hpExp439981, ht := by decide },
  { original := ⟨36886, by norm_num⟩, p := 439981, hp := Block36864.hp439981, r := 145026, t := 186281, hrt := by decide, hc1 := Block36864.hc1439981, hpExp := Block36864.hpExp439981, ht := by decide },
  { original := ⟨36887, by norm_num⟩, p := 439981, hp := Block36864.hp439981, r := 164172, t := 257851, hrt := by decide, hc1 := Block36864.hc1439981, hpExp := Block36864.hpExp439981, ht := by decide },
  { original := ⟨36888, by norm_num⟩, p := 439991, hp := Block36864.hp439991, r := 201111, t := 385332, hrt := by decide, hc1 := Block36864.hc1439991, hpExp := Block36864.hpExp439991, ht := by decide },
  { original := ⟨36889, by norm_num⟩, p := 440023, hp := Block36864.hp440023, r := 142336, t := 201530, hrt := by decide, hc1 := Block36864.hc1440023, hpExp := Block36864.hpExp440023, ht := by decide },
  { original := ⟨36890, by norm_num⟩, p := 440023, hp := Block36864.hp440023, r := 320443, t := 420950, hrt := by decide, hc1 := Block36864.hc1440023, hpExp := Block36864.hpExp440023, ht := by decide },
  { original := ⟨36891, by norm_num⟩, p := 440023, hp := Block36864.hp440023, r := 345758, t := 257566, hrt := by decide, hc1 := Block36864.hc1440023, hpExp := Block36864.hpExp440023, ht := by decide },
  { original := ⟨36892, by norm_num⟩, p := 440039, hp := Block36864.hp440039, r := 122438, t := 139274, hrt := by decide, hc1 := Block36864.hc1440039, hpExp := Block36864.hpExp440039, ht := by decide },
  { original := ⟨36893, by norm_num⟩, p := 440159, hp := Block36864.hp440159, r := 82124, t := 246224, hrt := by decide, hc1 := Block36864.hc1440159, hpExp := Block36864.hpExp440159, ht := by decide },
  { original := ⟨36894, by norm_num⟩, p := 440159, hp := Block36864.hp440159, r := 135814, t := 222344, hrt := by decide, hc1 := Block36864.hc1440159, hpExp := Block36864.hpExp440159, ht := by decide },
  { original := ⟨36895, by norm_num⟩, p := 440159, hp := Block36864.hp440159, r := 242656, t := 411750, hrt := by decide, hc1 := Block36864.hc1440159, hpExp := Block36864.hpExp440159, ht := by decide },
  { original := ⟨36896, by norm_num⟩, p := 440177, hp := Block36864.hp440177, r := 27038, t := 233755, hrt := by decide, hc1 := Block36864.hc1440177, hpExp := Block36864.hpExp440177, ht := by decide },
  { original := ⟨36897, by norm_num⟩, p := 440203, hp := Block36864.hp440203, r := 258303, t := 378623, hrt := by decide, hc1 := Block36864.hc1440203, hpExp := Block36864.hpExp440203, ht := by decide },
  { original := ⟨36898, by norm_num⟩, p := 440221, hp := Block36864.hp440221, r := 322098, t := 145305, hrt := by decide, hc1 := Block36864.hc1440221, hpExp := Block36864.hpExp440221, ht := by decide },
  { original := ⟨36899, by norm_num⟩, p := 440227, hp := Block36864.hp440227, r := 4442, t := 210401, hrt := by decide, hc1 := Block36864.hc1440227, hpExp := Block36864.hpExp440227, ht := by decide },
  { original := ⟨36900, by norm_num⟩, p := 440227, hp := Block36864.hp440227, r := 172258, t := 433294, hrt := by decide, hc1 := Block36864.hc1440227, hpExp := Block36864.hpExp440227, ht := by decide },
  { original := ⟨36901, by norm_num⟩, p := 440227, hp := Block36864.hp440227, r := 217667, t := 236759, hrt := by decide, hc1 := Block36864.hc1440227, hpExp := Block36864.hpExp440227, ht := by decide },
  { original := ⟨36902, by norm_num⟩, p := 440269, hp := Block36864.hp440269, r := 64620, t := 9607, hrt := by decide, hc1 := Block36864.hc1440269, hpExp := Block36864.hpExp440269, ht := by decide },
  { original := ⟨36903, by norm_num⟩, p := 440281, hp := Block36864.hp440281, r := 335248, t := 400894, hrt := by decide, hc1 := Block36864.hc1440281, hpExp := Block36864.hpExp440281, ht := by decide },
  { original := ⟨36904, by norm_num⟩, p := 440303, hp := Block36864.hp440303, r := 262059, t := 22264, hrt := by decide, hc1 := Block36864.hc1440303, hpExp := Block36864.hpExp440303, ht := by decide },
  { original := ⟨36905, by norm_num⟩, p := 440329, hp := Block36864.hp440329, r := 169293, t := 47531, hrt := by decide, hc1 := Block36864.hc1440329, hpExp := Block36864.hpExp440329, ht := by decide },
  { original := ⟨36906, by norm_num⟩, p := 440347, hp := Block36864.hp440347, r := 21939, t := 193206, hrt := by decide, hc1 := Block36864.hc1440347, hpExp := Block36864.hpExp440347, ht := by decide },
  { original := ⟨36907, by norm_num⟩, p := 440383, hp := Block36864.hp440383, r := 63661, t := 32608, hrt := by decide, hc1 := Block36864.hc1440383, hpExp := Block36864.hpExp440383, ht := by decide },
  { original := ⟨36908, by norm_num⟩, p := 440389, hp := Block36864.hp440389, r := 123798, t := 60151, hrt := by decide, hc1 := Block36864.hc1440389, hpExp := Block36864.hpExp440389, ht := by decide },
  { original := ⟨36909, by norm_num⟩, p := 440389, hp := Block36864.hp440389, r := 312006, t := 10439, hrt := by decide, hc1 := Block36864.hc1440389, hpExp := Block36864.hpExp440389, ht := by decide },
  { original := ⟨36910, by norm_num⟩, p := 440389, hp := Block36864.hp440389, r := 379237, t := 369799, hrt := by decide, hc1 := Block36864.hc1440389, hpExp := Block36864.hpExp440389, ht := by decide },
  { original := ⟨36911, by norm_num⟩, p := 440399, hp := Block36864.hp440399, r := 371794, t := 412618, hrt := by decide, hc1 := Block36864.hc1440399, hpExp := Block36864.hpExp440399, ht := by decide },
  { original := ⟨36912, by norm_num⟩, p := 440431, hp := Block36864.hp440431, r := 234002, t := 35648, hrt := by decide, hc1 := Block36864.hc1440431, hpExp := Block36864.hpExp440431, ht := by decide },
  { original := ⟨36913, by norm_num⟩, p := 440443, hp := Block36864.hp440443, r := 130901, t := 329884, hrt := by decide, hc1 := Block36864.hc1440443, hpExp := Block36864.hpExp440443, ht := by decide },
  { original := ⟨36914, by norm_num⟩, p := 440471, hp := Block36864.hp440471, r := 241477, t := 390095, hrt := by decide, hc1 := Block36864.hc1440471, hpExp := Block36864.hpExp440471, ht := by decide },
  { original := ⟨36915, by norm_num⟩, p := 440507, hp := Block36864.hp440507, r := 71200, t := 412496, hrt := by decide, hc1 := Block36864.hc1440507, hpExp := Block36864.hpExp440507, ht := by decide },
  { original := ⟨36916, by norm_num⟩, p := 440507, hp := Block36864.hp440507, r := 194610, t := 10247, hrt := by decide, hc1 := Block36864.hc1440507, hpExp := Block36864.hpExp440507, ht := by decide },
  { original := ⟨36917, by norm_num⟩, p := 440507, hp := Block36864.hp440507, r := 412341, t := 17764, hrt := by decide, hc1 := Block36864.hc1440507, hpExp := Block36864.hpExp440507, ht := by decide },
  { original := ⟨36918, by norm_num⟩, p := 440509, hp := Block36864.hp440509, r := 4867, t := 143133, hrt := by decide, hc1 := Block36864.hc1440509, hpExp := Block36864.hpExp440509, ht := by decide },
  { original := ⟨36919, by norm_num⟩, p := 440543, hp := Block36864.hp440543, r := 276189, t := 201178, hrt := by decide, hc1 := Block36864.hc1440543, hpExp := Block36864.hpExp440543, ht := by decide },
  { original := ⟨36920, by norm_num⟩, p := 440569, hp := Block36864.hp440569, r := 428926, t := 358978, hrt := by decide, hc1 := Block36864.hc1440569, hpExp := Block36864.hpExp440569, ht := by decide },
  { original := ⟨36921, by norm_num⟩, p := 440581, hp := Block36864.hp440581, r := 436679, t := 142487, hrt := by decide, hc1 := Block36864.hc1440581, hpExp := Block36864.hpExp440581, ht := by decide },
  { original := ⟨36922, by norm_num⟩, p := 440641, hp := Block36864.hp440641, r := 15478, t := 363937, hrt := by decide, hc1 := Block36864.hc1440641, hpExp := Block36864.hpExp440641, ht := by decide },
  { original := ⟨36923, by norm_num⟩, p := 440651, hp := Block36864.hp440651, r := 213255, t := 190297, hrt := by decide, hc1 := Block36864.hc1440651, hpExp := Block36864.hpExp440651, ht := by decide },
  { original := ⟨36924, by norm_num⟩, p := 440651, hp := Block36864.hp440651, r := 286107, t := 111405, hrt := by decide, hc1 := Block36864.hc1440651, hpExp := Block36864.hpExp440651, ht := by decide },
  { original := ⟨36925, by norm_num⟩, p := 440651, hp := Block36864.hp440651, r := 337841, t := 138949, hrt := by decide, hc1 := Block36864.hc1440651, hpExp := Block36864.hpExp440651, ht := by decide },
  { original := ⟨36926, by norm_num⟩, p := 440653, hp := Block36864.hp440653, r := 177737, t := 202616, hrt := by decide, hc1 := Block36864.hc1440653, hpExp := Block36864.hpExp440653, ht := by decide },
  { original := ⟨36927, by norm_num⟩, p := 440677, hp := Block36864.hp440677, r := 331564, t := 351836, hrt := by decide, hc1 := Block36864.hc1440677, hpExp := Block36864.hpExp440677, ht := by decide },
  { original := ⟨36928, by norm_num⟩, p := 440681, hp := Block36864.hp440681, r := 350759, t := 25111, hrt := by decide, hc1 := Block36864.hc1440681, hpExp := Block36864.hpExp440681, ht := by decide },
  { original := ⟨36929, by norm_num⟩, p := 440681, hp := Block36864.hp440681, r := 382769, t := 118877, hrt := by decide, hc1 := Block36864.hc1440681, hpExp := Block36864.hpExp440681, ht := by decide },
  { original := ⟨36930, by norm_num⟩, p := 440681, hp := Block36864.hp440681, r := 386896, t := 296693, hrt := by decide, hc1 := Block36864.hc1440681, hpExp := Block36864.hpExp440681, ht := by decide },
  { original := ⟨36931, by norm_num⟩, p := 440711, hp := Block36864.hp440711, r := 182107, t := 133248, hrt := by decide, hc1 := Block36864.hc1440711, hpExp := Block36864.hpExp440711, ht := by decide },
  { original := ⟨36932, by norm_num⟩, p := 440761, hp := Block36864.hp440761, r := 128059, t := 194325, hrt := by decide, hc1 := Block36864.hc1440761, hpExp := Block36864.hpExp440761, ht := by decide },
  { original := ⟨36933, by norm_num⟩, p := 440773, hp := Block36864.hp440773, r := 421920, t := 311291, hrt := by decide, hc1 := Block36864.hc1440773, hpExp := Block36864.hpExp440773, ht := by decide },
  { original := ⟨36934, by norm_num⟩, p := 440807, hp := Block36864.hp440807, r := 227966, t := 367854, hrt := by decide, hc1 := Block36864.hc1440807, hpExp := Block36864.hpExp440807, ht := by decide },
  { original := ⟨36935, by norm_num⟩, p := 440831, hp := Block36864.hp440831, r := 43874, t := 284000, hrt := by decide, hc1 := Block36864.hc1440831, hpExp := Block36864.hpExp440831, ht := by decide },
  { original := ⟨36936, by norm_num⟩, p := 440849, hp := Block36864.hp440849, r := 284713, t := 257777, hrt := by decide, hc1 := Block36864.hc1440849, hpExp := Block36864.hpExp440849, ht := by decide },
  { original := ⟨36937, by norm_num⟩, p := 440911, hp := Block36864.hp440911, r := 131407, t := 138616, hrt := by decide, hc1 := Block36864.hc1440911, hpExp := Block36864.hpExp440911, ht := by decide },
  { original := ⟨36938, by norm_num⟩, p := 440939, hp := Block36864.hp440939, r := 231602, t := 420529, hrt := by decide, hc1 := Block36864.hc1440939, hpExp := Block36864.hpExp440939, ht := by decide },
  { original := ⟨36939, by norm_num⟩, p := 440939, hp := Block36864.hp440939, r := 289897, t := 314796, hrt := by decide, hc1 := Block36864.hc1440939, hpExp := Block36864.hpExp440939, ht := by decide },
  { original := ⟨36940, by norm_num⟩, p := 440939, hp := Block36864.hp440939, r := 354169, t := 146553, hrt := by decide, hc1 := Block36864.hc1440939, hpExp := Block36864.hpExp440939, ht := by decide },
  { original := ⟨36941, by norm_num⟩, p := 440941, hp := Block36864.hp440941, r := 112834, t := 97142, hrt := by decide, hc1 := Block36864.hc1440941, hpExp := Block36864.hpExp440941, ht := by decide },
  { original := ⟨36942, by norm_num⟩, p := 440941, hp := Block36864.hp440941, r := 336677, t := 345864, hrt := by decide, hc1 := Block36864.hc1440941, hpExp := Block36864.hpExp440941, ht := by decide },
  { original := ⟨36943, by norm_num⟩, p := 440941, hp := Block36864.hp440941, r := 399590, t := 438876, hrt := by decide, hc1 := Block36864.hc1440941, hpExp := Block36864.hpExp440941, ht := by decide },
  { original := ⟨36944, by norm_num⟩, p := 440953, hp := Block36864.hp440953, r := 7335, t := 112345, hrt := by decide, hc1 := Block36864.hc1440953, hpExp := Block36864.hpExp440953, ht := by decide },
  { original := ⟨36945, by norm_num⟩, p := 440953, hp := Block36864.hp440953, r := 141139, t := 115027, hrt := by decide, hc1 := Block36864.hc1440953, hpExp := Block36864.hpExp440953, ht := by decide },
  { original := ⟨36946, by norm_num⟩, p := 440953, hp := Block36864.hp440953, r := 414967, t := 213581, hrt := by decide, hc1 := Block36864.hc1440953, hpExp := Block36864.hpExp440953, ht := by decide },
  { original := ⟨36947, by norm_num⟩, p := 440959, hp := Block36864.hp440959, r := 116705, t := 110148, hrt := by decide, hc1 := Block36864.hc1440959, hpExp := Block36864.hpExp440959, ht := by decide },
  { original := ⟨36948, by norm_num⟩, p := 440983, hp := Block36864.hp440983, r := 6577, t := 381040, hrt := by decide, hc1 := Block36864.hc1440983, hpExp := Block36864.hpExp440983, ht := by decide },
  { original := ⟨36949, by norm_num⟩, p := 440989, hp := Block36864.hp440989, r := 152630, t := 319715, hrt := by decide, hc1 := Block36864.hc1440989, hpExp := Block36864.hpExp440989, ht := by decide },
  { original := ⟨36950, by norm_num⟩, p := 440989, hp := Block36864.hp440989, r := 213058, t := 113319, hrt := by decide, hc1 := Block36864.hc1440989, hpExp := Block36864.hpExp440989, ht := by decide },
  { original := ⟨36951, by norm_num⟩, p := 440989, hp := Block36864.hp440989, r := 432689, t := 7955, hrt := by decide, hc1 := Block36864.hc1440989, hpExp := Block36864.hpExp440989, ht := by decide },
  { original := ⟨36952, by norm_num⟩, p := 441011, hp := Block36864.hp441011, r := 427138, t := 341570, hrt := by decide, hc1 := Block36864.hc1441011, hpExp := Block36864.hpExp441011, ht := by decide },
  { original := ⟨36953, by norm_num⟩, p := 441041, hp := Block36864.hp441041, r := 363374, t := 72620, hrt := by decide, hc1 := Block36864.hc1441041, hpExp := Block36864.hpExp441041, ht := by decide },
  { original := ⟨36954, by norm_num⟩, p := 441043, hp := Block36864.hp441043, r := 42446, t := 396880, hrt := by decide, hc1 := Block36864.hc1441043, hpExp := Block36864.hpExp441043, ht := by decide },
  { original := ⟨36955, by norm_num⟩, p := 441053, hp := Block36864.hp441053, r := 35345, t := 242334, hrt := by decide, hc1 := Block36864.hc1441053, hpExp := Block36864.hpExp441053, ht := by decide },
  { original := ⟨36956, by norm_num⟩, p := 441053, hp := Block36864.hp441053, r := 154060, t := 369212, hrt := by decide, hc1 := Block36864.hc1441053, hpExp := Block36864.hpExp441053, ht := by decide },
  { original := ⟨36957, by norm_num⟩, p := 441053, hp := Block36864.hp441053, r := 334129, t := 270560, hrt := by decide, hc1 := Block36864.hc1441053, hpExp := Block36864.hpExp441053, ht := by decide },
  { original := ⟨36958, by norm_num⟩, p := 441073, hp := Block36864.hp441073, r := 250494, t := 9772, hrt := by decide, hc1 := Block36864.hc1441073, hpExp := Block36864.hpExp441073, ht := by decide },
  { original := ⟨36959, by norm_num⟩, p := 441101, hp := Block36864.hp441101, r := 184365, t := 223324, hrt := by decide, hc1 := Block36864.hc1441101, hpExp := Block36864.hpExp441101, ht := by decide },
  { original := ⟨36960, by norm_num⟩, p := 441101, hp := Block36864.hp441101, r := 211891, t := 403455, hrt := by decide, hc1 := Block36864.hc1441101, hpExp := Block36864.hpExp441101, ht := by decide },
  { original := ⟨36961, by norm_num⟩, p := 441101, hp := Block36864.hp441101, r := 379048, t := 255423, hrt := by decide, hc1 := Block36864.hc1441101, hpExp := Block36864.hpExp441101, ht := by decide },
  { original := ⟨36962, by norm_num⟩, p := 441109, hp := Block36864.hp441109, r := 183099, t := 149803, hrt := by decide, hc1 := Block36864.hc1441109, hpExp := Block36864.hpExp441109, ht := by decide },
  { original := ⟨36963, by norm_num⟩, p := 441121, hp := Block36864.hp441121, r := 8967, t := 293482, hrt := by decide, hc1 := Block36864.hc1441121, hpExp := Block36864.hpExp441121, ht := by decide },
  { original := ⟨36964, by norm_num⟩, p := 441121, hp := Block36864.hp441121, r := 112313, t := 91279, hrt := by decide, hc1 := Block36864.hc1441121, hpExp := Block36864.hpExp441121, ht := by decide },
  { original := ⟨36965, by norm_num⟩, p := 441121, hp := Block36864.hp441121, r := 158045, t := 56360, hrt := by decide, hc1 := Block36864.hc1441121, hpExp := Block36864.hpExp441121, ht := by decide },
  { original := ⟨36966, by norm_num⟩, p := 441127, hp := Block36864.hp441127, r := 200466, t := 35189, hrt := by decide, hc1 := Block36864.hc1441127, hpExp := Block36864.hpExp441127, ht := by decide },
  { original := ⟨36967, by norm_num⟩, p := 441179, hp := Block36864.hp441179, r := 143303, t := 33834, hrt := by decide, hc1 := Block36864.hc1441179, hpExp := Block36864.hpExp441179, ht := by decide },
  { original := ⟨36968, by norm_num⟩, p := 441179, hp := Block36864.hp441179, r := 198426, t := 367229, hrt := by decide, hc1 := Block36864.hc1441179, hpExp := Block36864.hpExp441179, ht := by decide },
  { original := ⟨36969, by norm_num⟩, p := 441179, hp := Block36864.hp441179, r := 395087, t := 40116, hrt := by decide, hc1 := Block36864.hc1441179, hpExp := Block36864.hpExp441179, ht := by decide },
  { original := ⟨36970, by norm_num⟩, p := 441187, hp := Block36864.hp441187, r := 333561, t := 342725, hrt := by decide, hc1 := Block36864.hc1441187, hpExp := Block36864.hpExp441187, ht := by decide },
  { original := ⟨36971, by norm_num⟩, p := 441193, hp := Block36864.hp441193, r := 217327, t := 146367, hrt := by decide, hc1 := Block36864.hc1441193, hpExp := Block36864.hpExp441193, ht := by decide },
  { original := ⟨36972, by norm_num⟩, p := 441281, hp := Block36864.hp441281, r := 67206, t := 209676, hrt := by decide, hc1 := Block36864.hc1441281, hpExp := Block36864.hpExp441281, ht := by decide },
  { original := ⟨36973, by norm_num⟩, p := 441307, hp := Block36864.hp441307, r := 73427, t := 361901, hrt := by decide, hc1 := Block36864.hc1441307, hpExp := Block36864.hpExp441307, ht := by decide },
  { original := ⟨36974, by norm_num⟩, p := 441349, hp := Block36864.hp441349, r := 292518, t := 3043, hrt := by decide, hc1 := Block36864.hc1441349, hpExp := Block36864.hpExp441349, ht := by decide },
  { original := ⟨36975, by norm_num⟩, p := 441359, hp := Block36864.hp441359, r := 406735, t := 257300, hrt := by decide, hc1 := Block36864.hc1441359, hpExp := Block36864.hpExp441359, ht := by decide },
  { original := ⟨36976, by norm_num⟩, p := 441361, hp := Block36864.hp441361, r := 156695, t := 34058, hrt := by decide, hc1 := Block36864.hc1441361, hpExp := Block36864.hpExp441361, ht := by decide },
  { original := ⟨36977, by norm_num⟩, p := 441361, hp := Block36864.hp441361, r := 364279, t := 357917, hrt := by decide, hc1 := Block36864.hc1441361, hpExp := Block36864.hpExp441361, ht := by decide },
  { original := ⟨36978, by norm_num⟩, p := 441361, hp := Block36864.hp441361, r := 374738, t := 49386, hrt := by decide, hc1 := Block36864.hc1441361, hpExp := Block36864.hpExp441361, ht := by decide },
  { original := ⟨36979, by norm_num⟩, p := 441403, hp := Block36864.hp441403, r := 261360, t := 140678, hrt := by decide, hc1 := Block36864.hc1441403, hpExp := Block36864.hpExp441403, ht := by decide },
  { original := ⟨36980, by norm_num⟩, p := 441443, hp := Block36864.hp441443, r := 346478, t := 165884, hrt := by decide, hc1 := Block36864.hc1441443, hpExp := Block36864.hpExp441443, ht := by decide },
  { original := ⟨36981, by norm_num⟩, p := 441449, hp := Block36864.hp441449, r := 90538, t := 210906, hrt := by decide, hc1 := Block36864.hc1441449, hpExp := Block36864.hpExp441449, ht := by decide },
  { original := ⟨36982, by norm_num⟩, p := 441461, hp := Block36864.hp441461, r := 84482, t := 176014, hrt := by decide, hc1 := Block36864.hc1441461, hpExp := Block36864.hpExp441461, ht := by decide },
  { original := ⟨36983, by norm_num⟩, p := 441499, hp := Block36864.hp441499, r := 232948, t := 295515, hrt := by decide, hc1 := Block36864.hc1441499, hpExp := Block36864.hpExp441499, ht := by decide },
  { original := ⟨36984, by norm_num⟩, p := 441517, hp := Block36864.hp441517, r := 222941, t := 258913, hrt := by decide, hc1 := Block36864.hc1441517, hpExp := Block36864.hpExp441517, ht := by decide },
  { original := ⟨36985, by norm_num⟩, p := 441527, hp := Block36864.hp441527, r := 112272, t := 25172, hrt := by decide, hc1 := Block36864.hc1441527, hpExp := Block36864.hpExp441527, ht := by decide },
  { original := ⟨36986, by norm_num⟩, p := 441547, hp := Block36864.hp441547, r := 292379, t := 32729, hrt := by decide, hc1 := Block36864.hc1441547, hpExp := Block36864.hpExp441547, ht := by decide },
  { original := ⟨36987, by norm_num⟩, p := 441557, hp := Block36864.hp441557, r := 41166, t := 437058, hrt := by decide, hc1 := Block36864.hc1441557, hpExp := Block36864.hpExp441557, ht := by decide },
  { original := ⟨36988, by norm_num⟩, p := 441569, hp := Block36864.hp441569, r := 272165, t := 282426, hrt := by decide, hc1 := Block36864.hc1441569, hpExp := Block36864.hpExp441569, ht := by decide },
  { original := ⟨36989, by norm_num⟩, p := 441587, hp := Block36864.hp441587, r := 157004, t := 390201, hrt := by decide, hc1 := Block36864.hc1441587, hpExp := Block36864.hpExp441587, ht := by decide },
  { original := ⟨36990, by norm_num⟩, p := 441613, hp := Block36864.hp441613, r := 114101, t := 425776, hrt := by decide, hc1 := Block36864.hc1441613, hpExp := Block36864.hpExp441613, ht := by decide },
  { original := ⟨36991, by norm_num⟩, p := 441619, hp := Block36864.hp441619, r := 438817, t := 137592, hrt := by decide, hc1 := Block36864.hc1441619, hpExp := Block36864.hpExp441619, ht := by decide },
  { original := ⟨36992, by norm_num⟩, p := 441631, hp := Block36864.hp441631, r := 279292, t := 436429, hrt := by decide, hc1 := Block36864.hc1441631, hpExp := Block36864.hpExp441631, ht := by decide },
  { original := ⟨36993, by norm_num⟩, p := 441647, hp := Block36864.hp441647, r := 212421, t := 30458, hrt := by decide, hc1 := Block36864.hc1441647, hpExp := Block36864.hpExp441647, ht := by decide },
  { original := ⟨36994, by norm_num⟩, p := 441647, hp := Block36864.hp441647, r := 239507, t := 26885, hrt := by decide, hc1 := Block36864.hc1441647, hpExp := Block36864.hpExp441647, ht := by decide },
  { original := ⟨36995, by norm_num⟩, p := 441647, hp := Block36864.hp441647, r := 430067, t := 384304, hrt := by decide, hc1 := Block36864.hc1441647, hpExp := Block36864.hpExp441647, ht := by decide },
  { original := ⟨36996, by norm_num⟩, p := 441667, hp := Block36864.hp441667, r := 248983, t := 54707, hrt := by decide, hc1 := Block36864.hc1441667, hpExp := Block36864.hpExp441667, ht := by decide },
  { original := ⟨36997, by norm_num⟩, p := 441703, hp := Block36864.hp441703, r := 16803, t := 137199, hrt := by decide, hc1 := Block36864.hc1441703, hpExp := Block36864.hpExp441703, ht := by decide },
  { original := ⟨36998, by norm_num⟩, p := 441751, hp := Block36864.hp441751, r := 132953, t := 388490, hrt := by decide, hc1 := Block36864.hc1441751, hpExp := Block36864.hpExp441751, ht := by decide },
  { original := ⟨36999, by norm_num⟩, p := 441787, hp := Block36864.hp441787, r := 288090, t := 329964, hrt := by decide, hc1 := Block36864.hc1441787, hpExp := Block36864.hpExp441787, ht := by decide },
  { original := ⟨37000, by norm_num⟩, p := 441799, hp := Block36864.hp441799, r := 346496, t := 134403, hrt := by decide, hc1 := Block36864.hc1441799, hpExp := Block36864.hpExp441799, ht := by decide },
  { original := ⟨37001, by norm_num⟩, p := 441811, hp := Block36864.hp441811, r := 18499, t := 227704, hrt := by decide, hc1 := Block36864.hc1441811, hpExp := Block36864.hpExp441811, ht := by decide },
  { original := ⟨37002, by norm_num⟩, p := 441811, hp := Block36864.hp441811, r := 177595, t := 432626, hrt := by decide, hc1 := Block36864.hc1441811, hpExp := Block36864.hpExp441811, ht := by decide },
  { original := ⟨37003, by norm_num⟩, p := 441811, hp := Block36864.hp441811, r := 414584, t := 223292, hrt := by decide, hc1 := Block36864.hc1441811, hpExp := Block36864.hpExp441811, ht := by decide },
  { original := ⟨37004, by norm_num⟩, p := 441829, hp := Block36864.hp441829, r := 405970, t := 242839, hrt := by decide, hc1 := Block36864.hc1441829, hpExp := Block36864.hpExp441829, ht := by decide },
  { original := ⟨37005, by norm_num⟩, p := 441841, hp := Block36864.hp441841, r := 25505, t := 206523, hrt := by decide, hc1 := Block36864.hc1441841, hpExp := Block36864.hpExp441841, ht := by decide },
  { original := ⟨37006, by norm_num⟩, p := 441841, hp := Block36864.hp441841, r := 107354, t := 395655, hrt := by decide, hc1 := Block36864.hc1441841, hpExp := Block36864.hpExp441841, ht := by decide },
  { original := ⟨37007, by norm_num⟩, p := 441841, hp := Block36864.hp441841, r := 163340, t := 281504, hrt := by decide, hc1 := Block36864.hc1441841, hpExp := Block36864.hpExp441841, ht := by decide },
  { original := ⟨37008, by norm_num⟩, p := 441887, hp := Block36864.hp441887, r := 356385, t := 404060, hrt := by decide, hc1 := Block36864.hc1441887, hpExp := Block36864.hpExp441887, ht := by decide },
  { original := ⟨37009, by norm_num⟩, p := 441907, hp := Block36864.hp441907, r := 24270, t := 393826, hrt := by decide, hc1 := Block36864.hc1441907, hpExp := Block36864.hpExp441907, ht := by decide },
  { original := ⟨37010, by norm_num⟩, p := 441907, hp := Block36864.hp441907, r := 318033, t := 53634, hrt := by decide, hc1 := Block36864.hc1441907, hpExp := Block36864.hpExp441907, ht := by decide },
  { original := ⟨37011, by norm_num⟩, p := 441907, hp := Block36864.hp441907, r := 416775, t := 436354, hrt := by decide, hc1 := Block36864.hc1441907, hpExp := Block36864.hpExp441907, ht := by decide },
  { original := ⟨37012, by norm_num⟩, p := 441913, hp := Block36864.hp441913, r := 385765, t := 341693, hrt := by decide, hc1 := Block36864.hc1441913, hpExp := Block36864.hpExp441913, ht := by decide },
  { original := ⟨37013, by norm_num⟩, p := 441937, hp := Block36864.hp441937, r := 41192, t := 86248, hrt := by decide, hc1 := Block36864.hc1441937, hpExp := Block36864.hpExp441937, ht := by decide },
  { original := ⟨37014, by norm_num⟩, p := 441937, hp := Block36864.hp441937, r := 53128, t := 214555, hrt := by decide, hc1 := Block36864.hc1441937, hpExp := Block36864.hpExp441937, ht := by decide },
  { original := ⟨37015, by norm_num⟩, p := 441937, hp := Block36864.hp441937, r := 92914, t := 141134, hrt := by decide, hc1 := Block36864.hc1441937, hpExp := Block36864.hpExp441937, ht := by decide },
  { original := ⟨37016, by norm_num⟩, p := 441953, hp := Block36864.hp441953, r := 255728, t := 440441, hrt := by decide, hc1 := Block36864.hc1441953, hpExp := Block36864.hpExp441953, ht := by decide },
  { original := ⟨37017, by norm_num⟩, p := 441971, hp := Block36864.hp441971, r := 298314, t := 50111, hrt := by decide, hc1 := Block36864.hc1441971, hpExp := Block36864.hpExp441971, ht := by decide },
  { original := ⟨37018, by norm_num⟩, p := 442003, hp := Block36864.hp442003, r := 216860, t := 418181, hrt := by decide, hc1 := Block36864.hc1442003, hpExp := Block36864.hpExp442003, ht := by decide },
  { original := ⟨37019, by norm_num⟩, p := 442003, hp := Block36864.hp442003, r := 319317, t := 185919, hrt := by decide, hc1 := Block36864.hc1442003, hpExp := Block36864.hpExp442003, ht := by decide },
  { original := ⟨37020, by norm_num⟩, p := 442003, hp := Block36864.hp442003, r := 367290, t := 279906, hrt := by decide, hc1 := Block36864.hc1442003, hpExp := Block36864.hpExp442003, ht := by decide },
  { original := ⟨37021, by norm_num⟩, p := 442007, hp := Block36864.hp442007, r := 105639, t := 412470, hrt := by decide, hc1 := Block36864.hc1442007, hpExp := Block36864.hpExp442007, ht := by decide },
  { original := ⟨37022, by norm_num⟩, p := 442007, hp := Block36864.hp442007, r := 123929, t := 365469, hrt := by decide, hc1 := Block36864.hc1442007, hpExp := Block36864.hpExp442007, ht := by decide },
  { original := ⟨37023, by norm_num⟩, p := 442007, hp := Block36864.hp442007, r := 402139, t := 106075, hrt := by decide, hc1 := Block36864.hc1442007, hpExp := Block36864.hpExp442007, ht := by decide },
  { original := ⟨37024, by norm_num⟩, p := 442027, hp := Block36864.hp442027, r := 348910, t := 420106, hrt := by decide, hc1 := Block36864.hc1442027, hpExp := Block36864.hpExp442027, ht := by decide },
  { original := ⟨37025, by norm_num⟩, p := 442031, hp := Block36864.hp442031, r := 82556, t := 83224, hrt := by decide, hc1 := Block36864.hc1442031, hpExp := Block36864.hpExp442031, ht := by decide },
  { original := ⟨37026, by norm_num⟩, p := 442033, hp := Block36864.hp442033, r := 4289, t := 403279, hrt := by decide, hc1 := Block36864.hc1442033, hpExp := Block36864.hpExp442033, ht := by decide },
  { original := ⟨37027, by norm_num⟩, p := 442033, hp := Block36864.hp442033, r := 158971, t := 270932, hrt := by decide, hc1 := Block36864.hc1442033, hpExp := Block36864.hpExp442033, ht := by decide },
  { original := ⟨37028, by norm_num⟩, p := 442033, hp := Block36864.hp442033, r := 399631, t := 209855, hrt := by decide, hc1 := Block36864.hc1442033, hpExp := Block36864.hpExp442033, ht := by decide },
  { original := ⟨37029, by norm_num⟩, p := 442069, hp := Block36864.hp442069, r := 214471, t := 315826, hrt := by decide, hc1 := Block36864.hc1442069, hpExp := Block36864.hpExp442069, ht := by decide },
  { original := ⟨37030, by norm_num⟩, p := 442109, hp := Block36864.hp442109, r := 124333, t := 423888, hrt := by decide, hc1 := Block36864.hc1442109, hpExp := Block36864.hpExp442109, ht := by decide },
  { original := ⟨37031, by norm_num⟩, p := 442109, hp := Block36864.hp442109, r := 210267, t := 11051, hrt := by decide, hc1 := Block36864.hc1442109, hpExp := Block36864.hpExp442109, ht := by decide },
  { original := ⟨37032, by norm_num⟩, p := 442109, hp := Block36864.hp442109, r := 337312, t := 7170, hrt := by decide, hc1 := Block36864.hc1442109, hpExp := Block36864.hpExp442109, ht := by decide },
  { original := ⟨37033, by norm_num⟩, p := 442121, hp := Block36864.hp442121, r := 81584, t := 229208, hrt := by decide, hc1 := Block36864.hc1442121, hpExp := Block36864.hpExp442121, ht := by decide },
  { original := ⟨37034, by norm_num⟩, p := 442121, hp := Block36864.hp442121, r := 97652, t := 16608, hrt := by decide, hc1 := Block36864.hc1442121, hpExp := Block36864.hpExp442121, ht := by decide },
  { original := ⟨37035, by norm_num⟩, p := 442121, hp := Block36864.hp442121, r := 393256, t := 196305, hrt := by decide, hc1 := Block36864.hc1442121, hpExp := Block36864.hpExp442121, ht := by decide },
  { original := ⟨37036, by norm_num⟩, p := 442139, hp := Block36864.hp442139, r := 43408, t := 332573, hrt := by decide, hc1 := Block36864.hc1442139, hpExp := Block36864.hpExp442139, ht := by decide },
  { original := ⟨37037, by norm_num⟩, p := 442147, hp := Block36864.hp442147, r := 360198, t := 292499, hrt := by decide, hc1 := Block36864.hc1442147, hpExp := Block36864.hpExp442147, ht := by decide },
  { original := ⟨37038, by norm_num⟩, p := 442157, hp := Block36864.hp442157, r := 58490, t := 14587, hrt := by decide, hc1 := Block36864.hc1442157, hpExp := Block36864.hpExp442157, ht := by decide },
  { original := ⟨37039, by norm_num⟩, p := 442171, hp := Block36864.hp442171, r := 265138, t := 319203, hrt := by decide, hc1 := Block36864.hc1442171, hpExp := Block36864.hpExp442171, ht := by decide },
  { original := ⟨37040, by norm_num⟩, p := 442181, hp := Block36864.hp442181, r := 224218, t := 194635, hrt := by decide, hc1 := Block36864.hc1442181, hpExp := Block36864.hpExp442181, ht := by decide },
  { original := ⟨37041, by norm_num⟩, p := 442181, hp := Block36864.hp442181, r := 281182, t := 349207, hrt := by decide, hc1 := Block36864.hc1442181, hpExp := Block36864.hpExp442181, ht := by decide },
  { original := ⟨37042, by norm_num⟩, p := 442181, hp := Block36864.hp442181, r := 284194, t := 340520, hrt := by decide, hc1 := Block36864.hc1442181, hpExp := Block36864.hpExp442181, ht := by decide },
  { original := ⟨37043, by norm_num⟩, p := 442193, hp := Block36864.hp442193, r := 235996, t := 97548, hrt := by decide, hc1 := Block36864.hc1442193, hpExp := Block36864.hpExp442193, ht := by decide },
  { original := ⟨37044, by norm_num⟩, p := 442207, hp := Block36864.hp442207, r := 320330, t := 136579, hrt := by decide, hc1 := Block36864.hc1442207, hpExp := Block36864.hpExp442207, ht := by decide },
  { original := ⟨37045, by norm_num⟩, p := 442217, hp := Block36864.hp442217, r := 155348, t := 389341, hrt := by decide, hc1 := Block36864.hc1442217, hpExp := Block36864.hpExp442217, ht := by decide },
  { original := ⟨37046, by norm_num⟩, p := 442229, hp := Block36864.hp442229, r := 127358, t := 224124, hrt := by decide, hc1 := Block36864.hc1442229, hpExp := Block36864.hpExp442229, ht := by decide },
  { original := ⟨37047, by norm_num⟩, p := 442237, hp := Block36864.hp442237, r := 392420, t := 225751, hrt := by decide, hc1 := Block36864.hc1442237, hpExp := Block36864.hpExp442237, ht := by decide },
  { original := ⟨37048, by norm_num⟩, p := 442271, hp := Block36864.hp442271, r := 159874, t := 31986, hrt := by decide, hc1 := Block36864.hc1442271, hpExp := Block36864.hpExp442271, ht := by decide },
  { original := ⟨37049, by norm_num⟩, p := 442319, hp := Block36864.hp442319, r := 22265, t := 422298, hrt := by decide, hc1 := Block36864.hc1442319, hpExp := Block36864.hpExp442319, ht := by decide },
  { original := ⟨37050, by norm_num⟩, p := 442327, hp := Block36864.hp442327, r := 49892, t := 232595, hrt := by decide, hc1 := Block36864.hc1442327, hpExp := Block36864.hpExp442327, ht := by decide },
  { original := ⟨37051, by norm_num⟩, p := 442363, hp := Block36864.hp442363, r := 198752, t := 320191, hrt := by decide, hc1 := Block36864.hc1442363, hpExp := Block36864.hpExp442363, ht := by decide },
  { original := ⟨37052, by norm_num⟩, p := 442367, hp := Block36864.hp442367, r := 316569, t := 343179, hrt := by decide, hc1 := Block36864.hc1442367, hpExp := Block36864.hpExp442367, ht := by decide },
  { original := ⟨37053, by norm_num⟩, p := 442399, hp := Block36864.hp442399, r := 274012, t := 315182, hrt := by decide, hc1 := Block36864.hc1442399, hpExp := Block36864.hpExp442399, ht := by decide },
  { original := ⟨37054, by norm_num⟩, p := 442439, hp := Block36864.hp442439, r := 81685, t := 134173, hrt := by decide, hc1 := Block36864.hc1442439, hpExp := Block36864.hpExp442439, ht := by decide },
  { original := ⟨37055, by norm_num⟩, p := 442439, hp := Block36864.hp442439, r := 105454, t := 395401, hrt := by decide, hc1 := Block36864.hc1442439, hpExp := Block36864.hpExp442439, ht := by decide },
  { original := ⟨37056, by norm_num⟩, p := 442439, hp := Block36864.hp442439, r := 160873, t := 355304, hrt := by decide, hc1 := Block36864.hc1442439, hpExp := Block36864.hpExp442439, ht := by decide },
  { original := ⟨37057, by norm_num⟩, p := 442469, hp := Block36864.hp442469, r := 97248, t := 220361, hrt := by decide, hc1 := Block36864.hc1442469, hpExp := Block36864.hpExp442469, ht := by decide },
  { original := ⟨37058, by norm_num⟩, p := 442487, hp := Block36864.hp442487, r := 139159, t := 214599, hrt := by decide, hc1 := Block36864.hc1442487, hpExp := Block36864.hpExp442487, ht := by decide },
  { original := ⟨37059, by norm_num⟩, p := 442489, hp := Block36864.hp442489, r := 119839, t := 317629, hrt := by decide, hc1 := Block36864.hc1442489, hpExp := Block36864.hpExp442489, ht := by decide },
  { original := ⟨37060, by norm_num⟩, p := 442499, hp := Block36864.hp442499, r := 50707, t := 359151, hrt := by decide, hc1 := Block36864.hc1442499, hpExp := Block36864.hpExp442499, ht := by decide },
  { original := ⟨37061, by norm_num⟩, p := 442499, hp := Block36864.hp442499, r := 136275, t := 155353, hrt := by decide, hc1 := Block36864.hc1442499, hpExp := Block36864.hpExp442499, ht := by decide },
  { original := ⟨37062, by norm_num⟩, p := 442499, hp := Block36864.hp442499, r := 311073, t := 370494, hrt := by decide, hc1 := Block36864.hc1442499, hpExp := Block36864.hpExp442499, ht := by decide },
  { original := ⟨37063, by norm_num⟩, p := 442501, hp := Block36864.hp442501, r := 323132, t := 67949, hrt := by decide, hc1 := Block36864.hc1442501, hpExp := Block36864.hpExp442501, ht := by decide },
  { original := ⟨37064, by norm_num⟩, p := 442517, hp := Block36864.hp442517, r := 33503, t := 243704, hrt := by decide, hc1 := Block36864.hc1442517, hpExp := Block36864.hpExp442517, ht := by decide },
  { original := ⟨37065, by norm_num⟩, p := 442531, hp := Block36864.hp442531, r := 218654, t := 228277, hrt := by decide, hc1 := Block36864.hc1442531, hpExp := Block36864.hpExp442531, ht := by decide },
  { original := ⟨37066, by norm_num⟩, p := 442571, hp := Block36864.hp442571, r := 65512, t := 174940, hrt := by decide, hc1 := Block36864.hc1442571, hpExp := Block36864.hpExp442571, ht := by decide },
  { original := ⟨37067, by norm_num⟩, p := 442577, hp := Block36864.hp442577, r := 397388, t := 189318, hrt := by decide, hc1 := Block36864.hc1442577, hpExp := Block36864.hpExp442577, ht := by decide },
  { original := ⟨37068, by norm_num⟩, p := 442601, hp := Block36864.hp442601, r := 49902, t := 331069, hrt := by decide, hc1 := Block36864.hc1442601, hpExp := Block36864.hpExp442601, ht := by decide },
  { original := ⟨37069, by norm_num⟩, p := 442601, hp := Block36864.hp442601, r := 198609, t := 175730, hrt := by decide, hc1 := Block36864.hc1442601, hpExp := Block36864.hpExp442601, ht := by decide },
  { original := ⟨37070, by norm_num⟩, p := 442601, hp := Block36864.hp442601, r := 323287, t := 378403, hrt := by decide, hc1 := Block36864.hc1442601, hpExp := Block36864.hpExp442601, ht := by decide },
  { original := ⟨37071, by norm_num⟩, p := 442609, hp := Block36864.hp442609, r := 34387, t := 26315, hrt := by decide, hc1 := Block36864.hc1442609, hpExp := Block36864.hpExp442609, ht := by decide },
  { original := ⟨37072, by norm_num⟩, p := 442609, hp := Block36864.hp442609, r := 188774, t := 87775, hrt := by decide, hc1 := Block36864.hc1442609, hpExp := Block36864.hpExp442609, ht := by decide },
  { original := ⟨37073, by norm_num⟩, p := 442609, hp := Block36864.hp442609, r := 334982, t := 328519, hrt := by decide, hc1 := Block36864.hc1442609, hpExp := Block36864.hpExp442609, ht := by decide },
  { original := ⟨37074, by norm_num⟩, p := 442619, hp := Block36864.hp442619, r := 387172, t := 342044, hrt := by decide, hc1 := Block36864.hc1442619, hpExp := Block36864.hpExp442619, ht := by decide },
  { original := ⟨37075, by norm_num⟩, p := 442633, hp := Block36864.hp442633, r := 34417, t := 251725, hrt := by decide, hc1 := Block36864.hc1442633, hpExp := Block36864.hpExp442633, ht := by decide },
  { original := ⟨37076, by norm_num⟩, p := 442633, hp := Block36864.hp442633, r := 53429, t := 80597, hrt := by decide, hc1 := Block36864.hc1442633, hpExp := Block36864.hpExp442633, ht := by decide },
  { original := ⟨37077, by norm_num⟩, p := 442633, hp := Block36864.hp442633, r := 158184, t := 110311, hrt := by decide, hc1 := Block36864.hc1442633, hpExp := Block36864.hpExp442633, ht := by decide },
  { original := ⟨37078, by norm_num⟩, p := 442691, hp := Block36864.hp442691, r := 219180, t := 196631, hrt := by decide, hc1 := Block36864.hc1442691, hpExp := Block36864.hpExp442691, ht := by decide },
  { original := ⟨37079, by norm_num⟩, p := 442691, hp := Block36864.hp442691, r := 372303, t := 234138, hrt := by decide, hc1 := Block36864.hc1442691, hpExp := Block36864.hpExp442691, ht := by decide },
  { original := ⟨37080, by norm_num⟩, p := 442691, hp := Block36864.hp442691, r := 425645, t := 11922, hrt := by decide, hc1 := Block36864.hc1442691, hpExp := Block36864.hpExp442691, ht := by decide },
  { original := ⟨37081, by norm_num⟩, p := 442699, hp := Block36864.hp442699, r := 13967, t := 291410, hrt := by decide, hc1 := Block36864.hc1442699, hpExp := Block36864.hpExp442699, ht := by decide },
  { original := ⟨37082, by norm_num⟩, p := 442699, hp := Block36864.hp442699, r := 68424, t := 334811, hrt := by decide, hc1 := Block36864.hc1442699, hpExp := Block36864.hpExp442699, ht := by decide },
  { original := ⟨37083, by norm_num⟩, p := 442699, hp := Block36864.hp442699, r := 368740, t := 259177, hrt := by decide, hc1 := Block36864.hc1442699, hpExp := Block36864.hpExp442699, ht := by decide },
  { original := ⟨37084, by norm_num⟩, p := 442703, hp := Block36864.hp442703, r := 118952, t := 247611, hrt := by decide, hc1 := Block36864.hc1442703, hpExp := Block36864.hpExp442703, ht := by decide },
  { original := ⟨37085, by norm_num⟩, p := 442747, hp := Block36864.hp442747, r := 17481, t := 71633, hrt := by decide, hc1 := Block36864.hc1442747, hpExp := Block36864.hpExp442747, ht := by decide },
  { original := ⟨37086, by norm_num⟩, p := 442753, hp := Block36864.hp442753, r := 249507, t := 368892, hrt := by decide, hc1 := Block36864.hc1442753, hpExp := Block36864.hpExp442753, ht := by decide },
  { original := ⟨37087, by norm_num⟩, p := 442763, hp := Block36864.hp442763, r := 334268, t := 241375, hrt := by decide, hc1 := Block36864.hc1442763, hpExp := Block36864.hpExp442763, ht := by decide },
  { original := ⟨37088, by norm_num⟩, p := 442769, hp := Block36864.hp442769, r := 359778, t := 312503, hrt := by decide, hc1 := Block36864.hc1442769, hpExp := Block36864.hpExp442769, ht := by decide },
  { original := ⟨37089, by norm_num⟩, p := 442777, hp := Block36864.hp442777, r := 369350, t := 382404, hrt := by decide, hc1 := Block36864.hc1442777, hpExp := Block36864.hpExp442777, ht := by decide },
  { original := ⟨37090, by norm_num⟩, p := 442789, hp := Block36864.hp442789, r := 98323, t := 347897, hrt := by decide, hc1 := Block36864.hc1442789, hpExp := Block36864.hpExp442789, ht := by decide },
  { original := ⟨37091, by norm_num⟩, p := 442807, hp := Block36864.hp442807, r := 121519, t := 252844, hrt := by decide, hc1 := Block36864.hc1442807, hpExp := Block36864.hpExp442807, ht := by decide },
  { original := ⟨37092, by norm_num⟩, p := 442817, hp := Block36864.hp442817, r := 53093, t := 383843, hrt := by decide, hc1 := Block36864.hc1442817, hpExp := Block36864.hpExp442817, ht := by decide },
  { original := ⟨37093, by norm_num⟩, p := 442817, hp := Block36864.hp442817, r := 137475, t := 35687, hrt := by decide, hc1 := Block36864.hc1442817, hpExp := Block36864.hpExp442817, ht := by decide },
  { original := ⟨37094, by norm_num⟩, p := 442817, hp := Block36864.hp442817, r := 439253, t := 23287, hrt := by decide, hc1 := Block36864.hc1442817, hpExp := Block36864.hpExp442817, ht := by decide },
  { original := ⟨37095, by norm_num⟩, p := 442823, hp := Block36864.hp442823, r := 376445, t := 266387, hrt := by decide, hc1 := Block36864.hc1442823, hpExp := Block36864.hpExp442823, ht := by decide },
  { original := ⟨37096, by norm_num⟩, p := 442829, hp := Block36864.hp442829, r := 413112, t := 290604, hrt := by decide, hc1 := Block36864.hc1442829, hpExp := Block36864.hpExp442829, ht := by decide },
  { original := ⟨37097, by norm_num⟩, p := 442831, hp := Block36864.hp442831, r := 269835, t := 66359, hrt := by decide, hc1 := Block36864.hc1442831, hpExp := Block36864.hpExp442831, ht := by decide },
  { original := ⟨37098, by norm_num⟩, p := 442837, hp := Block36864.hp442837, r := 133127, t := 213326, hrt := by decide, hc1 := Block36864.hc1442837, hpExp := Block36864.hpExp442837, ht := by decide },
  { original := ⟨37099, by norm_num⟩, p := 442837, hp := Block36864.hp442837, r := 246594, t := 248611, hrt := by decide, hc1 := Block36864.hc1442837, hpExp := Block36864.hpExp442837, ht := by decide },
  { original := ⟨37100, by norm_num⟩, p := 442837, hp := Block36864.hp442837, r := 433105, t := 423737, hrt := by decide, hc1 := Block36864.hc1442837, hpExp := Block36864.hpExp442837, ht := by decide },
  { original := ⟨37101, by norm_num⟩, p := 442843, hp := Block36864.hp442843, r := 211566, t := 120725, hrt := by decide, hc1 := Block36864.hc1442843, hpExp := Block36864.hpExp442843, ht := by decide },
  { original := ⟨37102, by norm_num⟩, p := 442861, hp := Block36864.hp442861, r := 199428, t := 120021, hrt := by decide, hc1 := Block36864.hc1442861, hpExp := Block36864.hpExp442861, ht := by decide },
  { original := ⟨37103, by norm_num⟩, p := 442879, hp := Block36864.hp442879, r := 252755, t := 93974, hrt := by decide, hc1 := Block36864.hc1442879, hpExp := Block36864.hpExp442879, ht := by decide },
  { original := ⟨37104, by norm_num⟩, p := 442903, hp := Block36864.hp442903, r := 250162, t := 173092, hrt := by decide, hc1 := Block36864.hc1442903, hpExp := Block36864.hpExp442903, ht := by decide },
  { original := ⟨37105, by norm_num⟩, p := 442961, hp := Block36864.hp442961, r := 398, t := 399784, hrt := by decide, hc1 := Block36864.hc1442961, hpExp := Block36864.hpExp442961, ht := by decide },
  { original := ⟨37106, by norm_num⟩, p := 442973, hp := Block36864.hp442973, r := 90724, t := 345071, hrt := by decide, hc1 := Block36864.hc1442973, hpExp := Block36864.hpExp442973, ht := by decide },
  { original := ⟨37107, by norm_num⟩, p := 442979, hp := Block36864.hp442979, r := 323829, t := 401509, hrt := by decide, hc1 := Block36864.hc1442979, hpExp := Block36864.hpExp442979, ht := by decide },
  { original := ⟨37108, by norm_num⟩, p := 442987, hp := Block36864.hp442987, r := 291015, t := 435128, hrt := by decide, hc1 := Block36864.hc1442987, hpExp := Block36864.hpExp442987, ht := by decide },
  { original := ⟨37109, by norm_num⟩, p := 443011, hp := Block36864.hp443011, r := 440046, t := 184241, hrt := by decide, hc1 := Block36864.hc1443011, hpExp := Block36864.hpExp443011, ht := by decide },
  { original := ⟨37110, by norm_num⟩, p := 443017, hp := Block36864.hp443017, r := 123083, t := 98750, hrt := by decide, hc1 := Block36864.hc1443017, hpExp := Block36864.hpExp443017, ht := by decide },
  { original := ⟨37111, by norm_num⟩, p := 443039, hp := Block36864.hp443039, r := 383354, t := 181279, hrt := by decide, hc1 := Block36864.hc1443039, hpExp := Block36864.hpExp443039, ht := by decide },
  { original := ⟨37112, by norm_num⟩, p := 443041, hp := Block36864.hp443041, r := 119929, t := 334391, hrt := by decide, hc1 := Block36864.hc1443041, hpExp := Block36864.hpExp443041, ht := by decide },
  { original := ⟨37113, by norm_num⟩, p := 443057, hp := Block36864.hp443057, r := 328696, t := 374627, hrt := by decide, hc1 := Block36864.hc1443057, hpExp := Block36864.hpExp443057, ht := by decide },
  { original := ⟨37114, by norm_num⟩, p := 443077, hp := Block36864.hp443077, r := 393322, t := 370648, hrt := by decide, hc1 := Block36864.hc1443077, hpExp := Block36864.hpExp443077, ht := by decide },
  { original := ⟨37115, by norm_num⟩, p := 443089, hp := Block36864.hp443089, r := 204689, t := 60731, hrt := by decide, hc1 := Block36864.hc1443089, hpExp := Block36864.hpExp443089, ht := by decide },
  { original := ⟨37116, by norm_num⟩, p := 443117, hp := Block36864.hp443117, r := 301937, t := 325125, hrt := by decide, hc1 := Block36864.hc1443117, hpExp := Block36864.hpExp443117, ht := by decide },
  { original := ⟨37117, by norm_num⟩, p := 443129, hp := Block36864.hp443129, r := 308685, t := 235179, hrt := by decide, hc1 := Block36864.hc1443129, hpExp := Block36864.hpExp443129, ht := by decide },
  { original := ⟨37118, by norm_num⟩, p := 443129, hp := Block36864.hp443129, r := 351416, t := 392148, hrt := by decide, hc1 := Block36864.hc1443129, hpExp := Block36864.hpExp443129, ht := by decide },
  { original := ⟨37119, by norm_num⟩, p := 443129, hp := Block36864.hp443129, r := 386170, t := 258931, hrt := by decide, hc1 := Block36864.hc1443129, hpExp := Block36864.hpExp443129, ht := by decide },
  { original := ⟨37120, by norm_num⟩, p := 443147, hp := Block36864.hp443147, r := 7416, t := 37887, hrt := by decide, hc1 := Block36864.hc1443147, hpExp := Block36864.hpExp443147, ht := by decide },
  { original := ⟨37121, by norm_num⟩, p := 443147, hp := Block36864.hp443147, r := 34312, t := 15165, hrt := by decide, hc1 := Block36864.hc1443147, hpExp := Block36864.hpExp443147, ht := by decide },
  { original := ⟨37122, by norm_num⟩, p := 443147, hp := Block36864.hp443147, r := 164793, t := 390095, hrt := by decide, hc1 := Block36864.hc1443147, hpExp := Block36864.hpExp443147, ht := by decide },
  { original := ⟨37123, by norm_num⟩, p := 443159, hp := Block36864.hp443159, r := 12626, t := 371865, hrt := by decide, hc1 := Block36864.hc1443159, hpExp := Block36864.hpExp443159, ht := by decide },
  { original := ⟨37124, by norm_num⟩, p := 443159, hp := Block36864.hp443159, r := 115906, t := 397146, hrt := by decide, hc1 := Block36864.hc1443159, hpExp := Block36864.hpExp443159, ht := by decide },
  { original := ⟨37125, by norm_num⟩, p := 443159, hp := Block36864.hp443159, r := 387968, t := 117307, hrt := by decide, hc1 := Block36864.hc1443159, hpExp := Block36864.hpExp443159, ht := by decide },
  { original := ⟨37126, by norm_num⟩, p := 443167, hp := Block36864.hp443167, r := 283640, t := 138740, hrt := by decide, hc1 := Block36864.hc1443167, hpExp := Block36864.hpExp443167, ht := by decide },
  { original := ⟨37127, by norm_num⟩, p := 443171, hp := Block36864.hp443171, r := 132817, t := 147827, hrt := by decide, hc1 := Block36864.hc1443171, hpExp := Block36864.hpExp443171, ht := by decide },
  { original := ⟨37128, by norm_num⟩, p := 443203, hp := Block36864.hp443203, r := 7609, t := 325268, hrt := by decide, hc1 := Block36864.hc1443203, hpExp := Block36864.hpExp443203, ht := by decide },
  { original := ⟨37129, by norm_num⟩, p := 443231, hp := Block36864.hp443231, r := 147755, t := 264713, hrt := by decide, hc1 := Block36864.hc1443231, hpExp := Block36864.hpExp443231, ht := by decide },
  { original := ⟨37130, by norm_num⟩, p := 443243, hp := Block36864.hp443243, r := 77564, t := 424604, hrt := by decide, hc1 := Block36864.hc1443243, hpExp := Block36864.hpExp443243, ht := by decide },
  { original := ⟨37131, by norm_num⟩, p := 443249, hp := Block36864.hp443249, r := 397453, t := 414412, hrt := by decide, hc1 := Block36864.hc1443249, hpExp := Block36864.hpExp443249, ht := by decide },
  { original := ⟨37132, by norm_num⟩, p := 443263, hp := Block36864.hp443263, r := 134547, t := 367690, hrt := by decide, hc1 := Block36864.hc1443263, hpExp := Block36864.hpExp443263, ht := by decide },
  { original := ⟨37133, by norm_num⟩, p := 443273, hp := Block36864.hp443273, r := 110228, t := 239588, hrt := by decide, hc1 := Block36864.hc1443273, hpExp := Block36864.hpExp443273, ht := by decide },
  { original := ⟨37134, by norm_num⟩, p := 443291, hp := Block36864.hp443291, r := 210611, t := 153670, hrt := by decide, hc1 := Block36864.hc1443291, hpExp := Block36864.hpExp443291, ht := by decide },
  { original := ⟨37135, by norm_num⟩, p := 443293, hp := Block36864.hp443293, r := 112673, t := 192852, hrt := by decide, hc1 := Block36864.hc1443293, hpExp := Block36864.hpExp443293, ht := by decide },
  { original := ⟨37136, by norm_num⟩, p := 443293, hp := Block36864.hp443293, r := 388108, t := 248289, hrt := by decide, hc1 := Block36864.hc1443293, hpExp := Block36864.hpExp443293, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime36864 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert36864 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert36864_original : CertSeq 36864 cert36864 := by intro i; fin_cases i <;> rfl

theorem cert36864_rawRoot (i : Fin 256) : rawEval (cert36864 i).p (cert36864 i).r = 0 := by
  exact cert_rawRoot (cert36864 i)

@[simp] theorem prime36864_absNorm (i : Fin 256) :
    (prime36864 i).asIdeal.absNorm = (cert36864 i).p := by
  simp [prime36864]

@[simp] theorem prime36864_inertiaDeg (i : Fin 256) :
    (prime36864 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime36864]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert36864_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert36864_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime36864_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime36864_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
