import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block87552
theorem hp1127111 : Nat.Prime 1127111 := by norm_num
theorem hc11127111 : (K28Cubic.c1 : ZMod 1127111) ≠ 0 := by decide
theorem hpExp1127111 : ¬ 1127111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127149 : Nat.Prime 1127149 := by norm_num
theorem hc11127149 : (K28Cubic.c1 : ZMod 1127149) ≠ 0 := by decide
theorem hpExp1127149 : ¬ 1127149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127183 : Nat.Prime 1127183 := by norm_num
theorem hc11127183 : (K28Cubic.c1 : ZMod 1127183) ≠ 0 := by decide
theorem hpExp1127183 : ¬ 1127183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127209 : Nat.Prime 1127209 := by norm_num
theorem hc11127209 : (K28Cubic.c1 : ZMod 1127209) ≠ 0 := by decide
theorem hpExp1127209 : ¬ 1127209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127221 : Nat.Prime 1127221 := by norm_num
theorem hc11127221 : (K28Cubic.c1 : ZMod 1127221) ≠ 0 := by decide
theorem hpExp1127221 : ¬ 1127221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127227 : Nat.Prime 1127227 := by norm_num
theorem hc11127227 : (K28Cubic.c1 : ZMod 1127227) ≠ 0 := by decide
theorem hpExp1127227 : ¬ 1127227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127263 : Nat.Prime 1127263 := by norm_num
theorem hc11127263 : (K28Cubic.c1 : ZMod 1127263) ≠ 0 := by decide
theorem hpExp1127263 : ¬ 1127263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127281 : Nat.Prime 1127281 := by norm_num
theorem hc11127281 : (K28Cubic.c1 : ZMod 1127281) ≠ 0 := by decide
theorem hpExp1127281 : ¬ 1127281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127297 : Nat.Prime 1127297 := by norm_num
theorem hc11127297 : (K28Cubic.c1 : ZMod 1127297) ≠ 0 := by decide
theorem hpExp1127297 : ¬ 1127297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127303 : Nat.Prime 1127303 := by norm_num
theorem hc11127303 : (K28Cubic.c1 : ZMod 1127303) ≠ 0 := by decide
theorem hpExp1127303 : ¬ 1127303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127311 : Nat.Prime 1127311 := by norm_num
theorem hc11127311 : (K28Cubic.c1 : ZMod 1127311) ≠ 0 := by decide
theorem hpExp1127311 : ¬ 1127311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127333 : Nat.Prime 1127333 := by norm_num
theorem hc11127333 : (K28Cubic.c1 : ZMod 1127333) ≠ 0 := by decide
theorem hpExp1127333 : ¬ 1127333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127351 : Nat.Prime 1127351 := by norm_num
theorem hc11127351 : (K28Cubic.c1 : ZMod 1127351) ≠ 0 := by decide
theorem hpExp1127351 : ¬ 1127351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127369 : Nat.Prime 1127369 := by norm_num
theorem hc11127369 : (K28Cubic.c1 : ZMod 1127369) ≠ 0 := by decide
theorem hpExp1127369 : ¬ 1127369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127383 : Nat.Prime 1127383 := by norm_num
theorem hc11127383 : (K28Cubic.c1 : ZMod 1127383) ≠ 0 := by decide
theorem hpExp1127383 : ¬ 1127383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127407 : Nat.Prime 1127407 := by norm_num
theorem hc11127407 : (K28Cubic.c1 : ZMod 1127407) ≠ 0 := by decide
theorem hpExp1127407 : ¬ 1127407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127411 : Nat.Prime 1127411 := by norm_num
theorem hc11127411 : (K28Cubic.c1 : ZMod 1127411) ≠ 0 := by decide
theorem hpExp1127411 : ¬ 1127411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127443 : Nat.Prime 1127443 := by norm_num
theorem hc11127443 : (K28Cubic.c1 : ZMod 1127443) ≠ 0 := by decide
theorem hpExp1127443 : ¬ 1127443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127447 : Nat.Prime 1127447 := by norm_num
theorem hc11127447 : (K28Cubic.c1 : ZMod 1127447) ≠ 0 := by decide
theorem hpExp1127447 : ¬ 1127447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127453 : Nat.Prime 1127453 := by norm_num
theorem hc11127453 : (K28Cubic.c1 : ZMod 1127453) ≠ 0 := by decide
theorem hpExp1127453 : ¬ 1127453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127461 : Nat.Prime 1127461 := by norm_num
theorem hc11127461 : (K28Cubic.c1 : ZMod 1127461) ≠ 0 := by decide
theorem hpExp1127461 : ¬ 1127461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127507 : Nat.Prime 1127507 := by norm_num
theorem hc11127507 : (K28Cubic.c1 : ZMod 1127507) ≠ 0 := by decide
theorem hpExp1127507 : ¬ 1127507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127513 : Nat.Prime 1127513 := by norm_num
theorem hc11127513 : (K28Cubic.c1 : ZMod 1127513) ≠ 0 := by decide
theorem hpExp1127513 : ¬ 1127513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127531 : Nat.Prime 1127531 := by norm_num
theorem hc11127531 : (K28Cubic.c1 : ZMod 1127531) ≠ 0 := by decide
theorem hpExp1127531 : ¬ 1127531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127561 : Nat.Prime 1127561 := by norm_num
theorem hc11127561 : (K28Cubic.c1 : ZMod 1127561) ≠ 0 := by decide
theorem hpExp1127561 : ¬ 1127561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127587 : Nat.Prime 1127587 := by norm_num
theorem hc11127587 : (K28Cubic.c1 : ZMod 1127587) ≠ 0 := by decide
theorem hpExp1127587 : ¬ 1127587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127617 : Nat.Prime 1127617 := by norm_num
theorem hc11127617 : (K28Cubic.c1 : ZMod 1127617) ≠ 0 := by decide
theorem hpExp1127617 : ¬ 1127617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127641 : Nat.Prime 1127641 := by norm_num
theorem hc11127641 : (K28Cubic.c1 : ZMod 1127641) ≠ 0 := by decide
theorem hpExp1127641 : ¬ 1127641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127657 : Nat.Prime 1127657 := by norm_num
theorem hc11127657 : (K28Cubic.c1 : ZMod 1127657) ≠ 0 := by decide
theorem hpExp1127657 : ¬ 1127657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127683 : Nat.Prime 1127683 := by norm_num
theorem hc11127683 : (K28Cubic.c1 : ZMod 1127683) ≠ 0 := by decide
theorem hpExp1127683 : ¬ 1127683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127701 : Nat.Prime 1127701 := by norm_num
theorem hc11127701 : (K28Cubic.c1 : ZMod 1127701) ≠ 0 := by decide
theorem hpExp1127701 : ¬ 1127701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127767 : Nat.Prime 1127767 := by norm_num
theorem hc11127767 : (K28Cubic.c1 : ZMod 1127767) ≠ 0 := by decide
theorem hpExp1127767 : ¬ 1127767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127773 : Nat.Prime 1127773 := by norm_num
theorem hc11127773 : (K28Cubic.c1 : ZMod 1127773) ≠ 0 := by decide
theorem hpExp1127773 : ¬ 1127773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127801 : Nat.Prime 1127801 := by norm_num
theorem hc11127801 : (K28Cubic.c1 : ZMod 1127801) ≠ 0 := by decide
theorem hpExp1127801 : ¬ 1127801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127803 : Nat.Prime 1127803 := by norm_num
theorem hc11127803 : (K28Cubic.c1 : ZMod 1127803) ≠ 0 := by decide
theorem hpExp1127803 : ¬ 1127803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127809 : Nat.Prime 1127809 := by norm_num
theorem hc11127809 : (K28Cubic.c1 : ZMod 1127809) ≠ 0 := by decide
theorem hpExp1127809 : ¬ 1127809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127813 : Nat.Prime 1127813 := by norm_num
theorem hc11127813 : (K28Cubic.c1 : ZMod 1127813) ≠ 0 := by decide
theorem hpExp1127813 : ¬ 1127813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127837 : Nat.Prime 1127837 := by norm_num
theorem hc11127837 : (K28Cubic.c1 : ZMod 1127837) ≠ 0 := by decide
theorem hpExp1127837 : ¬ 1127837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127891 : Nat.Prime 1127891 := by norm_num
theorem hc11127891 : (K28Cubic.c1 : ZMod 1127891) ≠ 0 := by decide
theorem hpExp1127891 : ¬ 1127891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127911 : Nat.Prime 1127911 := by norm_num
theorem hc11127911 : (K28Cubic.c1 : ZMod 1127911) ≠ 0 := by decide
theorem hpExp1127911 : ¬ 1127911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127947 : Nat.Prime 1127947 := by norm_num
theorem hc11127947 : (K28Cubic.c1 : ZMod 1127947) ≠ 0 := by decide
theorem hpExp1127947 : ¬ 1127947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127969 : Nat.Prime 1127969 := by norm_num
theorem hc11127969 : (K28Cubic.c1 : ZMod 1127969) ≠ 0 := by decide
theorem hpExp1127969 : ¬ 1127969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127983 : Nat.Prime 1127983 := by norm_num
theorem hc11127983 : (K28Cubic.c1 : ZMod 1127983) ≠ 0 := by decide
theorem hpExp1127983 : ¬ 1127983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1127993 : Nat.Prime 1127993 := by norm_num
theorem hc11127993 : (K28Cubic.c1 : ZMod 1127993) ≠ 0 := by decide
theorem hpExp1127993 : ¬ 1127993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1127993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128037 : Nat.Prime 1128037 := by norm_num
theorem hc11128037 : (K28Cubic.c1 : ZMod 1128037) ≠ 0 := by decide
theorem hpExp1128037 : ¬ 1128037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128089 : Nat.Prime 1128089 := by norm_num
theorem hc11128089 : (K28Cubic.c1 : ZMod 1128089) ≠ 0 := by decide
theorem hpExp1128089 : ¬ 1128089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128091 : Nat.Prime 1128091 := by norm_num
theorem hc11128091 : (K28Cubic.c1 : ZMod 1128091) ≠ 0 := by decide
theorem hpExp1128091 : ¬ 1128091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128107 : Nat.Prime 1128107 := by norm_num
theorem hc11128107 : (K28Cubic.c1 : ZMod 1128107) ≠ 0 := by decide
theorem hpExp1128107 : ¬ 1128107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128109 : Nat.Prime 1128109 := by norm_num
theorem hc11128109 : (K28Cubic.c1 : ZMod 1128109) ≠ 0 := by decide
theorem hpExp1128109 : ¬ 1128109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128151 : Nat.Prime 1128151 := by norm_num
theorem hc11128151 : (K28Cubic.c1 : ZMod 1128151) ≠ 0 := by decide
theorem hpExp1128151 : ¬ 1128151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128161 : Nat.Prime 1128161 := by norm_num
theorem hc11128161 : (K28Cubic.c1 : ZMod 1128161) ≠ 0 := by decide
theorem hpExp1128161 : ¬ 1128161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128181 : Nat.Prime 1128181 := by norm_num
theorem hc11128181 : (K28Cubic.c1 : ZMod 1128181) ≠ 0 := by decide
theorem hpExp1128181 : ¬ 1128181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128233 : Nat.Prime 1128233 := by norm_num
theorem hc11128233 : (K28Cubic.c1 : ZMod 1128233) ≠ 0 := by decide
theorem hpExp1128233 : ¬ 1128233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128247 : Nat.Prime 1128247 := by norm_num
theorem hc11128247 : (K28Cubic.c1 : ZMod 1128247) ≠ 0 := by decide
theorem hpExp1128247 : ¬ 1128247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128251 : Nat.Prime 1128251 := by norm_num
theorem hc11128251 : (K28Cubic.c1 : ZMod 1128251) ≠ 0 := by decide
theorem hpExp1128251 : ¬ 1128251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128287 : Nat.Prime 1128287 := by norm_num
theorem hc11128287 : (K28Cubic.c1 : ZMod 1128287) ≠ 0 := by decide
theorem hpExp1128287 : ¬ 1128287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128289 : Nat.Prime 1128289 := by norm_num
theorem hc11128289 : (K28Cubic.c1 : ZMod 1128289) ≠ 0 := by decide
theorem hpExp1128289 : ¬ 1128289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128293 : Nat.Prime 1128293 := by norm_num
theorem hc11128293 : (K28Cubic.c1 : ZMod 1128293) ≠ 0 := by decide
theorem hpExp1128293 : ¬ 1128293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128313 : Nat.Prime 1128313 := by norm_num
theorem hc11128313 : (K28Cubic.c1 : ZMod 1128313) ≠ 0 := by decide
theorem hpExp1128313 : ¬ 1128313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128349 : Nat.Prime 1128349 := by norm_num
theorem hc11128349 : (K28Cubic.c1 : ZMod 1128349) ≠ 0 := by decide
theorem hpExp1128349 : ¬ 1128349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128371 : Nat.Prime 1128371 := by norm_num
theorem hc11128371 : (K28Cubic.c1 : ZMod 1128371) ≠ 0 := by decide
theorem hpExp1128371 : ¬ 1128371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128383 : Nat.Prime 1128383 := by norm_num
theorem hc11128383 : (K28Cubic.c1 : ZMod 1128383) ≠ 0 := by decide
theorem hpExp1128383 : ¬ 1128383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128397 : Nat.Prime 1128397 := by norm_num
theorem hc11128397 : (K28Cubic.c1 : ZMod 1128397) ≠ 0 := by decide
theorem hpExp1128397 : ¬ 1128397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128427 : Nat.Prime 1128427 := by norm_num
theorem hc11128427 : (K28Cubic.c1 : ZMod 1128427) ≠ 0 := by decide
theorem hpExp1128427 : ¬ 1128427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128451 : Nat.Prime 1128451 := by norm_num
theorem hc11128451 : (K28Cubic.c1 : ZMod 1128451) ≠ 0 := by decide
theorem hpExp1128451 : ¬ 1128451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128497 : Nat.Prime 1128497 := by norm_num
theorem hc11128497 : (K28Cubic.c1 : ZMod 1128497) ≠ 0 := by decide
theorem hpExp1128497 : ¬ 1128497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128499 : Nat.Prime 1128499 := by norm_num
theorem hc11128499 : (K28Cubic.c1 : ZMod 1128499) ≠ 0 := by decide
theorem hpExp1128499 : ¬ 1128499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128503 : Nat.Prime 1128503 := by norm_num
theorem hc11128503 : (K28Cubic.c1 : ZMod 1128503) ≠ 0 := by decide
theorem hpExp1128503 : ¬ 1128503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128509 : Nat.Prime 1128509 := by norm_num
theorem hc11128509 : (K28Cubic.c1 : ZMod 1128509) ≠ 0 := by decide
theorem hpExp1128509 : ¬ 1128509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128527 : Nat.Prime 1128527 := by norm_num
theorem hc11128527 : (K28Cubic.c1 : ZMod 1128527) ≠ 0 := by decide
theorem hpExp1128527 : ¬ 1128527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128539 : Nat.Prime 1128539 := by norm_num
theorem hc11128539 : (K28Cubic.c1 : ZMod 1128539) ≠ 0 := by decide
theorem hpExp1128539 : ¬ 1128539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128553 : Nat.Prime 1128553 := by norm_num
theorem hc11128553 : (K28Cubic.c1 : ZMod 1128553) ≠ 0 := by decide
theorem hpExp1128553 : ¬ 1128553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128557 : Nat.Prime 1128557 := by norm_num
theorem hc11128557 : (K28Cubic.c1 : ZMod 1128557) ≠ 0 := by decide
theorem hpExp1128557 : ¬ 1128557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128599 : Nat.Prime 1128599 := by norm_num
theorem hc11128599 : (K28Cubic.c1 : ZMod 1128599) ≠ 0 := by decide
theorem hpExp1128599 : ¬ 1128599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128601 : Nat.Prime 1128601 := by norm_num
theorem hc11128601 : (K28Cubic.c1 : ZMod 1128601) ≠ 0 := by decide
theorem hpExp1128601 : ¬ 1128601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128623 : Nat.Prime 1128623 := by norm_num
theorem hc11128623 : (K28Cubic.c1 : ZMod 1128623) ≠ 0 := by decide
theorem hpExp1128623 : ¬ 1128623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128641 : Nat.Prime 1128641 := by norm_num
theorem hc11128641 : (K28Cubic.c1 : ZMod 1128641) ≠ 0 := by decide
theorem hpExp1128641 : ¬ 1128641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128691 : Nat.Prime 1128691 := by norm_num
theorem hc11128691 : (K28Cubic.c1 : ZMod 1128691) ≠ 0 := by decide
theorem hpExp1128691 : ¬ 1128691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128703 : Nat.Prime 1128703 := by norm_num
theorem hc11128703 : (K28Cubic.c1 : ZMod 1128703) ≠ 0 := by decide
theorem hpExp1128703 : ¬ 1128703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128727 : Nat.Prime 1128727 := by norm_num
theorem hc11128727 : (K28Cubic.c1 : ZMod 1128727) ≠ 0 := by decide
theorem hpExp1128727 : ¬ 1128727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128731 : Nat.Prime 1128731 := by norm_num
theorem hc11128731 : (K28Cubic.c1 : ZMod 1128731) ≠ 0 := by decide
theorem hpExp1128731 : ¬ 1128731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128769 : Nat.Prime 1128769 := by norm_num
theorem hc11128769 : (K28Cubic.c1 : ZMod 1128769) ≠ 0 := by decide
theorem hpExp1128769 : ¬ 1128769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128773 : Nat.Prime 1128773 := by norm_num
theorem hc11128773 : (K28Cubic.c1 : ZMod 1128773) ≠ 0 := by decide
theorem hpExp1128773 : ¬ 1128773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128779 : Nat.Prime 1128779 := by norm_num
theorem hc11128779 : (K28Cubic.c1 : ZMod 1128779) ≠ 0 := by decide
theorem hpExp1128779 : ¬ 1128779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128781 : Nat.Prime 1128781 := by norm_num
theorem hc11128781 : (K28Cubic.c1 : ZMod 1128781) ≠ 0 := by decide
theorem hpExp1128781 : ¬ 1128781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128823 : Nat.Prime 1128823 := by norm_num
theorem hc11128823 : (K28Cubic.c1 : ZMod 1128823) ≠ 0 := by decide
theorem hpExp1128823 : ¬ 1128823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128889 : Nat.Prime 1128889 := by norm_num
theorem hc11128889 : (K28Cubic.c1 : ZMod 1128889) ≠ 0 := by decide
theorem hpExp1128889 : ¬ 1128889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128901 : Nat.Prime 1128901 := by norm_num
theorem hc11128901 : (K28Cubic.c1 : ZMod 1128901) ≠ 0 := by decide
theorem hpExp1128901 : ¬ 1128901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128917 : Nat.Prime 1128917 := by norm_num
theorem hc11128917 : (K28Cubic.c1 : ZMod 1128917) ≠ 0 := by decide
theorem hpExp1128917 : ¬ 1128917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128931 : Nat.Prime 1128931 := by norm_num
theorem hc11128931 : (K28Cubic.c1 : ZMod 1128931) ≠ 0 := by decide
theorem hpExp1128931 : ¬ 1128931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128937 : Nat.Prime 1128937 := by norm_num
theorem hc11128937 : (K28Cubic.c1 : ZMod 1128937) ≠ 0 := by decide
theorem hpExp1128937 : ¬ 1128937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128947 : Nat.Prime 1128947 := by norm_num
theorem hc11128947 : (K28Cubic.c1 : ZMod 1128947) ≠ 0 := by decide
theorem hpExp1128947 : ¬ 1128947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128949 : Nat.Prime 1128949 := by norm_num
theorem hc11128949 : (K28Cubic.c1 : ZMod 1128949) ≠ 0 := by decide
theorem hpExp1128949 : ¬ 1128949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1128977 : Nat.Prime 1128977 := by norm_num
theorem hc11128977 : (K28Cubic.c1 : ZMod 1128977) ≠ 0 := by decide
theorem hpExp1128977 : ¬ 1128977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1128977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129013 : Nat.Prime 1129013 := by norm_num
theorem hc11129013 : (K28Cubic.c1 : ZMod 1129013) ≠ 0 := by decide
theorem hpExp1129013 : ¬ 1129013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129019 : Nat.Prime 1129019 := by norm_num
theorem hc11129019 : (K28Cubic.c1 : ZMod 1129019) ≠ 0 := by decide
theorem hpExp1129019 : ¬ 1129019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129033 : Nat.Prime 1129033 := by norm_num
theorem hc11129033 : (K28Cubic.c1 : ZMod 1129033) ≠ 0 := by decide
theorem hpExp1129033 : ¬ 1129033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129043 : Nat.Prime 1129043 := by norm_num
theorem hc11129043 : (K28Cubic.c1 : ZMod 1129043) ≠ 0 := by decide
theorem hpExp1129043 : ¬ 1129043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129103 : Nat.Prime 1129103 := by norm_num
theorem hc11129103 : (K28Cubic.c1 : ZMod 1129103) ≠ 0 := by decide
theorem hpExp1129103 : ¬ 1129103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129109 : Nat.Prime 1129109 := by norm_num
theorem hc11129109 : (K28Cubic.c1 : ZMod 1129109) ≠ 0 := by decide
theorem hpExp1129109 : ¬ 1129109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129133 : Nat.Prime 1129133 := by norm_num
theorem hc11129133 : (K28Cubic.c1 : ZMod 1129133) ≠ 0 := by decide
theorem hpExp1129133 : ¬ 1129133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129187 : Nat.Prime 1129187 := by norm_num
theorem hc11129187 : (K28Cubic.c1 : ZMod 1129187) ≠ 0 := by decide
theorem hpExp1129187 : ¬ 1129187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129211 : Nat.Prime 1129211 := by norm_num
theorem hc11129211 : (K28Cubic.c1 : ZMod 1129211) ≠ 0 := by decide
theorem hpExp1129211 : ¬ 1129211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129213 : Nat.Prime 1129213 := by norm_num
theorem hc11129213 : (K28Cubic.c1 : ZMod 1129213) ≠ 0 := by decide
theorem hpExp1129213 : ¬ 1129213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129229 : Nat.Prime 1129229 := by norm_num
theorem hc11129229 : (K28Cubic.c1 : ZMod 1129229) ≠ 0 := by decide
theorem hpExp1129229 : ¬ 1129229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129253 : Nat.Prime 1129253 := by norm_num
theorem hc11129253 : (K28Cubic.c1 : ZMod 1129253) ≠ 0 := by decide
theorem hpExp1129253 : ¬ 1129253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129283 : Nat.Prime 1129283 := by norm_num
theorem hc11129283 : (K28Cubic.c1 : ZMod 1129283) ≠ 0 := by decide
theorem hpExp1129283 : ¬ 1129283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129307 : Nat.Prime 1129307 := by norm_num
theorem hc11129307 : (K28Cubic.c1 : ZMod 1129307) ≠ 0 := by decide
theorem hpExp1129307 : ¬ 1129307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129313 : Nat.Prime 1129313 := by norm_num
theorem hc11129313 : (K28Cubic.c1 : ZMod 1129313) ≠ 0 := by decide
theorem hpExp1129313 : ¬ 1129313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129343 : Nat.Prime 1129343 := by norm_num
theorem hc11129343 : (K28Cubic.c1 : ZMod 1129343) ≠ 0 := by decide
theorem hpExp1129343 : ¬ 1129343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129367 : Nat.Prime 1129367 := by norm_num
theorem hc11129367 : (K28Cubic.c1 : ZMod 1129367) ≠ 0 := by decide
theorem hpExp1129367 : ¬ 1129367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129391 : Nat.Prime 1129391 := by norm_num
theorem hc11129391 : (K28Cubic.c1 : ZMod 1129391) ≠ 0 := by decide
theorem hpExp1129391 : ¬ 1129391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129409 : Nat.Prime 1129409 := by norm_num
theorem hc11129409 : (K28Cubic.c1 : ZMod 1129409) ≠ 0 := by decide
theorem hpExp1129409 : ¬ 1129409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129439 : Nat.Prime 1129439 := by norm_num
theorem hc11129439 : (K28Cubic.c1 : ZMod 1129439) ≠ 0 := by decide
theorem hpExp1129439 : ¬ 1129439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129441 : Nat.Prime 1129441 := by norm_num
theorem hc11129441 : (K28Cubic.c1 : ZMod 1129441) ≠ 0 := by decide
theorem hpExp1129441 : ¬ 1129441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129459 : Nat.Prime 1129459 := by norm_num
theorem hc11129459 : (K28Cubic.c1 : ZMod 1129459) ≠ 0 := by decide
theorem hpExp1129459 : ¬ 1129459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129487 : Nat.Prime 1129487 := by norm_num
theorem hc11129487 : (K28Cubic.c1 : ZMod 1129487) ≠ 0 := by decide
theorem hpExp1129487 : ¬ 1129487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129489 : Nat.Prime 1129489 := by norm_num
theorem hc11129489 : (K28Cubic.c1 : ZMod 1129489) ≠ 0 := by decide
theorem hpExp1129489 : ¬ 1129489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129501 : Nat.Prime 1129501 := by norm_num
theorem hc11129501 : (K28Cubic.c1 : ZMod 1129501) ≠ 0 := by decide
theorem hpExp1129501 : ¬ 1129501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129511 : Nat.Prime 1129511 := by norm_num
theorem hc11129511 : (K28Cubic.c1 : ZMod 1129511) ≠ 0 := by decide
theorem hpExp1129511 : ¬ 1129511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129559 : Nat.Prime 1129559 := by norm_num
theorem hc11129559 : (K28Cubic.c1 : ZMod 1129559) ≠ 0 := by decide
theorem hpExp1129559 : ¬ 1129559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129571 : Nat.Prime 1129571 := by norm_num
theorem hc11129571 : (K28Cubic.c1 : ZMod 1129571) ≠ 0 := by decide
theorem hpExp1129571 : ¬ 1129571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129577 : Nat.Prime 1129577 := by norm_num
theorem hc11129577 : (K28Cubic.c1 : ZMod 1129577) ≠ 0 := by decide
theorem hpExp1129577 : ¬ 1129577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129603 : Nat.Prime 1129603 := by norm_num
theorem hc11129603 : (K28Cubic.c1 : ZMod 1129603) ≠ 0 := by decide
theorem hpExp1129603 : ¬ 1129603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129619 : Nat.Prime 1129619 := by norm_num
theorem hc11129619 : (K28Cubic.c1 : ZMod 1129619) ≠ 0 := by decide
theorem hpExp1129619 : ¬ 1129619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129643 : Nat.Prime 1129643 := by norm_num
theorem hc11129643 : (K28Cubic.c1 : ZMod 1129643) ≠ 0 := by decide
theorem hpExp1129643 : ¬ 1129643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129663 : Nat.Prime 1129663 := by norm_num
theorem hc11129663 : (K28Cubic.c1 : ZMod 1129663) ≠ 0 := by decide
theorem hpExp1129663 : ¬ 1129663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129699 : Nat.Prime 1129699 := by norm_num
theorem hc11129699 : (K28Cubic.c1 : ZMod 1129699) ≠ 0 := by decide
theorem hpExp1129699 : ¬ 1129699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129717 : Nat.Prime 1129717 := by norm_num
theorem hc11129717 : (K28Cubic.c1 : ZMod 1129717) ≠ 0 := by decide
theorem hpExp1129717 : ¬ 1129717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129729 : Nat.Prime 1129729 := by norm_num
theorem hc11129729 : (K28Cubic.c1 : ZMod 1129729) ≠ 0 := by decide
theorem hpExp1129729 : ¬ 1129729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129741 : Nat.Prime 1129741 := by norm_num
theorem hc11129741 : (K28Cubic.c1 : ZMod 1129741) ≠ 0 := by decide
theorem hpExp1129741 : ¬ 1129741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129757 : Nat.Prime 1129757 := by norm_num
theorem hc11129757 : (K28Cubic.c1 : ZMod 1129757) ≠ 0 := by decide
theorem hpExp1129757 : ¬ 1129757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129787 : Nat.Prime 1129787 := by norm_num
theorem hc11129787 : (K28Cubic.c1 : ZMod 1129787) ≠ 0 := by decide
theorem hpExp1129787 : ¬ 1129787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129819 : Nat.Prime 1129819 := by norm_num
theorem hc11129819 : (K28Cubic.c1 : ZMod 1129819) ≠ 0 := by decide
theorem hpExp1129819 : ¬ 1129819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129831 : Nat.Prime 1129831 := by norm_num
theorem hc11129831 : (K28Cubic.c1 : ZMod 1129831) ≠ 0 := by decide
theorem hpExp1129831 : ¬ 1129831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129841 : Nat.Prime 1129841 := by norm_num
theorem hc11129841 : (K28Cubic.c1 : ZMod 1129841) ≠ 0 := by decide
theorem hpExp1129841 : ¬ 1129841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129847 : Nat.Prime 1129847 := by norm_num
theorem hc11129847 : (K28Cubic.c1 : ZMod 1129847) ≠ 0 := by decide
theorem hpExp1129847 : ¬ 1129847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129853 : Nat.Prime 1129853 := by norm_num
theorem hc11129853 : (K28Cubic.c1 : ZMod 1129853) ≠ 0 := by decide
theorem hpExp1129853 : ¬ 1129853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129859 : Nat.Prime 1129859 := by norm_num
theorem hc11129859 : (K28Cubic.c1 : ZMod 1129859) ≠ 0 := by decide
theorem hpExp1129859 : ¬ 1129859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129861 : Nat.Prime 1129861 := by norm_num
theorem hc11129861 : (K28Cubic.c1 : ZMod 1129861) ≠ 0 := by decide
theorem hpExp1129861 : ¬ 1129861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129889 : Nat.Prime 1129889 := by norm_num
theorem hc11129889 : (K28Cubic.c1 : ZMod 1129889) ≠ 0 := by decide
theorem hpExp1129889 : ¬ 1129889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129897 : Nat.Prime 1129897 := by norm_num
theorem hc11129897 : (K28Cubic.c1 : ZMod 1129897) ≠ 0 := by decide
theorem hpExp1129897 : ¬ 1129897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129957 : Nat.Prime 1129957 := by norm_num
theorem hc11129957 : (K28Cubic.c1 : ZMod 1129957) ≠ 0 := by decide
theorem hpExp1129957 : ¬ 1129957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129963 : Nat.Prime 1129963 := by norm_num
theorem hc11129963 : (K28Cubic.c1 : ZMod 1129963) ≠ 0 := by decide
theorem hpExp1129963 : ¬ 1129963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1129991 : Nat.Prime 1129991 := by norm_num
theorem hc11129991 : (K28Cubic.c1 : ZMod 1129991) ≠ 0 := by decide
theorem hpExp1129991 : ¬ 1129991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130023 : Nat.Prime 1130023 := by norm_num
theorem hc11130023 : (K28Cubic.c1 : ZMod 1130023) ≠ 0 := by decide
theorem hpExp1130023 : ¬ 1130023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130039 : Nat.Prime 1130039 := by norm_num
theorem hc11130039 : (K28Cubic.c1 : ZMod 1130039) ≠ 0 := by decide
theorem hpExp1130039 : ¬ 1130039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130047 : Nat.Prime 1130047 := by norm_num
theorem hc11130047 : (K28Cubic.c1 : ZMod 1130047) ≠ 0 := by decide
theorem hpExp1130047 : ¬ 1130047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130053 : Nat.Prime 1130053 := by norm_num
theorem hc11130053 : (K28Cubic.c1 : ZMod 1130053) ≠ 0 := by decide
theorem hpExp1130053 : ¬ 1130053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130081 : Nat.Prime 1130081 := by norm_num
theorem hc11130081 : (K28Cubic.c1 : ZMod 1130081) ≠ 0 := by decide
theorem hpExp1130081 : ¬ 1130081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130099 : Nat.Prime 1130099 := by norm_num
theorem hc11130099 : (K28Cubic.c1 : ZMod 1130099) ≠ 0 := by decide
theorem hpExp1130099 : ¬ 1130099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130117 : Nat.Prime 1130117 := by norm_num
theorem hc11130117 : (K28Cubic.c1 : ZMod 1130117) ≠ 0 := by decide
theorem hpExp1130117 : ¬ 1130117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130131 : Nat.Prime 1130131 := by norm_num
theorem hc11130131 : (K28Cubic.c1 : ZMod 1130131) ≠ 0 := by decide
theorem hpExp1130131 : ¬ 1130131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130251 : Nat.Prime 1130251 := by norm_num
theorem hc11130251 : (K28Cubic.c1 : ZMod 1130251) ≠ 0 := by decide
theorem hpExp1130251 : ¬ 1130251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130267 : Nat.Prime 1130267 := by norm_num
theorem hc11130267 : (K28Cubic.c1 : ZMod 1130267) ≠ 0 := by decide
theorem hpExp1130267 : ¬ 1130267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130281 : Nat.Prime 1130281 := by norm_num
theorem hc11130281 : (K28Cubic.c1 : ZMod 1130281) ≠ 0 := by decide
theorem hpExp1130281 : ¬ 1130281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130293 : Nat.Prime 1130293 := by norm_num
theorem hc11130293 : (K28Cubic.c1 : ZMod 1130293) ≠ 0 := by decide
theorem hpExp1130293 : ¬ 1130293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130317 : Nat.Prime 1130317 := by norm_num
theorem hc11130317 : (K28Cubic.c1 : ZMod 1130317) ≠ 0 := by decide
theorem hpExp1130317 : ¬ 1130317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130321 : Nat.Prime 1130321 := by norm_num
theorem hc11130321 : (K28Cubic.c1 : ZMod 1130321) ≠ 0 := by decide
theorem hpExp1130321 : ¬ 1130321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130407 : Nat.Prime 1130407 := by norm_num
theorem hc11130407 : (K28Cubic.c1 : ZMod 1130407) ≠ 0 := by decide
theorem hpExp1130407 : ¬ 1130407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130413 : Nat.Prime 1130413 := by norm_num
theorem hc11130413 : (K28Cubic.c1 : ZMod 1130413) ≠ 0 := by decide
theorem hpExp1130413 : ¬ 1130413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130417 : Nat.Prime 1130417 := by norm_num
theorem hc11130417 : (K28Cubic.c1 : ZMod 1130417) ≠ 0 := by decide
theorem hpExp1130417 : ¬ 1130417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130431 : Nat.Prime 1130431 := by norm_num
theorem hc11130431 : (K28Cubic.c1 : ZMod 1130431) ≠ 0 := by decide
theorem hpExp1130431 : ¬ 1130431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130497 : Nat.Prime 1130497 := by norm_num
theorem hc11130497 : (K28Cubic.c1 : ZMod 1130497) ≠ 0 := by decide
theorem hpExp1130497 : ¬ 1130497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130501 : Nat.Prime 1130501 := by norm_num
theorem hc11130501 : (K28Cubic.c1 : ZMod 1130501) ≠ 0 := by decide
theorem hpExp1130501 : ¬ 1130501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1130561 : Nat.Prime 1130561 := by norm_num
theorem hc11130561 : (K28Cubic.c1 : ZMod 1130561) ≠ 0 := by decide
theorem hpExp1130561 : ¬ 1130561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1130561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block87552

/-- Raw-root certificates 87552 through 87807; original columns are stored explicitly. -/
def cert87552 : Fin 256 → RootCert := ![
  { original := ⟨87569, by norm_num⟩, p := 1127111, hp := Block87552.hp1127111, r := 177032, t := 162474, hrt := by decide, hc1 := Block87552.hc11127111, hpExp := Block87552.hpExp1127111, ht := by decide },
  { original := ⟨87570, by norm_num⟩, p := 1127149, hp := Block87552.hp1127149, r := 1025554, t := 511120, hrt := by decide, hc1 := Block87552.hc11127149, hpExp := Block87552.hpExp1127149, ht := by decide },
  { original := ⟨87571, by norm_num⟩, p := 1127183, hp := Block87552.hp1127183, r := 559744, t := 1028257, hrt := by decide, hc1 := Block87552.hc11127183, hpExp := Block87552.hpExp1127183, ht := by decide },
  { original := ⟨87572, by norm_num⟩, p := 1127183, hp := Block87552.hp1127183, r := 756945, t := 451489, hrt := by decide, hc1 := Block87552.hc11127183, hpExp := Block87552.hpExp1127183, ht := by decide },
  { original := ⟨87573, by norm_num⟩, p := 1127183, hp := Block87552.hp1127183, r := 929458, t := 774620, hrt := by decide, hc1 := Block87552.hc11127183, hpExp := Block87552.hpExp1127183, ht := by decide },
  { original := ⟨87574, by norm_num⟩, p := 1127209, hp := Block87552.hp1127209, r := 674863, t := 232280, hrt := by decide, hc1 := Block87552.hc11127209, hpExp := Block87552.hpExp1127209, ht := by decide },
  { original := ⟨87575, by norm_num⟩, p := 1127221, hp := Block87552.hp1127221, r := 968959, t := 678780, hrt := by decide, hc1 := Block87552.hc11127221, hpExp := Block87552.hpExp1127221, ht := by decide },
  { original := ⟨87576, by norm_num⟩, p := 1127227, hp := Block87552.hp1127227, r := 881891, t := 458355, hrt := by decide, hc1 := Block87552.hc11127227, hpExp := Block87552.hpExp1127227, ht := by decide },
  { original := ⟨87577, by norm_num⟩, p := 1127263, hp := Block87552.hp1127263, r := 450720, t := 124651, hrt := by decide, hc1 := Block87552.hc11127263, hpExp := Block87552.hpExp1127263, ht := by decide },
  { original := ⟨87578, by norm_num⟩, p := 1127281, hp := Block87552.hp1127281, r := 123161, t := 130304, hrt := by decide, hc1 := Block87552.hc11127281, hpExp := Block87552.hpExp1127281, ht := by decide },
  { original := ⟨87579, by norm_num⟩, p := 1127297, hp := Block87552.hp1127297, r := 60134, t := 1039309, hrt := by decide, hc1 := Block87552.hc11127297, hpExp := Block87552.hpExp1127297, ht := by decide },
  { original := ⟨87580, by norm_num⟩, p := 1127297, hp := Block87552.hp1127297, r := 971775, t := 705086, hrt := by decide, hc1 := Block87552.hc11127297, hpExp := Block87552.hpExp1127297, ht := by decide },
  { original := ⟨87581, by norm_num⟩, p := 1127297, hp := Block87552.hp1127297, r := 1043086, t := 510199, hrt := by decide, hc1 := Block87552.hc11127297, hpExp := Block87552.hpExp1127297, ht := by decide },
  { original := ⟨87582, by norm_num⟩, p := 1127303, hp := Block87552.hp1127303, r := 119660, t := 386714, hrt := by decide, hc1 := Block87552.hc11127303, hpExp := Block87552.hpExp1127303, ht := by decide },
  { original := ⟨87583, by norm_num⟩, p := 1127311, hp := Block87552.hp1127311, r := 1039894, t := 409703, hrt := by decide, hc1 := Block87552.hc11127311, hpExp := Block87552.hpExp1127311, ht := by decide },
  { original := ⟨87584, by norm_num⟩, p := 1127333, hp := Block87552.hp1127333, r := 498510, t := 1116569, hrt := by decide, hc1 := Block87552.hc11127333, hpExp := Block87552.hpExp1127333, ht := by decide },
  { original := ⟨87585, by norm_num⟩, p := 1127351, hp := Block87552.hp1127351, r := 920235, t := 831428, hrt := by decide, hc1 := Block87552.hc11127351, hpExp := Block87552.hpExp1127351, ht := by decide },
  { original := ⟨87586, by norm_num⟩, p := 1127369, hp := Block87552.hp1127369, r := 857508, t := 903023, hrt := by decide, hc1 := Block87552.hc11127369, hpExp := Block87552.hpExp1127369, ht := by decide },
  { original := ⟨87587, by norm_num⟩, p := 1127383, hp := Block87552.hp1127383, r := 1100062, t := 808095, hrt := by decide, hc1 := Block87552.hc11127383, hpExp := Block87552.hpExp1127383, ht := by decide },
  { original := ⟨87588, by norm_num⟩, p := 1127407, hp := Block87552.hp1127407, r := 281305, t := 1036903, hrt := by decide, hc1 := Block87552.hc11127407, hpExp := Block87552.hpExp1127407, ht := by decide },
  { original := ⟨87589, by norm_num⟩, p := 1127407, hp := Block87552.hp1127407, r := 483085, t := 607736, hrt := by decide, hc1 := Block87552.hc11127407, hpExp := Block87552.hpExp1127407, ht := by decide },
  { original := ⟨87590, by norm_num⟩, p := 1127407, hp := Block87552.hp1127407, r := 505975, t := 610175, hrt := by decide, hc1 := Block87552.hc11127407, hpExp := Block87552.hpExp1127407, ht := by decide },
  { original := ⟨87591, by norm_num⟩, p := 1127411, hp := Block87552.hp1127411, r := 654744, t := 821034, hrt := by decide, hc1 := Block87552.hc11127411, hpExp := Block87552.hpExp1127411, ht := by decide },
  { original := ⟨87592, by norm_num⟩, p := 1127411, hp := Block87552.hp1127411, r := 882738, t := 1088779, hrt := by decide, hc1 := Block87552.hc11127411, hpExp := Block87552.hpExp1127411, ht := by decide },
  { original := ⟨87593, by norm_num⟩, p := 1127411, hp := Block87552.hp1127411, r := 938484, t := 345009, hrt := by decide, hc1 := Block87552.hc11127411, hpExp := Block87552.hpExp1127411, ht := by decide },
  { original := ⟨87594, by norm_num⟩, p := 1127443, hp := Block87552.hp1127443, r := 376648, t := 1126854, hrt := by decide, hc1 := Block87552.hc11127443, hpExp := Block87552.hpExp1127443, ht := by decide },
  { original := ⟨87595, by norm_num⟩, p := 1127443, hp := Block87552.hp1127443, r := 688710, t := 244942, hrt := by decide, hc1 := Block87552.hc11127443, hpExp := Block87552.hpExp1127443, ht := by decide },
  { original := ⟨87596, by norm_num⟩, p := 1127443, hp := Block87552.hp1127443, r := 1086357, t := 883090, hrt := by decide, hc1 := Block87552.hc11127443, hpExp := Block87552.hpExp1127443, ht := by decide },
  { original := ⟨87597, by norm_num⟩, p := 1127447, hp := Block87552.hp1127447, r := 19368, t := 376045, hrt := by decide, hc1 := Block87552.hc11127447, hpExp := Block87552.hpExp1127447, ht := by decide },
  { original := ⟨87598, by norm_num⟩, p := 1127453, hp := Block87552.hp1127453, r := 193593, t := 782709, hrt := by decide, hc1 := Block87552.hc11127453, hpExp := Block87552.hpExp1127453, ht := by decide },
  { original := ⟨87599, by norm_num⟩, p := 1127461, hp := Block87552.hp1127461, r := 517976, t := 953017, hrt := by decide, hc1 := Block87552.hc11127461, hpExp := Block87552.hpExp1127461, ht := by decide },
  { original := ⟨87600, by norm_num⟩, p := 1127507, hp := Block87552.hp1127507, r := 534506, t := 1111397, hrt := by decide, hc1 := Block87552.hc11127507, hpExp := Block87552.hpExp1127507, ht := by decide },
  { original := ⟨87601, by norm_num⟩, p := 1127513, hp := Block87552.hp1127513, r := 392019, t := 383193, hrt := by decide, hc1 := Block87552.hc11127513, hpExp := Block87552.hpExp1127513, ht := by decide },
  { original := ⟨87602, by norm_num⟩, p := 1127531, hp := Block87552.hp1127531, r := 237043, t := 1027021, hrt := by decide, hc1 := Block87552.hc11127531, hpExp := Block87552.hpExp1127531, ht := by decide },
  { original := ⟨87603, by norm_num⟩, p := 1127531, hp := Block87552.hp1127531, r := 949988, t := 615667, hrt := by decide, hc1 := Block87552.hc11127531, hpExp := Block87552.hpExp1127531, ht := by decide },
  { original := ⟨87604, by norm_num⟩, p := 1127531, hp := Block87552.hp1127531, r := 965182, t := 612374, hrt := by decide, hc1 := Block87552.hc11127531, hpExp := Block87552.hpExp1127531, ht := by decide },
  { original := ⟨87605, by norm_num⟩, p := 1127561, hp := Block87552.hp1127561, r := 504465, t := 673933, hrt := by decide, hc1 := Block87552.hc11127561, hpExp := Block87552.hpExp1127561, ht := by decide },
  { original := ⟨87606, by norm_num⟩, p := 1127587, hp := Block87552.hp1127587, r := 853162, t := 159979, hrt := by decide, hc1 := Block87552.hc11127587, hpExp := Block87552.hpExp1127587, ht := by decide },
  { original := ⟨87607, by norm_num⟩, p := 1127617, hp := Block87552.hp1127617, r := 111382, t := 426804, hrt := by decide, hc1 := Block87552.hc11127617, hpExp := Block87552.hpExp1127617, ht := by decide },
  { original := ⟨87608, by norm_num⟩, p := 1127617, hp := Block87552.hp1127617, r := 199289, t := 906149, hrt := by decide, hc1 := Block87552.hc11127617, hpExp := Block87552.hpExp1127617, ht := by decide },
  { original := ⟨87609, by norm_num⟩, p := 1127617, hp := Block87552.hp1127617, r := 983173, t := 922281, hrt := by decide, hc1 := Block87552.hc11127617, hpExp := Block87552.hpExp1127617, ht := by decide },
  { original := ⟨87610, by norm_num⟩, p := 1127641, hp := Block87552.hp1127641, r := 1120829, t := 378301, hrt := by decide, hc1 := Block87552.hc11127641, hpExp := Block87552.hpExp1127641, ht := by decide },
  { original := ⟨87611, by norm_num⟩, p := 1127657, hp := Block87552.hp1127657, r := 419658, t := 228009, hrt := by decide, hc1 := Block87552.hc11127657, hpExp := Block87552.hpExp1127657, ht := by decide },
  { original := ⟨87612, by norm_num⟩, p := 1127683, hp := Block87552.hp1127683, r := 278405, t := 881114, hrt := by decide, hc1 := Block87552.hc11127683, hpExp := Block87552.hpExp1127683, ht := by decide },
  { original := ⟨87613, by norm_num⟩, p := 1127683, hp := Block87552.hp1127683, r := 777645, t := 228232, hrt := by decide, hc1 := Block87552.hc11127683, hpExp := Block87552.hpExp1127683, ht := by decide },
  { original := ⟨87614, by norm_num⟩, p := 1127683, hp := Block87552.hp1127683, r := 1108707, t := 18337, hrt := by decide, hc1 := Block87552.hc11127683, hpExp := Block87552.hpExp1127683, ht := by decide },
  { original := ⟨87615, by norm_num⟩, p := 1127701, hp := Block87552.hp1127701, r := 1062046, t := 415696, hrt := by decide, hc1 := Block87552.hc11127701, hpExp := Block87552.hpExp1127701, ht := by decide },
  { original := ⟨87616, by norm_num⟩, p := 1127767, hp := Block87552.hp1127767, r := 996433, t := 444117, hrt := by decide, hc1 := Block87552.hc11127767, hpExp := Block87552.hpExp1127767, ht := by decide },
  { original := ⟨87617, by norm_num⟩, p := 1127773, hp := Block87552.hp1127773, r := 159394, t := 240888, hrt := by decide, hc1 := Block87552.hc11127773, hpExp := Block87552.hpExp1127773, ht := by decide },
  { original := ⟨87618, by norm_num⟩, p := 1127801, hp := Block87552.hp1127801, r := 1006858, t := 589868, hrt := by decide, hc1 := Block87552.hc11127801, hpExp := Block87552.hpExp1127801, ht := by decide },
  { original := ⟨87619, by norm_num⟩, p := 1127803, hp := Block87552.hp1127803, r := 5102, t := 345471, hrt := by decide, hc1 := Block87552.hc11127803, hpExp := Block87552.hpExp1127803, ht := by decide },
  { original := ⟨87620, by norm_num⟩, p := 1127809, hp := Block87552.hp1127809, r := 431240, t := 822182, hrt := by decide, hc1 := Block87552.hc11127809, hpExp := Block87552.hpExp1127809, ht := by decide },
  { original := ⟨87621, by norm_num⟩, p := 1127813, hp := Block87552.hp1127813, r := 243826, t := 28320, hrt := by decide, hc1 := Block87552.hc11127813, hpExp := Block87552.hpExp1127813, ht := by decide },
  { original := ⟨87622, by norm_num⟩, p := 1127813, hp := Block87552.hp1127813, r := 820025, t := 173295, hrt := by decide, hc1 := Block87552.hc11127813, hpExp := Block87552.hpExp1127813, ht := by decide },
  { original := ⟨87623, by norm_num⟩, p := 1127813, hp := Block87552.hp1127813, r := 991861, t := 926198, hrt := by decide, hc1 := Block87552.hc11127813, hpExp := Block87552.hpExp1127813, ht := by decide },
  { original := ⟨87624, by norm_num⟩, p := 1127837, hp := Block87552.hp1127837, r := 163268, t := 878545, hrt := by decide, hc1 := Block87552.hc11127837, hpExp := Block87552.hpExp1127837, ht := by decide },
  { original := ⟨87625, by norm_num⟩, p := 1127891, hp := Block87552.hp1127891, r := 303257, t := 852354, hrt := by decide, hc1 := Block87552.hc11127891, hpExp := Block87552.hpExp1127891, ht := by decide },
  { original := ⟨87626, by norm_num⟩, p := 1127891, hp := Block87552.hp1127891, r := 862421, t := 214110, hrt := by decide, hc1 := Block87552.hc11127891, hpExp := Block87552.hpExp1127891, ht := by decide },
  { original := ⟨87627, by norm_num⟩, p := 1127891, hp := Block87552.hp1127891, r := 1052128, t := 61427, hrt := by decide, hc1 := Block87552.hc11127891, hpExp := Block87552.hpExp1127891, ht := by decide },
  { original := ⟨87628, by norm_num⟩, p := 1127911, hp := Block87552.hp1127911, r := 631625, t := 1053447, hrt := by decide, hc1 := Block87552.hc11127911, hpExp := Block87552.hpExp1127911, ht := by decide },
  { original := ⟨87629, by norm_num⟩, p := 1127947, hp := Block87552.hp1127947, r := 824017, t := 34403, hrt := by decide, hc1 := Block87552.hc11127947, hpExp := Block87552.hpExp1127947, ht := by decide },
  { original := ⟨87630, by norm_num⟩, p := 1127969, hp := Block87552.hp1127969, r := 449114, t := 1122028, hrt := by decide, hc1 := Block87552.hc11127969, hpExp := Block87552.hpExp1127969, ht := by decide },
  { original := ⟨87631, by norm_num⟩, p := 1127969, hp := Block87552.hp1127969, r := 485079, t := 66715, hrt := by decide, hc1 := Block87552.hc11127969, hpExp := Block87552.hpExp1127969, ht := by decide },
  { original := ⟨87632, by norm_num⟩, p := 1127969, hp := Block87552.hp1127969, r := 647469, t := 1067195, hrt := by decide, hc1 := Block87552.hc11127969, hpExp := Block87552.hpExp1127969, ht := by decide },
  { original := ⟨87633, by norm_num⟩, p := 1127983, hp := Block87552.hp1127983, r := 326449, t := 351046, hrt := by decide, hc1 := Block87552.hc11127983, hpExp := Block87552.hpExp1127983, ht := by decide },
  { original := ⟨87634, by norm_num⟩, p := 1127993, hp := Block87552.hp1127993, r := 405745, t := 703445, hrt := by decide, hc1 := Block87552.hc11127993, hpExp := Block87552.hpExp1127993, ht := by decide },
  { original := ⟨87635, by norm_num⟩, p := 1127993, hp := Block87552.hp1127993, r := 725353, t := 561673, hrt := by decide, hc1 := Block87552.hc11127993, hpExp := Block87552.hpExp1127993, ht := by decide },
  { original := ⟨87636, by norm_num⟩, p := 1127993, hp := Block87552.hp1127993, r := 901149, t := 990868, hrt := by decide, hc1 := Block87552.hc11127993, hpExp := Block87552.hpExp1127993, ht := by decide },
  { original := ⟨87637, by norm_num⟩, p := 1128037, hp := Block87552.hp1128037, r := 410101, t := 236287, hrt := by decide, hc1 := Block87552.hc11128037, hpExp := Block87552.hpExp1128037, ht := by decide },
  { original := ⟨87638, by norm_num⟩, p := 1128089, hp := Block87552.hp1128089, r := 284687, t := 165293, hrt := by decide, hc1 := Block87552.hc11128089, hpExp := Block87552.hpExp1128089, ht := by decide },
  { original := ⟨87639, by norm_num⟩, p := 1128089, hp := Block87552.hp1128089, r := 310872, t := 1119947, hrt := by decide, hc1 := Block87552.hc11128089, hpExp := Block87552.hpExp1128089, ht := by decide },
  { original := ⟨87640, by norm_num⟩, p := 1128089, hp := Block87552.hp1128089, r := 1069341, t := 970938, hrt := by decide, hc1 := Block87552.hc11128089, hpExp := Block87552.hpExp1128089, ht := by decide },
  { original := ⟨87641, by norm_num⟩, p := 1128091, hp := Block87552.hp1128091, r := 2254, t := 292154, hrt := by decide, hc1 := Block87552.hc11128091, hpExp := Block87552.hpExp1128091, ht := by decide },
  { original := ⟨87642, by norm_num⟩, p := 1128091, hp := Block87552.hp1128091, r := 240728, t := 436361, hrt := by decide, hc1 := Block87552.hc11128091, hpExp := Block87552.hpExp1128091, ht := by decide },
  { original := ⟨87643, by norm_num⟩, p := 1128091, hp := Block87552.hp1128091, r := 292372, t := 399576, hrt := by decide, hc1 := Block87552.hc11128091, hpExp := Block87552.hpExp1128091, ht := by decide },
  { original := ⟨87644, by norm_num⟩, p := 1128107, hp := Block87552.hp1128107, r := 111254, t := 754839, hrt := by decide, hc1 := Block87552.hc11128107, hpExp := Block87552.hpExp1128107, ht := by decide },
  { original := ⟨87645, by norm_num⟩, p := 1128109, hp := Block87552.hp1128109, r := 487281, t := 956866, hrt := by decide, hc1 := Block87552.hc11128109, hpExp := Block87552.hpExp1128109, ht := by decide },
  { original := ⟨87646, by norm_num⟩, p := 1128151, hp := Block87552.hp1128151, r := 94173, t := 284130, hrt := by decide, hc1 := Block87552.hc11128151, hpExp := Block87552.hpExp1128151, ht := by decide },
  { original := ⟨87647, by norm_num⟩, p := 1128161, hp := Block87552.hp1128161, r := 267270, t := 975950, hrt := by decide, hc1 := Block87552.hc11128161, hpExp := Block87552.hpExp1128161, ht := by decide },
  { original := ⟨87648, by norm_num⟩, p := 1128181, hp := Block87552.hp1128181, r := 570971, t := 747034, hrt := by decide, hc1 := Block87552.hc11128181, hpExp := Block87552.hpExp1128181, ht := by decide },
  { original := ⟨87649, by norm_num⟩, p := 1128181, hp := Block87552.hp1128181, r := 649951, t := 250997, hrt := by decide, hc1 := Block87552.hc11128181, hpExp := Block87552.hpExp1128181, ht := by decide },
  { original := ⟨87650, by norm_num⟩, p := 1128181, hp := Block87552.hp1128181, r := 814228, t := 130150, hrt := by decide, hc1 := Block87552.hc11128181, hpExp := Block87552.hpExp1128181, ht := by decide },
  { original := ⟨87651, by norm_num⟩, p := 1128233, hp := Block87552.hp1128233, r := 583349, t := 52041, hrt := by decide, hc1 := Block87552.hc11128233, hpExp := Block87552.hpExp1128233, ht := by decide },
  { original := ⟨87652, by norm_num⟩, p := 1128247, hp := Block87552.hp1128247, r := 372552, t := 365348, hrt := by decide, hc1 := Block87552.hc11128247, hpExp := Block87552.hpExp1128247, ht := by decide },
  { original := ⟨87653, by norm_num⟩, p := 1128251, hp := Block87552.hp1128251, r := 95038, t := 458659, hrt := by decide, hc1 := Block87552.hc11128251, hpExp := Block87552.hpExp1128251, ht := by decide },
  { original := ⟨87654, by norm_num⟩, p := 1128287, hp := Block87552.hp1128287, r := 992688, t := 739085, hrt := by decide, hc1 := Block87552.hc11128287, hpExp := Block87552.hpExp1128287, ht := by decide },
  { original := ⟨87655, by norm_num⟩, p := 1128289, hp := Block87552.hp1128289, r := 81459, t := 824492, hrt := by decide, hc1 := Block87552.hc11128289, hpExp := Block87552.hpExp1128289, ht := by decide },
  { original := ⟨87656, by norm_num⟩, p := 1128293, hp := Block87552.hp1128293, r := 332065, t := 1027296, hrt := by decide, hc1 := Block87552.hc11128293, hpExp := Block87552.hpExp1128293, ht := by decide },
  { original := ⟨87657, by norm_num⟩, p := 1128313, hp := Block87552.hp1128313, r := 86961, t := 411455, hrt := by decide, hc1 := Block87552.hc11128313, hpExp := Block87552.hpExp1128313, ht := by decide },
  { original := ⟨87658, by norm_num⟩, p := 1128313, hp := Block87552.hp1128313, r := 433031, t := 1036748, hrt := by decide, hc1 := Block87552.hc11128313, hpExp := Block87552.hpExp1128313, ht := by decide },
  { original := ⟨87659, by norm_num⟩, p := 1128313, hp := Block87552.hp1128313, r := 821668, t := 808423, hrt := by decide, hc1 := Block87552.hc11128313, hpExp := Block87552.hpExp1128313, ht := by decide },
  { original := ⟨87660, by norm_num⟩, p := 1128349, hp := Block87552.hp1128349, r := 318124, t := 290162, hrt := by decide, hc1 := Block87552.hc11128349, hpExp := Block87552.hpExp1128349, ht := by decide },
  { original := ⟨87661, by norm_num⟩, p := 1128371, hp := Block87552.hp1128371, r := 1005206, t := 227503, hrt := by decide, hc1 := Block87552.hc11128371, hpExp := Block87552.hpExp1128371, ht := by decide },
  { original := ⟨87662, by norm_num⟩, p := 1128383, hp := Block87552.hp1128383, r := 504273, t := 623759, hrt := by decide, hc1 := Block87552.hc11128383, hpExp := Block87552.hpExp1128383, ht := by decide },
  { original := ⟨87663, by norm_num⟩, p := 1128383, hp := Block87552.hp1128383, r := 508708, t := 756507, hrt := by decide, hc1 := Block87552.hc11128383, hpExp := Block87552.hpExp1128383, ht := by decide },
  { original := ⟨87664, by norm_num⟩, p := 1128383, hp := Block87552.hp1128383, r := 1128088, t := 876500, hrt := by decide, hc1 := Block87552.hc11128383, hpExp := Block87552.hpExp1128383, ht := by decide },
  { original := ⟨87665, by norm_num⟩, p := 1128397, hp := Block87552.hp1128397, r := 555213, t := 427435, hrt := by decide, hc1 := Block87552.hc11128397, hpExp := Block87552.hpExp1128397, ht := by decide },
  { original := ⟨87666, by norm_num⟩, p := 1128427, hp := Block87552.hp1128427, r := 70441, t := 904725, hrt := by decide, hc1 := Block87552.hc11128427, hpExp := Block87552.hpExp1128427, ht := by decide },
  { original := ⟨87667, by norm_num⟩, p := 1128451, hp := Block87552.hp1128451, r := 76924, t := 651440, hrt := by decide, hc1 := Block87552.hc11128451, hpExp := Block87552.hpExp1128451, ht := by decide },
  { original := ⟨87668, by norm_num⟩, p := 1128497, hp := Block87552.hp1128497, r := 677808, t := 735474, hrt := by decide, hc1 := Block87552.hc11128497, hpExp := Block87552.hpExp1128497, ht := by decide },
  { original := ⟨87669, by norm_num⟩, p := 1128499, hp := Block87552.hp1128499, r := 175859, t := 779467, hrt := by decide, hc1 := Block87552.hc11128499, hpExp := Block87552.hpExp1128499, ht := by decide },
  { original := ⟨87670, by norm_num⟩, p := 1128503, hp := Block87552.hp1128503, r := 421263, t := 388485, hrt := by decide, hc1 := Block87552.hc11128503, hpExp := Block87552.hpExp1128503, ht := by decide },
  { original := ⟨87671, by norm_num⟩, p := 1128503, hp := Block87552.hp1128503, r := 772601, t := 939147, hrt := by decide, hc1 := Block87552.hc11128503, hpExp := Block87552.hpExp1128503, ht := by decide },
  { original := ⟨87672, by norm_num⟩, p := 1128503, hp := Block87552.hp1128503, r := 853205, t := 929374, hrt := by decide, hc1 := Block87552.hc11128503, hpExp := Block87552.hpExp1128503, ht := by decide },
  { original := ⟨87673, by norm_num⟩, p := 1128509, hp := Block87552.hp1128509, r := 789017, t := 71117, hrt := by decide, hc1 := Block87552.hc11128509, hpExp := Block87552.hpExp1128509, ht := by decide },
  { original := ⟨87674, by norm_num⟩, p := 1128527, hp := Block87552.hp1128527, r := 529068, t := 338356, hrt := by decide, hc1 := Block87552.hc11128527, hpExp := Block87552.hpExp1128527, ht := by decide },
  { original := ⟨87675, by norm_num⟩, p := 1128539, hp := Block87552.hp1128539, r := 606278, t := 1056744, hrt := by decide, hc1 := Block87552.hc11128539, hpExp := Block87552.hpExp1128539, ht := by decide },
  { original := ⟨87676, by norm_num⟩, p := 1128553, hp := Block87552.hp1128553, r := 52047, t := 652269, hrt := by decide, hc1 := Block87552.hc11128553, hpExp := Block87552.hpExp1128553, ht := by decide },
  { original := ⟨87677, by norm_num⟩, p := 1128557, hp := Block87552.hp1128557, r := 587796, t := 158674, hrt := by decide, hc1 := Block87552.hc11128557, hpExp := Block87552.hpExp1128557, ht := by decide },
  { original := ⟨87678, by norm_num⟩, p := 1128599, hp := Block87552.hp1128599, r := 204334, t := 1111129, hrt := by decide, hc1 := Block87552.hc11128599, hpExp := Block87552.hpExp1128599, ht := by decide },
  { original := ⟨87679, by norm_num⟩, p := 1128599, hp := Block87552.hp1128599, r := 509193, t := 642298, hrt := by decide, hc1 := Block87552.hc11128599, hpExp := Block87552.hpExp1128599, ht := by decide },
  { original := ⟨87680, by norm_num⟩, p := 1128599, hp := Block87552.hp1128599, r := 593149, t := 503771, hrt := by decide, hc1 := Block87552.hc11128599, hpExp := Block87552.hpExp1128599, ht := by decide },
  { original := ⟨87681, by norm_num⟩, p := 1128601, hp := Block87552.hp1128601, r := 866474, t := 209547, hrt := by decide, hc1 := Block87552.hc11128601, hpExp := Block87552.hpExp1128601, ht := by decide },
  { original := ⟨87682, by norm_num⟩, p := 1128623, hp := Block87552.hp1128623, r := 29944, t := 337229, hrt := by decide, hc1 := Block87552.hc11128623, hpExp := Block87552.hpExp1128623, ht := by decide },
  { original := ⟨87683, by norm_num⟩, p := 1128623, hp := Block87552.hp1128623, r := 129464, t := 587048, hrt := by decide, hc1 := Block87552.hc11128623, hpExp := Block87552.hpExp1128623, ht := by decide },
  { original := ⟨87684, by norm_num⟩, p := 1128623, hp := Block87552.hp1128623, r := 878988, t := 204346, hrt := by decide, hc1 := Block87552.hc11128623, hpExp := Block87552.hpExp1128623, ht := by decide },
  { original := ⟨87685, by norm_num⟩, p := 1128641, hp := Block87552.hp1128641, r := 628635, t := 917018, hrt := by decide, hc1 := Block87552.hc11128641, hpExp := Block87552.hpExp1128641, ht := by decide },
  { original := ⟨87686, by norm_num⟩, p := 1128641, hp := Block87552.hp1128641, r := 930318, t := 615406, hrt := by decide, hc1 := Block87552.hc11128641, hpExp := Block87552.hpExp1128641, ht := by decide },
  { original := ⟨87687, by norm_num⟩, p := 1128641, hp := Block87552.hp1128641, r := 1033627, t := 724858, hrt := by decide, hc1 := Block87552.hc11128641, hpExp := Block87552.hpExp1128641, ht := by decide },
  { original := ⟨87688, by norm_num⟩, p := 1128691, hp := Block87552.hp1128691, r := 262121, t := 454457, hrt := by decide, hc1 := Block87552.hc11128691, hpExp := Block87552.hpExp1128691, ht := by decide },
  { original := ⟨87689, by norm_num⟩, p := 1128703, hp := Block87552.hp1128703, r := 26451, t := 817284, hrt := by decide, hc1 := Block87552.hc11128703, hpExp := Block87552.hpExp1128703, ht := by decide },
  { original := ⟨87690, by norm_num⟩, p := 1128703, hp := Block87552.hp1128703, r := 245724, t := 864293, hrt := by decide, hc1 := Block87552.hc11128703, hpExp := Block87552.hpExp1128703, ht := by decide },
  { original := ⟨87691, by norm_num⟩, p := 1128703, hp := Block87552.hp1128703, r := 813140, t := 575829, hrt := by decide, hc1 := Block87552.hc11128703, hpExp := Block87552.hpExp1128703, ht := by decide },
  { original := ⟨87692, by norm_num⟩, p := 1128727, hp := Block87552.hp1128727, r := 569227, t := 209292, hrt := by decide, hc1 := Block87552.hc11128727, hpExp := Block87552.hpExp1128727, ht := by decide },
  { original := ⟨87693, by norm_num⟩, p := 1128727, hp := Block87552.hp1128727, r := 638526, t := 325471, hrt := by decide, hc1 := Block87552.hc11128727, hpExp := Block87552.hpExp1128727, ht := by decide },
  { original := ⟨87694, by norm_num⟩, p := 1128727, hp := Block87552.hp1128727, r := 840736, t := 593964, hrt := by decide, hc1 := Block87552.hc11128727, hpExp := Block87552.hpExp1128727, ht := by decide },
  { original := ⟨87695, by norm_num⟩, p := 1128731, hp := Block87552.hp1128731, r := 133933, t := 563143, hrt := by decide, hc1 := Block87552.hc11128731, hpExp := Block87552.hpExp1128731, ht := by decide },
  { original := ⟨87696, by norm_num⟩, p := 1128731, hp := Block87552.hp1128731, r := 685498, t := 400436, hrt := by decide, hc1 := Block87552.hc11128731, hpExp := Block87552.hpExp1128731, ht := by decide },
  { original := ⟨87697, by norm_num⟩, p := 1128731, hp := Block87552.hp1128731, r := 699433, t := 165152, hrt := by decide, hc1 := Block87552.hc11128731, hpExp := Block87552.hpExp1128731, ht := by decide },
  { original := ⟨87698, by norm_num⟩, p := 1128769, hp := Block87552.hp1128769, r := 456411, t := 169473, hrt := by decide, hc1 := Block87552.hc11128769, hpExp := Block87552.hpExp1128769, ht := by decide },
  { original := ⟨87699, by norm_num⟩, p := 1128769, hp := Block87552.hp1128769, r := 684259, t := 123925, hrt := by decide, hc1 := Block87552.hc11128769, hpExp := Block87552.hpExp1128769, ht := by decide },
  { original := ⟨87700, by norm_num⟩, p := 1128769, hp := Block87552.hp1128769, r := 958914, t := 835371, hrt := by decide, hc1 := Block87552.hc11128769, hpExp := Block87552.hpExp1128769, ht := by decide },
  { original := ⟨87701, by norm_num⟩, p := 1128773, hp := Block87552.hp1128773, r := 824403, t := 374691, hrt := by decide, hc1 := Block87552.hc11128773, hpExp := Block87552.hpExp1128773, ht := by decide },
  { original := ⟨87702, by norm_num⟩, p := 1128779, hp := Block87552.hp1128779, r := 914813, t := 288850, hrt := by decide, hc1 := Block87552.hc11128779, hpExp := Block87552.hpExp1128779, ht := by decide },
  { original := ⟨87703, by norm_num⟩, p := 1128781, hp := Block87552.hp1128781, r := 569124, t := 204038, hrt := by decide, hc1 := Block87552.hc11128781, hpExp := Block87552.hpExp1128781, ht := by decide },
  { original := ⟨87704, by norm_num⟩, p := 1128823, hp := Block87552.hp1128823, r := 277439, t := 854709, hrt := by decide, hc1 := Block87552.hc11128823, hpExp := Block87552.hpExp1128823, ht := by decide },
  { original := ⟨87705, by norm_num⟩, p := 1128889, hp := Block87552.hp1128889, r := 540554, t := 308557, hrt := by decide, hc1 := Block87552.hc11128889, hpExp := Block87552.hpExp1128889, ht := by decide },
  { original := ⟨87706, by norm_num⟩, p := 1128901, hp := Block87552.hp1128901, r := 980526, t := 364213, hrt := by decide, hc1 := Block87552.hc11128901, hpExp := Block87552.hpExp1128901, ht := by decide },
  { original := ⟨87707, by norm_num⟩, p := 1128917, hp := Block87552.hp1128917, r := 443166, t := 100177, hrt := by decide, hc1 := Block87552.hc11128917, hpExp := Block87552.hpExp1128917, ht := by decide },
  { original := ⟨87708, by norm_num⟩, p := 1128931, hp := Block87552.hp1128931, r := 124962, t := 523733, hrt := by decide, hc1 := Block87552.hc11128931, hpExp := Block87552.hpExp1128931, ht := by decide },
  { original := ⟨87709, by norm_num⟩, p := 1128931, hp := Block87552.hp1128931, r := 712244, t := 997570, hrt := by decide, hc1 := Block87552.hc11128931, hpExp := Block87552.hpExp1128931, ht := by decide },
  { original := ⟨87710, by norm_num⟩, p := 1128931, hp := Block87552.hp1128931, r := 765661, t := 736559, hrt := by decide, hc1 := Block87552.hc11128931, hpExp := Block87552.hpExp1128931, ht := by decide },
  { original := ⟨87711, by norm_num⟩, p := 1128937, hp := Block87552.hp1128937, r := 599778, t := 606554, hrt := by decide, hc1 := Block87552.hc11128937, hpExp := Block87552.hpExp1128937, ht := by decide },
  { original := ⟨87712, by norm_num⟩, p := 1128947, hp := Block87552.hp1128947, r := 182611, t := 448471, hrt := by decide, hc1 := Block87552.hc11128947, hpExp := Block87552.hpExp1128947, ht := by decide },
  { original := ⟨87713, by norm_num⟩, p := 1128949, hp := Block87552.hp1128949, r := 586232, t := 1056267, hrt := by decide, hc1 := Block87552.hc11128949, hpExp := Block87552.hpExp1128949, ht := by decide },
  { original := ⟨87714, by norm_num⟩, p := 1128977, hp := Block87552.hp1128977, r := 57452, t := 7143, hrt := by decide, hc1 := Block87552.hc11128977, hpExp := Block87552.hpExp1128977, ht := by decide },
  { original := ⟨87715, by norm_num⟩, p := 1128977, hp := Block87552.hp1128977, r := 1039735, t := 410300, hrt := by decide, hc1 := Block87552.hc11128977, hpExp := Block87552.hpExp1128977, ht := by decide },
  { original := ⟨87716, by norm_num⟩, p := 1128977, hp := Block87552.hp1128977, r := 1053132, t := 711534, hrt := by decide, hc1 := Block87552.hc11128977, hpExp := Block87552.hpExp1128977, ht := by decide },
  { original := ⟨87717, by norm_num⟩, p := 1129013, hp := Block87552.hp1129013, r := 305475, t := 126347, hrt := by decide, hc1 := Block87552.hc11129013, hpExp := Block87552.hpExp1129013, ht := by decide },
  { original := ⟨87718, by norm_num⟩, p := 1129013, hp := Block87552.hp1129013, r := 678867, t := 362163, hrt := by decide, hc1 := Block87552.hc11129013, hpExp := Block87552.hpExp1129013, ht := by decide },
  { original := ⟨87719, by norm_num⟩, p := 1129013, hp := Block87552.hp1129013, r := 737113, t := 640503, hrt := by decide, hc1 := Block87552.hc11129013, hpExp := Block87552.hpExp1129013, ht := by decide },
  { original := ⟨87720, by norm_num⟩, p := 1129019, hp := Block87552.hp1129019, r := 317122, t := 1071201, hrt := by decide, hc1 := Block87552.hc11129019, hpExp := Block87552.hpExp1129019, ht := by decide },
  { original := ⟨87721, by norm_num⟩, p := 1129033, hp := Block87552.hp1129033, r := 517180, t := 1125215, hrt := by decide, hc1 := Block87552.hc11129033, hpExp := Block87552.hpExp1129033, ht := by decide },
  { original := ⟨87722, by norm_num⟩, p := 1129033, hp := Block87552.hp1129033, r := 564523, t := 695970, hrt := by decide, hc1 := Block87552.hc11129033, hpExp := Block87552.hpExp1129033, ht := by decide },
  { original := ⟨87723, by norm_num⟩, p := 1129033, hp := Block87552.hp1129033, r := 891388, t := 436881, hrt := by decide, hc1 := Block87552.hc11129033, hpExp := Block87552.hpExp1129033, ht := by decide },
  { original := ⟨87724, by norm_num⟩, p := 1129043, hp := Block87552.hp1129043, r := 502141, t := 610909, hrt := by decide, hc1 := Block87552.hc11129043, hpExp := Block87552.hpExp1129043, ht := by decide },
  { original := ⟨87725, by norm_num⟩, p := 1129103, hp := Block87552.hp1129103, r := 903483, t := 52984, hrt := by decide, hc1 := Block87552.hc11129103, hpExp := Block87552.hpExp1129103, ht := by decide },
  { original := ⟨87726, by norm_num⟩, p := 1129109, hp := Block87552.hp1129109, r := 216563, t := 968996, hrt := by decide, hc1 := Block87552.hc11129109, hpExp := Block87552.hpExp1129109, ht := by decide },
  { original := ⟨87727, by norm_num⟩, p := 1129109, hp := Block87552.hp1129109, r := 396184, t := 351919, hrt := by decide, hc1 := Block87552.hc11129109, hpExp := Block87552.hpExp1129109, ht := by decide },
  { original := ⟨87728, by norm_num⟩, p := 1129109, hp := Block87552.hp1129109, r := 641459, t := 937303, hrt := by decide, hc1 := Block87552.hc11129109, hpExp := Block87552.hpExp1129109, ht := by decide },
  { original := ⟨87729, by norm_num⟩, p := 1129133, hp := Block87552.hp1129133, r := 462464, t := 10706, hrt := by decide, hc1 := Block87552.hc11129133, hpExp := Block87552.hpExp1129133, ht := by decide },
  { original := ⟨87730, by norm_num⟩, p := 1129187, hp := Block87552.hp1129187, r := 747362, t := 755340, hrt := by decide, hc1 := Block87552.hc11129187, hpExp := Block87552.hpExp1129187, ht := by decide },
  { original := ⟨87731, by norm_num⟩, p := 1129211, hp := Block87552.hp1129211, r := 396820, t := 626589, hrt := by decide, hc1 := Block87552.hc11129211, hpExp := Block87552.hpExp1129211, ht := by decide },
  { original := ⟨87732, by norm_num⟩, p := 1129213, hp := Block87552.hp1129213, r := 896532, t := 147289, hrt := by decide, hc1 := Block87552.hc11129213, hpExp := Block87552.hpExp1129213, ht := by decide },
  { original := ⟨87733, by norm_num⟩, p := 1129229, hp := Block87552.hp1129229, r := 541734, t := 575468, hrt := by decide, hc1 := Block87552.hc11129229, hpExp := Block87552.hpExp1129229, ht := by decide },
  { original := ⟨87734, by norm_num⟩, p := 1129253, hp := Block87552.hp1129253, r := 165228, t := 788268, hrt := by decide, hc1 := Block87552.hc11129253, hpExp := Block87552.hpExp1129253, ht := by decide },
  { original := ⟨87735, by norm_num⟩, p := 1129253, hp := Block87552.hp1129253, r := 875667, t := 824482, hrt := by decide, hc1 := Block87552.hc11129253, hpExp := Block87552.hpExp1129253, ht := by decide },
  { original := ⟨87736, by norm_num⟩, p := 1129253, hp := Block87552.hp1129253, r := 1002187, t := 645756, hrt := by decide, hc1 := Block87552.hc11129253, hpExp := Block87552.hpExp1129253, ht := by decide },
  { original := ⟨87737, by norm_num⟩, p := 1129283, hp := Block87552.hp1129283, r := 344836, t := 143905, hrt := by decide, hc1 := Block87552.hc11129283, hpExp := Block87552.hpExp1129283, ht := by decide },
  { original := ⟨87738, by norm_num⟩, p := 1129283, hp := Block87552.hp1129283, r := 826281, t := 531548, hrt := by decide, hc1 := Block87552.hc11129283, hpExp := Block87552.hpExp1129283, ht := by decide },
  { original := ⟨87739, by norm_num⟩, p := 1129283, hp := Block87552.hp1129283, r := 1036051, t := 453830, hrt := by decide, hc1 := Block87552.hc11129283, hpExp := Block87552.hpExp1129283, ht := by decide },
  { original := ⟨87740, by norm_num⟩, p := 1129307, hp := Block87552.hp1129307, r := 634988, t := 641573, hrt := by decide, hc1 := Block87552.hc11129307, hpExp := Block87552.hpExp1129307, ht := by decide },
  { original := ⟨87741, by norm_num⟩, p := 1129313, hp := Block87552.hp1129313, r := 390683, t := 322549, hrt := by decide, hc1 := Block87552.hc11129313, hpExp := Block87552.hpExp1129313, ht := by decide },
  { original := ⟨87742, by norm_num⟩, p := 1129343, hp := Block87552.hp1129343, r := 101308, t := 715771, hrt := by decide, hc1 := Block87552.hc11129343, hpExp := Block87552.hpExp1129343, ht := by decide },
  { original := ⟨87743, by norm_num⟩, p := 1129343, hp := Block87552.hp1129343, r := 503750, t := 1103090, hrt := by decide, hc1 := Block87552.hc11129343, hpExp := Block87552.hpExp1129343, ht := by decide },
  { original := ⟨87744, by norm_num⟩, p := 1129343, hp := Block87552.hp1129343, r := 569385, t := 439825, hrt := by decide, hc1 := Block87552.hc11129343, hpExp := Block87552.hpExp1129343, ht := by decide },
  { original := ⟨87745, by norm_num⟩, p := 1129367, hp := Block87552.hp1129367, r := 218251, t := 252054, hrt := by decide, hc1 := Block87552.hc11129367, hpExp := Block87552.hpExp1129367, ht := by decide },
  { original := ⟨87746, by norm_num⟩, p := 1129391, hp := Block87552.hp1129391, r := 431430, t := 16622, hrt := by decide, hc1 := Block87552.hc11129391, hpExp := Block87552.hpExp1129391, ht := by decide },
  { original := ⟨87747, by norm_num⟩, p := 1129409, hp := Block87552.hp1129409, r := 518910, t := 432877, hrt := by decide, hc1 := Block87552.hc11129409, hpExp := Block87552.hpExp1129409, ht := by decide },
  { original := ⟨87748, by norm_num⟩, p := 1129439, hp := Block87552.hp1129439, r := 196774, t := 365783, hrt := by decide, hc1 := Block87552.hc11129439, hpExp := Block87552.hpExp1129439, ht := by decide },
  { original := ⟨87749, by norm_num⟩, p := 1129441, hp := Block87552.hp1129441, r := 541655, t := 89606, hrt := by decide, hc1 := Block87552.hc11129441, hpExp := Block87552.hpExp1129441, ht := by decide },
  { original := ⟨87750, by norm_num⟩, p := 1129441, hp := Block87552.hp1129441, r := 684009, t := 951485, hrt := by decide, hc1 := Block87552.hc11129441, hpExp := Block87552.hpExp1129441, ht := by decide },
  { original := ⟨87751, by norm_num⟩, p := 1129441, hp := Block87552.hp1129441, r := 699505, t := 88350, hrt := by decide, hc1 := Block87552.hc11129441, hpExp := Block87552.hpExp1129441, ht := by decide },
  { original := ⟨87752, by norm_num⟩, p := 1129459, hp := Block87552.hp1129459, r := 780368, t := 899079, hrt := by decide, hc1 := Block87552.hc11129459, hpExp := Block87552.hpExp1129459, ht := by decide },
  { original := ⟨87753, by norm_num⟩, p := 1129487, hp := Block87552.hp1129487, r := 385443, t := 174868, hrt := by decide, hc1 := Block87552.hc11129487, hpExp := Block87552.hpExp1129487, ht := by decide },
  { original := ⟨87754, by norm_num⟩, p := 1129489, hp := Block87552.hp1129489, r := 1095372, t := 139387, hrt := by decide, hc1 := Block87552.hc11129489, hpExp := Block87552.hpExp1129489, ht := by decide },
  { original := ⟨87755, by norm_num⟩, p := 1129501, hp := Block87552.hp1129501, r := 1093075, t := 605629, hrt := by decide, hc1 := Block87552.hc11129501, hpExp := Block87552.hpExp1129501, ht := by decide },
  { original := ⟨87756, by norm_num⟩, p := 1129511, hp := Block87552.hp1129511, r := 1125032, t := 624816, hrt := by decide, hc1 := Block87552.hc11129511, hpExp := Block87552.hpExp1129511, ht := by decide },
  { original := ⟨87757, by norm_num⟩, p := 1129559, hp := Block87552.hp1129559, r := 519081, t := 501384, hrt := by decide, hc1 := Block87552.hc11129559, hpExp := Block87552.hpExp1129559, ht := by decide },
  { original := ⟨87758, by norm_num⟩, p := 1129571, hp := Block87552.hp1129571, r := 276061, t := 547297, hrt := by decide, hc1 := Block87552.hc11129571, hpExp := Block87552.hpExp1129571, ht := by decide },
  { original := ⟨87759, by norm_num⟩, p := 1129571, hp := Block87552.hp1129571, r := 658907, t := 144752, hrt := by decide, hc1 := Block87552.hc11129571, hpExp := Block87552.hpExp1129571, ht := by decide },
  { original := ⟨87760, by norm_num⟩, p := 1129571, hp := Block87552.hp1129571, r := 674737, t := 437522, hrt := by decide, hc1 := Block87552.hc11129571, hpExp := Block87552.hpExp1129571, ht := by decide },
  { original := ⟨87761, by norm_num⟩, p := 1129577, hp := Block87552.hp1129577, r := 633689, t := 752003, hrt := by decide, hc1 := Block87552.hc11129577, hpExp := Block87552.hpExp1129577, ht := by decide },
  { original := ⟨87762, by norm_num⟩, p := 1129603, hp := Block87552.hp1129603, r := 694791, t := 1113269, hrt := by decide, hc1 := Block87552.hc11129603, hpExp := Block87552.hpExp1129603, ht := by decide },
  { original := ⟨87763, by norm_num⟩, p := 1129619, hp := Block87552.hp1129619, r := 523614, t := 516591, hrt := by decide, hc1 := Block87552.hc11129619, hpExp := Block87552.hpExp1129619, ht := by decide },
  { original := ⟨87764, by norm_num⟩, p := 1129619, hp := Block87552.hp1129619, r := 595002, t := 824932, hrt := by decide, hc1 := Block87552.hc11129619, hpExp := Block87552.hpExp1129619, ht := by decide },
  { original := ⟨87765, by norm_num⟩, p := 1129619, hp := Block87552.hp1129619, r := 741454, t := 917715, hrt := by decide, hc1 := Block87552.hc11129619, hpExp := Block87552.hpExp1129619, ht := by decide },
  { original := ⟨87766, by norm_num⟩, p := 1129643, hp := Block87552.hp1129643, r := 1064394, t := 1044280, hrt := by decide, hc1 := Block87552.hc11129643, hpExp := Block87552.hpExp1129643, ht := by decide },
  { original := ⟨87767, by norm_num⟩, p := 1129663, hp := Block87552.hp1129663, r := 540734, t := 653533, hrt := by decide, hc1 := Block87552.hc11129663, hpExp := Block87552.hpExp1129663, ht := by decide },
  { original := ⟨87768, by norm_num⟩, p := 1129699, hp := Block87552.hp1129699, r := 993308, t := 1072921, hrt := by decide, hc1 := Block87552.hc11129699, hpExp := Block87552.hpExp1129699, ht := by decide },
  { original := ⟨87769, by norm_num⟩, p := 1129717, hp := Block87552.hp1129717, r := 606201, t := 325133, hrt := by decide, hc1 := Block87552.hc11129717, hpExp := Block87552.hpExp1129717, ht := by decide },
  { original := ⟨87770, by norm_num⟩, p := 1129729, hp := Block87552.hp1129729, r := 25345, t := 633974, hrt := by decide, hc1 := Block87552.hc11129729, hpExp := Block87552.hpExp1129729, ht := by decide },
  { original := ⟨87771, by norm_num⟩, p := 1129741, hp := Block87552.hp1129741, r := 583096, t := 389187, hrt := by decide, hc1 := Block87552.hc11129741, hpExp := Block87552.hpExp1129741, ht := by decide },
  { original := ⟨87772, by norm_num⟩, p := 1129757, hp := Block87552.hp1129757, r := 327096, t := 1019122, hrt := by decide, hc1 := Block87552.hc11129757, hpExp := Block87552.hpExp1129757, ht := by decide },
  { original := ⟨87773, by norm_num⟩, p := 1129787, hp := Block87552.hp1129787, r := 873785, t := 1127784, hrt := by decide, hc1 := Block87552.hc11129787, hpExp := Block87552.hpExp1129787, ht := by decide },
  { original := ⟨87774, by norm_num⟩, p := 1129819, hp := Block87552.hp1129819, r := 885150, t := 311845, hrt := by decide, hc1 := Block87552.hc11129819, hpExp := Block87552.hpExp1129819, ht := by decide },
  { original := ⟨87775, by norm_num⟩, p := 1129831, hp := Block87552.hp1129831, r := 570896, t := 487177, hrt := by decide, hc1 := Block87552.hc11129831, hpExp := Block87552.hpExp1129831, ht := by decide },
  { original := ⟨87776, by norm_num⟩, p := 1129841, hp := Block87552.hp1129841, r := 989639, t := 1127893, hrt := by decide, hc1 := Block87552.hc11129841, hpExp := Block87552.hpExp1129841, ht := by decide },
  { original := ⟨87777, by norm_num⟩, p := 1129847, hp := Block87552.hp1129847, r := 226528, t := 731797, hrt := by decide, hc1 := Block87552.hc11129847, hpExp := Block87552.hpExp1129847, ht := by decide },
  { original := ⟨87778, by norm_num⟩, p := 1129847, hp := Block87552.hp1129847, r := 814462, t := 493424, hrt := by decide, hc1 := Block87552.hc11129847, hpExp := Block87552.hpExp1129847, ht := by decide },
  { original := ⟨87779, by norm_num⟩, p := 1129847, hp := Block87552.hp1129847, r := 1119913, t := 1034473, hrt := by decide, hc1 := Block87552.hc11129847, hpExp := Block87552.hpExp1129847, ht := by decide },
  { original := ⟨87780, by norm_num⟩, p := 1129853, hp := Block87552.hp1129853, r := 980535, t := 385026, hrt := by decide, hc1 := Block87552.hc11129853, hpExp := Block87552.hpExp1129853, ht := by decide },
  { original := ⟨87781, by norm_num⟩, p := 1129859, hp := Block87552.hp1129859, r := 478716, t := 630195, hrt := by decide, hc1 := Block87552.hc11129859, hpExp := Block87552.hpExp1129859, ht := by decide },
  { original := ⟨87782, by norm_num⟩, p := 1129859, hp := Block87552.hp1129859, r := 757106, t := 1035424, hrt := by decide, hc1 := Block87552.hc11129859, hpExp := Block87552.hpExp1129859, ht := by decide },
  { original := ⟨87783, by norm_num⟩, p := 1129859, hp := Block87552.hp1129859, r := 902690, t := 594099, hrt := by decide, hc1 := Block87552.hc11129859, hpExp := Block87552.hpExp1129859, ht := by decide },
  { original := ⟨87784, by norm_num⟩, p := 1129861, hp := Block87552.hp1129861, r := 311902, t := 18641, hrt := by decide, hc1 := Block87552.hc11129861, hpExp := Block87552.hpExp1129861, ht := by decide },
  { original := ⟨87785, by norm_num⟩, p := 1129861, hp := Block87552.hp1129861, r := 556332, t := 872046, hrt := by decide, hc1 := Block87552.hc11129861, hpExp := Block87552.hpExp1129861, ht := by decide },
  { original := ⟨87786, by norm_num⟩, p := 1129861, hp := Block87552.hp1129861, r := 691337, t := 239174, hrt := by decide, hc1 := Block87552.hc11129861, hpExp := Block87552.hpExp1129861, ht := by decide },
  { original := ⟨87787, by norm_num⟩, p := 1129889, hp := Block87552.hp1129889, r := 803167, t := 201912, hrt := by decide, hc1 := Block87552.hc11129889, hpExp := Block87552.hpExp1129889, ht := by decide },
  { original := ⟨87788, by norm_num⟩, p := 1129897, hp := Block87552.hp1129897, r := 605280, t := 529303, hrt := by decide, hc1 := Block87552.hc11129897, hpExp := Block87552.hpExp1129897, ht := by decide },
  { original := ⟨87789, by norm_num⟩, p := 1129957, hp := Block87552.hp1129957, r := 95002, t := 184662, hrt := by decide, hc1 := Block87552.hc11129957, hpExp := Block87552.hpExp1129957, ht := by decide },
  { original := ⟨87790, by norm_num⟩, p := 1129957, hp := Block87552.hp1129957, r := 187182, t := 447056, hrt := by decide, hc1 := Block87552.hc11129957, hpExp := Block87552.hpExp1129957, ht := by decide },
  { original := ⟨87791, by norm_num⟩, p := 1129957, hp := Block87552.hp1129957, r := 872223, t := 498239, hrt := by decide, hc1 := Block87552.hc11129957, hpExp := Block87552.hpExp1129957, ht := by decide },
  { original := ⟨87792, by norm_num⟩, p := 1129963, hp := Block87552.hp1129963, r := 726717, t := 231336, hrt := by decide, hc1 := Block87552.hc11129963, hpExp := Block87552.hpExp1129963, ht := by decide },
  { original := ⟨87793, by norm_num⟩, p := 1129991, hp := Block87552.hp1129991, r := 873166, t := 1024752, hrt := by decide, hc1 := Block87552.hc11129991, hpExp := Block87552.hpExp1129991, ht := by decide },
  { original := ⟨87794, by norm_num⟩, p := 1130023, hp := Block87552.hp1130023, r := 302361, t := 422827, hrt := by decide, hc1 := Block87552.hc11130023, hpExp := Block87552.hpExp1130023, ht := by decide },
  { original := ⟨87795, by norm_num⟩, p := 1130039, hp := Block87552.hp1130039, r := 659234, t := 704867, hrt := by decide, hc1 := Block87552.hc11130039, hpExp := Block87552.hpExp1130039, ht := by decide },
  { original := ⟨87796, by norm_num⟩, p := 1130047, hp := Block87552.hp1130047, r := 65145, t := 1015088, hrt := by decide, hc1 := Block87552.hc11130047, hpExp := Block87552.hpExp1130047, ht := by decide },
  { original := ⟨87797, by norm_num⟩, p := 1130053, hp := Block87552.hp1130053, r := 155479, t := 1046187, hrt := by decide, hc1 := Block87552.hc11130053, hpExp := Block87552.hpExp1130053, ht := by decide },
  { original := ⟨87798, by norm_num⟩, p := 1130081, hp := Block87552.hp1130081, r := 416348, t := 159544, hrt := by decide, hc1 := Block87552.hc11130081, hpExp := Block87552.hpExp1130081, ht := by decide },
  { original := ⟨87799, by norm_num⟩, p := 1130099, hp := Block87552.hp1130099, r := 597442, t := 684932, hrt := by decide, hc1 := Block87552.hc11130099, hpExp := Block87552.hpExp1130099, ht := by decide },
  { original := ⟨87800, by norm_num⟩, p := 1130099, hp := Block87552.hp1130099, r := 651095, t := 710907, hrt := by decide, hc1 := Block87552.hc11130099, hpExp := Block87552.hpExp1130099, ht := by decide },
  { original := ⟨87801, by norm_num⟩, p := 1130099, hp := Block87552.hp1130099, r := 757311, t := 864359, hrt := by decide, hc1 := Block87552.hc11130099, hpExp := Block87552.hpExp1130099, ht := by decide },
  { original := ⟨87802, by norm_num⟩, p := 1130117, hp := Block87552.hp1130117, r := 231185, t := 895406, hrt := by decide, hc1 := Block87552.hc11130117, hpExp := Block87552.hpExp1130117, ht := by decide },
  { original := ⟨87803, by norm_num⟩, p := 1130131, hp := Block87552.hp1130131, r := 621288, t := 178672, hrt := by decide, hc1 := Block87552.hc11130131, hpExp := Block87552.hpExp1130131, ht := by decide },
  { original := ⟨87804, by norm_num⟩, p := 1130131, hp := Block87552.hp1130131, r := 863306, t := 153933, hrt := by decide, hc1 := Block87552.hc11130131, hpExp := Block87552.hpExp1130131, ht := by decide },
  { original := ⟨87805, by norm_num⟩, p := 1130131, hp := Block87552.hp1130131, r := 885156, t := 797526, hrt := by decide, hc1 := Block87552.hc11130131, hpExp := Block87552.hpExp1130131, ht := by decide },
  { original := ⟨87806, by norm_num⟩, p := 1130251, hp := Block87552.hp1130251, r := 68101, t := 461479, hrt := by decide, hc1 := Block87552.hc11130251, hpExp := Block87552.hpExp1130251, ht := by decide },
  { original := ⟨87807, by norm_num⟩, p := 1130251, hp := Block87552.hp1130251, r := 197781, t := 662701, hrt := by decide, hc1 := Block87552.hc11130251, hpExp := Block87552.hpExp1130251, ht := by decide },
  { original := ⟨87808, by norm_num⟩, p := 1130251, hp := Block87552.hp1130251, r := 437642, t := 6071, hrt := by decide, hc1 := Block87552.hc11130251, hpExp := Block87552.hpExp1130251, ht := by decide },
  { original := ⟨87809, by norm_num⟩, p := 1130267, hp := Block87552.hp1130267, r := 967578, t := 633413, hrt := by decide, hc1 := Block87552.hc11130267, hpExp := Block87552.hpExp1130267, ht := by decide },
  { original := ⟨87810, by norm_num⟩, p := 1130281, hp := Block87552.hp1130281, r := 667354, t := 41943, hrt := by decide, hc1 := Block87552.hc11130281, hpExp := Block87552.hpExp1130281, ht := by decide },
  { original := ⟨87811, by norm_num⟩, p := 1130293, hp := Block87552.hp1130293, r := 220077, t := 565523, hrt := by decide, hc1 := Block87552.hc11130293, hpExp := Block87552.hpExp1130293, ht := by decide },
  { original := ⟨87812, by norm_num⟩, p := 1130317, hp := Block87552.hp1130317, r := 36267, t := 492719, hrt := by decide, hc1 := Block87552.hc11130317, hpExp := Block87552.hpExp1130317, ht := by decide },
  { original := ⟨87813, by norm_num⟩, p := 1130321, hp := Block87552.hp1130321, r := 907571, t := 706693, hrt := by decide, hc1 := Block87552.hc11130321, hpExp := Block87552.hpExp1130321, ht := by decide },
  { original := ⟨87814, by norm_num⟩, p := 1130407, hp := Block87552.hp1130407, r := 579443, t := 579823, hrt := by decide, hc1 := Block87552.hc11130407, hpExp := Block87552.hpExp1130407, ht := by decide },
  { original := ⟨87815, by norm_num⟩, p := 1130413, hp := Block87552.hp1130413, r := 492985, t := 760598, hrt := by decide, hc1 := Block87552.hc11130413, hpExp := Block87552.hpExp1130413, ht := by decide },
  { original := ⟨87816, by norm_num⟩, p := 1130417, hp := Block87552.hp1130417, r := 685317, t := 961648, hrt := by decide, hc1 := Block87552.hc11130417, hpExp := Block87552.hpExp1130417, ht := by decide },
  { original := ⟨87817, by norm_num⟩, p := 1130431, hp := Block87552.hp1130431, r := 869115, t := 132777, hrt := by decide, hc1 := Block87552.hc11130431, hpExp := Block87552.hpExp1130431, ht := by decide },
  { original := ⟨87818, by norm_num⟩, p := 1130431, hp := Block87552.hp1130431, r := 923922, t := 808470, hrt := by decide, hc1 := Block87552.hc11130431, hpExp := Block87552.hpExp1130431, ht := by decide },
  { original := ⟨87819, by norm_num⟩, p := 1130431, hp := Block87552.hp1130431, r := 986231, t := 189184, hrt := by decide, hc1 := Block87552.hc11130431, hpExp := Block87552.hpExp1130431, ht := by decide },
  { original := ⟨87820, by norm_num⟩, p := 1130497, hp := Block87552.hp1130497, r := 130190, t := 105013, hrt := by decide, hc1 := Block87552.hc11130497, hpExp := Block87552.hpExp1130497, ht := by decide },
  { original := ⟨87821, by norm_num⟩, p := 1130497, hp := Block87552.hp1130497, r := 153666, t := 1074149, hrt := by decide, hc1 := Block87552.hc11130497, hpExp := Block87552.hpExp1130497, ht := by decide },
  { original := ⟨87822, by norm_num⟩, p := 1130497, hp := Block87552.hp1130497, r := 595167, t := 1081832, hrt := by decide, hc1 := Block87552.hc11130497, hpExp := Block87552.hpExp1130497, ht := by decide },
  { original := ⟨87823, by norm_num⟩, p := 1130501, hp := Block87552.hp1130501, r := 521009, t := 323782, hrt := by decide, hc1 := Block87552.hc11130501, hpExp := Block87552.hpExp1130501, ht := by decide },
  { original := ⟨87824, by norm_num⟩, p := 1130561, hp := Block87552.hp1130561, r := 959799, t := 342373, hrt := by decide, hc1 := Block87552.hc11130561, hpExp := Block87552.hpExp1130561, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime87552 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert87552 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert87552_original : CertSeq 87552 cert87552 := by intro i; fin_cases i <;> rfl

theorem cert87552_rawRoot (i : Fin 256) : rawEval (cert87552 i).p (cert87552 i).r = 0 := by
  exact cert_rawRoot (cert87552 i)

@[simp] theorem prime87552_absNorm (i : Fin 256) :
    (prime87552 i).asIdeal.absNorm = (cert87552 i).p := by
  simp [prime87552]

@[simp] theorem prime87552_inertiaDeg (i : Fin 256) :
    (prime87552 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime87552]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert87552_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert87552_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime87552_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime87552_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
