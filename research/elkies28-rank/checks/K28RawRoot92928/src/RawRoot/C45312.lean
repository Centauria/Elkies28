import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block45312
theorem hp551233 : Nat.Prime 551233 := by norm_num
theorem hc1551233 : (K28Cubic.c1 : ZMod 551233) ≠ 0 := by decide
theorem hpExp551233 : ¬ 551233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551269 : Nat.Prime 551269 := by norm_num
theorem hc1551269 : (K28Cubic.c1 : ZMod 551269) ≠ 0 := by decide
theorem hpExp551269 : ¬ 551269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551281 : Nat.Prime 551281 := by norm_num
theorem hc1551281 : (K28Cubic.c1 : ZMod 551281) ≠ 0 := by decide
theorem hpExp551281 : ¬ 551281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551297 : Nat.Prime 551297 := by norm_num
theorem hc1551297 : (K28Cubic.c1 : ZMod 551297) ≠ 0 := by decide
theorem hpExp551297 : ¬ 551297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551339 : Nat.Prime 551339 := by norm_num
theorem hc1551339 : (K28Cubic.c1 : ZMod 551339) ≠ 0 := by decide
theorem hpExp551339 : ¬ 551339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551381 : Nat.Prime 551381 := by norm_num
theorem hc1551381 : (K28Cubic.c1 : ZMod 551381) ≠ 0 := by decide
theorem hpExp551381 : ¬ 551381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551407 : Nat.Prime 551407 := by norm_num
theorem hc1551407 : (K28Cubic.c1 : ZMod 551407) ≠ 0 := by decide
theorem hpExp551407 : ¬ 551407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551423 : Nat.Prime 551423 := by norm_num
theorem hc1551423 : (K28Cubic.c1 : ZMod 551423) ≠ 0 := by decide
theorem hpExp551423 : ¬ 551423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551461 : Nat.Prime 551461 := by norm_num
theorem hc1551461 : (K28Cubic.c1 : ZMod 551461) ≠ 0 := by decide
theorem hpExp551461 : ¬ 551461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551483 : Nat.Prime 551483 := by norm_num
theorem hc1551483 : (K28Cubic.c1 : ZMod 551483) ≠ 0 := by decide
theorem hpExp551483 : ¬ 551483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551489 : Nat.Prime 551489 := by norm_num
theorem hc1551489 : (K28Cubic.c1 : ZMod 551489) ≠ 0 := by decide
theorem hpExp551489 : ¬ 551489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551503 : Nat.Prime 551503 := by norm_num
theorem hc1551503 : (K28Cubic.c1 : ZMod 551503) ≠ 0 := by decide
theorem hpExp551503 : ¬ 551503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551569 : Nat.Prime 551569 := by norm_num
theorem hc1551569 : (K28Cubic.c1 : ZMod 551569) ≠ 0 := by decide
theorem hpExp551569 : ¬ 551569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551581 : Nat.Prime 551581 := by norm_num
theorem hc1551581 : (K28Cubic.c1 : ZMod 551581) ≠ 0 := by decide
theorem hpExp551581 : ¬ 551581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551587 : Nat.Prime 551587 := by norm_num
theorem hc1551587 : (K28Cubic.c1 : ZMod 551587) ≠ 0 := by decide
theorem hpExp551587 : ¬ 551587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551651 : Nat.Prime 551651 := by norm_num
theorem hc1551651 : (K28Cubic.c1 : ZMod 551651) ≠ 0 := by decide
theorem hpExp551651 : ¬ 551651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551653 : Nat.Prime 551653 := by norm_num
theorem hc1551653 : (K28Cubic.c1 : ZMod 551653) ≠ 0 := by decide
theorem hpExp551653 : ¬ 551653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551659 : Nat.Prime 551659 := by norm_num
theorem hc1551659 : (K28Cubic.c1 : ZMod 551659) ≠ 0 := by decide
theorem hpExp551659 : ¬ 551659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551671 : Nat.Prime 551671 := by norm_num
theorem hc1551671 : (K28Cubic.c1 : ZMod 551671) ≠ 0 := by decide
theorem hpExp551671 : ¬ 551671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551689 : Nat.Prime 551689 := by norm_num
theorem hc1551689 : (K28Cubic.c1 : ZMod 551689) ≠ 0 := by decide
theorem hpExp551689 : ¬ 551689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551693 : Nat.Prime 551693 := by norm_num
theorem hc1551693 : (K28Cubic.c1 : ZMod 551693) ≠ 0 := by decide
theorem hpExp551693 : ¬ 551693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551713 : Nat.Prime 551713 := by norm_num
theorem hc1551713 : (K28Cubic.c1 : ZMod 551713) ≠ 0 := by decide
theorem hpExp551713 : ¬ 551713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551717 : Nat.Prime 551717 := by norm_num
theorem hc1551717 : (K28Cubic.c1 : ZMod 551717) ≠ 0 := by decide
theorem hpExp551717 : ¬ 551717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551723 : Nat.Prime 551723 := by norm_num
theorem hc1551723 : (K28Cubic.c1 : ZMod 551723) ≠ 0 := by decide
theorem hpExp551723 : ¬ 551723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551729 : Nat.Prime 551729 := by norm_num
theorem hc1551729 : (K28Cubic.c1 : ZMod 551729) ≠ 0 := by decide
theorem hpExp551729 : ¬ 551729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551731 : Nat.Prime 551731 := by norm_num
theorem hc1551731 : (K28Cubic.c1 : ZMod 551731) ≠ 0 := by decide
theorem hpExp551731 : ¬ 551731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551743 : Nat.Prime 551743 := by norm_num
theorem hc1551743 : (K28Cubic.c1 : ZMod 551743) ≠ 0 := by decide
theorem hpExp551743 : ¬ 551743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551753 : Nat.Prime 551753 := by norm_num
theorem hc1551753 : (K28Cubic.c1 : ZMod 551753) ≠ 0 := by decide
theorem hpExp551753 : ¬ 551753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551767 : Nat.Prime 551767 := by norm_num
theorem hc1551767 : (K28Cubic.c1 : ZMod 551767) ≠ 0 := by decide
theorem hpExp551767 : ¬ 551767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551773 : Nat.Prime 551773 := by norm_num
theorem hc1551773 : (K28Cubic.c1 : ZMod 551773) ≠ 0 := by decide
theorem hpExp551773 : ¬ 551773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551801 : Nat.Prime 551801 := by norm_num
theorem hc1551801 : (K28Cubic.c1 : ZMod 551801) ≠ 0 := by decide
theorem hpExp551801 : ¬ 551801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551861 : Nat.Prime 551861 := by norm_num
theorem hc1551861 : (K28Cubic.c1 : ZMod 551861) ≠ 0 := by decide
theorem hpExp551861 : ¬ 551861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551909 : Nat.Prime 551909 := by norm_num
theorem hc1551909 : (K28Cubic.c1 : ZMod 551909) ≠ 0 := by decide
theorem hpExp551909 : ¬ 551909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551917 : Nat.Prime 551917 := by norm_num
theorem hc1551917 : (K28Cubic.c1 : ZMod 551917) ≠ 0 := by decide
theorem hpExp551917 : ¬ 551917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551951 : Nat.Prime 551951 := by norm_num
theorem hc1551951 : (K28Cubic.c1 : ZMod 551951) ≠ 0 := by decide
theorem hpExp551951 : ¬ 551951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551959 : Nat.Prime 551959 := by norm_num
theorem hc1551959 : (K28Cubic.c1 : ZMod 551959) ≠ 0 := by decide
theorem hpExp551959 : ¬ 551959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552011 : Nat.Prime 552011 := by norm_num
theorem hc1552011 : (K28Cubic.c1 : ZMod 552011) ≠ 0 := by decide
theorem hpExp552011 : ¬ 552011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552029 : Nat.Prime 552029 := by norm_num
theorem hc1552029 : (K28Cubic.c1 : ZMod 552029) ≠ 0 := by decide
theorem hpExp552029 : ¬ 552029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552031 : Nat.Prime 552031 := by norm_num
theorem hc1552031 : (K28Cubic.c1 : ZMod 552031) ≠ 0 := by decide
theorem hpExp552031 : ¬ 552031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552047 : Nat.Prime 552047 := by norm_num
theorem hc1552047 : (K28Cubic.c1 : ZMod 552047) ≠ 0 := by decide
theorem hpExp552047 : ¬ 552047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552053 : Nat.Prime 552053 := by norm_num
theorem hc1552053 : (K28Cubic.c1 : ZMod 552053) ≠ 0 := by decide
theorem hpExp552053 : ¬ 552053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552091 : Nat.Prime 552091 := by norm_num
theorem hc1552091 : (K28Cubic.c1 : ZMod 552091) ≠ 0 := by decide
theorem hpExp552091 : ¬ 552091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552107 : Nat.Prime 552107 := by norm_num
theorem hc1552107 : (K28Cubic.c1 : ZMod 552107) ≠ 0 := by decide
theorem hpExp552107 : ¬ 552107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552127 : Nat.Prime 552127 := by norm_num
theorem hc1552127 : (K28Cubic.c1 : ZMod 552127) ≠ 0 := by decide
theorem hpExp552127 : ¬ 552127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552179 : Nat.Prime 552179 := by norm_num
theorem hc1552179 : (K28Cubic.c1 : ZMod 552179) ≠ 0 := by decide
theorem hpExp552179 : ¬ 552179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552193 : Nat.Prime 552193 := by norm_num
theorem hc1552193 : (K28Cubic.c1 : ZMod 552193) ≠ 0 := by decide
theorem hpExp552193 : ¬ 552193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552217 : Nat.Prime 552217 := by norm_num
theorem hc1552217 : (K28Cubic.c1 : ZMod 552217) ≠ 0 := by decide
theorem hpExp552217 : ¬ 552217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552239 : Nat.Prime 552239 := by norm_num
theorem hc1552239 : (K28Cubic.c1 : ZMod 552239) ≠ 0 := by decide
theorem hpExp552239 : ¬ 552239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552241 : Nat.Prime 552241 := by norm_num
theorem hc1552241 : (K28Cubic.c1 : ZMod 552241) ≠ 0 := by decide
theorem hpExp552241 : ¬ 552241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552259 : Nat.Prime 552259 := by norm_num
theorem hc1552259 : (K28Cubic.c1 : ZMod 552259) ≠ 0 := by decide
theorem hpExp552259 : ¬ 552259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552263 : Nat.Prime 552263 := by norm_num
theorem hc1552263 : (K28Cubic.c1 : ZMod 552263) ≠ 0 := by decide
theorem hpExp552263 : ¬ 552263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552271 : Nat.Prime 552271 := by norm_num
theorem hc1552271 : (K28Cubic.c1 : ZMod 552271) ≠ 0 := by decide
theorem hpExp552271 : ¬ 552271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552283 : Nat.Prime 552283 := by norm_num
theorem hc1552283 : (K28Cubic.c1 : ZMod 552283) ≠ 0 := by decide
theorem hpExp552283 : ¬ 552283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552301 : Nat.Prime 552301 := by norm_num
theorem hc1552301 : (K28Cubic.c1 : ZMod 552301) ≠ 0 := by decide
theorem hpExp552301 : ¬ 552301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552317 : Nat.Prime 552317 := by norm_num
theorem hc1552317 : (K28Cubic.c1 : ZMod 552317) ≠ 0 := by decide
theorem hpExp552317 : ¬ 552317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552341 : Nat.Prime 552341 := by norm_num
theorem hc1552341 : (K28Cubic.c1 : ZMod 552341) ≠ 0 := by decide
theorem hpExp552341 : ¬ 552341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552353 : Nat.Prime 552353 := by norm_num
theorem hc1552353 : (K28Cubic.c1 : ZMod 552353) ≠ 0 := by decide
theorem hpExp552353 : ¬ 552353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552379 : Nat.Prime 552379 := by norm_num
theorem hc1552379 : (K28Cubic.c1 : ZMod 552379) ≠ 0 := by decide
theorem hpExp552379 : ¬ 552379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552401 : Nat.Prime 552401 := by norm_num
theorem hc1552401 : (K28Cubic.c1 : ZMod 552401) ≠ 0 := by decide
theorem hpExp552401 : ¬ 552401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552481 : Nat.Prime 552481 := by norm_num
theorem hc1552481 : (K28Cubic.c1 : ZMod 552481) ≠ 0 := by decide
theorem hpExp552481 : ¬ 552481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552491 : Nat.Prime 552491 := by norm_num
theorem hc1552491 : (K28Cubic.c1 : ZMod 552491) ≠ 0 := by decide
theorem hpExp552491 : ¬ 552491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552511 : Nat.Prime 552511 := by norm_num
theorem hc1552511 : (K28Cubic.c1 : ZMod 552511) ≠ 0 := by decide
theorem hpExp552511 : ¬ 552511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552523 : Nat.Prime 552523 := by norm_num
theorem hc1552523 : (K28Cubic.c1 : ZMod 552523) ≠ 0 := by decide
theorem hpExp552523 : ¬ 552523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552581 : Nat.Prime 552581 := by norm_num
theorem hc1552581 : (K28Cubic.c1 : ZMod 552581) ≠ 0 := by decide
theorem hpExp552581 : ¬ 552581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552583 : Nat.Prime 552583 := by norm_num
theorem hc1552583 : (K28Cubic.c1 : ZMod 552583) ≠ 0 := by decide
theorem hpExp552583 : ¬ 552583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552649 : Nat.Prime 552649 := by norm_num
theorem hc1552649 : (K28Cubic.c1 : ZMod 552649) ≠ 0 := by decide
theorem hpExp552649 : ¬ 552649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552677 : Nat.Prime 552677 := by norm_num
theorem hc1552677 : (K28Cubic.c1 : ZMod 552677) ≠ 0 := by decide
theorem hpExp552677 : ¬ 552677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552703 : Nat.Prime 552703 := by norm_num
theorem hc1552703 : (K28Cubic.c1 : ZMod 552703) ≠ 0 := by decide
theorem hpExp552703 : ¬ 552703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552707 : Nat.Prime 552707 := by norm_num
theorem hc1552707 : (K28Cubic.c1 : ZMod 552707) ≠ 0 := by decide
theorem hpExp552707 : ¬ 552707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552709 : Nat.Prime 552709 := by norm_num
theorem hc1552709 : (K28Cubic.c1 : ZMod 552709) ≠ 0 := by decide
theorem hpExp552709 : ¬ 552709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552749 : Nat.Prime 552749 := by norm_num
theorem hc1552749 : (K28Cubic.c1 : ZMod 552749) ≠ 0 := by decide
theorem hpExp552749 : ¬ 552749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552757 : Nat.Prime 552757 := by norm_num
theorem hc1552757 : (K28Cubic.c1 : ZMod 552757) ≠ 0 := by decide
theorem hpExp552757 : ¬ 552757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552787 : Nat.Prime 552787 := by norm_num
theorem hc1552787 : (K28Cubic.c1 : ZMod 552787) ≠ 0 := by decide
theorem hpExp552787 : ¬ 552787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552791 : Nat.Prime 552791 := by norm_num
theorem hc1552791 : (K28Cubic.c1 : ZMod 552791) ≠ 0 := by decide
theorem hpExp552791 : ¬ 552791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552793 : Nat.Prime 552793 := by norm_num
theorem hc1552793 : (K28Cubic.c1 : ZMod 552793) ≠ 0 := by decide
theorem hpExp552793 : ¬ 552793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552809 : Nat.Prime 552809 := by norm_num
theorem hc1552809 : (K28Cubic.c1 : ZMod 552809) ≠ 0 := by decide
theorem hpExp552809 : ¬ 552809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552821 : Nat.Prime 552821 := by norm_num
theorem hc1552821 : (K28Cubic.c1 : ZMod 552821) ≠ 0 := by decide
theorem hpExp552821 : ¬ 552821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552883 : Nat.Prime 552883 := by norm_num
theorem hc1552883 : (K28Cubic.c1 : ZMod 552883) ≠ 0 := by decide
theorem hpExp552883 : ¬ 552883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552887 : Nat.Prime 552887 := by norm_num
theorem hc1552887 : (K28Cubic.c1 : ZMod 552887) ≠ 0 := by decide
theorem hpExp552887 : ¬ 552887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552913 : Nat.Prime 552913 := by norm_num
theorem hc1552913 : (K28Cubic.c1 : ZMod 552913) ≠ 0 := by decide
theorem hpExp552913 : ¬ 552913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552917 : Nat.Prime 552917 := by norm_num
theorem hc1552917 : (K28Cubic.c1 : ZMod 552917) ≠ 0 := by decide
theorem hpExp552917 : ¬ 552917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552971 : Nat.Prime 552971 := by norm_num
theorem hc1552971 : (K28Cubic.c1 : ZMod 552971) ≠ 0 := by decide
theorem hpExp552971 : ¬ 552971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp552991 : Nat.Prime 552991 := by norm_num
theorem hc1552991 : (K28Cubic.c1 : ZMod 552991) ≠ 0 := by decide
theorem hpExp552991 : ¬ 552991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 552991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553013 : Nat.Prime 553013 := by norm_num
theorem hc1553013 : (K28Cubic.c1 : ZMod 553013) ≠ 0 := by decide
theorem hpExp553013 : ¬ 553013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553037 : Nat.Prime 553037 := by norm_num
theorem hc1553037 : (K28Cubic.c1 : ZMod 553037) ≠ 0 := by decide
theorem hpExp553037 : ¬ 553037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553043 : Nat.Prime 553043 := by norm_num
theorem hc1553043 : (K28Cubic.c1 : ZMod 553043) ≠ 0 := by decide
theorem hpExp553043 : ¬ 553043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553057 : Nat.Prime 553057 := by norm_num
theorem hc1553057 : (K28Cubic.c1 : ZMod 553057) ≠ 0 := by decide
theorem hpExp553057 : ¬ 553057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553073 : Nat.Prime 553073 := by norm_num
theorem hc1553073 : (K28Cubic.c1 : ZMod 553073) ≠ 0 := by decide
theorem hpExp553073 : ¬ 553073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553093 : Nat.Prime 553093 := by norm_num
theorem hc1553093 : (K28Cubic.c1 : ZMod 553093) ≠ 0 := by decide
theorem hpExp553093 : ¬ 553093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553123 : Nat.Prime 553123 := by norm_num
theorem hc1553123 : (K28Cubic.c1 : ZMod 553123) ≠ 0 := by decide
theorem hpExp553123 : ¬ 553123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553141 : Nat.Prime 553141 := by norm_num
theorem hc1553141 : (K28Cubic.c1 : ZMod 553141) ≠ 0 := by decide
theorem hpExp553141 : ¬ 553141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553153 : Nat.Prime 553153 := by norm_num
theorem hc1553153 : (K28Cubic.c1 : ZMod 553153) ≠ 0 := by decide
theorem hpExp553153 : ¬ 553153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553193 : Nat.Prime 553193 := by norm_num
theorem hc1553193 : (K28Cubic.c1 : ZMod 553193) ≠ 0 := by decide
theorem hpExp553193 : ¬ 553193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553207 : Nat.Prime 553207 := by norm_num
theorem hc1553207 : (K28Cubic.c1 : ZMod 553207) ≠ 0 := by decide
theorem hpExp553207 : ¬ 553207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553211 : Nat.Prime 553211 := by norm_num
theorem hc1553211 : (K28Cubic.c1 : ZMod 553211) ≠ 0 := by decide
theorem hpExp553211 : ¬ 553211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553229 : Nat.Prime 553229 := by norm_num
theorem hc1553229 : (K28Cubic.c1 : ZMod 553229) ≠ 0 := by decide
theorem hpExp553229 : ¬ 553229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553277 : Nat.Prime 553277 := by norm_num
theorem hc1553277 : (K28Cubic.c1 : ZMod 553277) ≠ 0 := by decide
theorem hpExp553277 : ¬ 553277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553279 : Nat.Prime 553279 := by norm_num
theorem hc1553279 : (K28Cubic.c1 : ZMod 553279) ≠ 0 := by decide
theorem hpExp553279 : ¬ 553279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553363 : Nat.Prime 553363 := by norm_num
theorem hc1553363 : (K28Cubic.c1 : ZMod 553363) ≠ 0 := by decide
theorem hpExp553363 : ¬ 553363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553369 : Nat.Prime 553369 := by norm_num
theorem hc1553369 : (K28Cubic.c1 : ZMod 553369) ≠ 0 := by decide
theorem hpExp553369 : ¬ 553369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553439 : Nat.Prime 553439 := by norm_num
theorem hc1553439 : (K28Cubic.c1 : ZMod 553439) ≠ 0 := by decide
theorem hpExp553439 : ¬ 553439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553447 : Nat.Prime 553447 := by norm_num
theorem hc1553447 : (K28Cubic.c1 : ZMod 553447) ≠ 0 := by decide
theorem hpExp553447 : ¬ 553447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553457 : Nat.Prime 553457 := by norm_num
theorem hc1553457 : (K28Cubic.c1 : ZMod 553457) ≠ 0 := by decide
theorem hpExp553457 : ¬ 553457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553463 : Nat.Prime 553463 := by norm_num
theorem hc1553463 : (K28Cubic.c1 : ZMod 553463) ≠ 0 := by decide
theorem hpExp553463 : ¬ 553463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553471 : Nat.Prime 553471 := by norm_num
theorem hc1553471 : (K28Cubic.c1 : ZMod 553471) ≠ 0 := by decide
theorem hpExp553471 : ¬ 553471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553481 : Nat.Prime 553481 := by norm_num
theorem hc1553481 : (K28Cubic.c1 : ZMod 553481) ≠ 0 := by decide
theorem hpExp553481 : ¬ 553481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553513 : Nat.Prime 553513 := by norm_num
theorem hc1553513 : (K28Cubic.c1 : ZMod 553513) ≠ 0 := by decide
theorem hpExp553513 : ¬ 553513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553517 : Nat.Prime 553517 := by norm_num
theorem hc1553517 : (K28Cubic.c1 : ZMod 553517) ≠ 0 := by decide
theorem hpExp553517 : ¬ 553517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553529 : Nat.Prime 553529 := by norm_num
theorem hc1553529 : (K28Cubic.c1 : ZMod 553529) ≠ 0 := by decide
theorem hpExp553529 : ¬ 553529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553561 : Nat.Prime 553561 := by norm_num
theorem hc1553561 : (K28Cubic.c1 : ZMod 553561) ≠ 0 := by decide
theorem hpExp553561 : ¬ 553561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553573 : Nat.Prime 553573 := by norm_num
theorem hc1553573 : (K28Cubic.c1 : ZMod 553573) ≠ 0 := by decide
theorem hpExp553573 : ¬ 553573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553591 : Nat.Prime 553591 := by norm_num
theorem hc1553591 : (K28Cubic.c1 : ZMod 553591) ≠ 0 := by decide
theorem hpExp553591 : ¬ 553591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553601 : Nat.Prime 553601 := by norm_num
theorem hc1553601 : (K28Cubic.c1 : ZMod 553601) ≠ 0 := by decide
theorem hpExp553601 : ¬ 553601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553607 : Nat.Prime 553607 := by norm_num
theorem hc1553607 : (K28Cubic.c1 : ZMod 553607) ≠ 0 := by decide
theorem hpExp553607 : ¬ 553607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553649 : Nat.Prime 553649 := by norm_num
theorem hc1553649 : (K28Cubic.c1 : ZMod 553649) ≠ 0 := by decide
theorem hpExp553649 : ¬ 553649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553667 : Nat.Prime 553667 := by norm_num
theorem hc1553667 : (K28Cubic.c1 : ZMod 553667) ≠ 0 := by decide
theorem hpExp553667 : ¬ 553667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553681 : Nat.Prime 553681 := by norm_num
theorem hc1553681 : (K28Cubic.c1 : ZMod 553681) ≠ 0 := by decide
theorem hpExp553681 : ¬ 553681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553699 : Nat.Prime 553699 := by norm_num
theorem hc1553699 : (K28Cubic.c1 : ZMod 553699) ≠ 0 := by decide
theorem hpExp553699 : ¬ 553699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553703 : Nat.Prime 553703 := by norm_num
theorem hc1553703 : (K28Cubic.c1 : ZMod 553703) ≠ 0 := by decide
theorem hpExp553703 : ¬ 553703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553727 : Nat.Prime 553727 := by norm_num
theorem hc1553727 : (K28Cubic.c1 : ZMod 553727) ≠ 0 := by decide
theorem hpExp553727 : ¬ 553727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553747 : Nat.Prime 553747 := by norm_num
theorem hc1553747 : (K28Cubic.c1 : ZMod 553747) ≠ 0 := by decide
theorem hpExp553747 : ¬ 553747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553757 : Nat.Prime 553757 := by norm_num
theorem hc1553757 : (K28Cubic.c1 : ZMod 553757) ≠ 0 := by decide
theorem hpExp553757 : ¬ 553757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553759 : Nat.Prime 553759 := by norm_num
theorem hc1553759 : (K28Cubic.c1 : ZMod 553759) ≠ 0 := by decide
theorem hpExp553759 : ¬ 553759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553769 : Nat.Prime 553769 := by norm_num
theorem hc1553769 : (K28Cubic.c1 : ZMod 553769) ≠ 0 := by decide
theorem hpExp553769 : ¬ 553769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553789 : Nat.Prime 553789 := by norm_num
theorem hc1553789 : (K28Cubic.c1 : ZMod 553789) ≠ 0 := by decide
theorem hpExp553789 : ¬ 553789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553867 : Nat.Prime 553867 := by norm_num
theorem hc1553867 : (K28Cubic.c1 : ZMod 553867) ≠ 0 := by decide
theorem hpExp553867 : ¬ 553867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553873 : Nat.Prime 553873 := by norm_num
theorem hc1553873 : (K28Cubic.c1 : ZMod 553873) ≠ 0 := by decide
theorem hpExp553873 : ¬ 553873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553897 : Nat.Prime 553897 := by norm_num
theorem hc1553897 : (K28Cubic.c1 : ZMod 553897) ≠ 0 := by decide
theorem hpExp553897 : ¬ 553897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553901 : Nat.Prime 553901 := by norm_num
theorem hc1553901 : (K28Cubic.c1 : ZMod 553901) ≠ 0 := by decide
theorem hpExp553901 : ¬ 553901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553919 : Nat.Prime 553919 := by norm_num
theorem hc1553919 : (K28Cubic.c1 : ZMod 553919) ≠ 0 := by decide
theorem hpExp553919 : ¬ 553919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553933 : Nat.Prime 553933 := by norm_num
theorem hc1553933 : (K28Cubic.c1 : ZMod 553933) ≠ 0 := by decide
theorem hpExp553933 : ¬ 553933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553963 : Nat.Prime 553963 := by norm_num
theorem hc1553963 : (K28Cubic.c1 : ZMod 553963) ≠ 0 := by decide
theorem hpExp553963 : ¬ 553963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553981 : Nat.Prime 553981 := by norm_num
theorem hc1553981 : (K28Cubic.c1 : ZMod 553981) ≠ 0 := by decide
theorem hpExp553981 : ¬ 553981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp553991 : Nat.Prime 553991 := by norm_num
theorem hc1553991 : (K28Cubic.c1 : ZMod 553991) ≠ 0 := by decide
theorem hpExp553991 : ¬ 553991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 553991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554011 : Nat.Prime 554011 := by norm_num
theorem hc1554011 : (K28Cubic.c1 : ZMod 554011) ≠ 0 := by decide
theorem hpExp554011 : ¬ 554011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554051 : Nat.Prime 554051 := by norm_num
theorem hc1554051 : (K28Cubic.c1 : ZMod 554051) ≠ 0 := by decide
theorem hpExp554051 : ¬ 554051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554077 : Nat.Prime 554077 := by norm_num
theorem hc1554077 : (K28Cubic.c1 : ZMod 554077) ≠ 0 := by decide
theorem hpExp554077 : ¬ 554077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554087 : Nat.Prime 554087 := by norm_num
theorem hc1554087 : (K28Cubic.c1 : ZMod 554087) ≠ 0 := by decide
theorem hpExp554087 : ¬ 554087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554089 : Nat.Prime 554089 := by norm_num
theorem hc1554089 : (K28Cubic.c1 : ZMod 554089) ≠ 0 := by decide
theorem hpExp554089 : ¬ 554089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554123 : Nat.Prime 554123 := by norm_num
theorem hc1554123 : (K28Cubic.c1 : ZMod 554123) ≠ 0 := by decide
theorem hpExp554123 : ¬ 554123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554129 : Nat.Prime 554129 := by norm_num
theorem hc1554129 : (K28Cubic.c1 : ZMod 554129) ≠ 0 := by decide
theorem hpExp554129 : ¬ 554129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554137 : Nat.Prime 554137 := by norm_num
theorem hc1554137 : (K28Cubic.c1 : ZMod 554137) ≠ 0 := by decide
theorem hpExp554137 : ¬ 554137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554167 : Nat.Prime 554167 := by norm_num
theorem hc1554167 : (K28Cubic.c1 : ZMod 554167) ≠ 0 := by decide
theorem hpExp554167 : ¬ 554167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554179 : Nat.Prime 554179 := by norm_num
theorem hc1554179 : (K28Cubic.c1 : ZMod 554179) ≠ 0 := by decide
theorem hpExp554179 : ¬ 554179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554189 : Nat.Prime 554189 := by norm_num
theorem hc1554189 : (K28Cubic.c1 : ZMod 554189) ≠ 0 := by decide
theorem hpExp554189 : ¬ 554189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554207 : Nat.Prime 554207 := by norm_num
theorem hc1554207 : (K28Cubic.c1 : ZMod 554207) ≠ 0 := by decide
theorem hpExp554207 : ¬ 554207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554233 : Nat.Prime 554233 := by norm_num
theorem hc1554233 : (K28Cubic.c1 : ZMod 554233) ≠ 0 := by decide
theorem hpExp554233 : ¬ 554233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554237 : Nat.Prime 554237 := by norm_num
theorem hc1554237 : (K28Cubic.c1 : ZMod 554237) ≠ 0 := by decide
theorem hpExp554237 : ¬ 554237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554269 : Nat.Prime 554269 := by norm_num
theorem hc1554269 : (K28Cubic.c1 : ZMod 554269) ≠ 0 := by decide
theorem hpExp554269 : ¬ 554269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554293 : Nat.Prime 554293 := by norm_num
theorem hc1554293 : (K28Cubic.c1 : ZMod 554293) ≠ 0 := by decide
theorem hpExp554293 : ¬ 554293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554299 : Nat.Prime 554299 := by norm_num
theorem hc1554299 : (K28Cubic.c1 : ZMod 554299) ≠ 0 := by decide
theorem hpExp554299 : ¬ 554299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554347 : Nat.Prime 554347 := by norm_num
theorem hc1554347 : (K28Cubic.c1 : ZMod 554347) ≠ 0 := by decide
theorem hpExp554347 : ¬ 554347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554377 : Nat.Prime 554377 := by norm_num
theorem hc1554377 : (K28Cubic.c1 : ZMod 554377) ≠ 0 := by decide
theorem hpExp554377 : ¬ 554377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554383 : Nat.Prime 554383 := by norm_num
theorem hc1554383 : (K28Cubic.c1 : ZMod 554383) ≠ 0 := by decide
theorem hpExp554383 : ¬ 554383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554417 : Nat.Prime 554417 := by norm_num
theorem hc1554417 : (K28Cubic.c1 : ZMod 554417) ≠ 0 := by decide
theorem hpExp554417 : ¬ 554417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554419 : Nat.Prime 554419 := by norm_num
theorem hc1554419 : (K28Cubic.c1 : ZMod 554419) ≠ 0 := by decide
theorem hpExp554419 : ¬ 554419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554431 : Nat.Prime 554431 := by norm_num
theorem hc1554431 : (K28Cubic.c1 : ZMod 554431) ≠ 0 := by decide
theorem hpExp554431 : ¬ 554431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554453 : Nat.Prime 554453 := by norm_num
theorem hc1554453 : (K28Cubic.c1 : ZMod 554453) ≠ 0 := by decide
theorem hpExp554453 : ¬ 554453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554467 : Nat.Prime 554467 := by norm_num
theorem hc1554467 : (K28Cubic.c1 : ZMod 554467) ≠ 0 := by decide
theorem hpExp554467 : ¬ 554467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554503 : Nat.Prime 554503 := by norm_num
theorem hc1554503 : (K28Cubic.c1 : ZMod 554503) ≠ 0 := by decide
theorem hpExp554503 : ¬ 554503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554531 : Nat.Prime 554531 := by norm_num
theorem hc1554531 : (K28Cubic.c1 : ZMod 554531) ≠ 0 := by decide
theorem hpExp554531 : ¬ 554531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554569 : Nat.Prime 554569 := by norm_num
theorem hc1554569 : (K28Cubic.c1 : ZMod 554569) ≠ 0 := by decide
theorem hpExp554569 : ¬ 554569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554573 : Nat.Prime 554573 := by norm_num
theorem hc1554573 : (K28Cubic.c1 : ZMod 554573) ≠ 0 := by decide
theorem hpExp554573 : ¬ 554573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554597 : Nat.Prime 554597 := by norm_num
theorem hc1554597 : (K28Cubic.c1 : ZMod 554597) ≠ 0 := by decide
theorem hpExp554597 : ¬ 554597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554611 : Nat.Prime 554611 := by norm_num
theorem hc1554611 : (K28Cubic.c1 : ZMod 554611) ≠ 0 := by decide
theorem hpExp554611 : ¬ 554611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554633 : Nat.Prime 554633 := by norm_num
theorem hc1554633 : (K28Cubic.c1 : ZMod 554633) ≠ 0 := by decide
theorem hpExp554633 : ¬ 554633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554639 : Nat.Prime 554639 := by norm_num
theorem hc1554639 : (K28Cubic.c1 : ZMod 554639) ≠ 0 := by decide
theorem hpExp554639 : ¬ 554639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554641 : Nat.Prime 554641 := by norm_num
theorem hc1554641 : (K28Cubic.c1 : ZMod 554641) ≠ 0 := by decide
theorem hpExp554641 : ¬ 554641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554663 : Nat.Prime 554663 := by norm_num
theorem hc1554663 : (K28Cubic.c1 : ZMod 554663) ≠ 0 := by decide
theorem hpExp554663 : ¬ 554663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554677 : Nat.Prime 554677 := by norm_num
theorem hc1554677 : (K28Cubic.c1 : ZMod 554677) ≠ 0 := by decide
theorem hpExp554677 : ¬ 554677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554699 : Nat.Prime 554699 := by norm_num
theorem hc1554699 : (K28Cubic.c1 : ZMod 554699) ≠ 0 := by decide
theorem hpExp554699 : ¬ 554699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554707 : Nat.Prime 554707 := by norm_num
theorem hc1554707 : (K28Cubic.c1 : ZMod 554707) ≠ 0 := by decide
theorem hpExp554707 : ¬ 554707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554711 : Nat.Prime 554711 := by norm_num
theorem hc1554711 : (K28Cubic.c1 : ZMod 554711) ≠ 0 := by decide
theorem hpExp554711 : ¬ 554711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554731 : Nat.Prime 554731 := by norm_num
theorem hc1554731 : (K28Cubic.c1 : ZMod 554731) ≠ 0 := by decide
theorem hpExp554731 : ¬ 554731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554747 : Nat.Prime 554747 := by norm_num
theorem hc1554747 : (K28Cubic.c1 : ZMod 554747) ≠ 0 := by decide
theorem hpExp554747 : ¬ 554747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554753 : Nat.Prime 554753 := by norm_num
theorem hc1554753 : (K28Cubic.c1 : ZMod 554753) ≠ 0 := by decide
theorem hpExp554753 : ¬ 554753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554759 : Nat.Prime 554759 := by norm_num
theorem hc1554759 : (K28Cubic.c1 : ZMod 554759) ≠ 0 := by decide
theorem hpExp554759 : ¬ 554759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554767 : Nat.Prime 554767 := by norm_num
theorem hc1554767 : (K28Cubic.c1 : ZMod 554767) ≠ 0 := by decide
theorem hpExp554767 : ¬ 554767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554779 : Nat.Prime 554779 := by norm_num
theorem hc1554779 : (K28Cubic.c1 : ZMod 554779) ≠ 0 := by decide
theorem hpExp554779 : ¬ 554779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554789 : Nat.Prime 554789 := by norm_num
theorem hc1554789 : (K28Cubic.c1 : ZMod 554789) ≠ 0 := by decide
theorem hpExp554789 : ¬ 554789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554791 : Nat.Prime 554791 := by norm_num
theorem hc1554791 : (K28Cubic.c1 : ZMod 554791) ≠ 0 := by decide
theorem hpExp554791 : ¬ 554791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554797 : Nat.Prime 554797 := by norm_num
theorem hc1554797 : (K28Cubic.c1 : ZMod 554797) ≠ 0 := by decide
theorem hpExp554797 : ¬ 554797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block45312

/-- Raw-root certificates 45312 through 45567; original columns are stored explicitly. -/
def cert45312 : Fin 256 → RootCert := ![
  { original := ⟨45329, by norm_num⟩, p := 551233, hp := Block45312.hp551233, r := 517070, t := 79535, hrt := by decide, hc1 := Block45312.hc1551233, hpExp := Block45312.hpExp551233, ht := by decide },
  { original := ⟨45330, by norm_num⟩, p := 551269, hp := Block45312.hp551269, r := 402943, t := 68384, hrt := by decide, hc1 := Block45312.hc1551269, hpExp := Block45312.hpExp551269, ht := by decide },
  { original := ⟨45331, by norm_num⟩, p := 551281, hp := Block45312.hp551281, r := 536382, t := 498173, hrt := by decide, hc1 := Block45312.hc1551281, hpExp := Block45312.hpExp551281, ht := by decide },
  { original := ⟨45332, by norm_num⟩, p := 551297, hp := Block45312.hp551297, r := 343199, t := 37102, hrt := by decide, hc1 := Block45312.hc1551297, hpExp := Block45312.hpExp551297, ht := by decide },
  { original := ⟨45333, by norm_num⟩, p := 551339, hp := Block45312.hp551339, r := 254433, t := 516291, hrt := by decide, hc1 := Block45312.hc1551339, hpExp := Block45312.hpExp551339, ht := by decide },
  { original := ⟨45334, by norm_num⟩, p := 551381, hp := Block45312.hp551381, r := 320526, t := 64620, hrt := by decide, hc1 := Block45312.hc1551381, hpExp := Block45312.hpExp551381, ht := by decide },
  { original := ⟨45335, by norm_num⟩, p := 551407, hp := Block45312.hp551407, r := 14453, t := 72622, hrt := by decide, hc1 := Block45312.hc1551407, hpExp := Block45312.hpExp551407, ht := by decide },
  { original := ⟨45336, by norm_num⟩, p := 551423, hp := Block45312.hp551423, r := 262520, t := 179717, hrt := by decide, hc1 := Block45312.hc1551423, hpExp := Block45312.hpExp551423, ht := by decide },
  { original := ⟨45337, by norm_num⟩, p := 551461, hp := Block45312.hp551461, r := 284143, t := 337884, hrt := by decide, hc1 := Block45312.hc1551461, hpExp := Block45312.hpExp551461, ht := by decide },
  { original := ⟨45338, by norm_num⟩, p := 551461, hp := Block45312.hp551461, r := 293525, t := 266102, hrt := by decide, hc1 := Block45312.hc1551461, hpExp := Block45312.hpExp551461, ht := by decide },
  { original := ⟨45339, by norm_num⟩, p := 551461, hp := Block45312.hp551461, r := 405157, t := 498936, hrt := by decide, hc1 := Block45312.hc1551461, hpExp := Block45312.hpExp551461, ht := by decide },
  { original := ⟨45340, by norm_num⟩, p := 551483, hp := Block45312.hp551483, r := 239199, t := 388335, hrt := by decide, hc1 := Block45312.hc1551483, hpExp := Block45312.hpExp551483, ht := by decide },
  { original := ⟨45341, by norm_num⟩, p := 551489, hp := Block45312.hp551489, r := 175573, t := 310447, hrt := by decide, hc1 := Block45312.hc1551489, hpExp := Block45312.hpExp551489, ht := by decide },
  { original := ⟨45342, by norm_num⟩, p := 551503, hp := Block45312.hp551503, r := 410036, t := 12864, hrt := by decide, hc1 := Block45312.hc1551503, hpExp := Block45312.hpExp551503, ht := by decide },
  { original := ⟨45343, by norm_num⟩, p := 551569, hp := Block45312.hp551569, r := 16286, t := 479057, hrt := by decide, hc1 := Block45312.hc1551569, hpExp := Block45312.hpExp551569, ht := by decide },
  { original := ⟨45344, by norm_num⟩, p := 551581, hp := Block45312.hp551581, r := 518526, t := 157754, hrt := by decide, hc1 := Block45312.hc1551581, hpExp := Block45312.hpExp551581, ht := by decide },
  { original := ⟨45345, by norm_num⟩, p := 551587, hp := Block45312.hp551587, r := 356703, t := 201645, hrt := by decide, hc1 := Block45312.hc1551587, hpExp := Block45312.hpExp551587, ht := by decide },
  { original := ⟨45346, by norm_num⟩, p := 551651, hp := Block45312.hp551651, r := 119523, t := 495898, hrt := by decide, hc1 := Block45312.hc1551651, hpExp := Block45312.hpExp551651, ht := by decide },
  { original := ⟨45347, by norm_num⟩, p := 551653, hp := Block45312.hp551653, r := 35579, t := 186383, hrt := by decide, hc1 := Block45312.hc1551653, hpExp := Block45312.hpExp551653, ht := by decide },
  { original := ⟨45348, by norm_num⟩, p := 551653, hp := Block45312.hp551653, r := 50961, t := 400724, hrt := by decide, hc1 := Block45312.hc1551653, hpExp := Block45312.hpExp551653, ht := by decide },
  { original := ⟨45349, by norm_num⟩, p := 551653, hp := Block45312.hp551653, r := 421967, t := 516199, hrt := by decide, hc1 := Block45312.hc1551653, hpExp := Block45312.hpExp551653, ht := by decide },
  { original := ⟨45350, by norm_num⟩, p := 551659, hp := Block45312.hp551659, r := 216394, t := 74900, hrt := by decide, hc1 := Block45312.hc1551659, hpExp := Block45312.hpExp551659, ht := by decide },
  { original := ⟨45351, by norm_num⟩, p := 551659, hp := Block45312.hp551659, r := 370661, t := 404444, hrt := by decide, hc1 := Block45312.hc1551659, hpExp := Block45312.hpExp551659, ht := by decide },
  { original := ⟨45352, by norm_num⟩, p := 551659, hp := Block45312.hp551659, r := 397572, t := 72315, hrt := by decide, hc1 := Block45312.hc1551659, hpExp := Block45312.hpExp551659, ht := by decide },
  { original := ⟨45353, by norm_num⟩, p := 551671, hp := Block45312.hp551671, r := 77167, t := 177819, hrt := by decide, hc1 := Block45312.hc1551671, hpExp := Block45312.hpExp551671, ht := by decide },
  { original := ⟨45354, by norm_num⟩, p := 551689, hp := Block45312.hp551689, r := 284825, t := 402824, hrt := by decide, hc1 := Block45312.hc1551689, hpExp := Block45312.hpExp551689, ht := by decide },
  { original := ⟨45355, by norm_num⟩, p := 551693, hp := Block45312.hp551693, r := 492125, t := 36592, hrt := by decide, hc1 := Block45312.hc1551693, hpExp := Block45312.hpExp551693, ht := by decide },
  { original := ⟨45356, by norm_num⟩, p := 551713, hp := Block45312.hp551713, r := 330471, t := 6712, hrt := by decide, hc1 := Block45312.hc1551713, hpExp := Block45312.hpExp551713, ht := by decide },
  { original := ⟨45357, by norm_num⟩, p := 551717, hp := Block45312.hp551717, r := 543517, t := 348828, hrt := by decide, hc1 := Block45312.hc1551717, hpExp := Block45312.hpExp551717, ht := by decide },
  { original := ⟨45358, by norm_num⟩, p := 551723, hp := Block45312.hp551723, r := 93937, t := 320578, hrt := by decide, hc1 := Block45312.hc1551723, hpExp := Block45312.hpExp551723, ht := by decide },
  { original := ⟨45359, by norm_num⟩, p := 551729, hp := Block45312.hp551729, r := 355913, t := 145044, hrt := by decide, hc1 := Block45312.hc1551729, hpExp := Block45312.hpExp551729, ht := by decide },
  { original := ⟨45360, by norm_num⟩, p := 551731, hp := Block45312.hp551731, r := 289641, t := 6867, hrt := by decide, hc1 := Block45312.hc1551731, hpExp := Block45312.hpExp551731, ht := by decide },
  { original := ⟨45361, by norm_num⟩, p := 551743, hp := Block45312.hp551743, r := 393996, t := 132481, hrt := by decide, hc1 := Block45312.hc1551743, hpExp := Block45312.hpExp551743, ht := by decide },
  { original := ⟨45362, by norm_num⟩, p := 551753, hp := Block45312.hp551753, r := 30682, t := 206158, hrt := by decide, hc1 := Block45312.hc1551753, hpExp := Block45312.hpExp551753, ht := by decide },
  { original := ⟨45363, by norm_num⟩, p := 551767, hp := Block45312.hp551767, r := 491545, t := 130761, hrt := by decide, hc1 := Block45312.hc1551767, hpExp := Block45312.hpExp551767, ht := by decide },
  { original := ⟨45364, by norm_num⟩, p := 551773, hp := Block45312.hp551773, r := 85123, t := 283090, hrt := by decide, hc1 := Block45312.hc1551773, hpExp := Block45312.hpExp551773, ht := by decide },
  { original := ⟨45365, by norm_num⟩, p := 551773, hp := Block45312.hp551773, r := 479782, t := 122622, hrt := by decide, hc1 := Block45312.hc1551773, hpExp := Block45312.hpExp551773, ht := by decide },
  { original := ⟨45366, by norm_num⟩, p := 551773, hp := Block45312.hp551773, r := 512077, t := 146061, hrt := by decide, hc1 := Block45312.hc1551773, hpExp := Block45312.hpExp551773, ht := by decide },
  { original := ⟨45367, by norm_num⟩, p := 551801, hp := Block45312.hp551801, r := 58104, t := 129011, hrt := by decide, hc1 := Block45312.hc1551801, hpExp := Block45312.hpExp551801, ht := by decide },
  { original := ⟨45368, by norm_num⟩, p := 551861, hp := Block45312.hp551861, r := 37972, t := 257643, hrt := by decide, hc1 := Block45312.hc1551861, hpExp := Block45312.hpExp551861, ht := by decide },
  { original := ⟨45369, by norm_num⟩, p := 551909, hp := Block45312.hp551909, r := 171272, t := 157262, hrt := by decide, hc1 := Block45312.hc1551909, hpExp := Block45312.hpExp551909, ht := by decide },
  { original := ⟨45370, by norm_num⟩, p := 551909, hp := Block45312.hp551909, r := 255642, t := 532272, hrt := by decide, hc1 := Block45312.hc1551909, hpExp := Block45312.hpExp551909, ht := by decide },
  { original := ⟨45371, by norm_num⟩, p := 551909, hp := Block45312.hp551909, r := 405659, t := 414284, hrt := by decide, hc1 := Block45312.hc1551909, hpExp := Block45312.hpExp551909, ht := by decide },
  { original := ⟨45372, by norm_num⟩, p := 551917, hp := Block45312.hp551917, r := 550570, t := 126509, hrt := by decide, hc1 := Block45312.hc1551917, hpExp := Block45312.hpExp551917, ht := by decide },
  { original := ⟨45373, by norm_num⟩, p := 551951, hp := Block45312.hp551951, r := 541249, t := 312002, hrt := by decide, hc1 := Block45312.hc1551951, hpExp := Block45312.hpExp551951, ht := by decide },
  { original := ⟨45374, by norm_num⟩, p := 551959, hp := Block45312.hp551959, r := 16430, t := 429223, hrt := by decide, hc1 := Block45312.hc1551959, hpExp := Block45312.hpExp551959, ht := by decide },
  { original := ⟨45375, by norm_num⟩, p := 552011, hp := Block45312.hp552011, r := 65434, t := 145467, hrt := by decide, hc1 := Block45312.hc1552011, hpExp := Block45312.hpExp552011, ht := by decide },
  { original := ⟨45376, by norm_num⟩, p := 552011, hp := Block45312.hp552011, r := 365606, t := 92479, hrt := by decide, hc1 := Block45312.hc1552011, hpExp := Block45312.hpExp552011, ht := by decide },
  { original := ⟨45377, by norm_num⟩, p := 552011, hp := Block45312.hp552011, r := 406841, t := 314065, hrt := by decide, hc1 := Block45312.hc1552011, hpExp := Block45312.hpExp552011, ht := by decide },
  { original := ⟨45378, by norm_num⟩, p := 552029, hp := Block45312.hp552029, r := 325869, t := 3830, hrt := by decide, hc1 := Block45312.hc1552029, hpExp := Block45312.hpExp552029, ht := by decide },
  { original := ⟨45379, by norm_num⟩, p := 552031, hp := Block45312.hp552031, r := 208589, t := 282032, hrt := by decide, hc1 := Block45312.hc1552031, hpExp := Block45312.hpExp552031, ht := by decide },
  { original := ⟨45380, by norm_num⟩, p := 552047, hp := Block45312.hp552047, r := 29893, t := 496441, hrt := by decide, hc1 := Block45312.hc1552047, hpExp := Block45312.hpExp552047, ht := by decide },
  { original := ⟨45381, by norm_num⟩, p := 552053, hp := Block45312.hp552053, r := 189821, t := 42033, hrt := by decide, hc1 := Block45312.hc1552053, hpExp := Block45312.hpExp552053, ht := by decide },
  { original := ⟨45382, by norm_num⟩, p := 552053, hp := Block45312.hp552053, r := 261518, t := 160473, hrt := by decide, hc1 := Block45312.hc1552053, hpExp := Block45312.hpExp552053, ht := by decide },
  { original := ⟨45383, by norm_num⟩, p := 552053, hp := Block45312.hp552053, r := 392445, t := 349547, hrt := by decide, hc1 := Block45312.hc1552053, hpExp := Block45312.hpExp552053, ht := by decide },
  { original := ⟨45384, by norm_num⟩, p := 552091, hp := Block45312.hp552091, r := 166746, t := 96042, hrt := by decide, hc1 := Block45312.hc1552091, hpExp := Block45312.hpExp552091, ht := by decide },
  { original := ⟨45385, by norm_num⟩, p := 552107, hp := Block45312.hp552107, r := 140271, t := 196281, hrt := by decide, hc1 := Block45312.hc1552107, hpExp := Block45312.hpExp552107, ht := by decide },
  { original := ⟨45386, by norm_num⟩, p := 552127, hp := Block45312.hp552127, r := 425196, t := 292544, hrt := by decide, hc1 := Block45312.hc1552127, hpExp := Block45312.hpExp552127, ht := by decide },
  { original := ⟨45387, by norm_num⟩, p := 552179, hp := Block45312.hp552179, r := 520164, t := 410636, hrt := by decide, hc1 := Block45312.hc1552179, hpExp := Block45312.hpExp552179, ht := by decide },
  { original := ⟨45388, by norm_num⟩, p := 552193, hp := Block45312.hp552193, r := 528579, t := 226903, hrt := by decide, hc1 := Block45312.hc1552193, hpExp := Block45312.hpExp552193, ht := by decide },
  { original := ⟨45389, by norm_num⟩, p := 552217, hp := Block45312.hp552217, r := 496658, t := 208319, hrt := by decide, hc1 := Block45312.hc1552217, hpExp := Block45312.hpExp552217, ht := by decide },
  { original := ⟨45390, by norm_num⟩, p := 552239, hp := Block45312.hp552239, r := 253736, t := 193727, hrt := by decide, hc1 := Block45312.hc1552239, hpExp := Block45312.hpExp552239, ht := by decide },
  { original := ⟨45391, by norm_num⟩, p := 552241, hp := Block45312.hp552241, r := 521413, t := 321249, hrt := by decide, hc1 := Block45312.hc1552241, hpExp := Block45312.hpExp552241, ht := by decide },
  { original := ⟨45392, by norm_num⟩, p := 552259, hp := Block45312.hp552259, r := 77164, t := 299225, hrt := by decide, hc1 := Block45312.hc1552259, hpExp := Block45312.hpExp552259, ht := by decide },
  { original := ⟨45393, by norm_num⟩, p := 552259, hp := Block45312.hp552259, r := 270902, t := 347403, hrt := by decide, hc1 := Block45312.hc1552259, hpExp := Block45312.hpExp552259, ht := by decide },
  { original := ⟨45394, by norm_num⟩, p := 552259, hp := Block45312.hp552259, r := 299444, t := 457890, hrt := by decide, hc1 := Block45312.hc1552259, hpExp := Block45312.hpExp552259, ht := by decide },
  { original := ⟨45395, by norm_num⟩, p := 552263, hp := Block45312.hp552263, r := 414184, t := 198519, hrt := by decide, hc1 := Block45312.hc1552263, hpExp := Block45312.hpExp552263, ht := by decide },
  { original := ⟨45396, by norm_num⟩, p := 552271, hp := Block45312.hp552271, r := 108277, t := 180968, hrt := by decide, hc1 := Block45312.hc1552271, hpExp := Block45312.hpExp552271, ht := by decide },
  { original := ⟨45397, by norm_num⟩, p := 552271, hp := Block45312.hp552271, r := 259433, t := 461590, hrt := by decide, hc1 := Block45312.hc1552271, hpExp := Block45312.hpExp552271, ht := by decide },
  { original := ⟨45398, by norm_num⟩, p := 552271, hp := Block45312.hp552271, r := 395742, t := 461984, hrt := by decide, hc1 := Block45312.hc1552271, hpExp := Block45312.hpExp552271, ht := by decide },
  { original := ⟨45399, by norm_num⟩, p := 552283, hp := Block45312.hp552283, r := 546963, t := 100661, hrt := by decide, hc1 := Block45312.hc1552283, hpExp := Block45312.hpExp552283, ht := by decide },
  { original := ⟨45400, by norm_num⟩, p := 552301, hp := Block45312.hp552301, r := 13121, t := 352464, hrt := by decide, hc1 := Block45312.hc1552301, hpExp := Block45312.hpExp552301, ht := by decide },
  { original := ⟨45401, by norm_num⟩, p := 552301, hp := Block45312.hp552301, r := 209417, t := 328989, hrt := by decide, hc1 := Block45312.hc1552301, hpExp := Block45312.hpExp552301, ht := by decide },
  { original := ⟨45402, by norm_num⟩, p := 552301, hp := Block45312.hp552301, r := 349854, t := 423149, hrt := by decide, hc1 := Block45312.hc1552301, hpExp := Block45312.hpExp552301, ht := by decide },
  { original := ⟨45403, by norm_num⟩, p := 552317, hp := Block45312.hp552317, r := 25739, t := 153991, hrt := by decide, hc1 := Block45312.hc1552317, hpExp := Block45312.hpExp552317, ht := by decide },
  { original := ⟨45404, by norm_num⟩, p := 552341, hp := Block45312.hp552341, r := 289698, t := 119140, hrt := by decide, hc1 := Block45312.hc1552341, hpExp := Block45312.hpExp552341, ht := by decide },
  { original := ⟨45405, by norm_num⟩, p := 552353, hp := Block45312.hp552353, r := 159773, t := 107914, hrt := by decide, hc1 := Block45312.hc1552353, hpExp := Block45312.hpExp552353, ht := by decide },
  { original := ⟨45406, by norm_num⟩, p := 552379, hp := Block45312.hp552379, r := 40994, t := 317330, hrt := by decide, hc1 := Block45312.hc1552379, hpExp := Block45312.hpExp552379, ht := by decide },
  { original := ⟨45407, by norm_num⟩, p := 552379, hp := Block45312.hp552379, r := 319287, t := 232606, hrt := by decide, hc1 := Block45312.hc1552379, hpExp := Block45312.hpExp552379, ht := by decide },
  { original := ⟨45408, by norm_num⟩, p := 552379, hp := Block45312.hp552379, r := 493501, t := 2443, hrt := by decide, hc1 := Block45312.hc1552379, hpExp := Block45312.hpExp552379, ht := by decide },
  { original := ⟨45409, by norm_num⟩, p := 552401, hp := Block45312.hp552401, r := 135922, t := 67449, hrt := by decide, hc1 := Block45312.hc1552401, hpExp := Block45312.hpExp552401, ht := by decide },
  { original := ⟨45410, by norm_num⟩, p := 552481, hp := Block45312.hp552481, r := 159647, t := 96081, hrt := by decide, hc1 := Block45312.hc1552481, hpExp := Block45312.hpExp552481, ht := by decide },
  { original := ⟨45411, by norm_num⟩, p := 552491, hp := Block45312.hp552491, r := 288169, t := 123857, hrt := by decide, hc1 := Block45312.hc1552491, hpExp := Block45312.hpExp552491, ht := by decide },
  { original := ⟨45412, by norm_num⟩, p := 552511, hp := Block45312.hp552511, r := 198920, t := 530435, hrt := by decide, hc1 := Block45312.hc1552511, hpExp := Block45312.hpExp552511, ht := by decide },
  { original := ⟨45413, by norm_num⟩, p := 552523, hp := Block45312.hp552523, r := 91020, t := 358233, hrt := by decide, hc1 := Block45312.hc1552523, hpExp := Block45312.hpExp552523, ht := by decide },
  { original := ⟨45414, by norm_num⟩, p := 552523, hp := Block45312.hp552523, r := 474166, t := 441397, hrt := by decide, hc1 := Block45312.hc1552523, hpExp := Block45312.hpExp552523, ht := by decide },
  { original := ⟨45415, by norm_num⟩, p := 552523, hp := Block45312.hp552523, r := 535968, t := 305416, hrt := by decide, hc1 := Block45312.hc1552523, hpExp := Block45312.hpExp552523, ht := by decide },
  { original := ⟨45416, by norm_num⟩, p := 552581, hp := Block45312.hp552581, r := 391865, t := 234085, hrt := by decide, hc1 := Block45312.hc1552581, hpExp := Block45312.hpExp552581, ht := by decide },
  { original := ⟨45417, by norm_num⟩, p := 552583, hp := Block45312.hp552583, r := 401227, t := 244177, hrt := by decide, hc1 := Block45312.hc1552583, hpExp := Block45312.hpExp552583, ht := by decide },
  { original := ⟨45418, by norm_num⟩, p := 552649, hp := Block45312.hp552649, r := 251858, t := 139806, hrt := by decide, hc1 := Block45312.hc1552649, hpExp := Block45312.hpExp552649, ht := by decide },
  { original := ⟨45419, by norm_num⟩, p := 552677, hp := Block45312.hp552677, r := 464946, t := 112968, hrt := by decide, hc1 := Block45312.hc1552677, hpExp := Block45312.hpExp552677, ht := by decide },
  { original := ⟨45420, by norm_num⟩, p := 552703, hp := Block45312.hp552703, r := 280146, t := 335267, hrt := by decide, hc1 := Block45312.hc1552703, hpExp := Block45312.hpExp552703, ht := by decide },
  { original := ⟨45421, by norm_num⟩, p := 552707, hp := Block45312.hp552707, r := 4934, t := 547742, hrt := by decide, hc1 := Block45312.hc1552707, hpExp := Block45312.hpExp552707, ht := by decide },
  { original := ⟨45422, by norm_num⟩, p := 552709, hp := Block45312.hp552709, r := 104136, t := 543317, hrt := by decide, hc1 := Block45312.hc1552709, hpExp := Block45312.hpExp552709, ht := by decide },
  { original := ⟨45423, by norm_num⟩, p := 552709, hp := Block45312.hp552709, r := 223669, t := 75018, hrt := by decide, hc1 := Block45312.hc1552709, hpExp := Block45312.hpExp552709, ht := by decide },
  { original := ⟨45424, by norm_num⟩, p := 552709, hp := Block45312.hp552709, r := 434520, t := 487083, hrt := by decide, hc1 := Block45312.hc1552709, hpExp := Block45312.hpExp552709, ht := by decide },
  { original := ⟨45425, by norm_num⟩, p := 552749, hp := Block45312.hp552749, r := 19310, t := 370392, hrt := by decide, hc1 := Block45312.hc1552749, hpExp := Block45312.hpExp552749, ht := by decide },
  { original := ⟨45426, by norm_num⟩, p := 552749, hp := Block45312.hp552749, r := 88769, t := 57279, hrt := by decide, hc1 := Block45312.hc1552749, hpExp := Block45312.hpExp552749, ht := by decide },
  { original := ⟨45427, by norm_num⟩, p := 552749, hp := Block45312.hp552749, r := 517465, t := 125078, hrt := by decide, hc1 := Block45312.hc1552749, hpExp := Block45312.hpExp552749, ht := by decide },
  { original := ⟨45428, by norm_num⟩, p := 552757, hp := Block45312.hp552757, r := 263292, t := 511296, hrt := by decide, hc1 := Block45312.hc1552757, hpExp := Block45312.hpExp552757, ht := by decide },
  { original := ⟨45429, by norm_num⟩, p := 552787, hp := Block45312.hp552787, r := 96442, t := 371322, hrt := by decide, hc1 := Block45312.hc1552787, hpExp := Block45312.hpExp552787, ht := by decide },
  { original := ⟨45430, by norm_num⟩, p := 552787, hp := Block45312.hp552787, r := 132593, t := 59560, hrt := by decide, hc1 := Block45312.hc1552787, hpExp := Block45312.hpExp552787, ht := by decide },
  { original := ⟨45431, by norm_num⟩, p := 552787, hp := Block45312.hp552787, r := 135270, t := 121905, hrt := by decide, hc1 := Block45312.hc1552787, hpExp := Block45312.hpExp552787, ht := by decide },
  { original := ⟨45432, by norm_num⟩, p := 552791, hp := Block45312.hp552791, r := 152580, t := 272726, hrt := by decide, hc1 := Block45312.hc1552791, hpExp := Block45312.hpExp552791, ht := by decide },
  { original := ⟨45433, by norm_num⟩, p := 552793, hp := Block45312.hp552793, r := 507327, t := 448858, hrt := by decide, hc1 := Block45312.hc1552793, hpExp := Block45312.hpExp552793, ht := by decide },
  { original := ⟨45434, by norm_num⟩, p := 552809, hp := Block45312.hp552809, r := 511921, t := 420608, hrt := by decide, hc1 := Block45312.hc1552809, hpExp := Block45312.hpExp552809, ht := by decide },
  { original := ⟨45435, by norm_num⟩, p := 552821, hp := Block45312.hp552821, r := 203287, t := 517269, hrt := by decide, hc1 := Block45312.hc1552821, hpExp := Block45312.hpExp552821, ht := by decide },
  { original := ⟨45436, by norm_num⟩, p := 552883, hp := Block45312.hp552883, r := 302159, t := 192282, hrt := by decide, hc1 := Block45312.hc1552883, hpExp := Block45312.hpExp552883, ht := by decide },
  { original := ⟨45437, by norm_num⟩, p := 552883, hp := Block45312.hp552883, r := 458309, t := 173721, hrt := by decide, hc1 := Block45312.hc1552883, hpExp := Block45312.hpExp552883, ht := by decide },
  { original := ⟨45438, by norm_num⟩, p := 552883, hp := Block45312.hp552883, r := 518912, t := 186880, hrt := by decide, hc1 := Block45312.hc1552883, hpExp := Block45312.hpExp552883, ht := by decide },
  { original := ⟨45439, by norm_num⟩, p := 552887, hp := Block45312.hp552887, r := 172296, t := 494667, hrt := by decide, hc1 := Block45312.hc1552887, hpExp := Block45312.hpExp552887, ht := by decide },
  { original := ⟨45440, by norm_num⟩, p := 552913, hp := Block45312.hp552913, r := 334639, t := 185248, hrt := by decide, hc1 := Block45312.hc1552913, hpExp := Block45312.hpExp552913, ht := by decide },
  { original := ⟨45441, by norm_num⟩, p := 552917, hp := Block45312.hp552917, r := 186522, t := 32735, hrt := by decide, hc1 := Block45312.hc1552917, hpExp := Block45312.hpExp552917, ht := by decide },
  { original := ⟨45442, by norm_num⟩, p := 552971, hp := Block45312.hp552971, r := 268973, t := 87864, hrt := by decide, hc1 := Block45312.hc1552971, hpExp := Block45312.hpExp552971, ht := by decide },
  { original := ⟨45443, by norm_num⟩, p := 552991, hp := Block45312.hp552991, r := 301914, t := 169501, hrt := by decide, hc1 := Block45312.hc1552991, hpExp := Block45312.hpExp552991, ht := by decide },
  { original := ⟨45444, by norm_num⟩, p := 552991, hp := Block45312.hp552991, r := 332236, t := 145217, hrt := by decide, hc1 := Block45312.hc1552991, hpExp := Block45312.hpExp552991, ht := by decide },
  { original := ⟨45445, by norm_num⟩, p := 552991, hp := Block45312.hp552991, r := 440937, t := 238273, hrt := by decide, hc1 := Block45312.hc1552991, hpExp := Block45312.hpExp552991, ht := by decide },
  { original := ⟨45446, by norm_num⟩, p := 553013, hp := Block45312.hp553013, r := 376471, t := 500313, hrt := by decide, hc1 := Block45312.hc1553013, hpExp := Block45312.hpExp553013, ht := by decide },
  { original := ⟨45447, by norm_num⟩, p := 553037, hp := Block45312.hp553037, r := 334068, t := 87677, hrt := by decide, hc1 := Block45312.hc1553037, hpExp := Block45312.hpExp553037, ht := by decide },
  { original := ⟨45448, by norm_num⟩, p := 553043, hp := Block45312.hp553043, r := 378794, t := 292163, hrt := by decide, hc1 := Block45312.hc1553043, hpExp := Block45312.hpExp553043, ht := by decide },
  { original := ⟨45449, by norm_num⟩, p := 553057, hp := Block45312.hp553057, r := 119776, t := 235788, hrt := by decide, hc1 := Block45312.hc1553057, hpExp := Block45312.hpExp553057, ht := by decide },
  { original := ⟨45450, by norm_num⟩, p := 553073, hp := Block45312.hp553073, r := 273673, t := 525797, hrt := by decide, hc1 := Block45312.hc1553073, hpExp := Block45312.hpExp553073, ht := by decide },
  { original := ⟨45451, by norm_num⟩, p := 553093, hp := Block45312.hp553093, r := 476622, t := 17603, hrt := by decide, hc1 := Block45312.hc1553093, hpExp := Block45312.hpExp553093, ht := by decide },
  { original := ⟨45452, by norm_num⟩, p := 553123, hp := Block45312.hp553123, r := 398586, t := 449199, hrt := by decide, hc1 := Block45312.hc1553123, hpExp := Block45312.hpExp553123, ht := by decide },
  { original := ⟨45453, by norm_num⟩, p := 553141, hp := Block45312.hp553141, r := 179772, t := 175003, hrt := by decide, hc1 := Block45312.hc1553141, hpExp := Block45312.hpExp553141, ht := by decide },
  { original := ⟨45454, by norm_num⟩, p := 553153, hp := Block45312.hp553153, r := 476617, t := 184387, hrt := by decide, hc1 := Block45312.hc1553153, hpExp := Block45312.hpExp553153, ht := by decide },
  { original := ⟨45455, by norm_num⟩, p := 553193, hp := Block45312.hp553193, r := 140362, t := 344729, hrt := by decide, hc1 := Block45312.hc1553193, hpExp := Block45312.hpExp553193, ht := by decide },
  { original := ⟨45456, by norm_num⟩, p := 553207, hp := Block45312.hp553207, r := 48358, t := 116112, hrt := by decide, hc1 := Block45312.hc1553207, hpExp := Block45312.hpExp553207, ht := by decide },
  { original := ⟨45457, by norm_num⟩, p := 553207, hp := Block45312.hp553207, r := 127778, t := 399879, hrt := by decide, hc1 := Block45312.hc1553207, hpExp := Block45312.hpExp553207, ht := by decide },
  { original := ⟨45458, by norm_num⟩, p := 553207, hp := Block45312.hp553207, r := 354787, t := 37216, hrt := by decide, hc1 := Block45312.hc1553207, hpExp := Block45312.hpExp553207, ht := by decide },
  { original := ⟨45459, by norm_num⟩, p := 553211, hp := Block45312.hp553211, r := 168513, t := 475207, hrt := by decide, hc1 := Block45312.hc1553211, hpExp := Block45312.hpExp553211, ht := by decide },
  { original := ⟨45460, by norm_num⟩, p := 553229, hp := Block45312.hp553229, r := 4111, t := 41025, hrt := by decide, hc1 := Block45312.hc1553229, hpExp := Block45312.hpExp553229, ht := by decide },
  { original := ⟨45461, by norm_num⟩, p := 553277, hp := Block45312.hp553277, r := 333729, t := 295445, hrt := by decide, hc1 := Block45312.hc1553277, hpExp := Block45312.hpExp553277, ht := by decide },
  { original := ⟨45462, by norm_num⟩, p := 553279, hp := Block45312.hp553279, r := 1527, t := 34668, hrt := by decide, hc1 := Block45312.hc1553279, hpExp := Block45312.hpExp553279, ht := by decide },
  { original := ⟨45463, by norm_num⟩, p := 553279, hp := Block45312.hp553279, r := 64633, t := 246116, hrt := by decide, hc1 := Block45312.hc1553279, hpExp := Block45312.hpExp553279, ht := by decide },
  { original := ⟨45464, by norm_num⟩, p := 553279, hp := Block45312.hp553279, r := 178191, t := 272495, hrt := by decide, hc1 := Block45312.hc1553279, hpExp := Block45312.hpExp553279, ht := by decide },
  { original := ⟨45465, by norm_num⟩, p := 553363, hp := Block45312.hp553363, r := 151812, t := 156686, hrt := by decide, hc1 := Block45312.hc1553363, hpExp := Block45312.hpExp553363, ht := by decide },
  { original := ⟨45466, by norm_num⟩, p := 553363, hp := Block45312.hp553363, r := 410833, t := 149733, hrt := by decide, hc1 := Block45312.hc1553363, hpExp := Block45312.hpExp553363, ht := by decide },
  { original := ⟨45467, by norm_num⟩, p := 553363, hp := Block45312.hp553363, r := 546048, t := 246944, hrt := by decide, hc1 := Block45312.hc1553363, hpExp := Block45312.hpExp553363, ht := by decide },
  { original := ⟨45468, by norm_num⟩, p := 553369, hp := Block45312.hp553369, r := 59413, t := 371854, hrt := by decide, hc1 := Block45312.hc1553369, hpExp := Block45312.hpExp553369, ht := by decide },
  { original := ⟨45469, by norm_num⟩, p := 553369, hp := Block45312.hp553369, r := 248277, t := 16298, hrt := by decide, hc1 := Block45312.hc1553369, hpExp := Block45312.hpExp553369, ht := by decide },
  { original := ⟨45470, by norm_num⟩, p := 553369, hp := Block45312.hp553369, r := 256915, t := 165217, hrt := by decide, hc1 := Block45312.hc1553369, hpExp := Block45312.hpExp553369, ht := by decide },
  { original := ⟨45471, by norm_num⟩, p := 553439, hp := Block45312.hp553439, r := 430384, t := 485210, hrt := by decide, hc1 := Block45312.hc1553439, hpExp := Block45312.hpExp553439, ht := by decide },
  { original := ⟨45472, by norm_num⟩, p := 553447, hp := Block45312.hp553447, r := 549704, t := 238820, hrt := by decide, hc1 := Block45312.hc1553447, hpExp := Block45312.hpExp553447, ht := by decide },
  { original := ⟨45473, by norm_num⟩, p := 553457, hp := Block45312.hp553457, r := 360874, t := 288469, hrt := by decide, hc1 := Block45312.hc1553457, hpExp := Block45312.hpExp553457, ht := by decide },
  { original := ⟨45474, by norm_num⟩, p := 553463, hp := Block45312.hp553463, r := 259747, t := 332128, hrt := by decide, hc1 := Block45312.hc1553463, hpExp := Block45312.hpExp553463, ht := by decide },
  { original := ⟨45475, by norm_num⟩, p := 553471, hp := Block45312.hp553471, r := 105214, t := 52193, hrt := by decide, hc1 := Block45312.hc1553471, hpExp := Block45312.hpExp553471, ht := by decide },
  { original := ⟨45476, by norm_num⟩, p := 553481, hp := Block45312.hp553481, r := 136505, t := 14253, hrt := by decide, hc1 := Block45312.hc1553481, hpExp := Block45312.hpExp553481, ht := by decide },
  { original := ⟨45477, by norm_num⟩, p := 553481, hp := Block45312.hp553481, r := 218186, t := 175466, hrt := by decide, hc1 := Block45312.hc1553481, hpExp := Block45312.hpExp553481, ht := by decide },
  { original := ⟨45478, by norm_num⟩, p := 553481, hp := Block45312.hp553481, r := 362873, t := 363762, hrt := by decide, hc1 := Block45312.hc1553481, hpExp := Block45312.hpExp553481, ht := by decide },
  { original := ⟨45479, by norm_num⟩, p := 553513, hp := Block45312.hp553513, r := 401299, t := 66695, hrt := by decide, hc1 := Block45312.hc1553513, hpExp := Block45312.hpExp553513, ht := by decide },
  { original := ⟨45480, by norm_num⟩, p := 553517, hp := Block45312.hp553517, r := 36158, t := 22433, hrt := by decide, hc1 := Block45312.hc1553517, hpExp := Block45312.hpExp553517, ht := by decide },
  { original := ⟨45481, by norm_num⟩, p := 553529, hp := Block45312.hp553529, r := 170183, t := 431778, hrt := by decide, hc1 := Block45312.hc1553529, hpExp := Block45312.hpExp553529, ht := by decide },
  { original := ⟨45482, by norm_num⟩, p := 553529, hp := Block45312.hp553529, r := 184761, t := 223390, hrt := by decide, hc1 := Block45312.hc1553529, hpExp := Block45312.hpExp553529, ht := by decide },
  { original := ⟨45483, by norm_num⟩, p := 553529, hp := Block45312.hp553529, r := 524415, t := 451890, hrt := by decide, hc1 := Block45312.hc1553529, hpExp := Block45312.hpExp553529, ht := by decide },
  { original := ⟨45484, by norm_num⟩, p := 553561, hp := Block45312.hp553561, r := 524556, t := 298666, hrt := by decide, hc1 := Block45312.hc1553561, hpExp := Block45312.hpExp553561, ht := by decide },
  { original := ⟨45485, by norm_num⟩, p := 553573, hp := Block45312.hp553573, r := 53257, t := 170240, hrt := by decide, hc1 := Block45312.hc1553573, hpExp := Block45312.hpExp553573, ht := by decide },
  { original := ⟨45486, by norm_num⟩, p := 553591, hp := Block45312.hp553591, r := 431795, t := 456896, hrt := by decide, hc1 := Block45312.hc1553591, hpExp := Block45312.hpExp553591, ht := by decide },
  { original := ⟨45487, by norm_num⟩, p := 553601, hp := Block45312.hp553601, r := 128152, t := 368004, hrt := by decide, hc1 := Block45312.hc1553601, hpExp := Block45312.hpExp553601, ht := by decide },
  { original := ⟨45488, by norm_num⟩, p := 553607, hp := Block45312.hp553607, r := 13704, t := 218934, hrt := by decide, hc1 := Block45312.hc1553607, hpExp := Block45312.hpExp553607, ht := by decide },
  { original := ⟨45489, by norm_num⟩, p := 553649, hp := Block45312.hp553649, r := 187464, t := 296968, hrt := by decide, hc1 := Block45312.hc1553649, hpExp := Block45312.hpExp553649, ht := by decide },
  { original := ⟨45490, by norm_num⟩, p := 553667, hp := Block45312.hp553667, r := 194004, t := 83687, hrt := by decide, hc1 := Block45312.hc1553667, hpExp := Block45312.hpExp553667, ht := by decide },
  { original := ⟨45491, by norm_num⟩, p := 553681, hp := Block45312.hp553681, r := 446796, t := 265131, hrt := by decide, hc1 := Block45312.hc1553681, hpExp := Block45312.hpExp553681, ht := by decide },
  { original := ⟨45492, by norm_num⟩, p := 553699, hp := Block45312.hp553699, r := 15895, t := 375958, hrt := by decide, hc1 := Block45312.hc1553699, hpExp := Block45312.hpExp553699, ht := by decide },
  { original := ⟨45493, by norm_num⟩, p := 553699, hp := Block45312.hp553699, r := 170983, t := 111666, hrt := by decide, hc1 := Block45312.hc1553699, hpExp := Block45312.hpExp553699, ht := by decide },
  { original := ⟨45494, by norm_num⟩, p := 553699, hp := Block45312.hp553699, r := 526471, t := 66075, hrt := by decide, hc1 := Block45312.hc1553699, hpExp := Block45312.hpExp553699, ht := by decide },
  { original := ⟨45495, by norm_num⟩, p := 553703, hp := Block45312.hp553703, r := 34902, t := 310927, hrt := by decide, hc1 := Block45312.hc1553703, hpExp := Block45312.hpExp553703, ht := by decide },
  { original := ⟨45496, by norm_num⟩, p := 553703, hp := Block45312.hp553703, r := 352337, t := 315876, hrt := by decide, hc1 := Block45312.hc1553703, hpExp := Block45312.hpExp553703, ht := by decide },
  { original := ⟨45497, by norm_num⟩, p := 553703, hp := Block45312.hp553703, r := 415899, t := 480603, hrt := by decide, hc1 := Block45312.hc1553703, hpExp := Block45312.hpExp553703, ht := by decide },
  { original := ⟨45498, by norm_num⟩, p := 553727, hp := Block45312.hp553727, r := 40829, t := 535489, hrt := by decide, hc1 := Block45312.hc1553727, hpExp := Block45312.hpExp553727, ht := by decide },
  { original := ⟨45499, by norm_num⟩, p := 553747, hp := Block45312.hp553747, r := 332859, t := 177215, hrt := by decide, hc1 := Block45312.hc1553747, hpExp := Block45312.hpExp553747, ht := by decide },
  { original := ⟨45500, by norm_num⟩, p := 553757, hp := Block45312.hp553757, r := 360310, t := 56610, hrt := by decide, hc1 := Block45312.hc1553757, hpExp := Block45312.hpExp553757, ht := by decide },
  { original := ⟨45501, by norm_num⟩, p := 553759, hp := Block45312.hp553759, r := 166419, t := 80574, hrt := by decide, hc1 := Block45312.hc1553759, hpExp := Block45312.hpExp553759, ht := by decide },
  { original := ⟨45502, by norm_num⟩, p := 553769, hp := Block45312.hp553769, r := 141888, t := 388328, hrt := by decide, hc1 := Block45312.hc1553769, hpExp := Block45312.hpExp553769, ht := by decide },
  { original := ⟨45503, by norm_num⟩, p := 553769, hp := Block45312.hp553769, r := 368957, t := 147705, hrt := by decide, hc1 := Block45312.hc1553769, hpExp := Block45312.hpExp553769, ht := by decide },
  { original := ⟨45504, by norm_num⟩, p := 553769, hp := Block45312.hp553769, r := 418607, t := 17736, hrt := by decide, hc1 := Block45312.hc1553769, hpExp := Block45312.hpExp553769, ht := by decide },
  { original := ⟨45505, by norm_num⟩, p := 553789, hp := Block45312.hp553789, r := 365691, t := 450394, hrt := by decide, hc1 := Block45312.hc1553789, hpExp := Block45312.hpExp553789, ht := by decide },
  { original := ⟨45506, by norm_num⟩, p := 553867, hp := Block45312.hp553867, r := 72823, t := 532511, hrt := by decide, hc1 := Block45312.hc1553867, hpExp := Block45312.hpExp553867, ht := by decide },
  { original := ⟨45507, by norm_num⟩, p := 553867, hp := Block45312.hp553867, r := 303650, t := 12297, hrt := by decide, hc1 := Block45312.hc1553867, hpExp := Block45312.hpExp553867, ht := by decide },
  { original := ⟨45508, by norm_num⟩, p := 553867, hp := Block45312.hp553867, r := 355206, t := 9059, hrt := by decide, hc1 := Block45312.hc1553867, hpExp := Block45312.hpExp553867, ht := by decide },
  { original := ⟨45509, by norm_num⟩, p := 553873, hp := Block45312.hp553873, r := 243517, t := 470078, hrt := by decide, hc1 := Block45312.hc1553873, hpExp := Block45312.hpExp553873, ht := by decide },
  { original := ⟨45510, by norm_num⟩, p := 553897, hp := Block45312.hp553897, r := 345413, t := 174920, hrt := by decide, hc1 := Block45312.hc1553897, hpExp := Block45312.hpExp553897, ht := by decide },
  { original := ⟨45511, by norm_num⟩, p := 553901, hp := Block45312.hp553901, r := 232213, t := 450203, hrt := by decide, hc1 := Block45312.hc1553901, hpExp := Block45312.hpExp553901, ht := by decide },
  { original := ⟨45512, by norm_num⟩, p := 553919, hp := Block45312.hp553919, r := 328259, t := 237944, hrt := by decide, hc1 := Block45312.hc1553919, hpExp := Block45312.hpExp553919, ht := by decide },
  { original := ⟨45513, by norm_num⟩, p := 553933, hp := Block45312.hp553933, r := 119901, t := 283911, hrt := by decide, hc1 := Block45312.hc1553933, hpExp := Block45312.hpExp553933, ht := by decide },
  { original := ⟨45514, by norm_num⟩, p := 553963, hp := Block45312.hp553963, r := 221273, t := 80674, hrt := by decide, hc1 := Block45312.hc1553963, hpExp := Block45312.hpExp553963, ht := by decide },
  { original := ⟨45515, by norm_num⟩, p := 553981, hp := Block45312.hp553981, r := 136340, t := 379536, hrt := by decide, hc1 := Block45312.hc1553981, hpExp := Block45312.hpExp553981, ht := by decide },
  { original := ⟨45516, by norm_num⟩, p := 553991, hp := Block45312.hp553991, r := 503206, t := 540136, hrt := by decide, hc1 := Block45312.hc1553991, hpExp := Block45312.hpExp553991, ht := by decide },
  { original := ⟨45517, by norm_num⟩, p := 554011, hp := Block45312.hp554011, r := 310097, t := 201679, hrt := by decide, hc1 := Block45312.hc1554011, hpExp := Block45312.hpExp554011, ht := by decide },
  { original := ⟨45518, by norm_num⟩, p := 554051, hp := Block45312.hp554051, r := 223257, t := 290789, hrt := by decide, hc1 := Block45312.hc1554051, hpExp := Block45312.hpExp554051, ht := by decide },
  { original := ⟨45519, by norm_num⟩, p := 554077, hp := Block45312.hp554077, r := 153590, t := 486186, hrt := by decide, hc1 := Block45312.hc1554077, hpExp := Block45312.hpExp554077, ht := by decide },
  { original := ⟨45520, by norm_num⟩, p := 554087, hp := Block45312.hp554087, r := 151090, t := 530213, hrt := by decide, hc1 := Block45312.hc1554087, hpExp := Block45312.hpExp554087, ht := by decide },
  { original := ⟨45521, by norm_num⟩, p := 554087, hp := Block45312.hp554087, r := 407156, t := 255371, hrt := by decide, hc1 := Block45312.hc1554087, hpExp := Block45312.hpExp554087, ht := by decide },
  { original := ⟨45522, by norm_num⟩, p := 554087, hp := Block45312.hp554087, r := 444435, t := 322590, hrt := by decide, hc1 := Block45312.hc1554087, hpExp := Block45312.hpExp554087, ht := by decide },
  { original := ⟨45523, by norm_num⟩, p := 554089, hp := Block45312.hp554089, r := 404547, t := 278167, hrt := by decide, hc1 := Block45312.hc1554089, hpExp := Block45312.hpExp554089, ht := by decide },
  { original := ⟨45524, by norm_num⟩, p := 554123, hp := Block45312.hp554123, r := 346059, t := 362341, hrt := by decide, hc1 := Block45312.hc1554123, hpExp := Block45312.hpExp554123, ht := by decide },
  { original := ⟨45525, by norm_num⟩, p := 554129, hp := Block45312.hp554129, r := 27890, t := 222335, hrt := by decide, hc1 := Block45312.hc1554129, hpExp := Block45312.hpExp554129, ht := by decide },
  { original := ⟨45526, by norm_num⟩, p := 554129, hp := Block45312.hp554129, r := 37245, t := 518563, hrt := by decide, hc1 := Block45312.hc1554129, hpExp := Block45312.hpExp554129, ht := by decide },
  { original := ⟨45527, by norm_num⟩, p := 554129, hp := Block45312.hp554129, r := 454019, t := 367360, hrt := by decide, hc1 := Block45312.hc1554129, hpExp := Block45312.hpExp554129, ht := by decide },
  { original := ⟨45528, by norm_num⟩, p := 554137, hp := Block45312.hp554137, r := 425048, t := 128317, hrt := by decide, hc1 := Block45312.hc1554137, hpExp := Block45312.hpExp554137, ht := by decide },
  { original := ⟨45529, by norm_num⟩, p := 554137, hp := Block45312.hp554137, r := 468178, t := 24455, hrt := by decide, hc1 := Block45312.hc1554137, hpExp := Block45312.hpExp554137, ht := by decide },
  { original := ⟨45530, by norm_num⟩, p := 554137, hp := Block45312.hp554137, r := 491451, t := 401365, hrt := by decide, hc1 := Block45312.hc1554137, hpExp := Block45312.hpExp554137, ht := by decide },
  { original := ⟨45531, by norm_num⟩, p := 554167, hp := Block45312.hp554167, r := 217088, t := 52122, hrt := by decide, hc1 := Block45312.hc1554167, hpExp := Block45312.hpExp554167, ht := by decide },
  { original := ⟨45532, by norm_num⟩, p := 554179, hp := Block45312.hp554179, r := 386327, t := 378410, hrt := by decide, hc1 := Block45312.hc1554179, hpExp := Block45312.hpExp554179, ht := by decide },
  { original := ⟨45533, by norm_num⟩, p := 554189, hp := Block45312.hp554189, r := 365431, t := 113933, hrt := by decide, hc1 := Block45312.hc1554189, hpExp := Block45312.hpExp554189, ht := by decide },
  { original := ⟨45534, by norm_num⟩, p := 554207, hp := Block45312.hp554207, r := 278332, t := 358073, hrt := by decide, hc1 := Block45312.hc1554207, hpExp := Block45312.hpExp554207, ht := by decide },
  { original := ⟨45535, by norm_num⟩, p := 554233, hp := Block45312.hp554233, r := 195664, t := 423827, hrt := by decide, hc1 := Block45312.hc1554233, hpExp := Block45312.hpExp554233, ht := by decide },
  { original := ⟨45536, by norm_num⟩, p := 554237, hp := Block45312.hp554237, r := 111725, t := 129061, hrt := by decide, hc1 := Block45312.hc1554237, hpExp := Block45312.hpExp554237, ht := by decide },
  { original := ⟨45537, by norm_num⟩, p := 554269, hp := Block45312.hp554269, r := 444482, t := 269985, hrt := by decide, hc1 := Block45312.hc1554269, hpExp := Block45312.hpExp554269, ht := by decide },
  { original := ⟨45538, by norm_num⟩, p := 554293, hp := Block45312.hp554293, r := 441243, t := 390978, hrt := by decide, hc1 := Block45312.hc1554293, hpExp := Block45312.hpExp554293, ht := by decide },
  { original := ⟨45539, by norm_num⟩, p := 554299, hp := Block45312.hp554299, r := 125225, t := 335380, hrt := by decide, hc1 := Block45312.hc1554299, hpExp := Block45312.hpExp554299, ht := by decide },
  { original := ⟨45540, by norm_num⟩, p := 554347, hp := Block45312.hp554347, r := 164711, t := 331736, hrt := by decide, hc1 := Block45312.hc1554347, hpExp := Block45312.hpExp554347, ht := by decide },
  { original := ⟨45541, by norm_num⟩, p := 554377, hp := Block45312.hp554377, r := 398287, t := 67718, hrt := by decide, hc1 := Block45312.hc1554377, hpExp := Block45312.hpExp554377, ht := by decide },
  { original := ⟨45542, by norm_num⟩, p := 554383, hp := Block45312.hp554383, r := 127314, t := 155155, hrt := by decide, hc1 := Block45312.hc1554383, hpExp := Block45312.hpExp554383, ht := by decide },
  { original := ⟨45543, by norm_num⟩, p := 554417, hp := Block45312.hp554417, r := 532975, t := 404332, hrt := by decide, hc1 := Block45312.hc1554417, hpExp := Block45312.hpExp554417, ht := by decide },
  { original := ⟨45544, by norm_num⟩, p := 554419, hp := Block45312.hp554419, r := 542747, t := 445164, hrt := by decide, hc1 := Block45312.hc1554419, hpExp := Block45312.hpExp554419, ht := by decide },
  { original := ⟨45545, by norm_num⟩, p := 554431, hp := Block45312.hp554431, r := 545667, t := 134018, hrt := by decide, hc1 := Block45312.hc1554431, hpExp := Block45312.hpExp554431, ht := by decide },
  { original := ⟨45546, by norm_num⟩, p := 554453, hp := Block45312.hp554453, r := 263205, t := 88305, hrt := by decide, hc1 := Block45312.hc1554453, hpExp := Block45312.hpExp554453, ht := by decide },
  { original := ⟨45547, by norm_num⟩, p := 554467, hp := Block45312.hp554467, r := 93191, t := 466039, hrt := by decide, hc1 := Block45312.hc1554467, hpExp := Block45312.hpExp554467, ht := by decide },
  { original := ⟨45548, by norm_num⟩, p := 554467, hp := Block45312.hp554467, r := 126973, t := 94814, hrt := by decide, hc1 := Block45312.hc1554467, hpExp := Block45312.hpExp554467, ht := by decide },
  { original := ⟨45549, by norm_num⟩, p := 554467, hp := Block45312.hp554467, r := 439050, t := 548081, hrt := by decide, hc1 := Block45312.hc1554467, hpExp := Block45312.hpExp554467, ht := by decide },
  { original := ⟨45550, by norm_num⟩, p := 554503, hp := Block45312.hp554503, r := 3274, t := 264349, hrt := by decide, hc1 := Block45312.hc1554503, hpExp := Block45312.hpExp554503, ht := by decide },
  { original := ⟨45551, by norm_num⟩, p := 554531, hp := Block45312.hp554531, r := 200368, t := 478673, hrt := by decide, hc1 := Block45312.hc1554531, hpExp := Block45312.hpExp554531, ht := by decide },
  { original := ⟨45552, by norm_num⟩, p := 554531, hp := Block45312.hp554531, r := 224661, t := 342769, hrt := by decide, hc1 := Block45312.hc1554531, hpExp := Block45312.hpExp554531, ht := by decide },
  { original := ⟨45553, by norm_num⟩, p := 554531, hp := Block45312.hp554531, r := 511152, t := 287620, hrt := by decide, hc1 := Block45312.hc1554531, hpExp := Block45312.hpExp554531, ht := by decide },
  { original := ⟨45554, by norm_num⟩, p := 554569, hp := Block45312.hp554569, r := 201895, t := 130403, hrt := by decide, hc1 := Block45312.hc1554569, hpExp := Block45312.hpExp554569, ht := by decide },
  { original := ⟨45555, by norm_num⟩, p := 554573, hp := Block45312.hp554573, r := 198949, t := 465996, hrt := by decide, hc1 := Block45312.hc1554573, hpExp := Block45312.hpExp554573, ht := by decide },
  { original := ⟨45556, by norm_num⟩, p := 554597, hp := Block45312.hp554597, r := 302281, t := 100193, hrt := by decide, hc1 := Block45312.hc1554597, hpExp := Block45312.hpExp554597, ht := by decide },
  { original := ⟨45557, by norm_num⟩, p := 554611, hp := Block45312.hp554611, r := 273486, t := 341814, hrt := by decide, hc1 := Block45312.hc1554611, hpExp := Block45312.hpExp554611, ht := by decide },
  { original := ⟨45558, by norm_num⟩, p := 554611, hp := Block45312.hp554611, r := 279169, t := 288334, hrt := by decide, hc1 := Block45312.hc1554611, hpExp := Block45312.hpExp554611, ht := by decide },
  { original := ⟨45559, by norm_num⟩, p := 554611, hp := Block45312.hp554611, r := 519613, t := 479074, hrt := by decide, hc1 := Block45312.hc1554611, hpExp := Block45312.hpExp554611, ht := by decide },
  { original := ⟨45560, by norm_num⟩, p := 554633, hp := Block45312.hp554633, r := 203892, t := 531736, hrt := by decide, hc1 := Block45312.hc1554633, hpExp := Block45312.hpExp554633, ht := by decide },
  { original := ⟨45561, by norm_num⟩, p := 554639, hp := Block45312.hp554639, r := 55895, t := 305229, hrt := by decide, hc1 := Block45312.hc1554639, hpExp := Block45312.hpExp554639, ht := by decide },
  { original := ⟨45562, by norm_num⟩, p := 554639, hp := Block45312.hp554639, r := 102507, t := 130575, hrt := by decide, hc1 := Block45312.hc1554639, hpExp := Block45312.hpExp554639, ht := by decide },
  { original := ⟨45563, by norm_num⟩, p := 554639, hp := Block45312.hp554639, r := 490541, t := 118835, hrt := by decide, hc1 := Block45312.hc1554639, hpExp := Block45312.hpExp554639, ht := by decide },
  { original := ⟨45564, by norm_num⟩, p := 554641, hp := Block45312.hp554641, r := 396798, t := 175033, hrt := by decide, hc1 := Block45312.hc1554641, hpExp := Block45312.hpExp554641, ht := by decide },
  { original := ⟨45565, by norm_num⟩, p := 554663, hp := Block45312.hp554663, r := 3275, t := 519487, hrt := by decide, hc1 := Block45312.hc1554663, hpExp := Block45312.hpExp554663, ht := by decide },
  { original := ⟨45566, by norm_num⟩, p := 554677, hp := Block45312.hp554677, r := 471882, t := 382754, hrt := by decide, hc1 := Block45312.hc1554677, hpExp := Block45312.hpExp554677, ht := by decide },
  { original := ⟨45567, by norm_num⟩, p := 554699, hp := Block45312.hp554699, r := 187325, t := 80797, hrt := by decide, hc1 := Block45312.hc1554699, hpExp := Block45312.hpExp554699, ht := by decide },
  { original := ⟨45568, by norm_num⟩, p := 554707, hp := Block45312.hp554707, r := 533183, t := 533671, hrt := by decide, hc1 := Block45312.hc1554707, hpExp := Block45312.hpExp554707, ht := by decide },
  { original := ⟨45569, by norm_num⟩, p := 554711, hp := Block45312.hp554711, r := 234217, t := 180858, hrt := by decide, hc1 := Block45312.hc1554711, hpExp := Block45312.hpExp554711, ht := by decide },
  { original := ⟨45570, by norm_num⟩, p := 554731, hp := Block45312.hp554731, r := 310743, t := 102736, hrt := by decide, hc1 := Block45312.hc1554731, hpExp := Block45312.hpExp554731, ht := by decide },
  { original := ⟨45571, by norm_num⟩, p := 554747, hp := Block45312.hp554747, r := 8576, t := 67603, hrt := by decide, hc1 := Block45312.hc1554747, hpExp := Block45312.hpExp554747, ht := by decide },
  { original := ⟨45572, by norm_num⟩, p := 554753, hp := Block45312.hp554753, r := 99732, t := 164535, hrt := by decide, hc1 := Block45312.hc1554753, hpExp := Block45312.hpExp554753, ht := by decide },
  { original := ⟨45573, by norm_num⟩, p := 554753, hp := Block45312.hp554753, r := 194054, t := 306073, hrt := by decide, hc1 := Block45312.hc1554753, hpExp := Block45312.hpExp554753, ht := by decide },
  { original := ⟨45574, by norm_num⟩, p := 554753, hp := Block45312.hp554753, r := 449096, t := 84145, hrt := by decide, hc1 := Block45312.hc1554753, hpExp := Block45312.hpExp554753, ht := by decide },
  { original := ⟨45575, by norm_num⟩, p := 554759, hp := Block45312.hp554759, r := 461838, t := 469491, hrt := by decide, hc1 := Block45312.hc1554759, hpExp := Block45312.hpExp554759, ht := by decide },
  { original := ⟨45576, by norm_num⟩, p := 554767, hp := Block45312.hp554767, r := 66774, t := 221560, hrt := by decide, hc1 := Block45312.hc1554767, hpExp := Block45312.hpExp554767, ht := by decide },
  { original := ⟨45577, by norm_num⟩, p := 554767, hp := Block45312.hp554767, r := 367259, t := 543117, hrt := by decide, hc1 := Block45312.hc1554767, hpExp := Block45312.hpExp554767, ht := by decide },
  { original := ⟨45578, by norm_num⟩, p := 554767, hp := Block45312.hp554767, r := 517853, t := 344857, hrt := by decide, hc1 := Block45312.hc1554767, hpExp := Block45312.hpExp554767, ht := by decide },
  { original := ⟨45579, by norm_num⟩, p := 554779, hp := Block45312.hp554779, r := 72317, t := 543535, hrt := by decide, hc1 := Block45312.hc1554779, hpExp := Block45312.hpExp554779, ht := by decide },
  { original := ⟨45580, by norm_num⟩, p := 554789, hp := Block45312.hp554789, r := 24396, t := 401433, hrt := by decide, hc1 := Block45312.hc1554789, hpExp := Block45312.hpExp554789, ht := by decide },
  { original := ⟨45581, by norm_num⟩, p := 554789, hp := Block45312.hp554789, r := 172013, t := 88370, hrt := by decide, hc1 := Block45312.hc1554789, hpExp := Block45312.hpExp554789, ht := by decide },
  { original := ⟨45582, by norm_num⟩, p := 554789, hp := Block45312.hp554789, r := 229469, t := 64986, hrt := by decide, hc1 := Block45312.hc1554789, hpExp := Block45312.hpExp554789, ht := by decide },
  { original := ⟨45583, by norm_num⟩, p := 554791, hp := Block45312.hp554791, r := 547391, t := 501792, hrt := by decide, hc1 := Block45312.hc1554791, hpExp := Block45312.hpExp554791, ht := by decide },
  { original := ⟨45584, by norm_num⟩, p := 554797, hp := Block45312.hp554797, r := 142166, t := 429456, hrt := by decide, hc1 := Block45312.hc1554797, hpExp := Block45312.hpExp554797, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime45312 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert45312 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert45312_original : CertSeq 45312 cert45312 := by intro i; fin_cases i <;> rfl

theorem cert45312_rawRoot (i : Fin 256) : rawEval (cert45312 i).p (cert45312 i).r = 0 := by
  exact cert_rawRoot (cert45312 i)

@[simp] theorem prime45312_absNorm (i : Fin 256) :
    (prime45312 i).asIdeal.absNorm = (cert45312 i).p := by
  simp [prime45312]

@[simp] theorem prime45312_inertiaDeg (i : Fin 256) :
    (prime45312 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime45312]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert45312_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert45312_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime45312_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime45312_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
