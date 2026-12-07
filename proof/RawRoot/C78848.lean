import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block78848
theorem hp1005661 : Nat.Prime 1005661 := by norm_num
theorem hc11005661 : (K28Cubic.c1 : ZMod 1005661) ≠ 0 := by decide
theorem hpExp1005661 : ¬ 1005661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005677 : Nat.Prime 1005677 := by norm_num
theorem hc11005677 : (K28Cubic.c1 : ZMod 1005677) ≠ 0 := by decide
theorem hpExp1005677 : ¬ 1005677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005679 : Nat.Prime 1005679 := by norm_num
theorem hc11005679 : (K28Cubic.c1 : ZMod 1005679) ≠ 0 := by decide
theorem hpExp1005679 : ¬ 1005679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005701 : Nat.Prime 1005701 := by norm_num
theorem hc11005701 : (K28Cubic.c1 : ZMod 1005701) ≠ 0 := by decide
theorem hpExp1005701 : ¬ 1005701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005709 : Nat.Prime 1005709 := by norm_num
theorem hc11005709 : (K28Cubic.c1 : ZMod 1005709) ≠ 0 := by decide
theorem hpExp1005709 : ¬ 1005709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005761 : Nat.Prime 1005761 := by norm_num
theorem hc11005761 : (K28Cubic.c1 : ZMod 1005761) ≠ 0 := by decide
theorem hpExp1005761 : ¬ 1005761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005821 : Nat.Prime 1005821 := by norm_num
theorem hc11005821 : (K28Cubic.c1 : ZMod 1005821) ≠ 0 := by decide
theorem hpExp1005821 : ¬ 1005821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005827 : Nat.Prime 1005827 := by norm_num
theorem hc11005827 : (K28Cubic.c1 : ZMod 1005827) ≠ 0 := by decide
theorem hpExp1005827 : ¬ 1005827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005833 : Nat.Prime 1005833 := by norm_num
theorem hc11005833 : (K28Cubic.c1 : ZMod 1005833) ≠ 0 := by decide
theorem hpExp1005833 : ¬ 1005833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005911 : Nat.Prime 1005911 := by norm_num
theorem hc11005911 : (K28Cubic.c1 : ZMod 1005911) ≠ 0 := by decide
theorem hpExp1005911 : ¬ 1005911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005913 : Nat.Prime 1005913 := by norm_num
theorem hc11005913 : (K28Cubic.c1 : ZMod 1005913) ≠ 0 := by decide
theorem hpExp1005913 : ¬ 1005913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005931 : Nat.Prime 1005931 := by norm_num
theorem hc11005931 : (K28Cubic.c1 : ZMod 1005931) ≠ 0 := by decide
theorem hpExp1005931 : ¬ 1005931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005937 : Nat.Prime 1005937 := by norm_num
theorem hc11005937 : (K28Cubic.c1 : ZMod 1005937) ≠ 0 := by decide
theorem hpExp1005937 : ¬ 1005937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005959 : Nat.Prime 1005959 := by norm_num
theorem hc11005959 : (K28Cubic.c1 : ZMod 1005959) ≠ 0 := by decide
theorem hpExp1005959 : ¬ 1005959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1005971 : Nat.Prime 1005971 := by norm_num
theorem hc11005971 : (K28Cubic.c1 : ZMod 1005971) ≠ 0 := by decide
theorem hpExp1005971 : ¬ 1005971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1005971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006003 : Nat.Prime 1006003 := by norm_num
theorem hc11006003 : (K28Cubic.c1 : ZMod 1006003) ≠ 0 := by decide
theorem hpExp1006003 : ¬ 1006003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006021 : Nat.Prime 1006021 := by norm_num
theorem hc11006021 : (K28Cubic.c1 : ZMod 1006021) ≠ 0 := by decide
theorem hpExp1006021 : ¬ 1006021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006091 : Nat.Prime 1006091 := by norm_num
theorem hc11006091 : (K28Cubic.c1 : ZMod 1006091) ≠ 0 := by decide
theorem hpExp1006091 : ¬ 1006091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006123 : Nat.Prime 1006123 := by norm_num
theorem hc11006123 : (K28Cubic.c1 : ZMod 1006123) ≠ 0 := by decide
theorem hpExp1006123 : ¬ 1006123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006133 : Nat.Prime 1006133 := by norm_num
theorem hc11006133 : (K28Cubic.c1 : ZMod 1006133) ≠ 0 := by decide
theorem hpExp1006133 : ¬ 1006133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006151 : Nat.Prime 1006151 := by norm_num
theorem hc11006151 : (K28Cubic.c1 : ZMod 1006151) ≠ 0 := by decide
theorem hpExp1006151 : ¬ 1006151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006163 : Nat.Prime 1006163 := by norm_num
theorem hc11006163 : (K28Cubic.c1 : ZMod 1006163) ≠ 0 := by decide
theorem hpExp1006163 : ¬ 1006163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006171 : Nat.Prime 1006171 := by norm_num
theorem hc11006171 : (K28Cubic.c1 : ZMod 1006171) ≠ 0 := by decide
theorem hpExp1006171 : ¬ 1006171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006189 : Nat.Prime 1006189 := by norm_num
theorem hc11006189 : (K28Cubic.c1 : ZMod 1006189) ≠ 0 := by decide
theorem hpExp1006189 : ¬ 1006189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006217 : Nat.Prime 1006217 := by norm_num
theorem hc11006217 : (K28Cubic.c1 : ZMod 1006217) ≠ 0 := by decide
theorem hpExp1006217 : ¬ 1006217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006219 : Nat.Prime 1006219 := by norm_num
theorem hc11006219 : (K28Cubic.c1 : ZMod 1006219) ≠ 0 := by decide
theorem hpExp1006219 : ¬ 1006219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006231 : Nat.Prime 1006231 := by norm_num
theorem hc11006231 : (K28Cubic.c1 : ZMod 1006231) ≠ 0 := by decide
theorem hpExp1006231 : ¬ 1006231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006241 : Nat.Prime 1006241 := by norm_num
theorem hc11006241 : (K28Cubic.c1 : ZMod 1006241) ≠ 0 := by decide
theorem hpExp1006241 : ¬ 1006241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006249 : Nat.Prime 1006249 := by norm_num
theorem hc11006249 : (K28Cubic.c1 : ZMod 1006249) ≠ 0 := by decide
theorem hpExp1006249 : ¬ 1006249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006253 : Nat.Prime 1006253 := by norm_num
theorem hc11006253 : (K28Cubic.c1 : ZMod 1006253) ≠ 0 := by decide
theorem hpExp1006253 : ¬ 1006253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006279 : Nat.Prime 1006279 := by norm_num
theorem hc11006279 : (K28Cubic.c1 : ZMod 1006279) ≠ 0 := by decide
theorem hpExp1006279 : ¬ 1006279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006301 : Nat.Prime 1006301 := by norm_num
theorem hc11006301 : (K28Cubic.c1 : ZMod 1006301) ≠ 0 := by decide
theorem hpExp1006301 : ¬ 1006301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006303 : Nat.Prime 1006303 := by norm_num
theorem hc11006303 : (K28Cubic.c1 : ZMod 1006303) ≠ 0 := by decide
theorem hpExp1006303 : ¬ 1006303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006309 : Nat.Prime 1006309 := by norm_num
theorem hc11006309 : (K28Cubic.c1 : ZMod 1006309) ≠ 0 := by decide
theorem hpExp1006309 : ¬ 1006309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006333 : Nat.Prime 1006333 := by norm_num
theorem hc11006333 : (K28Cubic.c1 : ZMod 1006333) ≠ 0 := by decide
theorem hpExp1006333 : ¬ 1006333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006337 : Nat.Prime 1006337 := by norm_num
theorem hc11006337 : (K28Cubic.c1 : ZMod 1006337) ≠ 0 := by decide
theorem hpExp1006337 : ¬ 1006337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006339 : Nat.Prime 1006339 := by norm_num
theorem hc11006339 : (K28Cubic.c1 : ZMod 1006339) ≠ 0 := by decide
theorem hpExp1006339 : ¬ 1006339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006351 : Nat.Prime 1006351 := by norm_num
theorem hc11006351 : (K28Cubic.c1 : ZMod 1006351) ≠ 0 := by decide
theorem hpExp1006351 : ¬ 1006351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006367 : Nat.Prime 1006367 := by norm_num
theorem hc11006367 : (K28Cubic.c1 : ZMod 1006367) ≠ 0 := by decide
theorem hpExp1006367 : ¬ 1006367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006393 : Nat.Prime 1006393 := by norm_num
theorem hc11006393 : (K28Cubic.c1 : ZMod 1006393) ≠ 0 := by decide
theorem hpExp1006393 : ¬ 1006393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006463 : Nat.Prime 1006463 := by norm_num
theorem hc11006463 : (K28Cubic.c1 : ZMod 1006463) ≠ 0 := by decide
theorem hpExp1006463 : ¬ 1006463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006469 : Nat.Prime 1006469 := by norm_num
theorem hc11006469 : (K28Cubic.c1 : ZMod 1006469) ≠ 0 := by decide
theorem hpExp1006469 : ¬ 1006469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006493 : Nat.Prime 1006493 := by norm_num
theorem hc11006493 : (K28Cubic.c1 : ZMod 1006493) ≠ 0 := by decide
theorem hpExp1006493 : ¬ 1006493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006507 : Nat.Prime 1006507 := by norm_num
theorem hc11006507 : (K28Cubic.c1 : ZMod 1006507) ≠ 0 := by decide
theorem hpExp1006507 : ¬ 1006507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006513 : Nat.Prime 1006513 := by norm_num
theorem hc11006513 : (K28Cubic.c1 : ZMod 1006513) ≠ 0 := by decide
theorem hpExp1006513 : ¬ 1006513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006531 : Nat.Prime 1006531 := by norm_num
theorem hc11006531 : (K28Cubic.c1 : ZMod 1006531) ≠ 0 := by decide
theorem hpExp1006531 : ¬ 1006531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006543 : Nat.Prime 1006543 := by norm_num
theorem hc11006543 : (K28Cubic.c1 : ZMod 1006543) ≠ 0 := by decide
theorem hpExp1006543 : ¬ 1006543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006547 : Nat.Prime 1006547 := by norm_num
theorem hc11006547 : (K28Cubic.c1 : ZMod 1006547) ≠ 0 := by decide
theorem hpExp1006547 : ¬ 1006547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006559 : Nat.Prime 1006559 := by norm_num
theorem hc11006559 : (K28Cubic.c1 : ZMod 1006559) ≠ 0 := by decide
theorem hpExp1006559 : ¬ 1006559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006589 : Nat.Prime 1006589 := by norm_num
theorem hc11006589 : (K28Cubic.c1 : ZMod 1006589) ≠ 0 := by decide
theorem hpExp1006589 : ¬ 1006589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006609 : Nat.Prime 1006609 := by norm_num
theorem hc11006609 : (K28Cubic.c1 : ZMod 1006609) ≠ 0 := by decide
theorem hpExp1006609 : ¬ 1006609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006613 : Nat.Prime 1006613 := by norm_num
theorem hc11006613 : (K28Cubic.c1 : ZMod 1006613) ≠ 0 := by decide
theorem hpExp1006613 : ¬ 1006613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006637 : Nat.Prime 1006637 := by norm_num
theorem hc11006637 : (K28Cubic.c1 : ZMod 1006637) ≠ 0 := by decide
theorem hpExp1006637 : ¬ 1006637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006651 : Nat.Prime 1006651 := by norm_num
theorem hc11006651 : (K28Cubic.c1 : ZMod 1006651) ≠ 0 := by decide
theorem hpExp1006651 : ¬ 1006651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006711 : Nat.Prime 1006711 := by norm_num
theorem hc11006711 : (K28Cubic.c1 : ZMod 1006711) ≠ 0 := by decide
theorem hpExp1006711 : ¬ 1006711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006721 : Nat.Prime 1006721 := by norm_num
theorem hc11006721 : (K28Cubic.c1 : ZMod 1006721) ≠ 0 := by decide
theorem hpExp1006721 : ¬ 1006721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006751 : Nat.Prime 1006751 := by norm_num
theorem hc11006751 : (K28Cubic.c1 : ZMod 1006751) ≠ 0 := by decide
theorem hpExp1006751 : ¬ 1006751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006769 : Nat.Prime 1006769 := by norm_num
theorem hc11006769 : (K28Cubic.c1 : ZMod 1006769) ≠ 0 := by decide
theorem hpExp1006769 : ¬ 1006769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006781 : Nat.Prime 1006781 := by norm_num
theorem hc11006781 : (K28Cubic.c1 : ZMod 1006781) ≠ 0 := by decide
theorem hpExp1006781 : ¬ 1006781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006783 : Nat.Prime 1006783 := by norm_num
theorem hc11006783 : (K28Cubic.c1 : ZMod 1006783) ≠ 0 := by decide
theorem hpExp1006783 : ¬ 1006783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006847 : Nat.Prime 1006847 := by norm_num
theorem hc11006847 : (K28Cubic.c1 : ZMod 1006847) ≠ 0 := by decide
theorem hpExp1006847 : ¬ 1006847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006853 : Nat.Prime 1006853 := by norm_num
theorem hc11006853 : (K28Cubic.c1 : ZMod 1006853) ≠ 0 := by decide
theorem hpExp1006853 : ¬ 1006853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006861 : Nat.Prime 1006861 := by norm_num
theorem hc11006861 : (K28Cubic.c1 : ZMod 1006861) ≠ 0 := by decide
theorem hpExp1006861 : ¬ 1006861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006877 : Nat.Prime 1006877 := by norm_num
theorem hc11006877 : (K28Cubic.c1 : ZMod 1006877) ≠ 0 := by decide
theorem hpExp1006877 : ¬ 1006877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006883 : Nat.Prime 1006883 := by norm_num
theorem hc11006883 : (K28Cubic.c1 : ZMod 1006883) ≠ 0 := by decide
theorem hpExp1006883 : ¬ 1006883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006891 : Nat.Prime 1006891 := by norm_num
theorem hc11006891 : (K28Cubic.c1 : ZMod 1006891) ≠ 0 := by decide
theorem hpExp1006891 : ¬ 1006891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006933 : Nat.Prime 1006933 := by norm_num
theorem hc11006933 : (K28Cubic.c1 : ZMod 1006933) ≠ 0 := by decide
theorem hpExp1006933 : ¬ 1006933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006937 : Nat.Prime 1006937 := by norm_num
theorem hc11006937 : (K28Cubic.c1 : ZMod 1006937) ≠ 0 := by decide
theorem hpExp1006937 : ¬ 1006937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006949 : Nat.Prime 1006949 := by norm_num
theorem hc11006949 : (K28Cubic.c1 : ZMod 1006949) ≠ 0 := by decide
theorem hpExp1006949 : ¬ 1006949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006979 : Nat.Prime 1006979 := by norm_num
theorem hc11006979 : (K28Cubic.c1 : ZMod 1006979) ≠ 0 := by decide
theorem hpExp1006979 : ¬ 1006979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006987 : Nat.Prime 1006987 := by norm_num
theorem hc11006987 : (K28Cubic.c1 : ZMod 1006987) ≠ 0 := by decide
theorem hpExp1006987 : ¬ 1006987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1006991 : Nat.Prime 1006991 := by norm_num
theorem hc11006991 : (K28Cubic.c1 : ZMod 1006991) ≠ 0 := by decide
theorem hpExp1006991 : ¬ 1006991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1006991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007021 : Nat.Prime 1007021 := by norm_num
theorem hc11007021 : (K28Cubic.c1 : ZMod 1007021) ≠ 0 := by decide
theorem hpExp1007021 : ¬ 1007021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007023 : Nat.Prime 1007023 := by norm_num
theorem hc11007023 : (K28Cubic.c1 : ZMod 1007023) ≠ 0 := by decide
theorem hpExp1007023 : ¬ 1007023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007047 : Nat.Prime 1007047 := by norm_num
theorem hc11007047 : (K28Cubic.c1 : ZMod 1007047) ≠ 0 := by decide
theorem hpExp1007047 : ¬ 1007047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007059 : Nat.Prime 1007059 := by norm_num
theorem hc11007059 : (K28Cubic.c1 : ZMod 1007059) ≠ 0 := by decide
theorem hpExp1007059 : ¬ 1007059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007089 : Nat.Prime 1007089 := by norm_num
theorem hc11007089 : (K28Cubic.c1 : ZMod 1007089) ≠ 0 := by decide
theorem hpExp1007089 : ¬ 1007089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007119 : Nat.Prime 1007119 := by norm_num
theorem hc11007119 : (K28Cubic.c1 : ZMod 1007119) ≠ 0 := by decide
theorem hpExp1007119 : ¬ 1007119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007161 : Nat.Prime 1007161 := by norm_num
theorem hc11007161 : (K28Cubic.c1 : ZMod 1007161) ≠ 0 := by decide
theorem hpExp1007161 : ¬ 1007161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007173 : Nat.Prime 1007173 := by norm_num
theorem hc11007173 : (K28Cubic.c1 : ZMod 1007173) ≠ 0 := by decide
theorem hpExp1007173 : ¬ 1007173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007179 : Nat.Prime 1007179 := by norm_num
theorem hc11007179 : (K28Cubic.c1 : ZMod 1007179) ≠ 0 := by decide
theorem hpExp1007179 : ¬ 1007179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007231 : Nat.Prime 1007231 := by norm_num
theorem hc11007231 : (K28Cubic.c1 : ZMod 1007231) ≠ 0 := by decide
theorem hpExp1007231 : ¬ 1007231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007297 : Nat.Prime 1007297 := by norm_num
theorem hc11007297 : (K28Cubic.c1 : ZMod 1007297) ≠ 0 := by decide
theorem hpExp1007297 : ¬ 1007297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007299 : Nat.Prime 1007299 := by norm_num
theorem hc11007299 : (K28Cubic.c1 : ZMod 1007299) ≠ 0 := by decide
theorem hpExp1007299 : ¬ 1007299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007339 : Nat.Prime 1007339 := by norm_num
theorem hc11007339 : (K28Cubic.c1 : ZMod 1007339) ≠ 0 := by decide
theorem hpExp1007339 : ¬ 1007339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007381 : Nat.Prime 1007381 := by norm_num
theorem hc11007381 : (K28Cubic.c1 : ZMod 1007381) ≠ 0 := by decide
theorem hpExp1007381 : ¬ 1007381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007387 : Nat.Prime 1007387 := by norm_num
theorem hc11007387 : (K28Cubic.c1 : ZMod 1007387) ≠ 0 := by decide
theorem hpExp1007387 : ¬ 1007387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007417 : Nat.Prime 1007417 := by norm_num
theorem hc11007417 : (K28Cubic.c1 : ZMod 1007417) ≠ 0 := by decide
theorem hpExp1007417 : ¬ 1007417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007429 : Nat.Prime 1007429 := by norm_num
theorem hc11007429 : (K28Cubic.c1 : ZMod 1007429) ≠ 0 := by decide
theorem hpExp1007429 : ¬ 1007429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007441 : Nat.Prime 1007441 := by norm_num
theorem hc11007441 : (K28Cubic.c1 : ZMod 1007441) ≠ 0 := by decide
theorem hpExp1007441 : ¬ 1007441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007459 : Nat.Prime 1007459 := by norm_num
theorem hc11007459 : (K28Cubic.c1 : ZMod 1007459) ≠ 0 := by decide
theorem hpExp1007459 : ¬ 1007459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007467 : Nat.Prime 1007467 := by norm_num
theorem hc11007467 : (K28Cubic.c1 : ZMod 1007467) ≠ 0 := by decide
theorem hpExp1007467 : ¬ 1007467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007557 : Nat.Prime 1007557 := by norm_num
theorem hc11007557 : (K28Cubic.c1 : ZMod 1007557) ≠ 0 := by decide
theorem hpExp1007557 : ¬ 1007557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007597 : Nat.Prime 1007597 := by norm_num
theorem hc11007597 : (K28Cubic.c1 : ZMod 1007597) ≠ 0 := by decide
theorem hpExp1007597 : ¬ 1007597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007599 : Nat.Prime 1007599 := by norm_num
theorem hc11007599 : (K28Cubic.c1 : ZMod 1007599) ≠ 0 := by decide
theorem hpExp1007599 : ¬ 1007599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007647 : Nat.Prime 1007647 := by norm_num
theorem hc11007647 : (K28Cubic.c1 : ZMod 1007647) ≠ 0 := by decide
theorem hpExp1007647 : ¬ 1007647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007651 : Nat.Prime 1007651 := by norm_num
theorem hc11007651 : (K28Cubic.c1 : ZMod 1007651) ≠ 0 := by decide
theorem hpExp1007651 : ¬ 1007651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007681 : Nat.Prime 1007681 := by norm_num
theorem hc11007681 : (K28Cubic.c1 : ZMod 1007681) ≠ 0 := by decide
theorem hpExp1007681 : ¬ 1007681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007683 : Nat.Prime 1007683 := by norm_num
theorem hc11007683 : (K28Cubic.c1 : ZMod 1007683) ≠ 0 := by decide
theorem hpExp1007683 : ¬ 1007683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007701 : Nat.Prime 1007701 := by norm_num
theorem hc11007701 : (K28Cubic.c1 : ZMod 1007701) ≠ 0 := by decide
theorem hpExp1007701 : ¬ 1007701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007711 : Nat.Prime 1007711 := by norm_num
theorem hc11007711 : (K28Cubic.c1 : ZMod 1007711) ≠ 0 := by decide
theorem hpExp1007711 : ¬ 1007711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007719 : Nat.Prime 1007719 := by norm_num
theorem hc11007719 : (K28Cubic.c1 : ZMod 1007719) ≠ 0 := by decide
theorem hpExp1007719 : ¬ 1007719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007723 : Nat.Prime 1007723 := by norm_num
theorem hc11007723 : (K28Cubic.c1 : ZMod 1007723) ≠ 0 := by decide
theorem hpExp1007723 : ¬ 1007723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007731 : Nat.Prime 1007731 := by norm_num
theorem hc11007731 : (K28Cubic.c1 : ZMod 1007731) ≠ 0 := by decide
theorem hpExp1007731 : ¬ 1007731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007749 : Nat.Prime 1007749 := by norm_num
theorem hc11007749 : (K28Cubic.c1 : ZMod 1007749) ≠ 0 := by decide
theorem hpExp1007749 : ¬ 1007749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007753 : Nat.Prime 1007753 := by norm_num
theorem hc11007753 : (K28Cubic.c1 : ZMod 1007753) ≠ 0 := by decide
theorem hpExp1007753 : ¬ 1007753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007759 : Nat.Prime 1007759 := by norm_num
theorem hc11007759 : (K28Cubic.c1 : ZMod 1007759) ≠ 0 := by decide
theorem hpExp1007759 : ¬ 1007759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007771 : Nat.Prime 1007771 := by norm_num
theorem hc11007771 : (K28Cubic.c1 : ZMod 1007771) ≠ 0 := by decide
theorem hpExp1007771 : ¬ 1007771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007801 : Nat.Prime 1007801 := by norm_num
theorem hc11007801 : (K28Cubic.c1 : ZMod 1007801) ≠ 0 := by decide
theorem hpExp1007801 : ¬ 1007801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007807 : Nat.Prime 1007807 := by norm_num
theorem hc11007807 : (K28Cubic.c1 : ZMod 1007807) ≠ 0 := by decide
theorem hpExp1007807 : ¬ 1007807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007813 : Nat.Prime 1007813 := by norm_num
theorem hc11007813 : (K28Cubic.c1 : ZMod 1007813) ≠ 0 := by decide
theorem hpExp1007813 : ¬ 1007813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007857 : Nat.Prime 1007857 := by norm_num
theorem hc11007857 : (K28Cubic.c1 : ZMod 1007857) ≠ 0 := by decide
theorem hpExp1007857 : ¬ 1007857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007861 : Nat.Prime 1007861 := by norm_num
theorem hc11007861 : (K28Cubic.c1 : ZMod 1007861) ≠ 0 := by decide
theorem hpExp1007861 : ¬ 1007861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007873 : Nat.Prime 1007873 := by norm_num
theorem hc11007873 : (K28Cubic.c1 : ZMod 1007873) ≠ 0 := by decide
theorem hpExp1007873 : ¬ 1007873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007887 : Nat.Prime 1007887 := by norm_num
theorem hc11007887 : (K28Cubic.c1 : ZMod 1007887) ≠ 0 := by decide
theorem hpExp1007887 : ¬ 1007887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007891 : Nat.Prime 1007891 := by norm_num
theorem hc11007891 : (K28Cubic.c1 : ZMod 1007891) ≠ 0 := by decide
theorem hpExp1007891 : ¬ 1007891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007933 : Nat.Prime 1007933 := by norm_num
theorem hc11007933 : (K28Cubic.c1 : ZMod 1007933) ≠ 0 := by decide
theorem hpExp1007933 : ¬ 1007933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007939 : Nat.Prime 1007939 := by norm_num
theorem hc11007939 : (K28Cubic.c1 : ZMod 1007939) ≠ 0 := by decide
theorem hpExp1007939 : ¬ 1007939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007959 : Nat.Prime 1007959 := by norm_num
theorem hc11007959 : (K28Cubic.c1 : ZMod 1007959) ≠ 0 := by decide
theorem hpExp1007959 : ¬ 1007959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1007971 : Nat.Prime 1007971 := by norm_num
theorem hc11007971 : (K28Cubic.c1 : ZMod 1007971) ≠ 0 := by decide
theorem hpExp1007971 : ¬ 1007971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1007971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008013 : Nat.Prime 1008013 := by norm_num
theorem hc11008013 : (K28Cubic.c1 : ZMod 1008013) ≠ 0 := by decide
theorem hpExp1008013 : ¬ 1008013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008017 : Nat.Prime 1008017 := by norm_num
theorem hc11008017 : (K28Cubic.c1 : ZMod 1008017) ≠ 0 := by decide
theorem hpExp1008017 : ¬ 1008017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008031 : Nat.Prime 1008031 := by norm_num
theorem hc11008031 : (K28Cubic.c1 : ZMod 1008031) ≠ 0 := by decide
theorem hpExp1008031 : ¬ 1008031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008037 : Nat.Prime 1008037 := by norm_num
theorem hc11008037 : (K28Cubic.c1 : ZMod 1008037) ≠ 0 := by decide
theorem hpExp1008037 : ¬ 1008037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008041 : Nat.Prime 1008041 := by norm_num
theorem hc11008041 : (K28Cubic.c1 : ZMod 1008041) ≠ 0 := by decide
theorem hpExp1008041 : ¬ 1008041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008043 : Nat.Prime 1008043 := by norm_num
theorem hc11008043 : (K28Cubic.c1 : ZMod 1008043) ≠ 0 := by decide
theorem hpExp1008043 : ¬ 1008043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008101 : Nat.Prime 1008101 := by norm_num
theorem hc11008101 : (K28Cubic.c1 : ZMod 1008101) ≠ 0 := by decide
theorem hpExp1008101 : ¬ 1008101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008131 : Nat.Prime 1008131 := by norm_num
theorem hc11008131 : (K28Cubic.c1 : ZMod 1008131) ≠ 0 := by decide
theorem hpExp1008131 : ¬ 1008131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008157 : Nat.Prime 1008157 := by norm_num
theorem hc11008157 : (K28Cubic.c1 : ZMod 1008157) ≠ 0 := by decide
theorem hpExp1008157 : ¬ 1008157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008181 : Nat.Prime 1008181 := by norm_num
theorem hc11008181 : (K28Cubic.c1 : ZMod 1008181) ≠ 0 := by decide
theorem hpExp1008181 : ¬ 1008181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008193 : Nat.Prime 1008193 := by norm_num
theorem hc11008193 : (K28Cubic.c1 : ZMod 1008193) ≠ 0 := by decide
theorem hpExp1008193 : ¬ 1008193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008199 : Nat.Prime 1008199 := by norm_num
theorem hc11008199 : (K28Cubic.c1 : ZMod 1008199) ≠ 0 := by decide
theorem hpExp1008199 : ¬ 1008199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008223 : Nat.Prime 1008223 := by norm_num
theorem hc11008223 : (K28Cubic.c1 : ZMod 1008223) ≠ 0 := by decide
theorem hpExp1008223 : ¬ 1008223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008229 : Nat.Prime 1008229 := by norm_num
theorem hc11008229 : (K28Cubic.c1 : ZMod 1008229) ≠ 0 := by decide
theorem hpExp1008229 : ¬ 1008229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008239 : Nat.Prime 1008239 := by norm_num
theorem hc11008239 : (K28Cubic.c1 : ZMod 1008239) ≠ 0 := by decide
theorem hpExp1008239 : ¬ 1008239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008257 : Nat.Prime 1008257 := by norm_num
theorem hc11008257 : (K28Cubic.c1 : ZMod 1008257) ≠ 0 := by decide
theorem hpExp1008257 : ¬ 1008257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008317 : Nat.Prime 1008317 := by norm_num
theorem hc11008317 : (K28Cubic.c1 : ZMod 1008317) ≠ 0 := by decide
theorem hpExp1008317 : ¬ 1008317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008323 : Nat.Prime 1008323 := by norm_num
theorem hc11008323 : (K28Cubic.c1 : ZMod 1008323) ≠ 0 := by decide
theorem hpExp1008323 : ¬ 1008323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008331 : Nat.Prime 1008331 := by norm_num
theorem hc11008331 : (K28Cubic.c1 : ZMod 1008331) ≠ 0 := by decide
theorem hpExp1008331 : ¬ 1008331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008347 : Nat.Prime 1008347 := by norm_num
theorem hc11008347 : (K28Cubic.c1 : ZMod 1008347) ≠ 0 := by decide
theorem hpExp1008347 : ¬ 1008347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008353 : Nat.Prime 1008353 := by norm_num
theorem hc11008353 : (K28Cubic.c1 : ZMod 1008353) ≠ 0 := by decide
theorem hpExp1008353 : ¬ 1008353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008379 : Nat.Prime 1008379 := by norm_num
theorem hc11008379 : (K28Cubic.c1 : ZMod 1008379) ≠ 0 := by decide
theorem hpExp1008379 : ¬ 1008379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008407 : Nat.Prime 1008407 := by norm_num
theorem hc11008407 : (K28Cubic.c1 : ZMod 1008407) ≠ 0 := by decide
theorem hpExp1008407 : ¬ 1008407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008419 : Nat.Prime 1008419 := by norm_num
theorem hc11008419 : (K28Cubic.c1 : ZMod 1008419) ≠ 0 := by decide
theorem hpExp1008419 : ¬ 1008419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008421 : Nat.Prime 1008421 := by norm_num
theorem hc11008421 : (K28Cubic.c1 : ZMod 1008421) ≠ 0 := by decide
theorem hpExp1008421 : ¬ 1008421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008433 : Nat.Prime 1008433 := by norm_num
theorem hc11008433 : (K28Cubic.c1 : ZMod 1008433) ≠ 0 := by decide
theorem hpExp1008433 : ¬ 1008433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008437 : Nat.Prime 1008437 := by norm_num
theorem hc11008437 : (K28Cubic.c1 : ZMod 1008437) ≠ 0 := by decide
theorem hpExp1008437 : ¬ 1008437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008451 : Nat.Prime 1008451 := by norm_num
theorem hc11008451 : (K28Cubic.c1 : ZMod 1008451) ≠ 0 := by decide
theorem hpExp1008451 : ¬ 1008451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008467 : Nat.Prime 1008467 := by norm_num
theorem hc11008467 : (K28Cubic.c1 : ZMod 1008467) ≠ 0 := by decide
theorem hpExp1008467 : ¬ 1008467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008493 : Nat.Prime 1008493 := by norm_num
theorem hc11008493 : (K28Cubic.c1 : ZMod 1008493) ≠ 0 := by decide
theorem hpExp1008493 : ¬ 1008493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008503 : Nat.Prime 1008503 := by norm_num
theorem hc11008503 : (K28Cubic.c1 : ZMod 1008503) ≠ 0 := by decide
theorem hpExp1008503 : ¬ 1008503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008547 : Nat.Prime 1008547 := by norm_num
theorem hc11008547 : (K28Cubic.c1 : ZMod 1008547) ≠ 0 := by decide
theorem hpExp1008547 : ¬ 1008547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008563 : Nat.Prime 1008563 := by norm_num
theorem hc11008563 : (K28Cubic.c1 : ZMod 1008563) ≠ 0 := by decide
theorem hpExp1008563 : ¬ 1008563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008571 : Nat.Prime 1008571 := by norm_num
theorem hc11008571 : (K28Cubic.c1 : ZMod 1008571) ≠ 0 := by decide
theorem hpExp1008571 : ¬ 1008571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008587 : Nat.Prime 1008587 := by norm_num
theorem hc11008587 : (K28Cubic.c1 : ZMod 1008587) ≠ 0 := by decide
theorem hpExp1008587 : ¬ 1008587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008589 : Nat.Prime 1008589 := by norm_num
theorem hc11008589 : (K28Cubic.c1 : ZMod 1008589) ≠ 0 := by decide
theorem hpExp1008589 : ¬ 1008589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008607 : Nat.Prime 1008607 := by norm_num
theorem hc11008607 : (K28Cubic.c1 : ZMod 1008607) ≠ 0 := by decide
theorem hpExp1008607 : ¬ 1008607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008613 : Nat.Prime 1008613 := by norm_num
theorem hc11008613 : (K28Cubic.c1 : ZMod 1008613) ≠ 0 := by decide
theorem hpExp1008613 : ¬ 1008613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008659 : Nat.Prime 1008659 := by norm_num
theorem hc11008659 : (K28Cubic.c1 : ZMod 1008659) ≠ 0 := by decide
theorem hpExp1008659 : ¬ 1008659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008719 : Nat.Prime 1008719 := by norm_num
theorem hc11008719 : (K28Cubic.c1 : ZMod 1008719) ≠ 0 := by decide
theorem hpExp1008719 : ¬ 1008719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008743 : Nat.Prime 1008743 := by norm_num
theorem hc11008743 : (K28Cubic.c1 : ZMod 1008743) ≠ 0 := by decide
theorem hpExp1008743 : ¬ 1008743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008773 : Nat.Prime 1008773 := by norm_num
theorem hc11008773 : (K28Cubic.c1 : ZMod 1008773) ≠ 0 := by decide
theorem hpExp1008773 : ¬ 1008773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008779 : Nat.Prime 1008779 := by norm_num
theorem hc11008779 : (K28Cubic.c1 : ZMod 1008779) ≠ 0 := by decide
theorem hpExp1008779 : ¬ 1008779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008793 : Nat.Prime 1008793 := by norm_num
theorem hc11008793 : (K28Cubic.c1 : ZMod 1008793) ≠ 0 := by decide
theorem hpExp1008793 : ¬ 1008793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008809 : Nat.Prime 1008809 := by norm_num
theorem hc11008809 : (K28Cubic.c1 : ZMod 1008809) ≠ 0 := by decide
theorem hpExp1008809 : ¬ 1008809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008829 : Nat.Prime 1008829 := by norm_num
theorem hc11008829 : (K28Cubic.c1 : ZMod 1008829) ≠ 0 := by decide
theorem hpExp1008829 : ¬ 1008829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008851 : Nat.Prime 1008851 := by norm_num
theorem hc11008851 : (K28Cubic.c1 : ZMod 1008851) ≠ 0 := by decide
theorem hpExp1008851 : ¬ 1008851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008853 : Nat.Prime 1008853 := by norm_num
theorem hc11008853 : (K28Cubic.c1 : ZMod 1008853) ≠ 0 := by decide
theorem hpExp1008853 : ¬ 1008853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008857 : Nat.Prime 1008857 := by norm_num
theorem hc11008857 : (K28Cubic.c1 : ZMod 1008857) ≠ 0 := by decide
theorem hpExp1008857 : ¬ 1008857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008871 : Nat.Prime 1008871 := by norm_num
theorem hc11008871 : (K28Cubic.c1 : ZMod 1008871) ≠ 0 := by decide
theorem hpExp1008871 : ¬ 1008871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008901 : Nat.Prime 1008901 := by norm_num
theorem hc11008901 : (K28Cubic.c1 : ZMod 1008901) ≠ 0 := by decide
theorem hpExp1008901 : ¬ 1008901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008911 : Nat.Prime 1008911 := by norm_num
theorem hc11008911 : (K28Cubic.c1 : ZMod 1008911) ≠ 0 := by decide
theorem hpExp1008911 : ¬ 1008911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008947 : Nat.Prime 1008947 := by norm_num
theorem hc11008947 : (K28Cubic.c1 : ZMod 1008947) ≠ 0 := by decide
theorem hpExp1008947 : ¬ 1008947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008979 : Nat.Prime 1008979 := by norm_num
theorem hc11008979 : (K28Cubic.c1 : ZMod 1008979) ≠ 0 := by decide
theorem hpExp1008979 : ¬ 1008979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1008983 : Nat.Prime 1008983 := by norm_num
theorem hc11008983 : (K28Cubic.c1 : ZMod 1008983) ≠ 0 := by decide
theorem hpExp1008983 : ¬ 1008983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1008983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009037 : Nat.Prime 1009037 := by norm_num
theorem hc11009037 : (K28Cubic.c1 : ZMod 1009037) ≠ 0 := by decide
theorem hpExp1009037 : ¬ 1009037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009061 : Nat.Prime 1009061 := by norm_num
theorem hc11009061 : (K28Cubic.c1 : ZMod 1009061) ≠ 0 := by decide
theorem hpExp1009061 : ¬ 1009061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009097 : Nat.Prime 1009097 := by norm_num
theorem hc11009097 : (K28Cubic.c1 : ZMod 1009097) ≠ 0 := by decide
theorem hpExp1009097 : ¬ 1009097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009153 : Nat.Prime 1009153 := by norm_num
theorem hc11009153 : (K28Cubic.c1 : ZMod 1009153) ≠ 0 := by decide
theorem hpExp1009153 : ¬ 1009153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009159 : Nat.Prime 1009159 := by norm_num
theorem hc11009159 : (K28Cubic.c1 : ZMod 1009159) ≠ 0 := by decide
theorem hpExp1009159 : ¬ 1009159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009189 : Nat.Prime 1009189 := by norm_num
theorem hc11009189 : (K28Cubic.c1 : ZMod 1009189) ≠ 0 := by decide
theorem hpExp1009189 : ¬ 1009189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009193 : Nat.Prime 1009193 := by norm_num
theorem hc11009193 : (K28Cubic.c1 : ZMod 1009193) ≠ 0 := by decide
theorem hpExp1009193 : ¬ 1009193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1009199 : Nat.Prime 1009199 := by norm_num
theorem hc11009199 : (K28Cubic.c1 : ZMod 1009199) ≠ 0 := by decide
theorem hpExp1009199 : ¬ 1009199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block78848

/-- Raw-root certificates 78848 through 79103; original columns are stored explicitly. -/
def cert78848 : Fin 256 → RootCert := ![
  { original := ⟨78865, by norm_num⟩, p := 1005661, hp := Block78848.hp1005661, r := 405146, t := 859277, hrt := by decide, hc1 := Block78848.hc11005661, hpExp := Block78848.hpExp1005661, ht := by decide },
  { original := ⟨78866, by norm_num⟩, p := 1005661, hp := Block78848.hp1005661, r := 814544, t := 304068, hrt := by decide, hc1 := Block78848.hc11005661, hpExp := Block78848.hpExp1005661, ht := by decide },
  { original := ⟨78867, by norm_num⟩, p := 1005677, hp := Block78848.hp1005677, r := 273047, t := 835477, hrt := by decide, hc1 := Block78848.hc11005677, hpExp := Block78848.hpExp1005677, ht := by decide },
  { original := ⟨78868, by norm_num⟩, p := 1005679, hp := Block78848.hp1005679, r := 879093, t := 446763, hrt := by decide, hc1 := Block78848.hc11005679, hpExp := Block78848.hpExp1005679, ht := by decide },
  { original := ⟨78869, by norm_num⟩, p := 1005701, hp := Block78848.hp1005701, r := 974346, t := 314567, hrt := by decide, hc1 := Block78848.hc11005701, hpExp := Block78848.hpExp1005701, ht := by decide },
  { original := ⟨78870, by norm_num⟩, p := 1005709, hp := Block78848.hp1005709, r := 854552, t := 329712, hrt := by decide, hc1 := Block78848.hc11005709, hpExp := Block78848.hpExp1005709, ht := by decide },
  { original := ⟨78871, by norm_num⟩, p := 1005761, hp := Block78848.hp1005761, r := 76809, t := 828266, hrt := by decide, hc1 := Block78848.hc11005761, hpExp := Block78848.hpExp1005761, ht := by decide },
  { original := ⟨78872, by norm_num⟩, p := 1005761, hp := Block78848.hp1005761, r := 292420, t := 984568, hrt := by decide, hc1 := Block78848.hc11005761, hpExp := Block78848.hpExp1005761, ht := by decide },
  { original := ⟨78873, by norm_num⟩, p := 1005761, hp := Block78848.hp1005761, r := 424359, t := 198688, hrt := by decide, hc1 := Block78848.hc11005761, hpExp := Block78848.hpExp1005761, ht := by decide },
  { original := ⟨78874, by norm_num⟩, p := 1005821, hp := Block78848.hp1005821, r := 829282, t := 399261, hrt := by decide, hc1 := Block78848.hc11005821, hpExp := Block78848.hpExp1005821, ht := by decide },
  { original := ⟨78875, by norm_num⟩, p := 1005827, hp := Block78848.hp1005827, r := 350843, t := 401970, hrt := by decide, hc1 := Block78848.hc11005827, hpExp := Block78848.hpExp1005827, ht := by decide },
  { original := ⟨78876, by norm_num⟩, p := 1005833, hp := Block78848.hp1005833, r := 760914, t := 728056, hrt := by decide, hc1 := Block78848.hc11005833, hpExp := Block78848.hpExp1005833, ht := by decide },
  { original := ⟨78877, by norm_num⟩, p := 1005911, hp := Block78848.hp1005911, r := 638163, t := 981472, hrt := by decide, hc1 := Block78848.hc11005911, hpExp := Block78848.hpExp1005911, ht := by decide },
  { original := ⟨78878, by norm_num⟩, p := 1005913, hp := Block78848.hp1005913, r := 294977, t := 578229, hrt := by decide, hc1 := Block78848.hc11005913, hpExp := Block78848.hpExp1005913, ht := by decide },
  { original := ⟨78879, by norm_num⟩, p := 1005931, hp := Block78848.hp1005931, r := 842252, t := 194329, hrt := by decide, hc1 := Block78848.hc11005931, hpExp := Block78848.hpExp1005931, ht := by decide },
  { original := ⟨78880, by norm_num⟩, p := 1005937, hp := Block78848.hp1005937, r := 665842, t := 617490, hrt := by decide, hc1 := Block78848.hc11005937, hpExp := Block78848.hpExp1005937, ht := by decide },
  { original := ⟨78881, by norm_num⟩, p := 1005959, hp := Block78848.hp1005959, r := 159800, t := 358765, hrt := by decide, hc1 := Block78848.hc11005959, hpExp := Block78848.hpExp1005959, ht := by decide },
  { original := ⟨78882, by norm_num⟩, p := 1005971, hp := Block78848.hp1005971, r := 785074, t := 1002647, hrt := by decide, hc1 := Block78848.hc11005971, hpExp := Block78848.hpExp1005971, ht := by decide },
  { original := ⟨78883, by norm_num⟩, p := 1006003, hp := Block78848.hp1006003, r := 322099, t := 43400, hrt := by decide, hc1 := Block78848.hc11006003, hpExp := Block78848.hpExp1006003, ht := by decide },
  { original := ⟨78884, by norm_num⟩, p := 1006021, hp := Block78848.hp1006021, r := 645078, t := 499271, hrt := by decide, hc1 := Block78848.hc11006021, hpExp := Block78848.hpExp1006021, ht := by decide },
  { original := ⟨78885, by norm_num⟩, p := 1006091, hp := Block78848.hp1006091, r := 152903, t := 559570, hrt := by decide, hc1 := Block78848.hc11006091, hpExp := Block78848.hpExp1006091, ht := by decide },
  { original := ⟨78886, by norm_num⟩, p := 1006123, hp := Block78848.hp1006123, r := 815637, t := 221422, hrt := by decide, hc1 := Block78848.hc11006123, hpExp := Block78848.hpExp1006123, ht := by decide },
  { original := ⟨78887, by norm_num⟩, p := 1006133, hp := Block78848.hp1006133, r := 437339, t := 681585, hrt := by decide, hc1 := Block78848.hc11006133, hpExp := Block78848.hpExp1006133, ht := by decide },
  { original := ⟨78888, by norm_num⟩, p := 1006151, hp := Block78848.hp1006151, r := 958241, t := 119108, hrt := by decide, hc1 := Block78848.hc11006151, hpExp := Block78848.hpExp1006151, ht := by decide },
  { original := ⟨78889, by norm_num⟩, p := 1006163, hp := Block78848.hp1006163, r := 969403, t := 621685, hrt := by decide, hc1 := Block78848.hc11006163, hpExp := Block78848.hpExp1006163, ht := by decide },
  { original := ⟨78890, by norm_num⟩, p := 1006171, hp := Block78848.hp1006171, r := 784629, t := 172779, hrt := by decide, hc1 := Block78848.hc11006171, hpExp := Block78848.hpExp1006171, ht := by decide },
  { original := ⟨78891, by norm_num⟩, p := 1006189, hp := Block78848.hp1006189, r := 581732, t := 567503, hrt := by decide, hc1 := Block78848.hc11006189, hpExp := Block78848.hpExp1006189, ht := by decide },
  { original := ⟨78892, by norm_num⟩, p := 1006217, hp := Block78848.hp1006217, r := 139063, t := 394283, hrt := by decide, hc1 := Block78848.hc11006217, hpExp := Block78848.hpExp1006217, ht := by decide },
  { original := ⟨78893, by norm_num⟩, p := 1006219, hp := Block78848.hp1006219, r := 307968, t := 676127, hrt := by decide, hc1 := Block78848.hc11006219, hpExp := Block78848.hpExp1006219, ht := by decide },
  { original := ⟨78894, by norm_num⟩, p := 1006219, hp := Block78848.hp1006219, r := 759449, t := 139242, hrt := by decide, hc1 := Block78848.hc11006219, hpExp := Block78848.hpExp1006219, ht := by decide },
  { original := ⟨78895, by norm_num⟩, p := 1006219, hp := Block78848.hp1006219, r := 911578, t := 190850, hrt := by decide, hc1 := Block78848.hc11006219, hpExp := Block78848.hpExp1006219, ht := by decide },
  { original := ⟨78896, by norm_num⟩, p := 1006231, hp := Block78848.hp1006231, r := 411826, t := 213775, hrt := by decide, hc1 := Block78848.hc11006231, hpExp := Block78848.hpExp1006231, ht := by decide },
  { original := ⟨78897, by norm_num⟩, p := 1006241, hp := Block78848.hp1006241, r := 546594, t := 86145, hrt := by decide, hc1 := Block78848.hc11006241, hpExp := Block78848.hpExp1006241, ht := by decide },
  { original := ⟨78898, by norm_num⟩, p := 1006249, hp := Block78848.hp1006249, r := 993856, t := 926525, hrt := by decide, hc1 := Block78848.hc11006249, hpExp := Block78848.hpExp1006249, ht := by decide },
  { original := ⟨78899, by norm_num⟩, p := 1006253, hp := Block78848.hp1006253, r := 17387, t := 223290, hrt := by decide, hc1 := Block78848.hc11006253, hpExp := Block78848.hpExp1006253, ht := by decide },
  { original := ⟨78900, by norm_num⟩, p := 1006253, hp := Block78848.hp1006253, r := 682088, t := 869686, hrt := by decide, hc1 := Block78848.hc11006253, hpExp := Block78848.hpExp1006253, ht := by decide },
  { original := ⟨78901, by norm_num⟩, p := 1006253, hp := Block78848.hp1006253, r := 900192, t := 919530, hrt := by decide, hc1 := Block78848.hc11006253, hpExp := Block78848.hpExp1006253, ht := by decide },
  { original := ⟨78902, by norm_num⟩, p := 1006279, hp := Block78848.hp1006279, r := 542111, t := 376045, hrt := by decide, hc1 := Block78848.hc11006279, hpExp := Block78848.hpExp1006279, ht := by decide },
  { original := ⟨78903, by norm_num⟩, p := 1006279, hp := Block78848.hp1006279, r := 815477, t := 114376, hrt := by decide, hc1 := Block78848.hc11006279, hpExp := Block78848.hpExp1006279, ht := by decide },
  { original := ⟨78904, by norm_num⟩, p := 1006279, hp := Block78848.hp1006279, r := 893898, t := 515858, hrt := by decide, hc1 := Block78848.hc11006279, hpExp := Block78848.hpExp1006279, ht := by decide },
  { original := ⟨78905, by norm_num⟩, p := 1006301, hp := Block78848.hp1006301, r := 374147, t := 664181, hrt := by decide, hc1 := Block78848.hc11006301, hpExp := Block78848.hpExp1006301, ht := by decide },
  { original := ⟨78906, by norm_num⟩, p := 1006303, hp := Block78848.hp1006303, r := 840003, t := 549585, hrt := by decide, hc1 := Block78848.hc11006303, hpExp := Block78848.hpExp1006303, ht := by decide },
  { original := ⟨78907, by norm_num⟩, p := 1006309, hp := Block78848.hp1006309, r := 25328, t := 91151, hrt := by decide, hc1 := Block78848.hc11006309, hpExp := Block78848.hpExp1006309, ht := by decide },
  { original := ⟨78908, by norm_num⟩, p := 1006309, hp := Block78848.hp1006309, r := 392955, t := 902516, hrt := by decide, hc1 := Block78848.hc11006309, hpExp := Block78848.hpExp1006309, ht := by decide },
  { original := ⟨78909, by norm_num⟩, p := 1006309, hp := Block78848.hp1006309, r := 975175, t := 12642, hrt := by decide, hc1 := Block78848.hc11006309, hpExp := Block78848.hpExp1006309, ht := by decide },
  { original := ⟨78910, by norm_num⟩, p := 1006333, hp := Block78848.hp1006333, r := 631436, t := 99707, hrt := by decide, hc1 := Block78848.hc11006333, hpExp := Block78848.hpExp1006333, ht := by decide },
  { original := ⟨78911, by norm_num⟩, p := 1006337, hp := Block78848.hp1006337, r := 11525, t := 976649, hrt := by decide, hc1 := Block78848.hc11006337, hpExp := Block78848.hpExp1006337, ht := by decide },
  { original := ⟨78912, by norm_num⟩, p := 1006339, hp := Block78848.hp1006339, r := 116206, t := 88313, hrt := by decide, hc1 := Block78848.hc11006339, hpExp := Block78848.hpExp1006339, ht := by decide },
  { original := ⟨78913, by norm_num⟩, p := 1006351, hp := Block78848.hp1006351, r := 204237, t := 422400, hrt := by decide, hc1 := Block78848.hc11006351, hpExp := Block78848.hpExp1006351, ht := by decide },
  { original := ⟨78914, by norm_num⟩, p := 1006351, hp := Block78848.hp1006351, r := 374229, t := 140832, hrt := by decide, hc1 := Block78848.hc11006351, hpExp := Block78848.hpExp1006351, ht := by decide },
  { original := ⟨78915, by norm_num⟩, p := 1006351, hp := Block78848.hp1006351, r := 644895, t := 443119, hrt := by decide, hc1 := Block78848.hc11006351, hpExp := Block78848.hpExp1006351, ht := by decide },
  { original := ⟨78916, by norm_num⟩, p := 1006367, hp := Block78848.hp1006367, r := 624697, t := 792067, hrt := by decide, hc1 := Block78848.hc11006367, hpExp := Block78848.hpExp1006367, ht := by decide },
  { original := ⟨78917, by norm_num⟩, p := 1006393, hp := Block78848.hp1006393, r := 687006, t := 761141, hrt := by decide, hc1 := Block78848.hc11006393, hpExp := Block78848.hpExp1006393, ht := by decide },
  { original := ⟨78918, by norm_num⟩, p := 1006463, hp := Block78848.hp1006463, r := 235378, t := 764740, hrt := by decide, hc1 := Block78848.hc11006463, hpExp := Block78848.hpExp1006463, ht := by decide },
  { original := ⟨78919, by norm_num⟩, p := 1006463, hp := Block78848.hp1006463, r := 568550, t := 268309, hrt := by decide, hc1 := Block78848.hc11006463, hpExp := Block78848.hpExp1006463, ht := by decide },
  { original := ⟨78920, by norm_num⟩, p := 1006463, hp := Block78848.hp1006463, r := 814917, t := 979877, hrt := by decide, hc1 := Block78848.hc11006463, hpExp := Block78848.hpExp1006463, ht := by decide },
  { original := ⟨78921, by norm_num⟩, p := 1006469, hp := Block78848.hp1006469, r := 634482, t := 517887, hrt := by decide, hc1 := Block78848.hc11006469, hpExp := Block78848.hpExp1006469, ht := by decide },
  { original := ⟨78922, by norm_num⟩, p := 1006493, hp := Block78848.hp1006493, r := 227157, t := 591502, hrt := by decide, hc1 := Block78848.hc11006493, hpExp := Block78848.hpExp1006493, ht := by decide },
  { original := ⟨78923, by norm_num⟩, p := 1006507, hp := Block78848.hp1006507, r := 271783, t := 905620, hrt := by decide, hc1 := Block78848.hc11006507, hpExp := Block78848.hpExp1006507, ht := by decide },
  { original := ⟨78924, by norm_num⟩, p := 1006507, hp := Block78848.hp1006507, r := 303934, t := 381426, hrt := by decide, hc1 := Block78848.hc11006507, hpExp := Block78848.hpExp1006507, ht := by decide },
  { original := ⟨78925, by norm_num⟩, p := 1006507, hp := Block78848.hp1006507, r := 335140, t := 725968, hrt := by decide, hc1 := Block78848.hc11006507, hpExp := Block78848.hpExp1006507, ht := by decide },
  { original := ⟨78926, by norm_num⟩, p := 1006513, hp := Block78848.hp1006513, r := 537378, t := 713591, hrt := by decide, hc1 := Block78848.hc11006513, hpExp := Block78848.hpExp1006513, ht := by decide },
  { original := ⟨78927, by norm_num⟩, p := 1006531, hp := Block78848.hp1006531, r := 528166, t := 923806, hrt := by decide, hc1 := Block78848.hc11006531, hpExp := Block78848.hpExp1006531, ht := by decide },
  { original := ⟨78928, by norm_num⟩, p := 1006531, hp := Block78848.hp1006531, r := 795988, t := 583084, hrt := by decide, hc1 := Block78848.hc11006531, hpExp := Block78848.hpExp1006531, ht := by decide },
  { original := ⟨78929, by norm_num⟩, p := 1006531, hp := Block78848.hp1006531, r := 802632, t := 506172, hrt := by decide, hc1 := Block78848.hc11006531, hpExp := Block78848.hpExp1006531, ht := by decide },
  { original := ⟨78930, by norm_num⟩, p := 1006543, hp := Block78848.hp1006543, r := 268447, t := 74835, hrt := by decide, hc1 := Block78848.hc11006543, hpExp := Block78848.hpExp1006543, ht := by decide },
  { original := ⟨78931, by norm_num⟩, p := 1006543, hp := Block78848.hp1006543, r := 869093, t := 729708, hrt := by decide, hc1 := Block78848.hc11006543, hpExp := Block78848.hpExp1006543, ht := by decide },
  { original := ⟨78932, by norm_num⟩, p := 1006543, hp := Block78848.hp1006543, r := 927737, t := 202000, hrt := by decide, hc1 := Block78848.hc11006543, hpExp := Block78848.hpExp1006543, ht := by decide },
  { original := ⟨78933, by norm_num⟩, p := 1006547, hp := Block78848.hp1006547, r := 482576, t := 714655, hrt := by decide, hc1 := Block78848.hc11006547, hpExp := Block78848.hpExp1006547, ht := by decide },
  { original := ⟨78934, by norm_num⟩, p := 1006559, hp := Block78848.hp1006559, r := 900579, t := 19914, hrt := by decide, hc1 := Block78848.hc11006559, hpExp := Block78848.hpExp1006559, ht := by decide },
  { original := ⟨78935, by norm_num⟩, p := 1006589, hp := Block78848.hp1006589, r := 923082, t := 24341, hrt := by decide, hc1 := Block78848.hc11006589, hpExp := Block78848.hpExp1006589, ht := by decide },
  { original := ⟨78936, by norm_num⟩, p := 1006609, hp := Block78848.hp1006609, r := 219733, t := 26114, hrt := by decide, hc1 := Block78848.hc11006609, hpExp := Block78848.hpExp1006609, ht := by decide },
  { original := ⟨78937, by norm_num⟩, p := 1006609, hp := Block78848.hp1006609, r := 611309, t := 67695, hrt := by decide, hc1 := Block78848.hc11006609, hpExp := Block78848.hpExp1006609, ht := by decide },
  { original := ⟨78938, by norm_num⟩, p := 1006609, hp := Block78848.hp1006609, r := 645228, t := 912800, hrt := by decide, hc1 := Block78848.hc11006609, hpExp := Block78848.hpExp1006609, ht := by decide },
  { original := ⟨78939, by norm_num⟩, p := 1006613, hp := Block78848.hp1006613, r := 334716, t := 11467, hrt := by decide, hc1 := Block78848.hc11006613, hpExp := Block78848.hpExp1006613, ht := by decide },
  { original := ⟨78940, by norm_num⟩, p := 1006637, hp := Block78848.hp1006637, r := 381013, t := 932352, hrt := by decide, hc1 := Block78848.hc11006637, hpExp := Block78848.hpExp1006637, ht := by decide },
  { original := ⟨78941, by norm_num⟩, p := 1006651, hp := Block78848.hp1006651, r := 180773, t := 153556, hrt := by decide, hc1 := Block78848.hc11006651, hpExp := Block78848.hpExp1006651, ht := by decide },
  { original := ⟨78942, by norm_num⟩, p := 1006711, hp := Block78848.hp1006711, r := 431332, t := 32163, hrt := by decide, hc1 := Block78848.hc11006711, hpExp := Block78848.hpExp1006711, ht := by decide },
  { original := ⟨78943, by norm_num⟩, p := 1006721, hp := Block78848.hp1006721, r := 464740, t := 175633, hrt := by decide, hc1 := Block78848.hc11006721, hpExp := Block78848.hpExp1006721, ht := by decide },
  { original := ⟨78944, by norm_num⟩, p := 1006751, hp := Block78848.hp1006751, r := 194384, t := 955124, hrt := by decide, hc1 := Block78848.hc11006751, hpExp := Block78848.hpExp1006751, ht := by decide },
  { original := ⟨78945, by norm_num⟩, p := 1006751, hp := Block78848.hp1006751, r := 809323, t := 136508, hrt := by decide, hc1 := Block78848.hc11006751, hpExp := Block78848.hpExp1006751, ht := by decide },
  { original := ⟨78946, by norm_num⟩, p := 1006751, hp := Block78848.hp1006751, r := 898090, t := 921870, hrt := by decide, hc1 := Block78848.hc11006751, hpExp := Block78848.hpExp1006751, ht := by decide },
  { original := ⟨78947, by norm_num⟩, p := 1006769, hp := Block78848.hp1006769, r := 378923, t := 725401, hrt := by decide, hc1 := Block78848.hc11006769, hpExp := Block78848.hpExp1006769, ht := by decide },
  { original := ⟨78948, by norm_num⟩, p := 1006781, hp := Block78848.hp1006781, r := 560363, t := 365944, hrt := by decide, hc1 := Block78848.hc11006781, hpExp := Block78848.hpExp1006781, ht := by decide },
  { original := ⟨78949, by norm_num⟩, p := 1006783, hp := Block78848.hp1006783, r := 422043, t := 794163, hrt := by decide, hc1 := Block78848.hc11006783, hpExp := Block78848.hpExp1006783, ht := by decide },
  { original := ⟨78950, by norm_num⟩, p := 1006847, hp := Block78848.hp1006847, r := 929415, t := 640371, hrt := by decide, hc1 := Block78848.hc11006847, hpExp := Block78848.hpExp1006847, ht := by decide },
  { original := ⟨78951, by norm_num⟩, p := 1006853, hp := Block78848.hp1006853, r := 544935, t := 654764, hrt := by decide, hc1 := Block78848.hc11006853, hpExp := Block78848.hpExp1006853, ht := by decide },
  { original := ⟨78952, by norm_num⟩, p := 1006861, hp := Block78848.hp1006861, r := 110804, t := 117354, hrt := by decide, hc1 := Block78848.hc11006861, hpExp := Block78848.hpExp1006861, ht := by decide },
  { original := ⟨78953, by norm_num⟩, p := 1006877, hp := Block78848.hp1006877, r := 544676, t := 230963, hrt := by decide, hc1 := Block78848.hc11006877, hpExp := Block78848.hpExp1006877, ht := by decide },
  { original := ⟨78954, by norm_num⟩, p := 1006883, hp := Block78848.hp1006883, r := 301104, t := 364015, hrt := by decide, hc1 := Block78848.hc11006883, hpExp := Block78848.hpExp1006883, ht := by decide },
  { original := ⟨78955, by norm_num⟩, p := 1006883, hp := Block78848.hp1006883, r := 671539, t := 263179, hrt := by decide, hc1 := Block78848.hc11006883, hpExp := Block78848.hpExp1006883, ht := by decide },
  { original := ⟨78956, by norm_num⟩, p := 1006883, hp := Block78848.hp1006883, r := 775523, t := 379689, hrt := by decide, hc1 := Block78848.hc11006883, hpExp := Block78848.hpExp1006883, ht := by decide },
  { original := ⟨78957, by norm_num⟩, p := 1006891, hp := Block78848.hp1006891, r := 605579, t := 50243, hrt := by decide, hc1 := Block78848.hc11006891, hpExp := Block78848.hpExp1006891, ht := by decide },
  { original := ⟨78958, by norm_num⟩, p := 1006933, hp := Block78848.hp1006933, r := 506330, t := 302202, hrt := by decide, hc1 := Block78848.hc11006933, hpExp := Block78848.hpExp1006933, ht := by decide },
  { original := ⟨78959, by norm_num⟩, p := 1006937, hp := Block78848.hp1006937, r := 645691, t := 143048, hrt := by decide, hc1 := Block78848.hc11006937, hpExp := Block78848.hpExp1006937, ht := by decide },
  { original := ⟨78960, by norm_num⟩, p := 1006949, hp := Block78848.hp1006949, r := 138354, t := 963041, hrt := by decide, hc1 := Block78848.hc11006949, hpExp := Block78848.hpExp1006949, ht := by decide },
  { original := ⟨78961, by norm_num⟩, p := 1006949, hp := Block78848.hp1006949, r := 718334, t := 206621, hrt := by decide, hc1 := Block78848.hc11006949, hpExp := Block78848.hpExp1006949, ht := by decide },
  { original := ⟨78962, by norm_num⟩, p := 1006949, hp := Block78848.hp1006949, r := 833414, t := 844236, hrt := by decide, hc1 := Block78848.hc11006949, hpExp := Block78848.hpExp1006949, ht := by decide },
  { original := ⟨78963, by norm_num⟩, p := 1006979, hp := Block78848.hp1006979, r := 49983, t := 298701, hrt := by decide, hc1 := Block78848.hc11006979, hpExp := Block78848.hpExp1006979, ht := by decide },
  { original := ⟨78964, by norm_num⟩, p := 1006979, hp := Block78848.hp1006979, r := 220474, t := 715696, hrt := by decide, hc1 := Block78848.hc11006979, hpExp := Block78848.hpExp1006979, ht := by decide },
  { original := ⟨78965, by norm_num⟩, p := 1006979, hp := Block78848.hp1006979, r := 254562, t := 999561, hrt := by decide, hc1 := Block78848.hc11006979, hpExp := Block78848.hpExp1006979, ht := by decide },
  { original := ⟨78966, by norm_num⟩, p := 1006987, hp := Block78848.hp1006987, r := 860611, t := 798882, hrt := by decide, hc1 := Block78848.hc11006987, hpExp := Block78848.hpExp1006987, ht := by decide },
  { original := ⟨78967, by norm_num⟩, p := 1006991, hp := Block78848.hp1006991, r := 662815, t := 205469, hrt := by decide, hc1 := Block78848.hc11006991, hpExp := Block78848.hpExp1006991, ht := by decide },
  { original := ⟨78968, by norm_num⟩, p := 1007021, hp := Block78848.hp1007021, r := 622195, t := 954899, hrt := by decide, hc1 := Block78848.hc11007021, hpExp := Block78848.hpExp1007021, ht := by decide },
  { original := ⟨78969, by norm_num⟩, p := 1007023, hp := Block78848.hp1007023, r := 405605, t := 97666, hrt := by decide, hc1 := Block78848.hc11007023, hpExp := Block78848.hpExp1007023, ht := by decide },
  { original := ⟨78970, by norm_num⟩, p := 1007047, hp := Block78848.hp1007047, r := 418203, t := 593126, hrt := by decide, hc1 := Block78848.hc11007047, hpExp := Block78848.hpExp1007047, ht := by decide },
  { original := ⟨78971, by norm_num⟩, p := 1007059, hp := Block78848.hp1007059, r := 977556, t := 164985, hrt := by decide, hc1 := Block78848.hc11007059, hpExp := Block78848.hpExp1007059, ht := by decide },
  { original := ⟨78972, by norm_num⟩, p := 1007089, hp := Block78848.hp1007089, r := 282939, t := 969715, hrt := by decide, hc1 := Block78848.hc11007089, hpExp := Block78848.hpExp1007089, ht := by decide },
  { original := ⟨78973, by norm_num⟩, p := 1007119, hp := Block78848.hp1007119, r := 10074, t := 139725, hrt := by decide, hc1 := Block78848.hc11007119, hpExp := Block78848.hpExp1007119, ht := by decide },
  { original := ⟨78974, by norm_num⟩, p := 1007119, hp := Block78848.hp1007119, r := 347496, t := 607471, hrt := by decide, hc1 := Block78848.hc11007119, hpExp := Block78848.hpExp1007119, ht := by decide },
  { original := ⟨78975, by norm_num⟩, p := 1007119, hp := Block78848.hp1007119, r := 878998, t := 259923, hrt := by decide, hc1 := Block78848.hc11007119, hpExp := Block78848.hpExp1007119, ht := by decide },
  { original := ⟨78976, by norm_num⟩, p := 1007161, hp := Block78848.hp1007161, r := 930687, t := 47109, hrt := by decide, hc1 := Block78848.hc11007161, hpExp := Block78848.hpExp1007161, ht := by decide },
  { original := ⟨78977, by norm_num⟩, p := 1007173, hp := Block78848.hp1007173, r := 814188, t := 337765, hrt := by decide, hc1 := Block78848.hc11007173, hpExp := Block78848.hpExp1007173, ht := by decide },
  { original := ⟨78978, by norm_num⟩, p := 1007179, hp := Block78848.hp1007179, r := 498314, t := 708065, hrt := by decide, hc1 := Block78848.hc11007179, hpExp := Block78848.hpExp1007179, ht := by decide },
  { original := ⟨78979, by norm_num⟩, p := 1007231, hp := Block78848.hp1007231, r := 777630, t := 476483, hrt := by decide, hc1 := Block78848.hc11007231, hpExp := Block78848.hpExp1007231, ht := by decide },
  { original := ⟨78980, by norm_num⟩, p := 1007297, hp := Block78848.hp1007297, r := 141308, t := 303059, hrt := by decide, hc1 := Block78848.hc11007297, hpExp := Block78848.hpExp1007297, ht := by decide },
  { original := ⟨78981, by norm_num⟩, p := 1007299, hp := Block78848.hp1007299, r := 487333, t := 101478, hrt := by decide, hc1 := Block78848.hc11007299, hpExp := Block78848.hpExp1007299, ht := by decide },
  { original := ⟨78982, by norm_num⟩, p := 1007339, hp := Block78848.hp1007339, r := 711385, t := 237732, hrt := by decide, hc1 := Block78848.hc11007339, hpExp := Block78848.hpExp1007339, ht := by decide },
  { original := ⟨78983, by norm_num⟩, p := 1007381, hp := Block78848.hp1007381, r := 512382, t := 375638, hrt := by decide, hc1 := Block78848.hc11007381, hpExp := Block78848.hpExp1007381, ht := by decide },
  { original := ⟨78984, by norm_num⟩, p := 1007387, hp := Block78848.hp1007387, r := 428854, t := 554126, hrt := by decide, hc1 := Block78848.hc11007387, hpExp := Block78848.hpExp1007387, ht := by decide },
  { original := ⟨78985, by norm_num⟩, p := 1007417, hp := Block78848.hp1007417, r := 104728, t := 719531, hrt := by decide, hc1 := Block78848.hc11007417, hpExp := Block78848.hpExp1007417, ht := by decide },
  { original := ⟨78986, by norm_num⟩, p := 1007429, hp := Block78848.hp1007429, r := 903762, t := 304145, hrt := by decide, hc1 := Block78848.hc11007429, hpExp := Block78848.hpExp1007429, ht := by decide },
  { original := ⟨78987, by norm_num⟩, p := 1007441, hp := Block78848.hp1007441, r := 323641, t := 778073, hrt := by decide, hc1 := Block78848.hc11007441, hpExp := Block78848.hpExp1007441, ht := by decide },
  { original := ⟨78988, by norm_num⟩, p := 1007459, hp := Block78848.hp1007459, r := 450609, t := 151698, hrt := by decide, hc1 := Block78848.hc11007459, hpExp := Block78848.hpExp1007459, ht := by decide },
  { original := ⟨78989, by norm_num⟩, p := 1007459, hp := Block78848.hp1007459, r := 477818, t := 489589, hrt := by decide, hc1 := Block78848.hc11007459, hpExp := Block78848.hpExp1007459, ht := by decide },
  { original := ⟨78990, by norm_num⟩, p := 1007459, hp := Block78848.hp1007459, r := 519554, t := 366172, hrt := by decide, hc1 := Block78848.hc11007459, hpExp := Block78848.hpExp1007459, ht := by decide },
  { original := ⟨78991, by norm_num⟩, p := 1007467, hp := Block78848.hp1007467, r := 452320, t := 847825, hrt := by decide, hc1 := Block78848.hc11007467, hpExp := Block78848.hpExp1007467, ht := by decide },
  { original := ⟨78992, by norm_num⟩, p := 1007557, hp := Block78848.hp1007557, r := 503398, t := 901346, hrt := by decide, hc1 := Block78848.hc11007557, hpExp := Block78848.hpExp1007557, ht := by decide },
  { original := ⟨78993, by norm_num⟩, p := 1007597, hp := Block78848.hp1007597, r := 172017, t := 563655, hrt := by decide, hc1 := Block78848.hc11007597, hpExp := Block78848.hpExp1007597, ht := by decide },
  { original := ⟨78994, by norm_num⟩, p := 1007599, hp := Block78848.hp1007599, r := 896872, t := 764427, hrt := by decide, hc1 := Block78848.hc11007599, hpExp := Block78848.hpExp1007599, ht := by decide },
  { original := ⟨78995, by norm_num⟩, p := 1007647, hp := Block78848.hp1007647, r := 803667, t := 281798, hrt := by decide, hc1 := Block78848.hc11007647, hpExp := Block78848.hpExp1007647, ht := by decide },
  { original := ⟨78996, by norm_num⟩, p := 1007651, hp := Block78848.hp1007651, r := 195800, t := 875467, hrt := by decide, hc1 := Block78848.hc11007651, hpExp := Block78848.hpExp1007651, ht := by decide },
  { original := ⟨78997, by norm_num⟩, p := 1007681, hp := Block78848.hp1007681, r := 544538, t := 886840, hrt := by decide, hc1 := Block78848.hc11007681, hpExp := Block78848.hpExp1007681, ht := by decide },
  { original := ⟨78998, by norm_num⟩, p := 1007683, hp := Block78848.hp1007683, r := 117024, t := 220193, hrt := by decide, hc1 := Block78848.hc11007683, hpExp := Block78848.hpExp1007683, ht := by decide },
  { original := ⟨78999, by norm_num⟩, p := 1007683, hp := Block78848.hp1007683, r := 536394, t := 673044, hrt := by decide, hc1 := Block78848.hc11007683, hpExp := Block78848.hpExp1007683, ht := by decide },
  { original := ⟨79000, by norm_num⟩, p := 1007683, hp := Block78848.hp1007683, r := 943725, t := 114446, hrt := by decide, hc1 := Block78848.hc11007683, hpExp := Block78848.hpExp1007683, ht := by decide },
  { original := ⟨79001, by norm_num⟩, p := 1007701, hp := Block78848.hp1007701, r := 126673, t := 926709, hrt := by decide, hc1 := Block78848.hc11007701, hpExp := Block78848.hpExp1007701, ht := by decide },
  { original := ⟨79002, by norm_num⟩, p := 1007711, hp := Block78848.hp1007711, r := 313546, t := 362397, hrt := by decide, hc1 := Block78848.hc11007711, hpExp := Block78848.hpExp1007711, ht := by decide },
  { original := ⟨79003, by norm_num⟩, p := 1007711, hp := Block78848.hp1007711, r := 443403, t := 378041, hrt := by decide, hc1 := Block78848.hc11007711, hpExp := Block78848.hpExp1007711, ht := by decide },
  { original := ⟨79004, by norm_num⟩, p := 1007711, hp := Block78848.hp1007711, r := 792924, t := 267273, hrt := by decide, hc1 := Block78848.hc11007711, hpExp := Block78848.hpExp1007711, ht := by decide },
  { original := ⟨79005, by norm_num⟩, p := 1007719, hp := Block78848.hp1007719, r := 251835, t := 342915, hrt := by decide, hc1 := Block78848.hc11007719, hpExp := Block78848.hpExp1007719, ht := by decide },
  { original := ⟨79006, by norm_num⟩, p := 1007719, hp := Block78848.hp1007719, r := 466551, t := 493616, hrt := by decide, hc1 := Block78848.hc11007719, hpExp := Block78848.hpExp1007719, ht := by decide },
  { original := ⟨79007, by norm_num⟩, p := 1007719, hp := Block78848.hp1007719, r := 499757, t := 171188, hrt := by decide, hc1 := Block78848.hc11007719, hpExp := Block78848.hpExp1007719, ht := by decide },
  { original := ⟨79008, by norm_num⟩, p := 1007723, hp := Block78848.hp1007723, r := 71333, t := 822117, hrt := by decide, hc1 := Block78848.hc11007723, hpExp := Block78848.hpExp1007723, ht := by decide },
  { original := ⟨79009, by norm_num⟩, p := 1007723, hp := Block78848.hp1007723, r := 90903, t := 367477, hrt := by decide, hc1 := Block78848.hc11007723, hpExp := Block78848.hpExp1007723, ht := by decide },
  { original := ⟨79010, by norm_num⟩, p := 1007723, hp := Block78848.hp1007723, r := 605644, t := 825852, hrt := by decide, hc1 := Block78848.hc11007723, hpExp := Block78848.hpExp1007723, ht := by decide },
  { original := ⟨79011, by norm_num⟩, p := 1007731, hp := Block78848.hp1007731, r := 390325, t := 394615, hrt := by decide, hc1 := Block78848.hc11007731, hpExp := Block78848.hpExp1007731, ht := by decide },
  { original := ⟨79012, by norm_num⟩, p := 1007749, hp := Block78848.hp1007749, r := 62772, t := 626454, hrt := by decide, hc1 := Block78848.hc11007749, hpExp := Block78848.hpExp1007749, ht := by decide },
  { original := ⟨79013, by norm_num⟩, p := 1007749, hp := Block78848.hp1007749, r := 105273, t := 42002, hrt := by decide, hc1 := Block78848.hc11007749, hpExp := Block78848.hpExp1007749, ht := by decide },
  { original := ⟨79014, by norm_num⟩, p := 1007749, hp := Block78848.hp1007749, r := 978745, t := 339293, hrt := by decide, hc1 := Block78848.hc11007749, hpExp := Block78848.hpExp1007749, ht := by decide },
  { original := ⟨79015, by norm_num⟩, p := 1007753, hp := Block78848.hp1007753, r := 225433, t := 811491, hrt := by decide, hc1 := Block78848.hc11007753, hpExp := Block78848.hpExp1007753, ht := by decide },
  { original := ⟨79016, by norm_num⟩, p := 1007759, hp := Block78848.hp1007759, r := 510609, t := 264417, hrt := by decide, hc1 := Block78848.hc11007759, hpExp := Block78848.hpExp1007759, ht := by decide },
  { original := ⟨79017, by norm_num⟩, p := 1007771, hp := Block78848.hp1007771, r := 258205, t := 323634, hrt := by decide, hc1 := Block78848.hc11007771, hpExp := Block78848.hpExp1007771, ht := by decide },
  { original := ⟨79018, by norm_num⟩, p := 1007801, hp := Block78848.hp1007801, r := 574372, t := 50957, hrt := by decide, hc1 := Block78848.hc11007801, hpExp := Block78848.hpExp1007801, ht := by decide },
  { original := ⟨79019, by norm_num⟩, p := 1007807, hp := Block78848.hp1007807, r := 658450, t := 8263, hrt := by decide, hc1 := Block78848.hc11007807, hpExp := Block78848.hpExp1007807, ht := by decide },
  { original := ⟨79020, by norm_num⟩, p := 1007813, hp := Block78848.hp1007813, r := 770151, t := 156287, hrt := by decide, hc1 := Block78848.hc11007813, hpExp := Block78848.hpExp1007813, ht := by decide },
  { original := ⟨79021, by norm_num⟩, p := 1007857, hp := Block78848.hp1007857, r := 817270, t := 104083, hrt := by decide, hc1 := Block78848.hc11007857, hpExp := Block78848.hpExp1007857, ht := by decide },
  { original := ⟨79022, by norm_num⟩, p := 1007861, hp := Block78848.hp1007861, r := 834955, t := 165615, hrt := by decide, hc1 := Block78848.hc11007861, hpExp := Block78848.hpExp1007861, ht := by decide },
  { original := ⟨79023, by norm_num⟩, p := 1007873, hp := Block78848.hp1007873, r := 279286, t := 489460, hrt := by decide, hc1 := Block78848.hc11007873, hpExp := Block78848.hpExp1007873, ht := by decide },
  { original := ⟨79024, by norm_num⟩, p := 1007873, hp := Block78848.hp1007873, r := 393694, t := 547079, hrt := by decide, hc1 := Block78848.hc11007873, hpExp := Block78848.hpExp1007873, ht := by decide },
  { original := ⟨79025, by norm_num⟩, p := 1007873, hp := Block78848.hp1007873, r := 854079, t := 979207, hrt := by decide, hc1 := Block78848.hc11007873, hpExp := Block78848.hpExp1007873, ht := by decide },
  { original := ⟨79026, by norm_num⟩, p := 1007887, hp := Block78848.hp1007887, r := 715007, t := 617690, hrt := by decide, hc1 := Block78848.hc11007887, hpExp := Block78848.hpExp1007887, ht := by decide },
  { original := ⟨79027, by norm_num⟩, p := 1007891, hp := Block78848.hp1007891, r := 441211, t := 301756, hrt := by decide, hc1 := Block78848.hc11007891, hpExp := Block78848.hpExp1007891, ht := by decide },
  { original := ⟨79028, by norm_num⟩, p := 1007933, hp := Block78848.hp1007933, r := 609445, t := 411779, hrt := by decide, hc1 := Block78848.hc11007933, hpExp := Block78848.hpExp1007933, ht := by decide },
  { original := ⟨79029, by norm_num⟩, p := 1007939, hp := Block78848.hp1007939, r := 82201, t := 67551, hrt := by decide, hc1 := Block78848.hc11007939, hpExp := Block78848.hpExp1007939, ht := by decide },
  { original := ⟨79030, by norm_num⟩, p := 1007959, hp := Block78848.hp1007959, r := 486442, t := 275550, hrt := by decide, hc1 := Block78848.hc11007959, hpExp := Block78848.hpExp1007959, ht := by decide },
  { original := ⟨79031, by norm_num⟩, p := 1007971, hp := Block78848.hp1007971, r := 444996, t := 193790, hrt := by decide, hc1 := Block78848.hc11007971, hpExp := Block78848.hpExp1007971, ht := by decide },
  { original := ⟨79032, by norm_num⟩, p := 1008013, hp := Block78848.hp1008013, r := 379211, t := 670364, hrt := by decide, hc1 := Block78848.hc11008013, hpExp := Block78848.hpExp1008013, ht := by decide },
  { original := ⟨79033, by norm_num⟩, p := 1008013, hp := Block78848.hp1008013, r := 501402, t := 886954, hrt := by decide, hc1 := Block78848.hc11008013, hpExp := Block78848.hpExp1008013, ht := by decide },
  { original := ⟨79034, by norm_num⟩, p := 1008013, hp := Block78848.hp1008013, r := 720793, t := 458708, hrt := by decide, hc1 := Block78848.hc11008013, hpExp := Block78848.hpExp1008013, ht := by decide },
  { original := ⟨79035, by norm_num⟩, p := 1008017, hp := Block78848.hp1008017, r := 74470, t := 269085, hrt := by decide, hc1 := Block78848.hc11008017, hpExp := Block78848.hpExp1008017, ht := by decide },
  { original := ⟨79036, by norm_num⟩, p := 1008031, hp := Block78848.hp1008031, r := 933274, t := 404625, hrt := by decide, hc1 := Block78848.hc11008031, hpExp := Block78848.hpExp1008031, ht := by decide },
  { original := ⟨79037, by norm_num⟩, p := 1008037, hp := Block78848.hp1008037, r := 52452, t := 757067, hrt := by decide, hc1 := Block78848.hc11008037, hpExp := Block78848.hpExp1008037, ht := by decide },
  { original := ⟨79038, by norm_num⟩, p := 1008041, hp := Block78848.hp1008041, r := 188521, t := 445574, hrt := by decide, hc1 := Block78848.hc11008041, hpExp := Block78848.hpExp1008041, ht := by decide },
  { original := ⟨79039, by norm_num⟩, p := 1008041, hp := Block78848.hp1008041, r := 390327, t := 37435, hrt := by decide, hc1 := Block78848.hc11008041, hpExp := Block78848.hpExp1008041, ht := by decide },
  { original := ⟨79040, by norm_num⟩, p := 1008041, hp := Block78848.hp1008041, r := 832632, t := 525032, hrt := by decide, hc1 := Block78848.hc11008041, hpExp := Block78848.hpExp1008041, ht := by decide },
  { original := ⟨79041, by norm_num⟩, p := 1008043, hp := Block78848.hp1008043, r := 78278, t := 945552, hrt := by decide, hc1 := Block78848.hc11008043, hpExp := Block78848.hpExp1008043, ht := by decide },
  { original := ⟨79042, by norm_num⟩, p := 1008101, hp := Block78848.hp1008101, r := 204635, t := 33298, hrt := by decide, hc1 := Block78848.hc11008101, hpExp := Block78848.hpExp1008101, ht := by decide },
  { original := ⟨79043, by norm_num⟩, p := 1008101, hp := Block78848.hp1008101, r := 391597, t := 269709, hrt := by decide, hc1 := Block78848.hc11008101, hpExp := Block78848.hpExp1008101, ht := by decide },
  { original := ⟨79044, by norm_num⟩, p := 1008101, hp := Block78848.hp1008101, r := 418983, t := 705094, hrt := by decide, hc1 := Block78848.hc11008101, hpExp := Block78848.hpExp1008101, ht := by decide },
  { original := ⟨79045, by norm_num⟩, p := 1008131, hp := Block78848.hp1008131, r := 328474, t := 935552, hrt := by decide, hc1 := Block78848.hc11008131, hpExp := Block78848.hpExp1008131, ht := by decide },
  { original := ⟨79046, by norm_num⟩, p := 1008131, hp := Block78848.hp1008131, r := 584305, t := 718585, hrt := by decide, hc1 := Block78848.hc11008131, hpExp := Block78848.hpExp1008131, ht := by decide },
  { original := ⟨79047, by norm_num⟩, p := 1008131, hp := Block78848.hp1008131, r := 956808, t := 362125, hrt := by decide, hc1 := Block78848.hc11008131, hpExp := Block78848.hpExp1008131, ht := by decide },
  { original := ⟨79048, by norm_num⟩, p := 1008157, hp := Block78848.hp1008157, r := 856008, t := 595955, hrt := by decide, hc1 := Block78848.hc11008157, hpExp := Block78848.hpExp1008157, ht := by decide },
  { original := ⟨79049, by norm_num⟩, p := 1008181, hp := Block78848.hp1008181, r := 819973, t := 221394, hrt := by decide, hc1 := Block78848.hc11008181, hpExp := Block78848.hpExp1008181, ht := by decide },
  { original := ⟨79050, by norm_num⟩, p := 1008193, hp := Block78848.hp1008193, r := 114671, t := 532041, hrt := by decide, hc1 := Block78848.hc11008193, hpExp := Block78848.hpExp1008193, ht := by decide },
  { original := ⟨79051, by norm_num⟩, p := 1008199, hp := Block78848.hp1008199, r := 806758, t := 430515, hrt := by decide, hc1 := Block78848.hc11008199, hpExp := Block78848.hpExp1008199, ht := by decide },
  { original := ⟨79052, by norm_num⟩, p := 1008223, hp := Block78848.hp1008223, r := 589782, t := 210510, hrt := by decide, hc1 := Block78848.hc11008223, hpExp := Block78848.hpExp1008223, ht := by decide },
  { original := ⟨79053, by norm_num⟩, p := 1008229, hp := Block78848.hp1008229, r := 132517, t := 86147, hrt := by decide, hc1 := Block78848.hc11008229, hpExp := Block78848.hpExp1008229, ht := by decide },
  { original := ⟨79054, by norm_num⟩, p := 1008239, hp := Block78848.hp1008239, r := 713425, t := 26608, hrt := by decide, hc1 := Block78848.hc11008239, hpExp := Block78848.hpExp1008239, ht := by decide },
  { original := ⟨79055, by norm_num⟩, p := 1008257, hp := Block78848.hp1008257, r := 299377, t := 978774, hrt := by decide, hc1 := Block78848.hc11008257, hpExp := Block78848.hpExp1008257, ht := by decide },
  { original := ⟨79056, by norm_num⟩, p := 1008317, hp := Block78848.hp1008317, r := 926032, t := 353044, hrt := by decide, hc1 := Block78848.hc11008317, hpExp := Block78848.hpExp1008317, ht := by decide },
  { original := ⟨79057, by norm_num⟩, p := 1008323, hp := Block78848.hp1008323, r := 415389, t := 200058, hrt := by decide, hc1 := Block78848.hc11008323, hpExp := Block78848.hpExp1008323, ht := by decide },
  { original := ⟨79058, by norm_num⟩, p := 1008331, hp := Block78848.hp1008331, r := 502425, t := 52747, hrt := by decide, hc1 := Block78848.hc11008331, hpExp := Block78848.hpExp1008331, ht := by decide },
  { original := ⟨79059, by norm_num⟩, p := 1008347, hp := Block78848.hp1008347, r := 256922, t := 967901, hrt := by decide, hc1 := Block78848.hc11008347, hpExp := Block78848.hpExp1008347, ht := by decide },
  { original := ⟨79060, by norm_num⟩, p := 1008347, hp := Block78848.hp1008347, r := 990489, t := 1006345, hrt := by decide, hc1 := Block78848.hc11008347, hpExp := Block78848.hpExp1008347, ht := by decide },
  { original := ⟨79061, by norm_num⟩, p := 1008347, hp := Block78848.hp1008347, r := 999594, t := 42448, hrt := by decide, hc1 := Block78848.hc11008347, hpExp := Block78848.hpExp1008347, ht := by decide },
  { original := ⟨79062, by norm_num⟩, p := 1008353, hp := Block78848.hp1008353, r := 217093, t := 23745, hrt := by decide, hc1 := Block78848.hc11008353, hpExp := Block78848.hpExp1008353, ht := by decide },
  { original := ⟨79063, by norm_num⟩, p := 1008379, hp := Block78848.hp1008379, r := 148256, t := 355694, hrt := by decide, hc1 := Block78848.hc11008379, hpExp := Block78848.hpExp1008379, ht := by decide },
  { original := ⟨79064, by norm_num⟩, p := 1008407, hp := Block78848.hp1008407, r := 585098, t := 514853, hrt := by decide, hc1 := Block78848.hc11008407, hpExp := Block78848.hpExp1008407, ht := by decide },
  { original := ⟨79065, by norm_num⟩, p := 1008419, hp := Block78848.hp1008419, r := 271845, t := 15700, hrt := by decide, hc1 := Block78848.hc11008419, hpExp := Block78848.hpExp1008419, ht := by decide },
  { original := ⟨79066, by norm_num⟩, p := 1008421, hp := Block78848.hp1008421, r := 504253, t := 657905, hrt := by decide, hc1 := Block78848.hc11008421, hpExp := Block78848.hpExp1008421, ht := by decide },
  { original := ⟨79067, by norm_num⟩, p := 1008433, hp := Block78848.hp1008433, r := 903120, t := 745751, hrt := by decide, hc1 := Block78848.hc11008433, hpExp := Block78848.hpExp1008433, ht := by decide },
  { original := ⟨79068, by norm_num⟩, p := 1008437, hp := Block78848.hp1008437, r := 462933, t := 700233, hrt := by decide, hc1 := Block78848.hc11008437, hpExp := Block78848.hpExp1008437, ht := by decide },
  { original := ⟨79069, by norm_num⟩, p := 1008451, hp := Block78848.hp1008451, r := 557090, t := 64272, hrt := by decide, hc1 := Block78848.hc11008451, hpExp := Block78848.hpExp1008451, ht := by decide },
  { original := ⟨79070, by norm_num⟩, p := 1008467, hp := Block78848.hp1008467, r := 248540, t := 291561, hrt := by decide, hc1 := Block78848.hc11008467, hpExp := Block78848.hpExp1008467, ht := by decide },
  { original := ⟨79071, by norm_num⟩, p := 1008493, hp := Block78848.hp1008493, r := 501163, t := 712406, hrt := by decide, hc1 := Block78848.hc11008493, hpExp := Block78848.hpExp1008493, ht := by decide },
  { original := ⟨79072, by norm_num⟩, p := 1008503, hp := Block78848.hp1008503, r := 688661, t := 960723, hrt := by decide, hc1 := Block78848.hc11008503, hpExp := Block78848.hpExp1008503, ht := by decide },
  { original := ⟨79073, by norm_num⟩, p := 1008503, hp := Block78848.hp1008503, r := 778628, t := 894834, hrt := by decide, hc1 := Block78848.hc11008503, hpExp := Block78848.hpExp1008503, ht := by decide },
  { original := ⟨79074, by norm_num⟩, p := 1008503, hp := Block78848.hp1008503, r := 936084, t := 161449, hrt := by decide, hc1 := Block78848.hc11008503, hpExp := Block78848.hpExp1008503, ht := by decide },
  { original := ⟨79075, by norm_num⟩, p := 1008547, hp := Block78848.hp1008547, r := 13232, t := 459279, hrt := by decide, hc1 := Block78848.hc11008547, hpExp := Block78848.hpExp1008547, ht := by decide },
  { original := ⟨79076, by norm_num⟩, p := 1008563, hp := Block78848.hp1008563, r := 824136, t := 161411, hrt := by decide, hc1 := Block78848.hc11008563, hpExp := Block78848.hpExp1008563, ht := by decide },
  { original := ⟨79077, by norm_num⟩, p := 1008571, hp := Block78848.hp1008571, r := 585500, t := 863667, hrt := by decide, hc1 := Block78848.hc11008571, hpExp := Block78848.hpExp1008571, ht := by decide },
  { original := ⟨79078, by norm_num⟩, p := 1008587, hp := Block78848.hp1008587, r := 83694, t := 262855, hrt := by decide, hc1 := Block78848.hc11008587, hpExp := Block78848.hpExp1008587, ht := by decide },
  { original := ⟨79079, by norm_num⟩, p := 1008589, hp := Block78848.hp1008589, r := 430535, t := 113010, hrt := by decide, hc1 := Block78848.hc11008589, hpExp := Block78848.hpExp1008589, ht := by decide },
  { original := ⟨79080, by norm_num⟩, p := 1008607, hp := Block78848.hp1008607, r := 118003, t := 593979, hrt := by decide, hc1 := Block78848.hc11008607, hpExp := Block78848.hpExp1008607, ht := by decide },
  { original := ⟨79081, by norm_num⟩, p := 1008607, hp := Block78848.hp1008607, r := 627451, t := 124611, hrt := by decide, hc1 := Block78848.hc11008607, hpExp := Block78848.hpExp1008607, ht := by decide },
  { original := ⟨79082, by norm_num⟩, p := 1008607, hp := Block78848.hp1008607, r := 903978, t := 290017, hrt := by decide, hc1 := Block78848.hc11008607, hpExp := Block78848.hpExp1008607, ht := by decide },
  { original := ⟨79083, by norm_num⟩, p := 1008613, hp := Block78848.hp1008613, r := 64127, t := 870375, hrt := by decide, hc1 := Block78848.hc11008613, hpExp := Block78848.hpExp1008613, ht := by decide },
  { original := ⟨79084, by norm_num⟩, p := 1008659, hp := Block78848.hp1008659, r := 329928, t := 915756, hrt := by decide, hc1 := Block78848.hc11008659, hpExp := Block78848.hpExp1008659, ht := by decide },
  { original := ⟨79085, by norm_num⟩, p := 1008659, hp := Block78848.hp1008659, r := 392681, t := 871772, hrt := by decide, hc1 := Block78848.hc11008659, hpExp := Block78848.hpExp1008659, ht := by decide },
  { original := ⟨79086, by norm_num⟩, p := 1008659, hp := Block78848.hp1008659, r := 702233, t := 229790, hrt := by decide, hc1 := Block78848.hc11008659, hpExp := Block78848.hpExp1008659, ht := by decide },
  { original := ⟨79087, by norm_num⟩, p := 1008719, hp := Block78848.hp1008719, r := 660142, t := 989191, hrt := by decide, hc1 := Block78848.hc11008719, hpExp := Block78848.hpExp1008719, ht := by decide },
  { original := ⟨79088, by norm_num⟩, p := 1008743, hp := Block78848.hp1008743, r := 620481, t := 202643, hrt := by decide, hc1 := Block78848.hc11008743, hpExp := Block78848.hpExp1008743, ht := by decide },
  { original := ⟨79089, by norm_num⟩, p := 1008773, hp := Block78848.hp1008773, r := 54769, t := 763278, hrt := by decide, hc1 := Block78848.hc11008773, hpExp := Block78848.hpExp1008773, ht := by decide },
  { original := ⟨79090, by norm_num⟩, p := 1008773, hp := Block78848.hp1008773, r := 490571, t := 268723, hrt := by decide, hc1 := Block78848.hc11008773, hpExp := Block78848.hpExp1008773, ht := by decide },
  { original := ⟨79091, by norm_num⟩, p := 1008773, hp := Block78848.hp1008773, r := 838732, t := 985545, hrt := by decide, hc1 := Block78848.hc11008773, hpExp := Block78848.hpExp1008773, ht := by decide },
  { original := ⟨79092, by norm_num⟩, p := 1008779, hp := Block78848.hp1008779, r := 62776, t := 490113, hrt := by decide, hc1 := Block78848.hc11008779, hpExp := Block78848.hpExp1008779, ht := by decide },
  { original := ⟨79093, by norm_num⟩, p := 1008779, hp := Block78848.hp1008779, r := 225851, t := 255787, hrt := by decide, hc1 := Block78848.hc11008779, hpExp := Block78848.hpExp1008779, ht := by decide },
  { original := ⟨79094, by norm_num⟩, p := 1008779, hp := Block78848.hp1008779, r := 874883, t := 262879, hrt := by decide, hc1 := Block78848.hc11008779, hpExp := Block78848.hpExp1008779, ht := by decide },
  { original := ⟨79095, by norm_num⟩, p := 1008793, hp := Block78848.hp1008793, r := 89558, t := 556612, hrt := by decide, hc1 := Block78848.hc11008793, hpExp := Block78848.hpExp1008793, ht := by decide },
  { original := ⟨79096, by norm_num⟩, p := 1008809, hp := Block78848.hp1008809, r := 532604, t := 19419, hrt := by decide, hc1 := Block78848.hc11008809, hpExp := Block78848.hpExp1008809, ht := by decide },
  { original := ⟨79097, by norm_num⟩, p := 1008829, hp := Block78848.hp1008829, r := 772152, t := 235465, hrt := by decide, hc1 := Block78848.hc11008829, hpExp := Block78848.hpExp1008829, ht := by decide },
  { original := ⟨79098, by norm_num⟩, p := 1008829, hp := Block78848.hp1008829, r := 785563, t := 651864, hrt := by decide, hc1 := Block78848.hc11008829, hpExp := Block78848.hpExp1008829, ht := by decide },
  { original := ⟨79099, by norm_num⟩, p := 1008829, hp := Block78848.hp1008829, r := 812544, t := 121500, hrt := by decide, hc1 := Block78848.hc11008829, hpExp := Block78848.hpExp1008829, ht := by decide },
  { original := ⟨79100, by norm_num⟩, p := 1008851, hp := Block78848.hp1008851, r := 21580, t := 817379, hrt := by decide, hc1 := Block78848.hc11008851, hpExp := Block78848.hpExp1008851, ht := by decide },
  { original := ⟨79101, by norm_num⟩, p := 1008853, hp := Block78848.hp1008853, r := 933200, t := 252787, hrt := by decide, hc1 := Block78848.hc11008853, hpExp := Block78848.hpExp1008853, ht := by decide },
  { original := ⟨79102, by norm_num⟩, p := 1008857, hp := Block78848.hp1008857, r := 481343, t := 332502, hrt := by decide, hc1 := Block78848.hc11008857, hpExp := Block78848.hpExp1008857, ht := by decide },
  { original := ⟨79103, by norm_num⟩, p := 1008871, hp := Block78848.hp1008871, r := 896678, t := 955651, hrt := by decide, hc1 := Block78848.hc11008871, hpExp := Block78848.hpExp1008871, ht := by decide },
  { original := ⟨79104, by norm_num⟩, p := 1008901, hp := Block78848.hp1008901, r := 634806, t := 636141, hrt := by decide, hc1 := Block78848.hc11008901, hpExp := Block78848.hpExp1008901, ht := by decide },
  { original := ⟨79105, by norm_num⟩, p := 1008911, hp := Block78848.hp1008911, r := 28644, t := 958957, hrt := by decide, hc1 := Block78848.hc11008911, hpExp := Block78848.hpExp1008911, ht := by decide },
  { original := ⟨79106, by norm_num⟩, p := 1008947, hp := Block78848.hp1008947, r := 115481, t := 93031, hrt := by decide, hc1 := Block78848.hc11008947, hpExp := Block78848.hpExp1008947, ht := by decide },
  { original := ⟨79107, by norm_num⟩, p := 1008979, hp := Block78848.hp1008979, r := 336628, t := 307250, hrt := by decide, hc1 := Block78848.hc11008979, hpExp := Block78848.hpExp1008979, ht := by decide },
  { original := ⟨79108, by norm_num⟩, p := 1008983, hp := Block78848.hp1008983, r := 175495, t := 271163, hrt := by decide, hc1 := Block78848.hc11008983, hpExp := Block78848.hpExp1008983, ht := by decide },
  { original := ⟨79109, by norm_num⟩, p := 1009037, hp := Block78848.hp1009037, r := 419064, t := 817575, hrt := by decide, hc1 := Block78848.hc11009037, hpExp := Block78848.hpExp1009037, ht := by decide },
  { original := ⟨79110, by norm_num⟩, p := 1009037, hp := Block78848.hp1009037, r := 593077, t := 573273, hrt := by decide, hc1 := Block78848.hc11009037, hpExp := Block78848.hpExp1009037, ht := by decide },
  { original := ⟨79111, by norm_num⟩, p := 1009037, hp := Block78848.hp1009037, r := 932564, t := 627226, hrt := by decide, hc1 := Block78848.hc11009037, hpExp := Block78848.hpExp1009037, ht := by decide },
  { original := ⟨79112, by norm_num⟩, p := 1009061, hp := Block78848.hp1009061, r := 706066, t := 716885, hrt := by decide, hc1 := Block78848.hc11009061, hpExp := Block78848.hpExp1009061, ht := by decide },
  { original := ⟨79113, by norm_num⟩, p := 1009097, hp := Block78848.hp1009097, r := 900056, t := 781245, hrt := by decide, hc1 := Block78848.hc11009097, hpExp := Block78848.hpExp1009097, ht := by decide },
  { original := ⟨79114, by norm_num⟩, p := 1009153, hp := Block78848.hp1009153, r := 608626, t := 957335, hrt := by decide, hc1 := Block78848.hc11009153, hpExp := Block78848.hpExp1009153, ht := by decide },
  { original := ⟨79115, by norm_num⟩, p := 1009159, hp := Block78848.hp1009159, r := 604641, t := 442505, hrt := by decide, hc1 := Block78848.hc11009159, hpExp := Block78848.hpExp1009159, ht := by decide },
  { original := ⟨79116, by norm_num⟩, p := 1009189, hp := Block78848.hp1009189, r := 249804, t := 222800, hrt := by decide, hc1 := Block78848.hc11009189, hpExp := Block78848.hpExp1009189, ht := by decide },
  { original := ⟨79117, by norm_num⟩, p := 1009189, hp := Block78848.hp1009189, r := 636658, t := 347306, hrt := by decide, hc1 := Block78848.hc11009189, hpExp := Block78848.hpExp1009189, ht := by decide },
  { original := ⟨79118, by norm_num⟩, p := 1009189, hp := Block78848.hp1009189, r := 920717, t := 439083, hrt := by decide, hc1 := Block78848.hc11009189, hpExp := Block78848.hpExp1009189, ht := by decide },
  { original := ⟨79119, by norm_num⟩, p := 1009193, hp := Block78848.hp1009193, r := 452629, t := 583331, hrt := by decide, hc1 := Block78848.hc11009193, hpExp := Block78848.hpExp1009193, ht := by decide },
  { original := ⟨79120, by norm_num⟩, p := 1009199, hp := Block78848.hp1009199, r := 426715, t := 605226, hrt := by decide, hc1 := Block78848.hc11009199, hpExp := Block78848.hpExp1009199, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime78848 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert78848 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert78848_original : CertSeq 78848 cert78848 := by intro i; fin_cases i <;> rfl

theorem cert78848_rawRoot (i : Fin 256) : rawEval (cert78848 i).p (cert78848 i).r = 0 := by
  exact cert_rawRoot (cert78848 i)

@[simp] theorem prime78848_absNorm (i : Fin 256) :
    (prime78848 i).asIdeal.absNorm = (cert78848 i).p := by
  simp [prime78848]

@[simp] theorem prime78848_inertiaDeg (i : Fin 256) :
    (prime78848 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime78848]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert78848_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert78848_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime78848_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime78848_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
