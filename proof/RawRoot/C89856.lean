import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block89856
theorem hp1159153 : Nat.Prime 1159153 := by norm_num
theorem hc11159153 : (K28Cubic.c1 : ZMod 1159153) ≠ 0 := by decide
theorem hpExp1159153 : ¬ 1159153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159187 : Nat.Prime 1159187 := by norm_num
theorem hc11159187 : (K28Cubic.c1 : ZMod 1159187) ≠ 0 := by decide
theorem hpExp1159187 : ¬ 1159187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159189 : Nat.Prime 1159189 := by norm_num
theorem hc11159189 : (K28Cubic.c1 : ZMod 1159189) ≠ 0 := by decide
theorem hpExp1159189 : ¬ 1159189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159199 : Nat.Prime 1159199 := by norm_num
theorem hc11159199 : (K28Cubic.c1 : ZMod 1159199) ≠ 0 := by decide
theorem hpExp1159199 : ¬ 1159199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159201 : Nat.Prime 1159201 := by norm_num
theorem hc11159201 : (K28Cubic.c1 : ZMod 1159201) ≠ 0 := by decide
theorem hpExp1159201 : ¬ 1159201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159229 : Nat.Prime 1159229 := by norm_num
theorem hc11159229 : (K28Cubic.c1 : ZMod 1159229) ≠ 0 := by decide
theorem hpExp1159229 : ¬ 1159229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159231 : Nat.Prime 1159231 := by norm_num
theorem hc11159231 : (K28Cubic.c1 : ZMod 1159231) ≠ 0 := by decide
theorem hpExp1159231 : ¬ 1159231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159241 : Nat.Prime 1159241 := by norm_num
theorem hc11159241 : (K28Cubic.c1 : ZMod 1159241) ≠ 0 := by decide
theorem hpExp1159241 : ¬ 1159241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159259 : Nat.Prime 1159259 := by norm_num
theorem hc11159259 : (K28Cubic.c1 : ZMod 1159259) ≠ 0 := by decide
theorem hpExp1159259 : ¬ 1159259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159303 : Nat.Prime 1159303 := by norm_num
theorem hc11159303 : (K28Cubic.c1 : ZMod 1159303) ≠ 0 := by decide
theorem hpExp1159303 : ¬ 1159303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159337 : Nat.Prime 1159337 := by norm_num
theorem hc11159337 : (K28Cubic.c1 : ZMod 1159337) ≠ 0 := by decide
theorem hpExp1159337 : ¬ 1159337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159339 : Nat.Prime 1159339 := by norm_num
theorem hc11159339 : (K28Cubic.c1 : ZMod 1159339) ≠ 0 := by decide
theorem hpExp1159339 : ¬ 1159339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159381 : Nat.Prime 1159381 := by norm_num
theorem hc11159381 : (K28Cubic.c1 : ZMod 1159381) ≠ 0 := by decide
theorem hpExp1159381 : ¬ 1159381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159393 : Nat.Prime 1159393 := by norm_num
theorem hc11159393 : (K28Cubic.c1 : ZMod 1159393) ≠ 0 := by decide
theorem hpExp1159393 : ¬ 1159393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159397 : Nat.Prime 1159397 := by norm_num
theorem hc11159397 : (K28Cubic.c1 : ZMod 1159397) ≠ 0 := by decide
theorem hpExp1159397 : ¬ 1159397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159423 : Nat.Prime 1159423 := by norm_num
theorem hc11159423 : (K28Cubic.c1 : ZMod 1159423) ≠ 0 := by decide
theorem hpExp1159423 : ¬ 1159423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159429 : Nat.Prime 1159429 := by norm_num
theorem hc11159429 : (K28Cubic.c1 : ZMod 1159429) ≠ 0 := by decide
theorem hpExp1159429 : ¬ 1159429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159447 : Nat.Prime 1159447 := by norm_num
theorem hc11159447 : (K28Cubic.c1 : ZMod 1159447) ≠ 0 := by decide
theorem hpExp1159447 : ¬ 1159447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159463 : Nat.Prime 1159463 := by norm_num
theorem hc11159463 : (K28Cubic.c1 : ZMod 1159463) ≠ 0 := by decide
theorem hpExp1159463 : ¬ 1159463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159531 : Nat.Prime 1159531 := by norm_num
theorem hc11159531 : (K28Cubic.c1 : ZMod 1159531) ≠ 0 := by decide
theorem hpExp1159531 : ¬ 1159531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159541 : Nat.Prime 1159541 := by norm_num
theorem hc11159541 : (K28Cubic.c1 : ZMod 1159541) ≠ 0 := by decide
theorem hpExp1159541 : ¬ 1159541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159577 : Nat.Prime 1159577 := by norm_num
theorem hc11159577 : (K28Cubic.c1 : ZMod 1159577) ≠ 0 := by decide
theorem hpExp1159577 : ¬ 1159577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159583 : Nat.Prime 1159583 := by norm_num
theorem hc11159583 : (K28Cubic.c1 : ZMod 1159583) ≠ 0 := by decide
theorem hpExp1159583 : ¬ 1159583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159597 : Nat.Prime 1159597 := by norm_num
theorem hc11159597 : (K28Cubic.c1 : ZMod 1159597) ≠ 0 := by decide
theorem hpExp1159597 : ¬ 1159597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159633 : Nat.Prime 1159633 := by norm_num
theorem hc11159633 : (K28Cubic.c1 : ZMod 1159633) ≠ 0 := by decide
theorem hpExp1159633 : ¬ 1159633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159661 : Nat.Prime 1159661 := by norm_num
theorem hc11159661 : (K28Cubic.c1 : ZMod 1159661) ≠ 0 := by decide
theorem hpExp1159661 : ¬ 1159661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159663 : Nat.Prime 1159663 := by norm_num
theorem hc11159663 : (K28Cubic.c1 : ZMod 1159663) ≠ 0 := by decide
theorem hpExp1159663 : ¬ 1159663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159709 : Nat.Prime 1159709 := by norm_num
theorem hc11159709 : (K28Cubic.c1 : ZMod 1159709) ≠ 0 := by decide
theorem hpExp1159709 : ¬ 1159709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159787 : Nat.Prime 1159787 := by norm_num
theorem hc11159787 : (K28Cubic.c1 : ZMod 1159787) ≠ 0 := by decide
theorem hpExp1159787 : ¬ 1159787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159811 : Nat.Prime 1159811 := by norm_num
theorem hc11159811 : (K28Cubic.c1 : ZMod 1159811) ≠ 0 := by decide
theorem hpExp1159811 : ¬ 1159811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159853 : Nat.Prime 1159853 := by norm_num
theorem hc11159853 : (K28Cubic.c1 : ZMod 1159853) ≠ 0 := by decide
theorem hpExp1159853 : ¬ 1159853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159861 : Nat.Prime 1159861 := by norm_num
theorem hc11159861 : (K28Cubic.c1 : ZMod 1159861) ≠ 0 := by decide
theorem hpExp1159861 : ¬ 1159861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159877 : Nat.Prime 1159877 := by norm_num
theorem hc11159877 : (K28Cubic.c1 : ZMod 1159877) ≠ 0 := by decide
theorem hpExp1159877 : ¬ 1159877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159889 : Nat.Prime 1159889 := by norm_num
theorem hc11159889 : (K28Cubic.c1 : ZMod 1159889) ≠ 0 := by decide
theorem hpExp1159889 : ¬ 1159889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159909 : Nat.Prime 1159909 := by norm_num
theorem hc11159909 : (K28Cubic.c1 : ZMod 1159909) ≠ 0 := by decide
theorem hpExp1159909 : ¬ 1159909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159973 : Nat.Prime 1159973 := by norm_num
theorem hc11159973 : (K28Cubic.c1 : ZMod 1159973) ≠ 0 := by decide
theorem hpExp1159973 : ¬ 1159973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159981 : Nat.Prime 1159981 := by norm_num
theorem hc11159981 : (K28Cubic.c1 : ZMod 1159981) ≠ 0 := by decide
theorem hpExp1159981 : ¬ 1159981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159993 : Nat.Prime 1159993 := by norm_num
theorem hc11159993 : (K28Cubic.c1 : ZMod 1159993) ≠ 0 := by decide
theorem hpExp1159993 : ¬ 1159993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1159997 : Nat.Prime 1159997 := by norm_num
theorem hc11159997 : (K28Cubic.c1 : ZMod 1159997) ≠ 0 := by decide
theorem hpExp1159997 : ¬ 1159997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1159997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160009 : Nat.Prime 1160009 := by norm_num
theorem hc11160009 : (K28Cubic.c1 : ZMod 1160009) ≠ 0 := by decide
theorem hpExp1160009 : ¬ 1160009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160039 : Nat.Prime 1160039 := by norm_num
theorem hc11160039 : (K28Cubic.c1 : ZMod 1160039) ≠ 0 := by decide
theorem hpExp1160039 : ¬ 1160039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160041 : Nat.Prime 1160041 := by norm_num
theorem hc11160041 : (K28Cubic.c1 : ZMod 1160041) ≠ 0 := by decide
theorem hpExp1160041 : ¬ 1160041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160057 : Nat.Prime 1160057 := by norm_num
theorem hc11160057 : (K28Cubic.c1 : ZMod 1160057) ≠ 0 := by decide
theorem hpExp1160057 : ¬ 1160057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160077 : Nat.Prime 1160077 := by norm_num
theorem hc11160077 : (K28Cubic.c1 : ZMod 1160077) ≠ 0 := by decide
theorem hpExp1160077 : ¬ 1160077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160111 : Nat.Prime 1160111 := by norm_num
theorem hc11160111 : (K28Cubic.c1 : ZMod 1160111) ≠ 0 := by decide
theorem hpExp1160111 : ¬ 1160111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160147 : Nat.Prime 1160147 := by norm_num
theorem hc11160147 : (K28Cubic.c1 : ZMod 1160147) ≠ 0 := by decide
theorem hpExp1160147 : ¬ 1160147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160161 : Nat.Prime 1160161 := by norm_num
theorem hc11160161 : (K28Cubic.c1 : ZMod 1160161) ≠ 0 := by decide
theorem hpExp1160161 : ¬ 1160161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160167 : Nat.Prime 1160167 := by norm_num
theorem hc11160167 : (K28Cubic.c1 : ZMod 1160167) ≠ 0 := by decide
theorem hpExp1160167 : ¬ 1160167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160213 : Nat.Prime 1160213 := by norm_num
theorem hc11160213 : (K28Cubic.c1 : ZMod 1160213) ≠ 0 := by decide
theorem hpExp1160213 : ¬ 1160213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160221 : Nat.Prime 1160221 := by norm_num
theorem hc11160221 : (K28Cubic.c1 : ZMod 1160221) ≠ 0 := by decide
theorem hpExp1160221 : ¬ 1160221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160227 : Nat.Prime 1160227 := by norm_num
theorem hc11160227 : (K28Cubic.c1 : ZMod 1160227) ≠ 0 := by decide
theorem hpExp1160227 : ¬ 1160227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160251 : Nat.Prime 1160251 := by norm_num
theorem hc11160251 : (K28Cubic.c1 : ZMod 1160251) ≠ 0 := by decide
theorem hpExp1160251 : ¬ 1160251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160279 : Nat.Prime 1160279 := by norm_num
theorem hc11160279 : (K28Cubic.c1 : ZMod 1160279) ≠ 0 := by decide
theorem hpExp1160279 : ¬ 1160279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160297 : Nat.Prime 1160297 := by norm_num
theorem hc11160297 : (K28Cubic.c1 : ZMod 1160297) ≠ 0 := by decide
theorem hpExp1160297 : ¬ 1160297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160303 : Nat.Prime 1160303 := by norm_num
theorem hc11160303 : (K28Cubic.c1 : ZMod 1160303) ≠ 0 := by decide
theorem hpExp1160303 : ¬ 1160303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160309 : Nat.Prime 1160309 := by norm_num
theorem hc11160309 : (K28Cubic.c1 : ZMod 1160309) ≠ 0 := by decide
theorem hpExp1160309 : ¬ 1160309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160317 : Nat.Prime 1160317 := by norm_num
theorem hc11160317 : (K28Cubic.c1 : ZMod 1160317) ≠ 0 := by decide
theorem hpExp1160317 : ¬ 1160317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160351 : Nat.Prime 1160351 := by norm_num
theorem hc11160351 : (K28Cubic.c1 : ZMod 1160351) ≠ 0 := by decide
theorem hpExp1160351 : ¬ 1160351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160359 : Nat.Prime 1160359 := by norm_num
theorem hc11160359 : (K28Cubic.c1 : ZMod 1160359) ≠ 0 := by decide
theorem hpExp1160359 : ¬ 1160359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160363 : Nat.Prime 1160363 := by norm_num
theorem hc11160363 : (K28Cubic.c1 : ZMod 1160363) ≠ 0 := by decide
theorem hpExp1160363 : ¬ 1160363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160413 : Nat.Prime 1160413 := by norm_num
theorem hc11160413 : (K28Cubic.c1 : ZMod 1160413) ≠ 0 := by decide
theorem hpExp1160413 : ¬ 1160413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160429 : Nat.Prime 1160429 := by norm_num
theorem hc11160429 : (K28Cubic.c1 : ZMod 1160429) ≠ 0 := by decide
theorem hpExp1160429 : ¬ 1160429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160447 : Nat.Prime 1160447 := by norm_num
theorem hc11160447 : (K28Cubic.c1 : ZMod 1160447) ≠ 0 := by decide
theorem hpExp1160447 : ¬ 1160447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160449 : Nat.Prime 1160449 := by norm_num
theorem hc11160449 : (K28Cubic.c1 : ZMod 1160449) ≠ 0 := by decide
theorem hpExp1160449 : ¬ 1160449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160459 : Nat.Prime 1160459 := by norm_num
theorem hc11160459 : (K28Cubic.c1 : ZMod 1160459) ≠ 0 := by decide
theorem hpExp1160459 : ¬ 1160459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160473 : Nat.Prime 1160473 := by norm_num
theorem hc11160473 : (K28Cubic.c1 : ZMod 1160473) ≠ 0 := by decide
theorem hpExp1160473 : ¬ 1160473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160479 : Nat.Prime 1160479 := by norm_num
theorem hc11160479 : (K28Cubic.c1 : ZMod 1160479) ≠ 0 := by decide
theorem hpExp1160479 : ¬ 1160479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160491 : Nat.Prime 1160491 := by norm_num
theorem hc11160491 : (K28Cubic.c1 : ZMod 1160491) ≠ 0 := by decide
theorem hpExp1160491 : ¬ 1160491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160513 : Nat.Prime 1160513 := by norm_num
theorem hc11160513 : (K28Cubic.c1 : ZMod 1160513) ≠ 0 := by decide
theorem hpExp1160513 : ¬ 1160513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160543 : Nat.Prime 1160543 := by norm_num
theorem hc11160543 : (K28Cubic.c1 : ZMod 1160543) ≠ 0 := by decide
theorem hpExp1160543 : ¬ 1160543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160567 : Nat.Prime 1160567 := by norm_num
theorem hc11160567 : (K28Cubic.c1 : ZMod 1160567) ≠ 0 := by decide
theorem hpExp1160567 : ¬ 1160567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160569 : Nat.Prime 1160569 := by norm_num
theorem hc11160569 : (K28Cubic.c1 : ZMod 1160569) ≠ 0 := by decide
theorem hpExp1160569 : ¬ 1160569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160581 : Nat.Prime 1160581 := by norm_num
theorem hc11160581 : (K28Cubic.c1 : ZMod 1160581) ≠ 0 := by decide
theorem hpExp1160581 : ¬ 1160581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160597 : Nat.Prime 1160597 := by norm_num
theorem hc11160597 : (K28Cubic.c1 : ZMod 1160597) ≠ 0 := by decide
theorem hpExp1160597 : ¬ 1160597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160611 : Nat.Prime 1160611 := by norm_num
theorem hc11160611 : (K28Cubic.c1 : ZMod 1160611) ≠ 0 := by decide
theorem hpExp1160611 : ¬ 1160611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160639 : Nat.Prime 1160639 := by norm_num
theorem hc11160639 : (K28Cubic.c1 : ZMod 1160639) ≠ 0 := by decide
theorem hpExp1160639 : ¬ 1160639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160681 : Nat.Prime 1160681 := by norm_num
theorem hc11160681 : (K28Cubic.c1 : ZMod 1160681) ≠ 0 := by decide
theorem hpExp1160681 : ¬ 1160681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160713 : Nat.Prime 1160713 := by norm_num
theorem hc11160713 : (K28Cubic.c1 : ZMod 1160713) ≠ 0 := by decide
theorem hpExp1160713 : ¬ 1160713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160749 : Nat.Prime 1160749 := by norm_num
theorem hc11160749 : (K28Cubic.c1 : ZMod 1160749) ≠ 0 := by decide
theorem hpExp1160749 : ¬ 1160749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160807 : Nat.Prime 1160807 := by norm_num
theorem hc11160807 : (K28Cubic.c1 : ZMod 1160807) ≠ 0 := by decide
theorem hpExp1160807 : ¬ 1160807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160839 : Nat.Prime 1160839 := by norm_num
theorem hc11160839 : (K28Cubic.c1 : ZMod 1160839) ≠ 0 := by decide
theorem hpExp1160839 : ¬ 1160839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160893 : Nat.Prime 1160893 := by norm_num
theorem hc11160893 : (K28Cubic.c1 : ZMod 1160893) ≠ 0 := by decide
theorem hpExp1160893 : ¬ 1160893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160903 : Nat.Prime 1160903 := by norm_num
theorem hc11160903 : (K28Cubic.c1 : ZMod 1160903) ≠ 0 := by decide
theorem hpExp1160903 : ¬ 1160903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160911 : Nat.Prime 1160911 := by norm_num
theorem hc11160911 : (K28Cubic.c1 : ZMod 1160911) ≠ 0 := by decide
theorem hpExp1160911 : ¬ 1160911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160927 : Nat.Prime 1160927 := by norm_num
theorem hc11160927 : (K28Cubic.c1 : ZMod 1160927) ≠ 0 := by decide
theorem hpExp1160927 : ¬ 1160927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160941 : Nat.Prime 1160941 := by norm_num
theorem hc11160941 : (K28Cubic.c1 : ZMod 1160941) ≠ 0 := by decide
theorem hpExp1160941 : ¬ 1160941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160953 : Nat.Prime 1160953 := by norm_num
theorem hc11160953 : (K28Cubic.c1 : ZMod 1160953) ≠ 0 := by decide
theorem hpExp1160953 : ¬ 1160953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160977 : Nat.Prime 1160977 := by norm_num
theorem hc11160977 : (K28Cubic.c1 : ZMod 1160977) ≠ 0 := by decide
theorem hpExp1160977 : ¬ 1160977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160983 : Nat.Prime 1160983 := by norm_num
theorem hc11160983 : (K28Cubic.c1 : ZMod 1160983) ≠ 0 := by decide
theorem hpExp1160983 : ¬ 1160983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160987 : Nat.Prime 1160987 := by norm_num
theorem hc11160987 : (K28Cubic.c1 : ZMod 1160987) ≠ 0 := by decide
theorem hpExp1160987 : ¬ 1160987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1160989 : Nat.Prime 1160989 := by norm_num
theorem hc11160989 : (K28Cubic.c1 : ZMod 1160989) ≠ 0 := by decide
theorem hpExp1160989 : ¬ 1160989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1160989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161007 : Nat.Prime 1161007 := by norm_num
theorem hc11161007 : (K28Cubic.c1 : ZMod 1161007) ≠ 0 := by decide
theorem hpExp1161007 : ¬ 1161007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161011 : Nat.Prime 1161011 := by norm_num
theorem hc11161011 : (K28Cubic.c1 : ZMod 1161011) ≠ 0 := by decide
theorem hpExp1161011 : ¬ 1161011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161031 : Nat.Prime 1161031 := by norm_num
theorem hc11161031 : (K28Cubic.c1 : ZMod 1161031) ≠ 0 := by decide
theorem hpExp1161031 : ¬ 1161031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161037 : Nat.Prime 1161037 := by norm_num
theorem hc11161037 : (K28Cubic.c1 : ZMod 1161037) ≠ 0 := by decide
theorem hpExp1161037 : ¬ 1161037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161059 : Nat.Prime 1161059 := by norm_num
theorem hc11161059 : (K28Cubic.c1 : ZMod 1161059) ≠ 0 := by decide
theorem hpExp1161059 : ¬ 1161059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161077 : Nat.Prime 1161077 := by norm_num
theorem hc11161077 : (K28Cubic.c1 : ZMod 1161077) ≠ 0 := by decide
theorem hpExp1161077 : ¬ 1161077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161101 : Nat.Prime 1161101 := by norm_num
theorem hc11161101 : (K28Cubic.c1 : ZMod 1161101) ≠ 0 := by decide
theorem hpExp1161101 : ¬ 1161101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161107 : Nat.Prime 1161107 := by norm_num
theorem hc11161107 : (K28Cubic.c1 : ZMod 1161107) ≠ 0 := by decide
theorem hpExp1161107 : ¬ 1161107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161113 : Nat.Prime 1161113 := by norm_num
theorem hc11161113 : (K28Cubic.c1 : ZMod 1161113) ≠ 0 := by decide
theorem hpExp1161113 : ¬ 1161113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161137 : Nat.Prime 1161137 := by norm_num
theorem hc11161137 : (K28Cubic.c1 : ZMod 1161137) ≠ 0 := by decide
theorem hpExp1161137 : ¬ 1161137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161169 : Nat.Prime 1161169 := by norm_num
theorem hc11161169 : (K28Cubic.c1 : ZMod 1161169) ≠ 0 := by decide
theorem hpExp1161169 : ¬ 1161169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161203 : Nat.Prime 1161203 := by norm_num
theorem hc11161203 : (K28Cubic.c1 : ZMod 1161203) ≠ 0 := by decide
theorem hpExp1161203 : ¬ 1161203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161217 : Nat.Prime 1161217 := by norm_num
theorem hc11161217 : (K28Cubic.c1 : ZMod 1161217) ≠ 0 := by decide
theorem hpExp1161217 : ¬ 1161217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161227 : Nat.Prime 1161227 := by norm_num
theorem hc11161227 : (K28Cubic.c1 : ZMod 1161227) ≠ 0 := by decide
theorem hpExp1161227 : ¬ 1161227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161233 : Nat.Prime 1161233 := by norm_num
theorem hc11161233 : (K28Cubic.c1 : ZMod 1161233) ≠ 0 := by decide
theorem hpExp1161233 : ¬ 1161233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161239 : Nat.Prime 1161239 := by norm_num
theorem hc11161239 : (K28Cubic.c1 : ZMod 1161239) ≠ 0 := by decide
theorem hpExp1161239 : ¬ 1161239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161241 : Nat.Prime 1161241 := by norm_num
theorem hc11161241 : (K28Cubic.c1 : ZMod 1161241) ≠ 0 := by decide
theorem hpExp1161241 : ¬ 1161241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161263 : Nat.Prime 1161263 := by norm_num
theorem hc11161263 : (K28Cubic.c1 : ZMod 1161263) ≠ 0 := by decide
theorem hpExp1161263 : ¬ 1161263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161269 : Nat.Prime 1161269 := by norm_num
theorem hc11161269 : (K28Cubic.c1 : ZMod 1161269) ≠ 0 := by decide
theorem hpExp1161269 : ¬ 1161269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161289 : Nat.Prime 1161289 := by norm_num
theorem hc11161289 : (K28Cubic.c1 : ZMod 1161289) ≠ 0 := by decide
theorem hpExp1161289 : ¬ 1161289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161317 : Nat.Prime 1161317 := by norm_num
theorem hc11161317 : (K28Cubic.c1 : ZMod 1161317) ≠ 0 := by decide
theorem hpExp1161317 : ¬ 1161317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161331 : Nat.Prime 1161331 := by norm_num
theorem hc11161331 : (K28Cubic.c1 : ZMod 1161331) ≠ 0 := by decide
theorem hpExp1161331 : ¬ 1161331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161403 : Nat.Prime 1161403 := by norm_num
theorem hc11161403 : (K28Cubic.c1 : ZMod 1161403) ≠ 0 := by decide
theorem hpExp1161403 : ¬ 1161403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161443 : Nat.Prime 1161443 := by norm_num
theorem hc11161443 : (K28Cubic.c1 : ZMod 1161443) ≠ 0 := by decide
theorem hpExp1161443 : ¬ 1161443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161481 : Nat.Prime 1161481 := by norm_num
theorem hc11161481 : (K28Cubic.c1 : ZMod 1161481) ≠ 0 := by decide
theorem hpExp1161481 : ¬ 1161481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161487 : Nat.Prime 1161487 := by norm_num
theorem hc11161487 : (K28Cubic.c1 : ZMod 1161487) ≠ 0 := by decide
theorem hpExp1161487 : ¬ 1161487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161493 : Nat.Prime 1161493 := by norm_num
theorem hc11161493 : (K28Cubic.c1 : ZMod 1161493) ≠ 0 := by decide
theorem hpExp1161493 : ¬ 1161493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161499 : Nat.Prime 1161499 := by norm_num
theorem hc11161499 : (K28Cubic.c1 : ZMod 1161499) ≠ 0 := by decide
theorem hpExp1161499 : ¬ 1161499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161509 : Nat.Prime 1161509 := by norm_num
theorem hc11161509 : (K28Cubic.c1 : ZMod 1161509) ≠ 0 := by decide
theorem hpExp1161509 : ¬ 1161509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161529 : Nat.Prime 1161529 := by norm_num
theorem hc11161529 : (K28Cubic.c1 : ZMod 1161529) ≠ 0 := by decide
theorem hpExp1161529 : ¬ 1161529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161547 : Nat.Prime 1161547 := by norm_num
theorem hc11161547 : (K28Cubic.c1 : ZMod 1161547) ≠ 0 := by decide
theorem hpExp1161547 : ¬ 1161547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161551 : Nat.Prime 1161551 := by norm_num
theorem hc11161551 : (K28Cubic.c1 : ZMod 1161551) ≠ 0 := by decide
theorem hpExp1161551 : ¬ 1161551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161553 : Nat.Prime 1161553 := by norm_num
theorem hc11161553 : (K28Cubic.c1 : ZMod 1161553) ≠ 0 := by decide
theorem hpExp1161553 : ¬ 1161553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161581 : Nat.Prime 1161581 := by norm_num
theorem hc11161581 : (K28Cubic.c1 : ZMod 1161581) ≠ 0 := by decide
theorem hpExp1161581 : ¬ 1161581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161617 : Nat.Prime 1161617 := by norm_num
theorem hc11161617 : (K28Cubic.c1 : ZMod 1161617) ≠ 0 := by decide
theorem hpExp1161617 : ¬ 1161617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161647 : Nat.Prime 1161647 := by norm_num
theorem hc11161647 : (K28Cubic.c1 : ZMod 1161647) ≠ 0 := by decide
theorem hpExp1161647 : ¬ 1161647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161659 : Nat.Prime 1161659 := by norm_num
theorem hc11161659 : (K28Cubic.c1 : ZMod 1161659) ≠ 0 := by decide
theorem hpExp1161659 : ¬ 1161659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161683 : Nat.Prime 1161683 := by norm_num
theorem hc11161683 : (K28Cubic.c1 : ZMod 1161683) ≠ 0 := by decide
theorem hpExp1161683 : ¬ 1161683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161703 : Nat.Prime 1161703 := by norm_num
theorem hc11161703 : (K28Cubic.c1 : ZMod 1161703) ≠ 0 := by decide
theorem hpExp1161703 : ¬ 1161703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161749 : Nat.Prime 1161749 := by norm_num
theorem hc11161749 : (K28Cubic.c1 : ZMod 1161749) ≠ 0 := by decide
theorem hpExp1161749 : ¬ 1161749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161757 : Nat.Prime 1161757 := by norm_num
theorem hc11161757 : (K28Cubic.c1 : ZMod 1161757) ≠ 0 := by decide
theorem hpExp1161757 : ¬ 1161757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161761 : Nat.Prime 1161761 := by norm_num
theorem hc11161761 : (K28Cubic.c1 : ZMod 1161761) ≠ 0 := by decide
theorem hpExp1161761 : ¬ 1161761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161767 : Nat.Prime 1161767 := by norm_num
theorem hc11161767 : (K28Cubic.c1 : ZMod 1161767) ≠ 0 := by decide
theorem hpExp1161767 : ¬ 1161767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161781 : Nat.Prime 1161781 := by norm_num
theorem hc11161781 : (K28Cubic.c1 : ZMod 1161781) ≠ 0 := by decide
theorem hpExp1161781 : ¬ 1161781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161791 : Nat.Prime 1161791 := by norm_num
theorem hc11161791 : (K28Cubic.c1 : ZMod 1161791) ≠ 0 := by decide
theorem hpExp1161791 : ¬ 1161791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161829 : Nat.Prime 1161829 := by norm_num
theorem hc11161829 : (K28Cubic.c1 : ZMod 1161829) ≠ 0 := by decide
theorem hpExp1161829 : ¬ 1161829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161841 : Nat.Prime 1161841 := by norm_num
theorem hc11161841 : (K28Cubic.c1 : ZMod 1161841) ≠ 0 := by decide
theorem hpExp1161841 : ¬ 1161841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161851 : Nat.Prime 1161851 := by norm_num
theorem hc11161851 : (K28Cubic.c1 : ZMod 1161851) ≠ 0 := by decide
theorem hpExp1161851 : ¬ 1161851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161871 : Nat.Prime 1161871 := by norm_num
theorem hc11161871 : (K28Cubic.c1 : ZMod 1161871) ≠ 0 := by decide
theorem hpExp1161871 : ¬ 1161871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161877 : Nat.Prime 1161877 := by norm_num
theorem hc11161877 : (K28Cubic.c1 : ZMod 1161877) ≠ 0 := by decide
theorem hpExp1161877 : ¬ 1161877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161883 : Nat.Prime 1161883 := by norm_num
theorem hc11161883 : (K28Cubic.c1 : ZMod 1161883) ≠ 0 := by decide
theorem hpExp1161883 : ¬ 1161883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161931 : Nat.Prime 1161931 := by norm_num
theorem hc11161931 : (K28Cubic.c1 : ZMod 1161931) ≠ 0 := by decide
theorem hpExp1161931 : ¬ 1161931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161949 : Nat.Prime 1161949 := by norm_num
theorem hc11161949 : (K28Cubic.c1 : ZMod 1161949) ≠ 0 := by decide
theorem hpExp1161949 : ¬ 1161949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1161991 : Nat.Prime 1161991 := by norm_num
theorem hc11161991 : (K28Cubic.c1 : ZMod 1161991) ≠ 0 := by decide
theorem hpExp1161991 : ¬ 1161991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1161991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162037 : Nat.Prime 1162037 := by norm_num
theorem hc11162037 : (K28Cubic.c1 : ZMod 1162037) ≠ 0 := by decide
theorem hpExp1162037 : ¬ 1162037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162043 : Nat.Prime 1162043 := by norm_num
theorem hc11162043 : (K28Cubic.c1 : ZMod 1162043) ≠ 0 := by decide
theorem hpExp1162043 : ¬ 1162043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162061 : Nat.Prime 1162061 := by norm_num
theorem hc11162061 : (K28Cubic.c1 : ZMod 1162061) ≠ 0 := by decide
theorem hpExp1162061 : ¬ 1162061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162079 : Nat.Prime 1162079 := by norm_num
theorem hc11162079 : (K28Cubic.c1 : ZMod 1162079) ≠ 0 := by decide
theorem hpExp1162079 : ¬ 1162079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162093 : Nat.Prime 1162093 := by norm_num
theorem hc11162093 : (K28Cubic.c1 : ZMod 1162093) ≠ 0 := by decide
theorem hpExp1162093 : ¬ 1162093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162099 : Nat.Prime 1162099 := by norm_num
theorem hc11162099 : (K28Cubic.c1 : ZMod 1162099) ≠ 0 := by decide
theorem hpExp1162099 : ¬ 1162099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162129 : Nat.Prime 1162129 := by norm_num
theorem hc11162129 : (K28Cubic.c1 : ZMod 1162129) ≠ 0 := by decide
theorem hpExp1162129 : ¬ 1162129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162219 : Nat.Prime 1162219 := by norm_num
theorem hc11162219 : (K28Cubic.c1 : ZMod 1162219) ≠ 0 := by decide
theorem hpExp1162219 : ¬ 1162219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162243 : Nat.Prime 1162243 := by norm_num
theorem hc11162243 : (K28Cubic.c1 : ZMod 1162243) ≠ 0 := by decide
theorem hpExp1162243 : ¬ 1162243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162261 : Nat.Prime 1162261 := by norm_num
theorem hc11162261 : (K28Cubic.c1 : ZMod 1162261) ≠ 0 := by decide
theorem hpExp1162261 : ¬ 1162261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162279 : Nat.Prime 1162279 := by norm_num
theorem hc11162279 : (K28Cubic.c1 : ZMod 1162279) ≠ 0 := by decide
theorem hpExp1162279 : ¬ 1162279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162303 : Nat.Prime 1162303 := by norm_num
theorem hc11162303 : (K28Cubic.c1 : ZMod 1162303) ≠ 0 := by decide
theorem hpExp1162303 : ¬ 1162303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162367 : Nat.Prime 1162367 := by norm_num
theorem hc11162367 : (K28Cubic.c1 : ZMod 1162367) ≠ 0 := by decide
theorem hpExp1162367 : ¬ 1162367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162423 : Nat.Prime 1162423 := by norm_num
theorem hc11162423 : (K28Cubic.c1 : ZMod 1162423) ≠ 0 := by decide
theorem hpExp1162423 : ¬ 1162423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162453 : Nat.Prime 1162453 := by norm_num
theorem hc11162453 : (K28Cubic.c1 : ZMod 1162453) ≠ 0 := by decide
theorem hpExp1162453 : ¬ 1162453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162463 : Nat.Prime 1162463 := by norm_num
theorem hc11162463 : (K28Cubic.c1 : ZMod 1162463) ≠ 0 := by decide
theorem hpExp1162463 : ¬ 1162463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162471 : Nat.Prime 1162471 := by norm_num
theorem hc11162471 : (K28Cubic.c1 : ZMod 1162471) ≠ 0 := by decide
theorem hpExp1162471 : ¬ 1162471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162493 : Nat.Prime 1162493 := by norm_num
theorem hc11162493 : (K28Cubic.c1 : ZMod 1162493) ≠ 0 := by decide
theorem hpExp1162493 : ¬ 1162493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162529 : Nat.Prime 1162529 := by norm_num
theorem hc11162529 : (K28Cubic.c1 : ZMod 1162529) ≠ 0 := by decide
theorem hpExp1162529 : ¬ 1162529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block89856

/-- Raw-root certificates 89856 through 90111; original columns are stored explicitly. -/
def cert89856 : Fin 256 → RootCert := ![
  { original := ⟨89873, by norm_num⟩, p := 1159153, hp := Block89856.hp1159153, r := 635693, t := 17687, hrt := by decide, hc1 := Block89856.hc11159153, hpExp := Block89856.hpExp1159153, ht := by decide },
  { original := ⟨89874, by norm_num⟩, p := 1159153, hp := Block89856.hp1159153, r := 766240, t := 611570, hrt := by decide, hc1 := Block89856.hc11159153, hpExp := Block89856.hpExp1159153, ht := by decide },
  { original := ⟨89875, by norm_num⟩, p := 1159153, hp := Block89856.hp1159153, r := 1133326, t := 529896, hrt := by decide, hc1 := Block89856.hc11159153, hpExp := Block89856.hpExp1159153, ht := by decide },
  { original := ⟨89876, by norm_num⟩, p := 1159187, hp := Block89856.hp1159187, r := 75061, t := 515682, hrt := by decide, hc1 := Block89856.hc11159187, hpExp := Block89856.hpExp1159187, ht := by decide },
  { original := ⟨89877, by norm_num⟩, p := 1159189, hp := Block89856.hp1159189, r := 876164, t := 768161, hrt := by decide, hc1 := Block89856.hc11159189, hpExp := Block89856.hpExp1159189, ht := by decide },
  { original := ⟨89878, by norm_num⟩, p := 1159199, hp := Block89856.hp1159199, r := 374400, t := 278595, hrt := by decide, hc1 := Block89856.hc11159199, hpExp := Block89856.hpExp1159199, ht := by decide },
  { original := ⟨89879, by norm_num⟩, p := 1159201, hp := Block89856.hp1159201, r := 142614, t := 675583, hrt := by decide, hc1 := Block89856.hc11159201, hpExp := Block89856.hpExp1159201, ht := by decide },
  { original := ⟨89880, by norm_num⟩, p := 1159201, hp := Block89856.hp1159201, r := 573937, t := 943541, hrt := by decide, hc1 := Block89856.hc11159201, hpExp := Block89856.hpExp1159201, ht := by decide },
  { original := ⟨89881, by norm_num⟩, p := 1159201, hp := Block89856.hp1159201, r := 699263, t := 699278, hrt := by decide, hc1 := Block89856.hc11159201, hpExp := Block89856.hpExp1159201, ht := by decide },
  { original := ⟨89882, by norm_num⟩, p := 1159229, hp := Block89856.hp1159229, r := 31402, t := 509609, hrt := by decide, hc1 := Block89856.hc11159229, hpExp := Block89856.hpExp1159229, ht := by decide },
  { original := ⟨89883, by norm_num⟩, p := 1159231, hp := Block89856.hp1159231, r := 1017170, t := 1043675, hrt := by decide, hc1 := Block89856.hc11159231, hpExp := Block89856.hpExp1159231, ht := by decide },
  { original := ⟨89884, by norm_num⟩, p := 1159241, hp := Block89856.hp1159241, r := 301683, t := 647861, hrt := by decide, hc1 := Block89856.hc11159241, hpExp := Block89856.hpExp1159241, ht := by decide },
  { original := ⟨89885, by norm_num⟩, p := 1159259, hp := Block89856.hp1159259, r := 295625, t := 1158089, hrt := by decide, hc1 := Block89856.hc11159259, hpExp := Block89856.hpExp1159259, ht := by decide },
  { original := ⟨89886, by norm_num⟩, p := 1159303, hp := Block89856.hp1159303, r := 287405, t := 769953, hrt := by decide, hc1 := Block89856.hc11159303, hpExp := Block89856.hpExp1159303, ht := by decide },
  { original := ⟨89887, by norm_num⟩, p := 1159303, hp := Block89856.hp1159303, r := 418010, t := 838782, hrt := by decide, hc1 := Block89856.hc11159303, hpExp := Block89856.hpExp1159303, ht := by decide },
  { original := ⟨89888, by norm_num⟩, p := 1159303, hp := Block89856.hp1159303, r := 868838, t := 709871, hrt := by decide, hc1 := Block89856.hc11159303, hpExp := Block89856.hpExp1159303, ht := by decide },
  { original := ⟨89889, by norm_num⟩, p := 1159337, hp := Block89856.hp1159337, r := 252492, t := 379060, hrt := by decide, hc1 := Block89856.hc11159337, hpExp := Block89856.hpExp1159337, ht := by decide },
  { original := ⟨89890, by norm_num⟩, p := 1159337, hp := Block89856.hp1159337, r := 524714, t := 1110792, hrt := by decide, hc1 := Block89856.hc11159337, hpExp := Block89856.hpExp1159337, ht := by decide },
  { original := ⟨89891, by norm_num⟩, p := 1159337, hp := Block89856.hp1159337, r := 538579, t := 828822, hrt := by decide, hc1 := Block89856.hc11159337, hpExp := Block89856.hpExp1159337, ht := by decide },
  { original := ⟨89892, by norm_num⟩, p := 1159339, hp := Block89856.hp1159339, r := 295213, t := 670592, hrt := by decide, hc1 := Block89856.hc11159339, hpExp := Block89856.hpExp1159339, ht := by decide },
  { original := ⟨89893, by norm_num⟩, p := 1159381, hp := Block89856.hp1159381, r := 832355, t := 1044803, hrt := by decide, hc1 := Block89856.hc11159381, hpExp := Block89856.hpExp1159381, ht := by decide },
  { original := ⟨89894, by norm_num⟩, p := 1159393, hp := Block89856.hp1159393, r := 198599, t := 322883, hrt := by decide, hc1 := Block89856.hc11159393, hpExp := Block89856.hpExp1159393, ht := by decide },
  { original := ⟨89895, by norm_num⟩, p := 1159397, hp := Block89856.hp1159397, r := 570860, t := 50009, hrt := by decide, hc1 := Block89856.hc11159397, hpExp := Block89856.hpExp1159397, ht := by decide },
  { original := ⟨89896, by norm_num⟩, p := 1159397, hp := Block89856.hp1159397, r := 736622, t := 59489, hrt := by decide, hc1 := Block89856.hc11159397, hpExp := Block89856.hpExp1159397, ht := by decide },
  { original := ⟨89897, by norm_num⟩, p := 1159397, hp := Block89856.hp1159397, r := 934929, t := 1049899, hrt := by decide, hc1 := Block89856.hc11159397, hpExp := Block89856.hpExp1159397, ht := by decide },
  { original := ⟨89898, by norm_num⟩, p := 1159423, hp := Block89856.hp1159423, r := 694981, t := 51412, hrt := by decide, hc1 := Block89856.hc11159423, hpExp := Block89856.hpExp1159423, ht := by decide },
  { original := ⟨89899, by norm_num⟩, p := 1159429, hp := Block89856.hp1159429, r := 7003, t := 62090, hrt := by decide, hc1 := Block89856.hc11159429, hpExp := Block89856.hpExp1159429, ht := by decide },
  { original := ⟨89900, by norm_num⟩, p := 1159447, hp := Block89856.hp1159447, r := 516373, t := 1154427, hrt := by decide, hc1 := Block89856.hc11159447, hpExp := Block89856.hpExp1159447, ht := by decide },
  { original := ⟨89901, by norm_num⟩, p := 1159447, hp := Block89856.hp1159447, r := 616437, t := 530061, hrt := by decide, hc1 := Block89856.hc11159447, hpExp := Block89856.hpExp1159447, ht := by decide },
  { original := ⟨89902, by norm_num⟩, p := 1159447, hp := Block89856.hp1159447, r := 787843, t := 634406, hrt := by decide, hc1 := Block89856.hc11159447, hpExp := Block89856.hpExp1159447, ht := by decide },
  { original := ⟨89903, by norm_num⟩, p := 1159463, hp := Block89856.hp1159463, r := 755653, t := 334251, hrt := by decide, hc1 := Block89856.hc11159463, hpExp := Block89856.hpExp1159463, ht := by decide },
  { original := ⟨89904, by norm_num⟩, p := 1159531, hp := Block89856.hp1159531, r := 453996, t := 208963, hrt := by decide, hc1 := Block89856.hc11159531, hpExp := Block89856.hpExp1159531, ht := by decide },
  { original := ⟨89905, by norm_num⟩, p := 1159541, hp := Block89856.hp1159541, r := 1017801, t := 851641, hrt := by decide, hc1 := Block89856.hc11159541, hpExp := Block89856.hpExp1159541, ht := by decide },
  { original := ⟨89906, by norm_num⟩, p := 1159577, hp := Block89856.hp1159577, r := 317806, t := 1019691, hrt := by decide, hc1 := Block89856.hc11159577, hpExp := Block89856.hpExp1159577, ht := by decide },
  { original := ⟨89907, by norm_num⟩, p := 1159583, hp := Block89856.hp1159583, r := 392597, t := 261997, hrt := by decide, hc1 := Block89856.hc11159583, hpExp := Block89856.hpExp1159583, ht := by decide },
  { original := ⟨89908, by norm_num⟩, p := 1159597, hp := Block89856.hp1159597, r := 565651, t := 1075837, hrt := by decide, hc1 := Block89856.hc11159597, hpExp := Block89856.hpExp1159597, ht := by decide },
  { original := ⟨89909, by norm_num⟩, p := 1159633, hp := Block89856.hp1159633, r := 656117, t := 322739, hrt := by decide, hc1 := Block89856.hc11159633, hpExp := Block89856.hpExp1159633, ht := by decide },
  { original := ⟨89910, by norm_num⟩, p := 1159661, hp := Block89856.hp1159661, r := 314785, t := 484755, hrt := by decide, hc1 := Block89856.hc11159661, hpExp := Block89856.hpExp1159661, ht := by decide },
  { original := ⟨89911, by norm_num⟩, p := 1159663, hp := Block89856.hp1159663, r := 520072, t := 424539, hrt := by decide, hc1 := Block89856.hc11159663, hpExp := Block89856.hpExp1159663, ht := by decide },
  { original := ⟨89912, by norm_num⟩, p := 1159709, hp := Block89856.hp1159709, r := 875898, t := 147992, hrt := by decide, hc1 := Block89856.hc11159709, hpExp := Block89856.hpExp1159709, ht := by decide },
  { original := ⟨89913, by norm_num⟩, p := 1159787, hp := Block89856.hp1159787, r := 530485, t := 580127, hrt := by decide, hc1 := Block89856.hc11159787, hpExp := Block89856.hpExp1159787, ht := by decide },
  { original := ⟨89914, by norm_num⟩, p := 1159811, hp := Block89856.hp1159811, r := 248933, t := 311582, hrt := by decide, hc1 := Block89856.hc11159811, hpExp := Block89856.hpExp1159811, ht := by decide },
  { original := ⟨89915, by norm_num⟩, p := 1159853, hp := Block89856.hp1159853, r := 1075102, t := 261006, hrt := by decide, hc1 := Block89856.hc11159853, hpExp := Block89856.hpExp1159853, ht := by decide },
  { original := ⟨89916, by norm_num⟩, p := 1159861, hp := Block89856.hp1159861, r := 252695, t := 720071, hrt := by decide, hc1 := Block89856.hc11159861, hpExp := Block89856.hpExp1159861, ht := by decide },
  { original := ⟨89917, by norm_num⟩, p := 1159861, hp := Block89856.hp1159861, r := 419930, t := 642940, hrt := by decide, hc1 := Block89856.hc11159861, hpExp := Block89856.hpExp1159861, ht := by decide },
  { original := ⟨89918, by norm_num⟩, p := 1159861, hp := Block89856.hp1159861, r := 1114752, t := 956711, hrt := by decide, hc1 := Block89856.hc11159861, hpExp := Block89856.hpExp1159861, ht := by decide },
  { original := ⟨89919, by norm_num⟩, p := 1159877, hp := Block89856.hp1159877, r := 345800, t := 159512, hrt := by decide, hc1 := Block89856.hc11159877, hpExp := Block89856.hpExp1159877, ht := by decide },
  { original := ⟨89920, by norm_num⟩, p := 1159889, hp := Block89856.hp1159889, r := 286141, t := 865975, hrt := by decide, hc1 := Block89856.hc11159889, hpExp := Block89856.hpExp1159889, ht := by decide },
  { original := ⟨89921, by norm_num⟩, p := 1159909, hp := Block89856.hp1159909, r := 285200, t := 460958, hrt := by decide, hc1 := Block89856.hc11159909, hpExp := Block89856.hpExp1159909, ht := by decide },
  { original := ⟨89922, by norm_num⟩, p := 1159909, hp := Block89856.hp1159909, r := 405473, t := 90967, hrt := by decide, hc1 := Block89856.hc11159909, hpExp := Block89856.hpExp1159909, ht := by decide },
  { original := ⟨89923, by norm_num⟩, p := 1159909, hp := Block89856.hp1159909, r := 923553, t := 607984, hrt := by decide, hc1 := Block89856.hc11159909, hpExp := Block89856.hpExp1159909, ht := by decide },
  { original := ⟨89924, by norm_num⟩, p := 1159973, hp := Block89856.hp1159973, r := 41038, t := 1097861, hrt := by decide, hc1 := Block89856.hc11159973, hpExp := Block89856.hpExp1159973, ht := by decide },
  { original := ⟨89925, by norm_num⟩, p := 1159981, hp := Block89856.hp1159981, r := 14167, t := 704708, hrt := by decide, hc1 := Block89856.hc11159981, hpExp := Block89856.hpExp1159981, ht := by decide },
  { original := ⟨89926, by norm_num⟩, p := 1159981, hp := Block89856.hp1159981, r := 283393, t := 899026, hrt := by decide, hc1 := Block89856.hc11159981, hpExp := Block89856.hpExp1159981, ht := by decide },
  { original := ⟨89927, by norm_num⟩, p := 1159981, hp := Block89856.hp1159981, r := 692193, t := 716228, hrt := by decide, hc1 := Block89856.hc11159981, hpExp := Block89856.hpExp1159981, ht := by decide },
  { original := ⟨89928, by norm_num⟩, p := 1159993, hp := Block89856.hp1159993, r := 345365, t := 780909, hrt := by decide, hc1 := Block89856.hc11159993, hpExp := Block89856.hpExp1159993, ht := by decide },
  { original := ⟨89929, by norm_num⟩, p := 1159993, hp := Block89856.hp1159993, r := 551709, t := 382224, hrt := by decide, hc1 := Block89856.hc11159993, hpExp := Block89856.hpExp1159993, ht := by decide },
  { original := ⟨89930, by norm_num⟩, p := 1159993, hp := Block89856.hp1159993, r := 625373, t := 1156853, hrt := by decide, hc1 := Block89856.hc11159993, hpExp := Block89856.hpExp1159993, ht := by decide },
  { original := ⟨89931, by norm_num⟩, p := 1159997, hp := Block89856.hp1159997, r := 675730, t := 1020904, hrt := by decide, hc1 := Block89856.hc11159997, hpExp := Block89856.hpExp1159997, ht := by decide },
  { original := ⟨89932, by norm_num⟩, p := 1160009, hp := Block89856.hp1160009, r := 1013950, t := 9463, hrt := by decide, hc1 := Block89856.hc11160009, hpExp := Block89856.hpExp1160009, ht := by decide },
  { original := ⟨89933, by norm_num⟩, p := 1160039, hp := Block89856.hp1160039, r := 475609, t := 698974, hrt := by decide, hc1 := Block89856.hc11160039, hpExp := Block89856.hpExp1160039, ht := by decide },
  { original := ⟨89934, by norm_num⟩, p := 1160039, hp := Block89856.hp1160039, r := 759968, t := 1077419, hrt := by decide, hc1 := Block89856.hc11160039, hpExp := Block89856.hpExp1160039, ht := by decide },
  { original := ⟨89935, by norm_num⟩, p := 1160039, hp := Block89856.hp1160039, r := 781135, t := 543685, hrt := by decide, hc1 := Block89856.hc11160039, hpExp := Block89856.hpExp1160039, ht := by decide },
  { original := ⟨89936, by norm_num⟩, p := 1160041, hp := Block89856.hp1160041, r := 92668, t := 359177, hrt := by decide, hc1 := Block89856.hc11160041, hpExp := Block89856.hpExp1160041, ht := by decide },
  { original := ⟨89937, by norm_num⟩, p := 1160057, hp := Block89856.hp1160057, r := 628666, t := 245961, hrt := by decide, hc1 := Block89856.hc11160057, hpExp := Block89856.hpExp1160057, ht := by decide },
  { original := ⟨89938, by norm_num⟩, p := 1160077, hp := Block89856.hp1160077, r := 998326, t := 194960, hrt := by decide, hc1 := Block89856.hc11160077, hpExp := Block89856.hpExp1160077, ht := by decide },
  { original := ⟨89939, by norm_num⟩, p := 1160111, hp := Block89856.hp1160111, r := 1034699, t := 562494, hrt := by decide, hc1 := Block89856.hc11160111, hpExp := Block89856.hpExp1160111, ht := by decide },
  { original := ⟨89940, by norm_num⟩, p := 1160147, hp := Block89856.hp1160147, r := 20818, t := 807318, hrt := by decide, hc1 := Block89856.hc11160147, hpExp := Block89856.hpExp1160147, ht := by decide },
  { original := ⟨89941, by norm_num⟩, p := 1160147, hp := Block89856.hp1160147, r := 153898, t := 291207, hrt := by decide, hc1 := Block89856.hc11160147, hpExp := Block89856.hpExp1160147, ht := by decide },
  { original := ⟨89942, by norm_num⟩, p := 1160147, hp := Block89856.hp1160147, r := 963564, t := 61622, hrt := by decide, hc1 := Block89856.hc11160147, hpExp := Block89856.hpExp1160147, ht := by decide },
  { original := ⟨89943, by norm_num⟩, p := 1160161, hp := Block89856.hp1160161, r := 454245, t := 929802, hrt := by decide, hc1 := Block89856.hc11160161, hpExp := Block89856.hpExp1160161, ht := by decide },
  { original := ⟨89944, by norm_num⟩, p := 1160167, hp := Block89856.hp1160167, r := 360593, t := 29163, hrt := by decide, hc1 := Block89856.hc11160167, hpExp := Block89856.hpExp1160167, ht := by decide },
  { original := ⟨89945, by norm_num⟩, p := 1160213, hp := Block89856.hp1160213, r := 91784, t := 88587, hrt := by decide, hc1 := Block89856.hc11160213, hpExp := Block89856.hpExp1160213, ht := by decide },
  { original := ⟨89946, by norm_num⟩, p := 1160213, hp := Block89856.hp1160213, r := 423373, t := 304534, hrt := by decide, hc1 := Block89856.hc11160213, hpExp := Block89856.hpExp1160213, ht := by decide },
  { original := ⟨89947, by norm_num⟩, p := 1160213, hp := Block89856.hp1160213, r := 658310, t := 767092, hrt := by decide, hc1 := Block89856.hc11160213, hpExp := Block89856.hpExp1160213, ht := by decide },
  { original := ⟨89948, by norm_num⟩, p := 1160221, hp := Block89856.hp1160221, r := 21183, t := 15584, hrt := by decide, hc1 := Block89856.hc11160221, hpExp := Block89856.hpExp1160221, ht := by decide },
  { original := ⟨89949, by norm_num⟩, p := 1160227, hp := Block89856.hp1160227, r := 752667, t := 305376, hrt := by decide, hc1 := Block89856.hc11160227, hpExp := Block89856.hpExp1160227, ht := by decide },
  { original := ⟨89950, by norm_num⟩, p := 1160251, hp := Block89856.hp1160251, r := 795511, t := 334035, hrt := by decide, hc1 := Block89856.hc11160251, hpExp := Block89856.hpExp1160251, ht := by decide },
  { original := ⟨89951, by norm_num⟩, p := 1160279, hp := Block89856.hp1160279, r := 387967, t := 83665, hrt := by decide, hc1 := Block89856.hc11160279, hpExp := Block89856.hpExp1160279, ht := by decide },
  { original := ⟨89952, by norm_num⟩, p := 1160279, hp := Block89856.hp1160279, r := 731601, t := 5218, hrt := by decide, hc1 := Block89856.hc11160279, hpExp := Block89856.hpExp1160279, ht := by decide },
  { original := ⟨89953, by norm_num⟩, p := 1160279, hp := Block89856.hp1160279, r := 1047298, t := 1071396, hrt := by decide, hc1 := Block89856.hc11160279, hpExp := Block89856.hpExp1160279, ht := by decide },
  { original := ⟨89954, by norm_num⟩, p := 1160297, hp := Block89856.hp1160297, r := 199269, t := 1095278, hrt := by decide, hc1 := Block89856.hc11160297, hpExp := Block89856.hpExp1160297, ht := by decide },
  { original := ⟨89955, by norm_num⟩, p := 1160297, hp := Block89856.hp1160297, r := 690879, t := 433263, hrt := by decide, hc1 := Block89856.hc11160297, hpExp := Block89856.hpExp1160297, ht := by decide },
  { original := ⟨89956, by norm_num⟩, p := 1160297, hp := Block89856.hp1160297, r := 704196, t := 792053, hrt := by decide, hc1 := Block89856.hc11160297, hpExp := Block89856.hpExp1160297, ht := by decide },
  { original := ⟨89957, by norm_num⟩, p := 1160303, hp := Block89856.hp1160303, r := 1108063, t := 931893, hrt := by decide, hc1 := Block89856.hc11160303, hpExp := Block89856.hpExp1160303, ht := by decide },
  { original := ⟨89958, by norm_num⟩, p := 1160309, hp := Block89856.hp1160309, r := 204586, t := 614949, hrt := by decide, hc1 := Block89856.hc11160309, hpExp := Block89856.hpExp1160309, ht := by decide },
  { original := ⟨89959, by norm_num⟩, p := 1160309, hp := Block89856.hp1160309, r := 682757, t := 808690, hrt := by decide, hc1 := Block89856.hc11160309, hpExp := Block89856.hpExp1160309, ht := by decide },
  { original := ⟨89960, by norm_num⟩, p := 1160309, hp := Block89856.hp1160309, r := 814631, t := 896979, hrt := by decide, hc1 := Block89856.hc11160309, hpExp := Block89856.hpExp1160309, ht := by decide },
  { original := ⟨89961, by norm_num⟩, p := 1160317, hp := Block89856.hp1160317, r := 978107, t := 835214, hrt := by decide, hc1 := Block89856.hc11160317, hpExp := Block89856.hpExp1160317, ht := by decide },
  { original := ⟨89962, by norm_num⟩, p := 1160351, hp := Block89856.hp1160351, r := 738363, t := 573709, hrt := by decide, hc1 := Block89856.hc11160351, hpExp := Block89856.hpExp1160351, ht := by decide },
  { original := ⟨89963, by norm_num⟩, p := 1160359, hp := Block89856.hp1160359, r := 660943, t := 770747, hrt := by decide, hc1 := Block89856.hc11160359, hpExp := Block89856.hpExp1160359, ht := by decide },
  { original := ⟨89964, by norm_num⟩, p := 1160363, hp := Block89856.hp1160363, r := 765940, t := 239635, hrt := by decide, hc1 := Block89856.hc11160363, hpExp := Block89856.hpExp1160363, ht := by decide },
  { original := ⟨89965, by norm_num⟩, p := 1160413, hp := Block89856.hp1160413, r := 563340, t := 265596, hrt := by decide, hc1 := Block89856.hc11160413, hpExp := Block89856.hpExp1160413, ht := by decide },
  { original := ⟨89966, by norm_num⟩, p := 1160429, hp := Block89856.hp1160429, r := 808977, t := 794786, hrt := by decide, hc1 := Block89856.hc11160429, hpExp := Block89856.hpExp1160429, ht := by decide },
  { original := ⟨89967, by norm_num⟩, p := 1160447, hp := Block89856.hp1160447, r := 59926, t := 699133, hrt := by decide, hc1 := Block89856.hc11160447, hpExp := Block89856.hpExp1160447, ht := by decide },
  { original := ⟨89968, by norm_num⟩, p := 1160447, hp := Block89856.hp1160447, r := 77615, t := 63328, hrt := by decide, hc1 := Block89856.hc11160447, hpExp := Block89856.hpExp1160447, ht := by decide },
  { original := ⟨89969, by norm_num⟩, p := 1160447, hp := Block89856.hp1160447, r := 199006, t := 397986, hrt := by decide, hc1 := Block89856.hc11160447, hpExp := Block89856.hpExp1160447, ht := by decide },
  { original := ⟨89970, by norm_num⟩, p := 1160449, hp := Block89856.hp1160449, r := 449966, t := 956597, hrt := by decide, hc1 := Block89856.hc11160449, hpExp := Block89856.hpExp1160449, ht := by decide },
  { original := ⟨89971, by norm_num⟩, p := 1160459, hp := Block89856.hp1160459, r := 243852, t := 61932, hrt := by decide, hc1 := Block89856.hc11160459, hpExp := Block89856.hpExp1160459, ht := by decide },
  { original := ⟨89972, by norm_num⟩, p := 1160473, hp := Block89856.hp1160473, r := 340579, t := 703854, hrt := by decide, hc1 := Block89856.hc11160473, hpExp := Block89856.hpExp1160473, ht := by decide },
  { original := ⟨89973, by norm_num⟩, p := 1160479, hp := Block89856.hp1160479, r := 144413, t := 469833, hrt := by decide, hc1 := Block89856.hc11160479, hpExp := Block89856.hpExp1160479, ht := by decide },
  { original := ⟨89974, by norm_num⟩, p := 1160479, hp := Block89856.hp1160479, r := 669965, t := 8343, hrt := by decide, hc1 := Block89856.hc11160479, hpExp := Block89856.hpExp1160479, ht := by decide },
  { original := ⟨89975, by norm_num⟩, p := 1160479, hp := Block89856.hp1160479, r := 712438, t := 682303, hrt := by decide, hc1 := Block89856.hc11160479, hpExp := Block89856.hpExp1160479, ht := by decide },
  { original := ⟨89976, by norm_num⟩, p := 1160491, hp := Block89856.hp1160491, r := 119952, t := 473980, hrt := by decide, hc1 := Block89856.hc11160491, hpExp := Block89856.hpExp1160491, ht := by decide },
  { original := ⟨89977, by norm_num⟩, p := 1160513, hp := Block89856.hp1160513, r := 1042618, t := 1104098, hrt := by decide, hc1 := Block89856.hc11160513, hpExp := Block89856.hpExp1160513, ht := by decide },
  { original := ⟨89978, by norm_num⟩, p := 1160543, hp := Block89856.hp1160543, r := 910758, t := 253833, hrt := by decide, hc1 := Block89856.hc11160543, hpExp := Block89856.hpExp1160543, ht := by decide },
  { original := ⟨89979, by norm_num⟩, p := 1160567, hp := Block89856.hp1160567, r := 589312, t := 654712, hrt := by decide, hc1 := Block89856.hc11160567, hpExp := Block89856.hpExp1160567, ht := by decide },
  { original := ⟨89980, by norm_num⟩, p := 1160567, hp := Block89856.hp1160567, r := 611637, t := 120128, hrt := by decide, hc1 := Block89856.hc11160567, hpExp := Block89856.hpExp1160567, ht := by decide },
  { original := ⟨89981, by norm_num⟩, p := 1160567, hp := Block89856.hp1160567, r := 626243, t := 385727, hrt := by decide, hc1 := Block89856.hc11160567, hpExp := Block89856.hpExp1160567, ht := by decide },
  { original := ⟨89982, by norm_num⟩, p := 1160569, hp := Block89856.hp1160569, r := 169985, t := 369446, hrt := by decide, hc1 := Block89856.hc11160569, hpExp := Block89856.hpExp1160569, ht := by decide },
  { original := ⟨89983, by norm_num⟩, p := 1160569, hp := Block89856.hp1160569, r := 416833, t := 331647, hrt := by decide, hc1 := Block89856.hc11160569, hpExp := Block89856.hpExp1160569, ht := by decide },
  { original := ⟨89984, by norm_num⟩, p := 1160569, hp := Block89856.hp1160569, r := 1096500, t := 459476, hrt := by decide, hc1 := Block89856.hc11160569, hpExp := Block89856.hpExp1160569, ht := by decide },
  { original := ⟨89985, by norm_num⟩, p := 1160581, hp := Block89856.hp1160581, r := 26334, t := 1062715, hrt := by decide, hc1 := Block89856.hc11160581, hpExp := Block89856.hpExp1160581, ht := by decide },
  { original := ⟨89986, by norm_num⟩, p := 1160597, hp := Block89856.hp1160597, r := 747571, t := 744539, hrt := by decide, hc1 := Block89856.hc11160597, hpExp := Block89856.hpExp1160597, ht := by decide },
  { original := ⟨89987, by norm_num⟩, p := 1160611, hp := Block89856.hp1160611, r := 498740, t := 1143498, hrt := by decide, hc1 := Block89856.hc11160611, hpExp := Block89856.hpExp1160611, ht := by decide },
  { original := ⟨89988, by norm_num⟩, p := 1160639, hp := Block89856.hp1160639, r := 614286, t := 223674, hrt := by decide, hc1 := Block89856.hc11160639, hpExp := Block89856.hpExp1160639, ht := by decide },
  { original := ⟨89989, by norm_num⟩, p := 1160639, hp := Block89856.hp1160639, r := 674986, t := 711668, hrt := by decide, hc1 := Block89856.hc11160639, hpExp := Block89856.hpExp1160639, ht := by decide },
  { original := ⟨89990, by norm_num⟩, p := 1160639, hp := Block89856.hp1160639, r := 719351, t := 225297, hrt := by decide, hc1 := Block89856.hc11160639, hpExp := Block89856.hpExp1160639, ht := by decide },
  { original := ⟨89991, by norm_num⟩, p := 1160681, hp := Block89856.hp1160681, r := 409119, t := 696110, hrt := by decide, hc1 := Block89856.hc11160681, hpExp := Block89856.hpExp1160681, ht := by decide },
  { original := ⟨89992, by norm_num⟩, p := 1160713, hp := Block89856.hp1160713, r := 1141215, t := 444373, hrt := by decide, hc1 := Block89856.hc11160713, hpExp := Block89856.hpExp1160713, ht := by decide },
  { original := ⟨89993, by norm_num⟩, p := 1160749, hp := Block89856.hp1160749, r := 637102, t := 873744, hrt := by decide, hc1 := Block89856.hc11160749, hpExp := Block89856.hpExp1160749, ht := by decide },
  { original := ⟨89994, by norm_num⟩, p := 1160807, hp := Block89856.hp1160807, r := 498056, t := 609917, hrt := by decide, hc1 := Block89856.hc11160807, hpExp := Block89856.hpExp1160807, ht := by decide },
  { original := ⟨89995, by norm_num⟩, p := 1160839, hp := Block89856.hp1160839, r := 539721, t := 641735, hrt := by decide, hc1 := Block89856.hc11160839, hpExp := Block89856.hpExp1160839, ht := by decide },
  { original := ⟨89996, by norm_num⟩, p := 1160839, hp := Block89856.hp1160839, r := 612169, t := 750835, hrt := by decide, hc1 := Block89856.hc11160839, hpExp := Block89856.hpExp1160839, ht := by decide },
  { original := ⟨89997, by norm_num⟩, p := 1160839, hp := Block89856.hp1160839, r := 855722, t := 929108, hrt := by decide, hc1 := Block89856.hc11160839, hpExp := Block89856.hpExp1160839, ht := by decide },
  { original := ⟨89998, by norm_num⟩, p := 1160893, hp := Block89856.hp1160893, r := 30296, t := 1109970, hrt := by decide, hc1 := Block89856.hc11160893, hpExp := Block89856.hpExp1160893, ht := by decide },
  { original := ⟨89999, by norm_num⟩, p := 1160903, hp := Block89856.hp1160903, r := 43560, t := 656410, hrt := by decide, hc1 := Block89856.hc11160903, hpExp := Block89856.hpExp1160903, ht := by decide },
  { original := ⟨90000, by norm_num⟩, p := 1160903, hp := Block89856.hp1160903, r := 243380, t := 96762, hrt := by decide, hc1 := Block89856.hc11160903, hpExp := Block89856.hpExp1160903, ht := by decide },
  { original := ⟨90001, by norm_num⟩, p := 1160903, hp := Block89856.hp1160903, r := 809723, t := 407731, hrt := by decide, hc1 := Block89856.hc11160903, hpExp := Block89856.hpExp1160903, ht := by decide },
  { original := ⟨90002, by norm_num⟩, p := 1160911, hp := Block89856.hp1160911, r := 391948, t := 31641, hrt := by decide, hc1 := Block89856.hc11160911, hpExp := Block89856.hpExp1160911, ht := by decide },
  { original := ⟨90003, by norm_num⟩, p := 1160927, hp := Block89856.hp1160927, r := 534149, t := 721863, hrt := by decide, hc1 := Block89856.hc11160927, hpExp := Block89856.hpExp1160927, ht := by decide },
  { original := ⟨90004, by norm_num⟩, p := 1160941, hp := Block89856.hp1160941, r := 449059, t := 474848, hrt := by decide, hc1 := Block89856.hc11160941, hpExp := Block89856.hpExp1160941, ht := by decide },
  { original := ⟨90005, by norm_num⟩, p := 1160941, hp := Block89856.hp1160941, r := 582594, t := 941933, hrt := by decide, hc1 := Block89856.hc11160941, hpExp := Block89856.hpExp1160941, ht := by decide },
  { original := ⟨90006, by norm_num⟩, p := 1160941, hp := Block89856.hp1160941, r := 912056, t := 905101, hrt := by decide, hc1 := Block89856.hc11160941, hpExp := Block89856.hpExp1160941, ht := by decide },
  { original := ⟨90007, by norm_num⟩, p := 1160953, hp := Block89856.hp1160953, r := 104340, t := 725977, hrt := by decide, hc1 := Block89856.hc11160953, hpExp := Block89856.hpExp1160953, ht := by decide },
  { original := ⟨90008, by norm_num⟩, p := 1160953, hp := Block89856.hp1160953, r := 435427, t := 728448, hrt := by decide, hc1 := Block89856.hc11160953, hpExp := Block89856.hpExp1160953, ht := by decide },
  { original := ⟨90009, by norm_num⟩, p := 1160953, hp := Block89856.hp1160953, r := 636139, t := 867481, hrt := by decide, hc1 := Block89856.hc11160953, hpExp := Block89856.hpExp1160953, ht := by decide },
  { original := ⟨90010, by norm_num⟩, p := 1160977, hp := Block89856.hp1160977, r := 737075, t := 65761, hrt := by decide, hc1 := Block89856.hc11160977, hpExp := Block89856.hpExp1160977, ht := by decide },
  { original := ⟨90011, by norm_num⟩, p := 1160983, hp := Block89856.hp1160983, r := 57723, t := 1073745, hrt := by decide, hc1 := Block89856.hc11160983, hpExp := Block89856.hpExp1160983, ht := by decide },
  { original := ⟨90012, by norm_num⟩, p := 1160983, hp := Block89856.hp1160983, r := 257271, t := 699435, hrt := by decide, hc1 := Block89856.hc11160983, hpExp := Block89856.hpExp1160983, ht := by decide },
  { original := ⟨90013, by norm_num⟩, p := 1160983, hp := Block89856.hp1160983, r := 516909, t := 548786, hrt := by decide, hc1 := Block89856.hc11160983, hpExp := Block89856.hpExp1160983, ht := by decide },
  { original := ⟨90014, by norm_num⟩, p := 1160987, hp := Block89856.hp1160987, r := 1035980, t := 325633, hrt := by decide, hc1 := Block89856.hc11160987, hpExp := Block89856.hpExp1160987, ht := by decide },
  { original := ⟨90015, by norm_num⟩, p := 1160989, hp := Block89856.hp1160989, r := 292583, t := 526816, hrt := by decide, hc1 := Block89856.hc11160989, hpExp := Block89856.hpExp1160989, ht := by decide },
  { original := ⟨90016, by norm_num⟩, p := 1161007, hp := Block89856.hp1161007, r := 634662, t := 312756, hrt := by decide, hc1 := Block89856.hc11161007, hpExp := Block89856.hpExp1161007, ht := by decide },
  { original := ⟨90017, by norm_num⟩, p := 1161011, hp := Block89856.hp1161011, r := 824921, t := 546120, hrt := by decide, hc1 := Block89856.hc11161011, hpExp := Block89856.hpExp1161011, ht := by decide },
  { original := ⟨90018, by norm_num⟩, p := 1161011, hp := Block89856.hp1161011, r := 1108550, t := 28205, hrt := by decide, hc1 := Block89856.hc11161011, hpExp := Block89856.hpExp1161011, ht := by decide },
  { original := ⟨90019, by norm_num⟩, p := 1161011, hp := Block89856.hp1161011, r := 1112585, t := 586686, hrt := by decide, hc1 := Block89856.hc11161011, hpExp := Block89856.hpExp1161011, ht := by decide },
  { original := ⟨90020, by norm_num⟩, p := 1161031, hp := Block89856.hp1161031, r := 381745, t := 121599, hrt := by decide, hc1 := Block89856.hc11161031, hpExp := Block89856.hpExp1161031, ht := by decide },
  { original := ⟨90021, by norm_num⟩, p := 1161037, hp := Block89856.hp1161037, r := 1077411, t := 748846, hrt := by decide, hc1 := Block89856.hc11161037, hpExp := Block89856.hpExp1161037, ht := by decide },
  { original := ⟨90022, by norm_num⟩, p := 1161059, hp := Block89856.hp1161059, r := 779620, t := 337236, hrt := by decide, hc1 := Block89856.hc11161059, hpExp := Block89856.hpExp1161059, ht := by decide },
  { original := ⟨90023, by norm_num⟩, p := 1161077, hp := Block89856.hp1161077, r := 830575, t := 633486, hrt := by decide, hc1 := Block89856.hc11161077, hpExp := Block89856.hpExp1161077, ht := by decide },
  { original := ⟨90024, by norm_num⟩, p := 1161101, hp := Block89856.hp1161101, r := 7607, t := 213338, hrt := by decide, hc1 := Block89856.hc11161101, hpExp := Block89856.hpExp1161101, ht := by decide },
  { original := ⟨90025, by norm_num⟩, p := 1161101, hp := Block89856.hp1161101, r := 501445, t := 187584, hrt := by decide, hc1 := Block89856.hc11161101, hpExp := Block89856.hpExp1161101, ht := by decide },
  { original := ⟨90026, by norm_num⟩, p := 1161101, hp := Block89856.hp1161101, r := 839966, t := 760179, hrt := by decide, hc1 := Block89856.hc11161101, hpExp := Block89856.hpExp1161101, ht := by decide },
  { original := ⟨90027, by norm_num⟩, p := 1161107, hp := Block89856.hp1161107, r := 802592, t := 633566, hrt := by decide, hc1 := Block89856.hc11161107, hpExp := Block89856.hpExp1161107, ht := by decide },
  { original := ⟨90028, by norm_num⟩, p := 1161113, hp := Block89856.hp1161113, r := 245988, t := 343640, hrt := by decide, hc1 := Block89856.hc11161113, hpExp := Block89856.hpExp1161113, ht := by decide },
  { original := ⟨90029, by norm_num⟩, p := 1161137, hp := Block89856.hp1161137, r := 482471, t := 348071, hrt := by decide, hc1 := Block89856.hc11161137, hpExp := Block89856.hpExp1161137, ht := by decide },
  { original := ⟨90030, by norm_num⟩, p := 1161169, hp := Block89856.hp1161169, r := 859325, t := 352690, hrt := by decide, hc1 := Block89856.hc11161169, hpExp := Block89856.hpExp1161169, ht := by decide },
  { original := ⟨90031, by norm_num⟩, p := 1161203, hp := Block89856.hp1161203, r := 396648, t := 902014, hrt := by decide, hc1 := Block89856.hc11161203, hpExp := Block89856.hpExp1161203, ht := by decide },
  { original := ⟨90032, by norm_num⟩, p := 1161217, hp := Block89856.hp1161217, r := 123241, t := 534, hrt := by decide, hc1 := Block89856.hc11161217, hpExp := Block89856.hpExp1161217, ht := by decide },
  { original := ⟨90033, by norm_num⟩, p := 1161217, hp := Block89856.hp1161217, r := 211538, t := 1062674, hrt := by decide, hc1 := Block89856.hc11161217, hpExp := Block89856.hpExp1161217, ht := by decide },
  { original := ⟨90034, by norm_num⟩, p := 1161217, hp := Block89856.hp1161217, r := 570761, t := 98009, hrt := by decide, hc1 := Block89856.hc11161217, hpExp := Block89856.hpExp1161217, ht := by decide },
  { original := ⟨90035, by norm_num⟩, p := 1161227, hp := Block89856.hp1161227, r := 272847, t := 190240, hrt := by decide, hc1 := Block89856.hc11161227, hpExp := Block89856.hpExp1161227, ht := by decide },
  { original := ⟨90036, by norm_num⟩, p := 1161227, hp := Block89856.hp1161227, r := 360741, t := 1144334, hrt := by decide, hc1 := Block89856.hc11161227, hpExp := Block89856.hpExp1161227, ht := by decide },
  { original := ⟨90037, by norm_num⟩, p := 1161227, hp := Block89856.hp1161227, r := 485569, t := 987880, hrt := by decide, hc1 := Block89856.hc11161227, hpExp := Block89856.hpExp1161227, ht := by decide },
  { original := ⟨90038, by norm_num⟩, p := 1161233, hp := Block89856.hp1161233, r := 255485, t := 8374, hrt := by decide, hc1 := Block89856.hc11161233, hpExp := Block89856.hpExp1161233, ht := by decide },
  { original := ⟨90039, by norm_num⟩, p := 1161233, hp := Block89856.hp1161233, r := 932987, t := 1146961, hrt := by decide, hc1 := Block89856.hc11161233, hpExp := Block89856.hpExp1161233, ht := by decide },
  { original := ⟨90040, by norm_num⟩, p := 1161233, hp := Block89856.hp1161233, r := 1056061, t := 5898, hrt := by decide, hc1 := Block89856.hc11161233, hpExp := Block89856.hpExp1161233, ht := by decide },
  { original := ⟨90041, by norm_num⟩, p := 1161239, hp := Block89856.hp1161239, r := 172146, t := 82335, hrt := by decide, hc1 := Block89856.hc11161239, hpExp := Block89856.hpExp1161239, ht := by decide },
  { original := ⟨90042, by norm_num⟩, p := 1161239, hp := Block89856.hp1161239, r := 325709, t := 475842, hrt := by decide, hc1 := Block89856.hc11161239, hpExp := Block89856.hpExp1161239, ht := by decide },
  { original := ⟨90043, by norm_num⟩, p := 1161239, hp := Block89856.hp1161239, r := 394543, t := 603062, hrt := by decide, hc1 := Block89856.hc11161239, hpExp := Block89856.hpExp1161239, ht := by decide },
  { original := ⟨90044, by norm_num⟩, p := 1161241, hp := Block89856.hp1161241, r := 136653, t := 717995, hrt := by decide, hc1 := Block89856.hc11161241, hpExp := Block89856.hpExp1161241, ht := by decide },
  { original := ⟨90045, by norm_num⟩, p := 1161241, hp := Block89856.hp1161241, r := 601919, t := 858901, hrt := by decide, hc1 := Block89856.hc11161241, hpExp := Block89856.hpExp1161241, ht := by decide },
  { original := ⟨90046, by norm_num⟩, p := 1161241, hp := Block89856.hp1161241, r := 649874, t := 745586, hrt := by decide, hc1 := Block89856.hc11161241, hpExp := Block89856.hpExp1161241, ht := by decide },
  { original := ⟨90047, by norm_num⟩, p := 1161263, hp := Block89856.hp1161263, r := 441929, t := 923862, hrt := by decide, hc1 := Block89856.hc11161263, hpExp := Block89856.hpExp1161263, ht := by decide },
  { original := ⟨90048, by norm_num⟩, p := 1161269, hp := Block89856.hp1161269, r := 130940, t := 874055, hrt := by decide, hc1 := Block89856.hc11161269, hpExp := Block89856.hpExp1161269, ht := by decide },
  { original := ⟨90049, by norm_num⟩, p := 1161289, hp := Block89856.hp1161289, r := 214921, t := 715667, hrt := by decide, hc1 := Block89856.hc11161289, hpExp := Block89856.hpExp1161289, ht := by decide },
  { original := ⟨90050, by norm_num⟩, p := 1161317, hp := Block89856.hp1161317, r := 304275, t := 50900, hrt := by decide, hc1 := Block89856.hc11161317, hpExp := Block89856.hpExp1161317, ht := by decide },
  { original := ⟨90051, by norm_num⟩, p := 1161331, hp := Block89856.hp1161331, r := 508820, t := 993310, hrt := by decide, hc1 := Block89856.hc11161331, hpExp := Block89856.hpExp1161331, ht := by decide },
  { original := ⟨90052, by norm_num⟩, p := 1161403, hp := Block89856.hp1161403, r := 426565, t := 925066, hrt := by decide, hc1 := Block89856.hc11161403, hpExp := Block89856.hpExp1161403, ht := by decide },
  { original := ⟨90053, by norm_num⟩, p := 1161443, hp := Block89856.hp1161443, r := 626269, t := 607763, hrt := by decide, hc1 := Block89856.hc11161443, hpExp := Block89856.hpExp1161443, ht := by decide },
  { original := ⟨90054, by norm_num⟩, p := 1161481, hp := Block89856.hp1161481, r := 1015182, t := 757140, hrt := by decide, hc1 := Block89856.hc11161481, hpExp := Block89856.hpExp1161481, ht := by decide },
  { original := ⟨90055, by norm_num⟩, p := 1161481, hp := Block89856.hp1161481, r := 1043272, t := 558059, hrt := by decide, hc1 := Block89856.hc11161481, hpExp := Block89856.hpExp1161481, ht := by decide },
  { original := ⟨90056, by norm_num⟩, p := 1161481, hp := Block89856.hp1161481, r := 1046067, t := 1007763, hrt := by decide, hc1 := Block89856.hc11161481, hpExp := Block89856.hpExp1161481, ht := by decide },
  { original := ⟨90057, by norm_num⟩, p := 1161487, hp := Block89856.hp1161487, r := 418370, t := 900814, hrt := by decide, hc1 := Block89856.hc11161487, hpExp := Block89856.hpExp1161487, ht := by decide },
  { original := ⟨90058, by norm_num⟩, p := 1161493, hp := Block89856.hp1161493, r := 14190, t := 567140, hrt := by decide, hc1 := Block89856.hc11161493, hpExp := Block89856.hpExp1161493, ht := by decide },
  { original := ⟨90059, by norm_num⟩, p := 1161493, hp := Block89856.hp1161493, r := 861686, t := 556804, hrt := by decide, hc1 := Block89856.hc11161493, hpExp := Block89856.hpExp1161493, ht := by decide },
  { original := ⟨90060, by norm_num⟩, p := 1161493, hp := Block89856.hp1161493, r := 981258, t := 37549, hrt := by decide, hc1 := Block89856.hc11161493, hpExp := Block89856.hpExp1161493, ht := by decide },
  { original := ⟨90061, by norm_num⟩, p := 1161499, hp := Block89856.hp1161499, r := 13262, t := 490015, hrt := by decide, hc1 := Block89856.hc11161499, hpExp := Block89856.hpExp1161499, ht := by decide },
  { original := ⟨90062, by norm_num⟩, p := 1161499, hp := Block89856.hp1161499, r := 301493, t := 232116, hrt := by decide, hc1 := Block89856.hc11161499, hpExp := Block89856.hpExp1161499, ht := by decide },
  { original := ⟨90063, by norm_num⟩, p := 1161499, hp := Block89856.hp1161499, r := 972276, t := 439368, hrt := by decide, hc1 := Block89856.hc11161499, hpExp := Block89856.hpExp1161499, ht := by decide },
  { original := ⟨90064, by norm_num⟩, p := 1161509, hp := Block89856.hp1161509, r := 65865, t := 478124, hrt := by decide, hc1 := Block89856.hc11161509, hpExp := Block89856.hpExp1161509, ht := by decide },
  { original := ⟨90065, by norm_num⟩, p := 1161509, hp := Block89856.hp1161509, r := 153392, t := 133415, hrt := by decide, hc1 := Block89856.hc11161509, hpExp := Block89856.hpExp1161509, ht := by decide },
  { original := ⟨90066, by norm_num⟩, p := 1161509, hp := Block89856.hp1161509, r := 608333, t := 549970, hrt := by decide, hc1 := Block89856.hc11161509, hpExp := Block89856.hpExp1161509, ht := by decide },
  { original := ⟨90067, by norm_num⟩, p := 1161529, hp := Block89856.hp1161529, r := 397012, t := 1135598, hrt := by decide, hc1 := Block89856.hc11161529, hpExp := Block89856.hpExp1161529, ht := by decide },
  { original := ⟨90068, by norm_num⟩, p := 1161529, hp := Block89856.hp1161529, r := 570545, t := 454733, hrt := by decide, hc1 := Block89856.hc11161529, hpExp := Block89856.hpExp1161529, ht := by decide },
  { original := ⟨90069, by norm_num⟩, p := 1161529, hp := Block89856.hp1161529, r := 625222, t := 732727, hrt := by decide, hc1 := Block89856.hc11161529, hpExp := Block89856.hpExp1161529, ht := by decide },
  { original := ⟨90070, by norm_num⟩, p := 1161547, hp := Block89856.hp1161547, r := 910029, t := 490044, hrt := by decide, hc1 := Block89856.hc11161547, hpExp := Block89856.hpExp1161547, ht := by decide },
  { original := ⟨90071, by norm_num⟩, p := 1161551, hp := Block89856.hp1161551, r := 328256, t := 1122419, hrt := by decide, hc1 := Block89856.hc11161551, hpExp := Block89856.hpExp1161551, ht := by decide },
  { original := ⟨90072, by norm_num⟩, p := 1161553, hp := Block89856.hp1161553, r := 1091133, t := 957613, hrt := by decide, hc1 := Block89856.hc11161553, hpExp := Block89856.hpExp1161553, ht := by decide },
  { original := ⟨90073, by norm_num⟩, p := 1161581, hp := Block89856.hp1161581, r := 99426, t := 945184, hrt := by decide, hc1 := Block89856.hc11161581, hpExp := Block89856.hpExp1161581, ht := by decide },
  { original := ⟨90074, by norm_num⟩, p := 1161581, hp := Block89856.hp1161581, r := 745476, t := 142666, hrt := by decide, hc1 := Block89856.hc11161581, hpExp := Block89856.hpExp1161581, ht := by decide },
  { original := ⟨90075, by norm_num⟩, p := 1161581, hp := Block89856.hp1161581, r := 951100, t := 73731, hrt := by decide, hc1 := Block89856.hc11161581, hpExp := Block89856.hpExp1161581, ht := by decide },
  { original := ⟨90076, by norm_num⟩, p := 1161617, hp := Block89856.hp1161617, r := 811468, t := 5082, hrt := by decide, hc1 := Block89856.hc11161617, hpExp := Block89856.hpExp1161617, ht := by decide },
  { original := ⟨90077, by norm_num⟩, p := 1161647, hp := Block89856.hp1161647, r := 968158, t := 720130, hrt := by decide, hc1 := Block89856.hc11161647, hpExp := Block89856.hpExp1161647, ht := by decide },
  { original := ⟨90078, by norm_num⟩, p := 1161659, hp := Block89856.hp1161659, r := 681181, t := 156998, hrt := by decide, hc1 := Block89856.hc11161659, hpExp := Block89856.hpExp1161659, ht := by decide },
  { original := ⟨90079, by norm_num⟩, p := 1161659, hp := Block89856.hp1161659, r := 790889, t := 850466, hrt := by decide, hc1 := Block89856.hc11161659, hpExp := Block89856.hpExp1161659, ht := by decide },
  { original := ⟨90080, by norm_num⟩, p := 1161659, hp := Block89856.hp1161659, r := 1067649, t := 154195, hrt := by decide, hc1 := Block89856.hc11161659, hpExp := Block89856.hpExp1161659, ht := by decide },
  { original := ⟨90081, by norm_num⟩, p := 1161683, hp := Block89856.hp1161683, r := 413866, t := 172720, hrt := by decide, hc1 := Block89856.hc11161683, hpExp := Block89856.hpExp1161683, ht := by decide },
  { original := ⟨90082, by norm_num⟩, p := 1161703, hp := Block89856.hp1161703, r := 898065, t := 935132, hrt := by decide, hc1 := Block89856.hc11161703, hpExp := Block89856.hpExp1161703, ht := by decide },
  { original := ⟨90083, by norm_num⟩, p := 1161749, hp := Block89856.hp1161749, r := 659521, t := 60429, hrt := by decide, hc1 := Block89856.hc11161749, hpExp := Block89856.hpExp1161749, ht := by decide },
  { original := ⟨90084, by norm_num⟩, p := 1161749, hp := Block89856.hp1161749, r := 907340, t := 165814, hrt := by decide, hc1 := Block89856.hc11161749, hpExp := Block89856.hpExp1161749, ht := by decide },
  { original := ⟨90085, by norm_num⟩, p := 1161749, hp := Block89856.hp1161749, r := 1038085, t := 935506, hrt := by decide, hc1 := Block89856.hc11161749, hpExp := Block89856.hpExp1161749, ht := by decide },
  { original := ⟨90086, by norm_num⟩, p := 1161757, hp := Block89856.hp1161757, r := 858501, t := 411419, hrt := by decide, hc1 := Block89856.hc11161757, hpExp := Block89856.hpExp1161757, ht := by decide },
  { original := ⟨90087, by norm_num⟩, p := 1161761, hp := Block89856.hp1161761, r := 365444, t := 895207, hrt := by decide, hc1 := Block89856.hc11161761, hpExp := Block89856.hpExp1161761, ht := by decide },
  { original := ⟨90088, by norm_num⟩, p := 1161767, hp := Block89856.hp1161767, r := 578547, t := 377536, hrt := by decide, hc1 := Block89856.hc11161767, hpExp := Block89856.hpExp1161767, ht := by decide },
  { original := ⟨90089, by norm_num⟩, p := 1161781, hp := Block89856.hp1161781, r := 199841, t := 671715, hrt := by decide, hc1 := Block89856.hc11161781, hpExp := Block89856.hpExp1161781, ht := by decide },
  { original := ⟨90090, by norm_num⟩, p := 1161791, hp := Block89856.hp1161791, r := 681531, t := 230399, hrt := by decide, hc1 := Block89856.hc11161791, hpExp := Block89856.hpExp1161791, ht := by decide },
  { original := ⟨90091, by norm_num⟩, p := 1161829, hp := Block89856.hp1161829, r := 716782, t := 974663, hrt := by decide, hc1 := Block89856.hc11161829, hpExp := Block89856.hpExp1161829, ht := by decide },
  { original := ⟨90092, by norm_num⟩, p := 1161841, hp := Block89856.hp1161841, r := 1103871, t := 1052807, hrt := by decide, hc1 := Block89856.hc11161841, hpExp := Block89856.hpExp1161841, ht := by decide },
  { original := ⟨90093, by norm_num⟩, p := 1161851, hp := Block89856.hp1161851, r := 158035, t := 181093, hrt := by decide, hc1 := Block89856.hc11161851, hpExp := Block89856.hpExp1161851, ht := by decide },
  { original := ⟨90094, by norm_num⟩, p := 1161851, hp := Block89856.hp1161851, r := 969779, t := 758827, hrt := by decide, hc1 := Block89856.hc11161851, hpExp := Block89856.hpExp1161851, ht := by decide },
  { original := ⟨90095, by norm_num⟩, p := 1161851, hp := Block89856.hp1161851, r := 1051745, t := 221931, hrt := by decide, hc1 := Block89856.hc11161851, hpExp := Block89856.hpExp1161851, ht := by decide },
  { original := ⟨90096, by norm_num⟩, p := 1161871, hp := Block89856.hp1161871, r := 636515, t := 104741, hrt := by decide, hc1 := Block89856.hc11161871, hpExp := Block89856.hpExp1161871, ht := by decide },
  { original := ⟨90097, by norm_num⟩, p := 1161877, hp := Block89856.hp1161877, r := 831622, t := 229761, hrt := by decide, hc1 := Block89856.hc11161877, hpExp := Block89856.hpExp1161877, ht := by decide },
  { original := ⟨90098, by norm_num⟩, p := 1161883, hp := Block89856.hp1161883, r := 6672, t := 482837, hrt := by decide, hc1 := Block89856.hc11161883, hpExp := Block89856.hpExp1161883, ht := by decide },
  { original := ⟨90099, by norm_num⟩, p := 1161883, hp := Block89856.hp1161883, r := 932811, t := 893298, hrt := by decide, hc1 := Block89856.hc11161883, hpExp := Block89856.hpExp1161883, ht := by decide },
  { original := ⟨90100, by norm_num⟩, p := 1161883, hp := Block89856.hp1161883, r := 1049163, t := 947631, hrt := by decide, hc1 := Block89856.hc11161883, hpExp := Block89856.hpExp1161883, ht := by decide },
  { original := ⟨90101, by norm_num⟩, p := 1161931, hp := Block89856.hp1161931, r := 211086, t := 464343, hrt := by decide, hc1 := Block89856.hc11161931, hpExp := Block89856.hpExp1161931, ht := by decide },
  { original := ⟨90102, by norm_num⟩, p := 1161949, hp := Block89856.hp1161949, r := 133125, t := 248909, hrt := by decide, hc1 := Block89856.hc11161949, hpExp := Block89856.hpExp1161949, ht := by decide },
  { original := ⟨90103, by norm_num⟩, p := 1161949, hp := Block89856.hp1161949, r := 220414, t := 965803, hrt := by decide, hc1 := Block89856.hc11161949, hpExp := Block89856.hpExp1161949, ht := by decide },
  { original := ⟨90104, by norm_num⟩, p := 1161949, hp := Block89856.hp1161949, r := 414727, t := 1109186, hrt := by decide, hc1 := Block89856.hc11161949, hpExp := Block89856.hpExp1161949, ht := by decide },
  { original := ⟨90105, by norm_num⟩, p := 1161991, hp := Block89856.hp1161991, r := 1092367, t := 552166, hrt := by decide, hc1 := Block89856.hc11161991, hpExp := Block89856.hpExp1161991, ht := by decide },
  { original := ⟨90106, by norm_num⟩, p := 1162037, hp := Block89856.hp1162037, r := 328371, t := 1087218, hrt := by decide, hc1 := Block89856.hc11162037, hpExp := Block89856.hpExp1162037, ht := by decide },
  { original := ⟨90107, by norm_num⟩, p := 1162043, hp := Block89856.hp1162043, r := 1060699, t := 867877, hrt := by decide, hc1 := Block89856.hc11162043, hpExp := Block89856.hpExp1162043, ht := by decide },
  { original := ⟨90108, by norm_num⟩, p := 1162061, hp := Block89856.hp1162061, r := 430954, t := 510947, hrt := by decide, hc1 := Block89856.hc11162061, hpExp := Block89856.hpExp1162061, ht := by decide },
  { original := ⟨90109, by norm_num⟩, p := 1162079, hp := Block89856.hp1162079, r := 881454, t := 60467, hrt := by decide, hc1 := Block89856.hc11162079, hpExp := Block89856.hpExp1162079, ht := by decide },
  { original := ⟨90110, by norm_num⟩, p := 1162093, hp := Block89856.hp1162093, r := 768073, t := 457189, hrt := by decide, hc1 := Block89856.hc11162093, hpExp := Block89856.hpExp1162093, ht := by decide },
  { original := ⟨90111, by norm_num⟩, p := 1162099, hp := Block89856.hp1162099, r := 102464, t := 419056, hrt := by decide, hc1 := Block89856.hc11162099, hpExp := Block89856.hpExp1162099, ht := by decide },
  { original := ⟨90112, by norm_num⟩, p := 1162129, hp := Block89856.hp1162129, r := 1078770, t := 768050, hrt := by decide, hc1 := Block89856.hc11162129, hpExp := Block89856.hpExp1162129, ht := by decide },
  { original := ⟨90113, by norm_num⟩, p := 1162219, hp := Block89856.hp1162219, r := 1078158, t := 651313, hrt := by decide, hc1 := Block89856.hc11162219, hpExp := Block89856.hpExp1162219, ht := by decide },
  { original := ⟨90114, by norm_num⟩, p := 1162243, hp := Block89856.hp1162243, r := 1049068, t := 23751, hrt := by decide, hc1 := Block89856.hc11162243, hpExp := Block89856.hpExp1162243, ht := by decide },
  { original := ⟨90115, by norm_num⟩, p := 1162261, hp := Block89856.hp1162261, r := 808645, t := 1127970, hrt := by decide, hc1 := Block89856.hc11162261, hpExp := Block89856.hpExp1162261, ht := by decide },
  { original := ⟨90116, by norm_num⟩, p := 1162279, hp := Block89856.hp1162279, r := 336398, t := 129594, hrt := by decide, hc1 := Block89856.hc11162279, hpExp := Block89856.hpExp1162279, ht := by decide },
  { original := ⟨90117, by norm_num⟩, p := 1162303, hp := Block89856.hp1162303, r := 113798, t := 894574, hrt := by decide, hc1 := Block89856.hc11162303, hpExp := Block89856.hpExp1162303, ht := by decide },
  { original := ⟨90118, by norm_num⟩, p := 1162367, hp := Block89856.hp1162367, r := 1082266, t := 1435, hrt := by decide, hc1 := Block89856.hc11162367, hpExp := Block89856.hpExp1162367, ht := by decide },
  { original := ⟨90119, by norm_num⟩, p := 1162423, hp := Block89856.hp1162423, r := 1117207, t := 53579, hrt := by decide, hc1 := Block89856.hc11162423, hpExp := Block89856.hpExp1162423, ht := by decide },
  { original := ⟨90120, by norm_num⟩, p := 1162453, hp := Block89856.hp1162453, r := 65410, t := 992861, hrt := by decide, hc1 := Block89856.hc11162453, hpExp := Block89856.hpExp1162453, ht := by decide },
  { original := ⟨90121, by norm_num⟩, p := 1162453, hp := Block89856.hp1162453, r := 259226, t := 69526, hrt := by decide, hc1 := Block89856.hc11162453, hpExp := Block89856.hpExp1162453, ht := by decide },
  { original := ⟨90122, by norm_num⟩, p := 1162453, hp := Block89856.hp1162453, r := 498252, t := 100066, hrt := by decide, hc1 := Block89856.hc11162453, hpExp := Block89856.hpExp1162453, ht := by decide },
  { original := ⟨90123, by norm_num⟩, p := 1162463, hp := Block89856.hp1162463, r := 196258, t := 746968, hrt := by decide, hc1 := Block89856.hc11162463, hpExp := Block89856.hpExp1162463, ht := by decide },
  { original := ⟨90124, by norm_num⟩, p := 1162471, hp := Block89856.hp1162471, r := 323871, t := 1088673, hrt := by decide, hc1 := Block89856.hc11162471, hpExp := Block89856.hpExp1162471, ht := by decide },
  { original := ⟨90125, by norm_num⟩, p := 1162493, hp := Block89856.hp1162493, r := 5730, t := 1004507, hrt := by decide, hc1 := Block89856.hc11162493, hpExp := Block89856.hpExp1162493, ht := by decide },
  { original := ⟨90126, by norm_num⟩, p := 1162493, hp := Block89856.hp1162493, r := 41853, t := 980001, hrt := by decide, hc1 := Block89856.hc11162493, hpExp := Block89856.hpExp1162493, ht := by decide },
  { original := ⟨90127, by norm_num⟩, p := 1162493, hp := Block89856.hp1162493, r := 271039, t := 340478, hrt := by decide, hc1 := Block89856.hc11162493, hpExp := Block89856.hpExp1162493, ht := by decide },
  { original := ⟨90128, by norm_num⟩, p := 1162529, hp := Block89856.hp1162529, r := 903365, t := 172714, hrt := by decide, hc1 := Block89856.hc11162529, hpExp := Block89856.hpExp1162529, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime89856 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert89856 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert89856_original : CertSeq 89856 cert89856 := by intro i; fin_cases i <;> rfl

theorem cert89856_rawRoot (i : Fin 256) : rawEval (cert89856 i).p (cert89856 i).r = 0 := by
  exact cert_rawRoot (cert89856 i)

@[simp] theorem prime89856_absNorm (i : Fin 256) :
    (prime89856 i).asIdeal.absNorm = (cert89856 i).p := by
  simp [prime89856]

@[simp] theorem prime89856_inertiaDeg (i : Fin 256) :
    (prime89856 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime89856]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert89856_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert89856_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime89856_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime89856_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
