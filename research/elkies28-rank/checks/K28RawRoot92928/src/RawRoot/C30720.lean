import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block30720
theorem hp360169 : Nat.Prime 360169 := by norm_num
theorem hc1360169 : (K28Cubic.c1 : ZMod 360169) ≠ 0 := by decide
theorem hpExp360169 : ¬ 360169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360187 : Nat.Prime 360187 := by norm_num
theorem hc1360187 : (K28Cubic.c1 : ZMod 360187) ≠ 0 := by decide
theorem hpExp360187 : ¬ 360187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360197 : Nat.Prime 360197 := by norm_num
theorem hc1360197 : (K28Cubic.c1 : ZMod 360197) ≠ 0 := by decide
theorem hpExp360197 : ¬ 360197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360257 : Nat.Prime 360257 := by norm_num
theorem hc1360257 : (K28Cubic.c1 : ZMod 360257) ≠ 0 := by decide
theorem hpExp360257 : ¬ 360257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360271 : Nat.Prime 360271 := by norm_num
theorem hc1360271 : (K28Cubic.c1 : ZMod 360271) ≠ 0 := by decide
theorem hpExp360271 : ¬ 360271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360287 : Nat.Prime 360287 := by norm_num
theorem hc1360287 : (K28Cubic.c1 : ZMod 360287) ≠ 0 := by decide
theorem hpExp360287 : ¬ 360287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360289 : Nat.Prime 360289 := by norm_num
theorem hc1360289 : (K28Cubic.c1 : ZMod 360289) ≠ 0 := by decide
theorem hpExp360289 : ¬ 360289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360307 : Nat.Prime 360307 := by norm_num
theorem hc1360307 : (K28Cubic.c1 : ZMod 360307) ≠ 0 := by decide
theorem hpExp360307 : ¬ 360307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360317 : Nat.Prime 360317 := by norm_num
theorem hc1360317 : (K28Cubic.c1 : ZMod 360317) ≠ 0 := by decide
theorem hpExp360317 : ¬ 360317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360323 : Nat.Prime 360323 := by norm_num
theorem hc1360323 : (K28Cubic.c1 : ZMod 360323) ≠ 0 := by decide
theorem hpExp360323 : ¬ 360323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360407 : Nat.Prime 360407 := by norm_num
theorem hc1360407 : (K28Cubic.c1 : ZMod 360407) ≠ 0 := by decide
theorem hpExp360407 : ¬ 360407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360439 : Nat.Prime 360439 := by norm_num
theorem hc1360439 : (K28Cubic.c1 : ZMod 360439) ≠ 0 := by decide
theorem hpExp360439 : ¬ 360439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360457 : Nat.Prime 360457 := by norm_num
theorem hc1360457 : (K28Cubic.c1 : ZMod 360457) ≠ 0 := by decide
theorem hpExp360457 : ¬ 360457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360497 : Nat.Prime 360497 := by norm_num
theorem hc1360497 : (K28Cubic.c1 : ZMod 360497) ≠ 0 := by decide
theorem hpExp360497 : ¬ 360497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360509 : Nat.Prime 360509 := by norm_num
theorem hc1360509 : (K28Cubic.c1 : ZMod 360509) ≠ 0 := by decide
theorem hpExp360509 : ¬ 360509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360511 : Nat.Prime 360511 := by norm_num
theorem hc1360511 : (K28Cubic.c1 : ZMod 360511) ≠ 0 := by decide
theorem hpExp360511 : ¬ 360511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360541 : Nat.Prime 360541 := by norm_num
theorem hc1360541 : (K28Cubic.c1 : ZMod 360541) ≠ 0 := by decide
theorem hpExp360541 : ¬ 360541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360551 : Nat.Prime 360551 := by norm_num
theorem hc1360551 : (K28Cubic.c1 : ZMod 360551) ≠ 0 := by decide
theorem hpExp360551 : ¬ 360551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360611 : Nat.Prime 360611 := by norm_num
theorem hc1360611 : (K28Cubic.c1 : ZMod 360611) ≠ 0 := by decide
theorem hpExp360611 : ¬ 360611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360637 : Nat.Prime 360637 := by norm_num
theorem hc1360637 : (K28Cubic.c1 : ZMod 360637) ≠ 0 := by decide
theorem hpExp360637 : ¬ 360637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360649 : Nat.Prime 360649 := by norm_num
theorem hc1360649 : (K28Cubic.c1 : ZMod 360649) ≠ 0 := by decide
theorem hpExp360649 : ¬ 360649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360749 : Nat.Prime 360749 := by norm_num
theorem hc1360749 : (K28Cubic.c1 : ZMod 360749) ≠ 0 := by decide
theorem hpExp360749 : ¬ 360749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360769 : Nat.Prime 360769 := by norm_num
theorem hc1360769 : (K28Cubic.c1 : ZMod 360769) ≠ 0 := by decide
theorem hpExp360769 : ¬ 360769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360779 : Nat.Prime 360779 := by norm_num
theorem hc1360779 : (K28Cubic.c1 : ZMod 360779) ≠ 0 := by decide
theorem hpExp360779 : ¬ 360779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360781 : Nat.Prime 360781 := by norm_num
theorem hc1360781 : (K28Cubic.c1 : ZMod 360781) ≠ 0 := by decide
theorem hpExp360781 : ¬ 360781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360823 : Nat.Prime 360823 := by norm_num
theorem hc1360823 : (K28Cubic.c1 : ZMod 360823) ≠ 0 := by decide
theorem hpExp360823 : ¬ 360823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360851 : Nat.Prime 360851 := by norm_num
theorem hc1360851 : (K28Cubic.c1 : ZMod 360851) ≠ 0 := by decide
theorem hpExp360851 : ¬ 360851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360863 : Nat.Prime 360863 := by norm_num
theorem hc1360863 : (K28Cubic.c1 : ZMod 360863) ≠ 0 := by decide
theorem hpExp360863 : ¬ 360863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360869 : Nat.Prime 360869 := by norm_num
theorem hc1360869 : (K28Cubic.c1 : ZMod 360869) ≠ 0 := by decide
theorem hpExp360869 : ¬ 360869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360901 : Nat.Prime 360901 := by norm_num
theorem hc1360901 : (K28Cubic.c1 : ZMod 360901) ≠ 0 := by decide
theorem hpExp360901 : ¬ 360901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360907 : Nat.Prime 360907 := by norm_num
theorem hc1360907 : (K28Cubic.c1 : ZMod 360907) ≠ 0 := by decide
theorem hpExp360907 : ¬ 360907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360947 : Nat.Prime 360947 := by norm_num
theorem hc1360947 : (K28Cubic.c1 : ZMod 360947) ≠ 0 := by decide
theorem hpExp360947 : ¬ 360947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360953 : Nat.Prime 360953 := by norm_num
theorem hc1360953 : (K28Cubic.c1 : ZMod 360953) ≠ 0 := by decide
theorem hpExp360953 : ¬ 360953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360973 : Nat.Prime 360973 := by norm_num
theorem hc1360973 : (K28Cubic.c1 : ZMod 360973) ≠ 0 := by decide
theorem hpExp360973 : ¬ 360973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360977 : Nat.Prime 360977 := by norm_num
theorem hc1360977 : (K28Cubic.c1 : ZMod 360977) ≠ 0 := by decide
theorem hpExp360977 : ¬ 360977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360979 : Nat.Prime 360979 := by norm_num
theorem hc1360979 : (K28Cubic.c1 : ZMod 360979) ≠ 0 := by decide
theorem hpExp360979 : ¬ 360979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp360989 : Nat.Prime 360989 := by norm_num
theorem hc1360989 : (K28Cubic.c1 : ZMod 360989) ≠ 0 := by decide
theorem hpExp360989 : ¬ 360989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 360989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361001 : Nat.Prime 361001 := by norm_num
theorem hc1361001 : (K28Cubic.c1 : ZMod 361001) ≠ 0 := by decide
theorem hpExp361001 : ¬ 361001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361003 : Nat.Prime 361003 := by norm_num
theorem hc1361003 : (K28Cubic.c1 : ZMod 361003) ≠ 0 := by decide
theorem hpExp361003 : ¬ 361003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361033 : Nat.Prime 361033 := by norm_num
theorem hc1361033 : (K28Cubic.c1 : ZMod 361033) ≠ 0 := by decide
theorem hpExp361033 : ¬ 361033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361091 : Nat.Prime 361091 := by norm_num
theorem hc1361091 : (K28Cubic.c1 : ZMod 361091) ≠ 0 := by decide
theorem hpExp361091 : ¬ 361091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361111 : Nat.Prime 361111 := by norm_num
theorem hc1361111 : (K28Cubic.c1 : ZMod 361111) ≠ 0 := by decide
theorem hpExp361111 : ¬ 361111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361159 : Nat.Prime 361159 := by norm_num
theorem hc1361159 : (K28Cubic.c1 : ZMod 361159) ≠ 0 := by decide
theorem hpExp361159 : ¬ 361159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361183 : Nat.Prime 361183 := by norm_num
theorem hc1361183 : (K28Cubic.c1 : ZMod 361183) ≠ 0 := by decide
theorem hpExp361183 : ¬ 361183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361211 : Nat.Prime 361211 := by norm_num
theorem hc1361211 : (K28Cubic.c1 : ZMod 361211) ≠ 0 := by decide
theorem hpExp361211 : ¬ 361211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361217 : Nat.Prime 361217 := by norm_num
theorem hc1361217 : (K28Cubic.c1 : ZMod 361217) ≠ 0 := by decide
theorem hpExp361217 : ¬ 361217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361219 : Nat.Prime 361219 := by norm_num
theorem hc1361219 : (K28Cubic.c1 : ZMod 361219) ≠ 0 := by decide
theorem hpExp361219 : ¬ 361219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361223 : Nat.Prime 361223 := by norm_num
theorem hc1361223 : (K28Cubic.c1 : ZMod 361223) ≠ 0 := by decide
theorem hpExp361223 : ¬ 361223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361237 : Nat.Prime 361237 := by norm_num
theorem hc1361237 : (K28Cubic.c1 : ZMod 361237) ≠ 0 := by decide
theorem hpExp361237 : ¬ 361237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361241 : Nat.Prime 361241 := by norm_num
theorem hc1361241 : (K28Cubic.c1 : ZMod 361241) ≠ 0 := by decide
theorem hpExp361241 : ¬ 361241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361271 : Nat.Prime 361271 := by norm_num
theorem hc1361271 : (K28Cubic.c1 : ZMod 361271) ≠ 0 := by decide
theorem hpExp361271 : ¬ 361271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361279 : Nat.Prime 361279 := by norm_num
theorem hc1361279 : (K28Cubic.c1 : ZMod 361279) ≠ 0 := by decide
theorem hpExp361279 : ¬ 361279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361321 : Nat.Prime 361321 := by norm_num
theorem hc1361321 : (K28Cubic.c1 : ZMod 361321) ≠ 0 := by decide
theorem hpExp361321 : ¬ 361321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361337 : Nat.Prime 361337 := by norm_num
theorem hc1361337 : (K28Cubic.c1 : ZMod 361337) ≠ 0 := by decide
theorem hpExp361337 : ¬ 361337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361351 : Nat.Prime 361351 := by norm_num
theorem hc1361351 : (K28Cubic.c1 : ZMod 361351) ≠ 0 := by decide
theorem hpExp361351 : ¬ 361351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361357 : Nat.Prime 361357 := by norm_num
theorem hc1361357 : (K28Cubic.c1 : ZMod 361357) ≠ 0 := by decide
theorem hpExp361357 : ¬ 361357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361363 : Nat.Prime 361363 := by norm_num
theorem hc1361363 : (K28Cubic.c1 : ZMod 361363) ≠ 0 := by decide
theorem hpExp361363 : ¬ 361363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361373 : Nat.Prime 361373 := by norm_num
theorem hc1361373 : (K28Cubic.c1 : ZMod 361373) ≠ 0 := by decide
theorem hpExp361373 : ¬ 361373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361411 : Nat.Prime 361411 := by norm_num
theorem hc1361411 : (K28Cubic.c1 : ZMod 361411) ≠ 0 := by decide
theorem hpExp361411 : ¬ 361411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361421 : Nat.Prime 361421 := by norm_num
theorem hc1361421 : (K28Cubic.c1 : ZMod 361421) ≠ 0 := by decide
theorem hpExp361421 : ¬ 361421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361433 : Nat.Prime 361433 := by norm_num
theorem hc1361433 : (K28Cubic.c1 : ZMod 361433) ≠ 0 := by decide
theorem hpExp361433 : ¬ 361433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361441 : Nat.Prime 361441 := by norm_num
theorem hc1361441 : (K28Cubic.c1 : ZMod 361441) ≠ 0 := by decide
theorem hpExp361441 : ¬ 361441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361447 : Nat.Prime 361447 := by norm_num
theorem hc1361447 : (K28Cubic.c1 : ZMod 361447) ≠ 0 := by decide
theorem hpExp361447 : ¬ 361447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361451 : Nat.Prime 361451 := by norm_num
theorem hc1361451 : (K28Cubic.c1 : ZMod 361451) ≠ 0 := by decide
theorem hpExp361451 : ¬ 361451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361463 : Nat.Prime 361463 := by norm_num
theorem hc1361463 : (K28Cubic.c1 : ZMod 361463) ≠ 0 := by decide
theorem hpExp361463 : ¬ 361463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361469 : Nat.Prime 361469 := by norm_num
theorem hc1361469 : (K28Cubic.c1 : ZMod 361469) ≠ 0 := by decide
theorem hpExp361469 : ¬ 361469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361511 : Nat.Prime 361511 := by norm_num
theorem hc1361511 : (K28Cubic.c1 : ZMod 361511) ≠ 0 := by decide
theorem hpExp361511 : ¬ 361511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361523 : Nat.Prime 361523 := by norm_num
theorem hc1361523 : (K28Cubic.c1 : ZMod 361523) ≠ 0 := by decide
theorem hpExp361523 : ¬ 361523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361531 : Nat.Prime 361531 := by norm_num
theorem hc1361531 : (K28Cubic.c1 : ZMod 361531) ≠ 0 := by decide
theorem hpExp361531 : ¬ 361531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361577 : Nat.Prime 361577 := by norm_num
theorem hc1361577 : (K28Cubic.c1 : ZMod 361577) ≠ 0 := by decide
theorem hpExp361577 : ¬ 361577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361637 : Nat.Prime 361637 := by norm_num
theorem hc1361637 : (K28Cubic.c1 : ZMod 361637) ≠ 0 := by decide
theorem hpExp361637 : ¬ 361637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361643 : Nat.Prime 361643 := by norm_num
theorem hc1361643 : (K28Cubic.c1 : ZMod 361643) ≠ 0 := by decide
theorem hpExp361643 : ¬ 361643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361649 : Nat.Prime 361649 := by norm_num
theorem hc1361649 : (K28Cubic.c1 : ZMod 361649) ≠ 0 := by decide
theorem hpExp361649 : ¬ 361649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361663 : Nat.Prime 361663 := by norm_num
theorem hc1361663 : (K28Cubic.c1 : ZMod 361663) ≠ 0 := by decide
theorem hpExp361663 : ¬ 361663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361679 : Nat.Prime 361679 := by norm_num
theorem hc1361679 : (K28Cubic.c1 : ZMod 361679) ≠ 0 := by decide
theorem hpExp361679 : ¬ 361679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361687 : Nat.Prime 361687 := by norm_num
theorem hc1361687 : (K28Cubic.c1 : ZMod 361687) ≠ 0 := by decide
theorem hpExp361687 : ¬ 361687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361723 : Nat.Prime 361723 := by norm_num
theorem hc1361723 : (K28Cubic.c1 : ZMod 361723) ≠ 0 := by decide
theorem hpExp361723 : ¬ 361723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361727 : Nat.Prime 361727 := by norm_num
theorem hc1361727 : (K28Cubic.c1 : ZMod 361727) ≠ 0 := by decide
theorem hpExp361727 : ¬ 361727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361763 : Nat.Prime 361763 := by norm_num
theorem hc1361763 : (K28Cubic.c1 : ZMod 361763) ≠ 0 := by decide
theorem hpExp361763 : ¬ 361763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361789 : Nat.Prime 361789 := by norm_num
theorem hc1361789 : (K28Cubic.c1 : ZMod 361789) ≠ 0 := by decide
theorem hpExp361789 : ¬ 361789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361793 : Nat.Prime 361793 := by norm_num
theorem hc1361793 : (K28Cubic.c1 : ZMod 361793) ≠ 0 := by decide
theorem hpExp361793 : ¬ 361793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361807 : Nat.Prime 361807 := by norm_num
theorem hc1361807 : (K28Cubic.c1 : ZMod 361807) ≠ 0 := by decide
theorem hpExp361807 : ¬ 361807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361843 : Nat.Prime 361843 := by norm_num
theorem hc1361843 : (K28Cubic.c1 : ZMod 361843) ≠ 0 := by decide
theorem hpExp361843 : ¬ 361843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361871 : Nat.Prime 361871 := by norm_num
theorem hc1361871 : (K28Cubic.c1 : ZMod 361871) ≠ 0 := by decide
theorem hpExp361871 : ¬ 361871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361873 : Nat.Prime 361873 := by norm_num
theorem hc1361873 : (K28Cubic.c1 : ZMod 361873) ≠ 0 := by decide
theorem hpExp361873 : ¬ 361873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361901 : Nat.Prime 361901 := by norm_num
theorem hc1361901 : (K28Cubic.c1 : ZMod 361901) ≠ 0 := by decide
theorem hpExp361901 : ¬ 361901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361903 : Nat.Prime 361903 := by norm_num
theorem hc1361903 : (K28Cubic.c1 : ZMod 361903) ≠ 0 := by decide
theorem hpExp361903 : ¬ 361903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361909 : Nat.Prime 361909 := by norm_num
theorem hc1361909 : (K28Cubic.c1 : ZMod 361909) ≠ 0 := by decide
theorem hpExp361909 : ¬ 361909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361927 : Nat.Prime 361927 := by norm_num
theorem hc1361927 : (K28Cubic.c1 : ZMod 361927) ≠ 0 := by decide
theorem hpExp361927 : ¬ 361927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361943 : Nat.Prime 361943 := by norm_num
theorem hc1361943 : (K28Cubic.c1 : ZMod 361943) ≠ 0 := by decide
theorem hpExp361943 : ¬ 361943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361961 : Nat.Prime 361961 := by norm_num
theorem hc1361961 : (K28Cubic.c1 : ZMod 361961) ≠ 0 := by decide
theorem hpExp361961 : ¬ 361961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361967 : Nat.Prime 361967 := by norm_num
theorem hc1361967 : (K28Cubic.c1 : ZMod 361967) ≠ 0 := by decide
theorem hpExp361967 : ¬ 361967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361973 : Nat.Prime 361973 := by norm_num
theorem hc1361973 : (K28Cubic.c1 : ZMod 361973) ≠ 0 := by decide
theorem hpExp361973 : ¬ 361973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361979 : Nat.Prime 361979 := by norm_num
theorem hc1361979 : (K28Cubic.c1 : ZMod 361979) ≠ 0 := by decide
theorem hpExp361979 : ¬ 361979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp361993 : Nat.Prime 361993 := by norm_num
theorem hc1361993 : (K28Cubic.c1 : ZMod 361993) ≠ 0 := by decide
theorem hpExp361993 : ¬ 361993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 361993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362003 : Nat.Prime 362003 := by norm_num
theorem hc1362003 : (K28Cubic.c1 : ZMod 362003) ≠ 0 := by decide
theorem hpExp362003 : ¬ 362003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362027 : Nat.Prime 362027 := by norm_num
theorem hc1362027 : (K28Cubic.c1 : ZMod 362027) ≠ 0 := by decide
theorem hpExp362027 : ¬ 362027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362059 : Nat.Prime 362059 := by norm_num
theorem hc1362059 : (K28Cubic.c1 : ZMod 362059) ≠ 0 := by decide
theorem hpExp362059 : ¬ 362059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362069 : Nat.Prime 362069 := by norm_num
theorem hc1362069 : (K28Cubic.c1 : ZMod 362069) ≠ 0 := by decide
theorem hpExp362069 : ¬ 362069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362093 : Nat.Prime 362093 := by norm_num
theorem hc1362093 : (K28Cubic.c1 : ZMod 362093) ≠ 0 := by decide
theorem hpExp362093 : ¬ 362093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362099 : Nat.Prime 362099 := by norm_num
theorem hc1362099 : (K28Cubic.c1 : ZMod 362099) ≠ 0 := by decide
theorem hpExp362099 : ¬ 362099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362107 : Nat.Prime 362107 := by norm_num
theorem hc1362107 : (K28Cubic.c1 : ZMod 362107) ≠ 0 := by decide
theorem hpExp362107 : ¬ 362107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362137 : Nat.Prime 362137 := by norm_num
theorem hc1362137 : (K28Cubic.c1 : ZMod 362137) ≠ 0 := by decide
theorem hpExp362137 : ¬ 362137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362143 : Nat.Prime 362143 := by norm_num
theorem hc1362143 : (K28Cubic.c1 : ZMod 362143) ≠ 0 := by decide
theorem hpExp362143 : ¬ 362143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362147 : Nat.Prime 362147 := by norm_num
theorem hc1362147 : (K28Cubic.c1 : ZMod 362147) ≠ 0 := by decide
theorem hpExp362147 : ¬ 362147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362161 : Nat.Prime 362161 := by norm_num
theorem hc1362161 : (K28Cubic.c1 : ZMod 362161) ≠ 0 := by decide
theorem hpExp362161 : ¬ 362161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362177 : Nat.Prime 362177 := by norm_num
theorem hc1362177 : (K28Cubic.c1 : ZMod 362177) ≠ 0 := by decide
theorem hpExp362177 : ¬ 362177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362203 : Nat.Prime 362203 := by norm_num
theorem hc1362203 : (K28Cubic.c1 : ZMod 362203) ≠ 0 := by decide
theorem hpExp362203 : ¬ 362203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362213 : Nat.Prime 362213 := by norm_num
theorem hc1362213 : (K28Cubic.c1 : ZMod 362213) ≠ 0 := by decide
theorem hpExp362213 : ¬ 362213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362221 : Nat.Prime 362221 := by norm_num
theorem hc1362221 : (K28Cubic.c1 : ZMod 362221) ≠ 0 := by decide
theorem hpExp362221 : ¬ 362221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362237 : Nat.Prime 362237 := by norm_num
theorem hc1362237 : (K28Cubic.c1 : ZMod 362237) ≠ 0 := by decide
theorem hpExp362237 : ¬ 362237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362281 : Nat.Prime 362281 := by norm_num
theorem hc1362281 : (K28Cubic.c1 : ZMod 362281) ≠ 0 := by decide
theorem hpExp362281 : ¬ 362281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362291 : Nat.Prime 362291 := by norm_num
theorem hc1362291 : (K28Cubic.c1 : ZMod 362291) ≠ 0 := by decide
theorem hpExp362291 : ¬ 362291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362293 : Nat.Prime 362293 := by norm_num
theorem hc1362293 : (K28Cubic.c1 : ZMod 362293) ≠ 0 := by decide
theorem hpExp362293 : ¬ 362293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362309 : Nat.Prime 362309 := by norm_num
theorem hc1362309 : (K28Cubic.c1 : ZMod 362309) ≠ 0 := by decide
theorem hpExp362309 : ¬ 362309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362333 : Nat.Prime 362333 := by norm_num
theorem hc1362333 : (K28Cubic.c1 : ZMod 362333) ≠ 0 := by decide
theorem hpExp362333 : ¬ 362333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362347 : Nat.Prime 362347 := by norm_num
theorem hc1362347 : (K28Cubic.c1 : ZMod 362347) ≠ 0 := by decide
theorem hpExp362347 : ¬ 362347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362357 : Nat.Prime 362357 := by norm_num
theorem hc1362357 : (K28Cubic.c1 : ZMod 362357) ≠ 0 := by decide
theorem hpExp362357 : ¬ 362357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362363 : Nat.Prime 362363 := by norm_num
theorem hc1362363 : (K28Cubic.c1 : ZMod 362363) ≠ 0 := by decide
theorem hpExp362363 : ¬ 362363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362381 : Nat.Prime 362381 := by norm_num
theorem hc1362381 : (K28Cubic.c1 : ZMod 362381) ≠ 0 := by decide
theorem hpExp362381 : ¬ 362381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362393 : Nat.Prime 362393 := by norm_num
theorem hc1362393 : (K28Cubic.c1 : ZMod 362393) ≠ 0 := by decide
theorem hpExp362393 : ¬ 362393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362429 : Nat.Prime 362429 := by norm_num
theorem hc1362429 : (K28Cubic.c1 : ZMod 362429) ≠ 0 := by decide
theorem hpExp362429 : ¬ 362429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362431 : Nat.Prime 362431 := by norm_num
theorem hc1362431 : (K28Cubic.c1 : ZMod 362431) ≠ 0 := by decide
theorem hpExp362431 : ¬ 362431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362443 : Nat.Prime 362443 := by norm_num
theorem hc1362443 : (K28Cubic.c1 : ZMod 362443) ≠ 0 := by decide
theorem hpExp362443 : ¬ 362443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362449 : Nat.Prime 362449 := by norm_num
theorem hc1362449 : (K28Cubic.c1 : ZMod 362449) ≠ 0 := by decide
theorem hpExp362449 : ¬ 362449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362473 : Nat.Prime 362473 := by norm_num
theorem hc1362473 : (K28Cubic.c1 : ZMod 362473) ≠ 0 := by decide
theorem hpExp362473 : ¬ 362473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362521 : Nat.Prime 362521 := by norm_num
theorem hc1362521 : (K28Cubic.c1 : ZMod 362521) ≠ 0 := by decide
theorem hpExp362521 : ¬ 362521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362581 : Nat.Prime 362581 := by norm_num
theorem hc1362581 : (K28Cubic.c1 : ZMod 362581) ≠ 0 := by decide
theorem hpExp362581 : ¬ 362581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362599 : Nat.Prime 362599 := by norm_num
theorem hc1362599 : (K28Cubic.c1 : ZMod 362599) ≠ 0 := by decide
theorem hpExp362599 : ¬ 362599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362633 : Nat.Prime 362633 := by norm_num
theorem hc1362633 : (K28Cubic.c1 : ZMod 362633) ≠ 0 := by decide
theorem hpExp362633 : ¬ 362633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362657 : Nat.Prime 362657 := by norm_num
theorem hc1362657 : (K28Cubic.c1 : ZMod 362657) ≠ 0 := by decide
theorem hpExp362657 : ¬ 362657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362693 : Nat.Prime 362693 := by norm_num
theorem hc1362693 : (K28Cubic.c1 : ZMod 362693) ≠ 0 := by decide
theorem hpExp362693 : ¬ 362693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362707 : Nat.Prime 362707 := by norm_num
theorem hc1362707 : (K28Cubic.c1 : ZMod 362707) ≠ 0 := by decide
theorem hpExp362707 : ¬ 362707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362723 : Nat.Prime 362723 := by norm_num
theorem hc1362723 : (K28Cubic.c1 : ZMod 362723) ≠ 0 := by decide
theorem hpExp362723 : ¬ 362723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362741 : Nat.Prime 362741 := by norm_num
theorem hc1362741 : (K28Cubic.c1 : ZMod 362741) ≠ 0 := by decide
theorem hpExp362741 : ¬ 362741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362759 : Nat.Prime 362759 := by norm_num
theorem hc1362759 : (K28Cubic.c1 : ZMod 362759) ≠ 0 := by decide
theorem hpExp362759 : ¬ 362759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362801 : Nat.Prime 362801 := by norm_num
theorem hc1362801 : (K28Cubic.c1 : ZMod 362801) ≠ 0 := by decide
theorem hpExp362801 : ¬ 362801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362863 : Nat.Prime 362863 := by norm_num
theorem hc1362863 : (K28Cubic.c1 : ZMod 362863) ≠ 0 := by decide
theorem hpExp362863 : ¬ 362863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362911 : Nat.Prime 362911 := by norm_num
theorem hc1362911 : (K28Cubic.c1 : ZMod 362911) ≠ 0 := by decide
theorem hpExp362911 : ¬ 362911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362927 : Nat.Prime 362927 := by norm_num
theorem hc1362927 : (K28Cubic.c1 : ZMod 362927) ≠ 0 := by decide
theorem hpExp362927 : ¬ 362927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362969 : Nat.Prime 362969 := by norm_num
theorem hc1362969 : (K28Cubic.c1 : ZMod 362969) ≠ 0 := by decide
theorem hpExp362969 : ¬ 362969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp362987 : Nat.Prime 362987 := by norm_num
theorem hc1362987 : (K28Cubic.c1 : ZMod 362987) ≠ 0 := by decide
theorem hpExp362987 : ¬ 362987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 362987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363017 : Nat.Prime 363017 := by norm_num
theorem hc1363017 : (K28Cubic.c1 : ZMod 363017) ≠ 0 := by decide
theorem hpExp363017 : ¬ 363017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363019 : Nat.Prime 363019 := by norm_num
theorem hc1363019 : (K28Cubic.c1 : ZMod 363019) ≠ 0 := by decide
theorem hpExp363019 : ¬ 363019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363043 : Nat.Prime 363043 := by norm_num
theorem hc1363043 : (K28Cubic.c1 : ZMod 363043) ≠ 0 := by decide
theorem hpExp363043 : ¬ 363043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363047 : Nat.Prime 363047 := by norm_num
theorem hc1363047 : (K28Cubic.c1 : ZMod 363047) ≠ 0 := by decide
theorem hpExp363047 : ¬ 363047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363059 : Nat.Prime 363059 := by norm_num
theorem hc1363059 : (K28Cubic.c1 : ZMod 363059) ≠ 0 := by decide
theorem hpExp363059 : ¬ 363059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363061 : Nat.Prime 363061 := by norm_num
theorem hc1363061 : (K28Cubic.c1 : ZMod 363061) ≠ 0 := by decide
theorem hpExp363061 : ¬ 363061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363119 : Nat.Prime 363119 := by norm_num
theorem hc1363119 : (K28Cubic.c1 : ZMod 363119) ≠ 0 := by decide
theorem hpExp363119 : ¬ 363119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363151 : Nat.Prime 363151 := by norm_num
theorem hc1363151 : (K28Cubic.c1 : ZMod 363151) ≠ 0 := by decide
theorem hpExp363151 : ¬ 363151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363161 : Nat.Prime 363161 := by norm_num
theorem hc1363161 : (K28Cubic.c1 : ZMod 363161) ≠ 0 := by decide
theorem hpExp363161 : ¬ 363161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363173 : Nat.Prime 363173 := by norm_num
theorem hc1363173 : (K28Cubic.c1 : ZMod 363173) ≠ 0 := by decide
theorem hpExp363173 : ¬ 363173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363179 : Nat.Prime 363179 := by norm_num
theorem hc1363179 : (K28Cubic.c1 : ZMod 363179) ≠ 0 := by decide
theorem hpExp363179 : ¬ 363179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363199 : Nat.Prime 363199 := by norm_num
theorem hc1363199 : (K28Cubic.c1 : ZMod 363199) ≠ 0 := by decide
theorem hpExp363199 : ¬ 363199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363211 : Nat.Prime 363211 := by norm_num
theorem hc1363211 : (K28Cubic.c1 : ZMod 363211) ≠ 0 := by decide
theorem hpExp363211 : ¬ 363211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363217 : Nat.Prime 363217 := by norm_num
theorem hc1363217 : (K28Cubic.c1 : ZMod 363217) ≠ 0 := by decide
theorem hpExp363217 : ¬ 363217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363257 : Nat.Prime 363257 := by norm_num
theorem hc1363257 : (K28Cubic.c1 : ZMod 363257) ≠ 0 := by decide
theorem hpExp363257 : ¬ 363257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363269 : Nat.Prime 363269 := by norm_num
theorem hc1363269 : (K28Cubic.c1 : ZMod 363269) ≠ 0 := by decide
theorem hpExp363269 : ¬ 363269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363313 : Nat.Prime 363313 := by norm_num
theorem hc1363313 : (K28Cubic.c1 : ZMod 363313) ≠ 0 := by decide
theorem hpExp363313 : ¬ 363313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363329 : Nat.Prime 363329 := by norm_num
theorem hc1363329 : (K28Cubic.c1 : ZMod 363329) ≠ 0 := by decide
theorem hpExp363329 : ¬ 363329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363343 : Nat.Prime 363343 := by norm_num
theorem hc1363343 : (K28Cubic.c1 : ZMod 363343) ≠ 0 := by decide
theorem hpExp363343 : ¬ 363343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363359 : Nat.Prime 363359 := by norm_num
theorem hc1363359 : (K28Cubic.c1 : ZMod 363359) ≠ 0 := by decide
theorem hpExp363359 : ¬ 363359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363361 : Nat.Prime 363361 := by norm_num
theorem hc1363361 : (K28Cubic.c1 : ZMod 363361) ≠ 0 := by decide
theorem hpExp363361 : ¬ 363361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363367 : Nat.Prime 363367 := by norm_num
theorem hc1363367 : (K28Cubic.c1 : ZMod 363367) ≠ 0 := by decide
theorem hpExp363367 : ¬ 363367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363371 : Nat.Prime 363371 := by norm_num
theorem hc1363371 : (K28Cubic.c1 : ZMod 363371) ≠ 0 := by decide
theorem hpExp363371 : ¬ 363371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363401 : Nat.Prime 363401 := by norm_num
theorem hc1363401 : (K28Cubic.c1 : ZMod 363401) ≠ 0 := by decide
theorem hpExp363401 : ¬ 363401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363439 : Nat.Prime 363439 := by norm_num
theorem hc1363439 : (K28Cubic.c1 : ZMod 363439) ≠ 0 := by decide
theorem hpExp363439 : ¬ 363439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363463 : Nat.Prime 363463 := by norm_num
theorem hc1363463 : (K28Cubic.c1 : ZMod 363463) ≠ 0 := by decide
theorem hpExp363463 : ¬ 363463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363491 : Nat.Prime 363491 := by norm_num
theorem hc1363491 : (K28Cubic.c1 : ZMod 363491) ≠ 0 := by decide
theorem hpExp363491 : ¬ 363491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363497 : Nat.Prime 363497 := by norm_num
theorem hc1363497 : (K28Cubic.c1 : ZMod 363497) ≠ 0 := by decide
theorem hpExp363497 : ¬ 363497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363523 : Nat.Prime 363523 := by norm_num
theorem hc1363523 : (K28Cubic.c1 : ZMod 363523) ≠ 0 := by decide
theorem hpExp363523 : ¬ 363523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363529 : Nat.Prime 363529 := by norm_num
theorem hc1363529 : (K28Cubic.c1 : ZMod 363529) ≠ 0 := by decide
theorem hpExp363529 : ¬ 363529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363533 : Nat.Prime 363533 := by norm_num
theorem hc1363533 : (K28Cubic.c1 : ZMod 363533) ≠ 0 := by decide
theorem hpExp363533 : ¬ 363533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363541 : Nat.Prime 363541 := by norm_num
theorem hc1363541 : (K28Cubic.c1 : ZMod 363541) ≠ 0 := by decide
theorem hpExp363541 : ¬ 363541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block30720

/-- Raw-root certificates 30720 through 30975; original columns are stored explicitly. -/
def cert30720 : Fin 256 → RootCert := ![
  { original := ⟨30737, by norm_num⟩, p := 360169, hp := Block30720.hp360169, r := 63420, t := 226767, hrt := by decide, hc1 := Block30720.hc1360169, hpExp := Block30720.hpExp360169, ht := by decide },
  { original := ⟨30738, by norm_num⟩, p := 360169, hp := Block30720.hp360169, r := 169310, t := 352463, hrt := by decide, hc1 := Block30720.hc1360169, hpExp := Block30720.hpExp360169, ht := by decide },
  { original := ⟨30739, by norm_num⟩, p := 360169, hp := Block30720.hp360169, r := 351903, t := 141108, hrt := by decide, hc1 := Block30720.hc1360169, hpExp := Block30720.hpExp360169, ht := by decide },
  { original := ⟨30740, by norm_num⟩, p := 360187, hp := Block30720.hp360187, r := 72369, t := 193321, hrt := by decide, hc1 := Block30720.hc1360187, hpExp := Block30720.hpExp360187, ht := by decide },
  { original := ⟨30741, by norm_num⟩, p := 360197, hp := Block30720.hp360197, r := 153188, t := 201261, hrt := by decide, hc1 := Block30720.hc1360197, hpExp := Block30720.hpExp360197, ht := by decide },
  { original := ⟨30742, by norm_num⟩, p := 360257, hp := Block30720.hp360257, r := 40128, t := 86898, hrt := by decide, hc1 := Block30720.hc1360257, hpExp := Block30720.hpExp360257, ht := by decide },
  { original := ⟨30743, by norm_num⟩, p := 360271, hp := Block30720.hp360271, r := 344373, t := 343613, hrt := by decide, hc1 := Block30720.hc1360271, hpExp := Block30720.hpExp360271, ht := by decide },
  { original := ⟨30744, by norm_num⟩, p := 360287, hp := Block30720.hp360287, r := 212130, t := 109865, hrt := by decide, hc1 := Block30720.hc1360287, hpExp := Block30720.hpExp360287, ht := by decide },
  { original := ⟨30745, by norm_num⟩, p := 360287, hp := Block30720.hp360287, r := 339314, t := 158863, hrt := by decide, hc1 := Block30720.hc1360287, hpExp := Block30720.hpExp360287, ht := by decide },
  { original := ⟨30746, by norm_num⟩, p := 360287, hp := Block30720.hp360287, r := 358279, t := 91559, hrt := by decide, hc1 := Block30720.hc1360287, hpExp := Block30720.hpExp360287, ht := by decide },
  { original := ⟨30747, by norm_num⟩, p := 360289, hp := Block30720.hp360289, r := 247437, t := 348843, hrt := by decide, hc1 := Block30720.hc1360289, hpExp := Block30720.hpExp360289, ht := by decide },
  { original := ⟨30748, by norm_num⟩, p := 360307, hp := Block30720.hp360307, r := 59030, t := 11135, hrt := by decide, hc1 := Block30720.hc1360307, hpExp := Block30720.hpExp360307, ht := by decide },
  { original := ⟨30749, by norm_num⟩, p := 360317, hp := Block30720.hp360317, r := 297173, t := 47773, hrt := by decide, hc1 := Block30720.hc1360317, hpExp := Block30720.hpExp360317, ht := by decide },
  { original := ⟨30750, by norm_num⟩, p := 360323, hp := Block30720.hp360323, r := 84226, t := 358955, hrt := by decide, hc1 := Block30720.hc1360323, hpExp := Block30720.hpExp360323, ht := by decide },
  { original := ⟨30751, by norm_num⟩, p := 360407, hp := Block30720.hp360407, r := 79128, t := 48022, hrt := by decide, hc1 := Block30720.hc1360407, hpExp := Block30720.hpExp360407, ht := by decide },
  { original := ⟨30752, by norm_num⟩, p := 360439, hp := Block30720.hp360439, r := 18750, t := 67880, hrt := by decide, hc1 := Block30720.hc1360439, hpExp := Block30720.hpExp360439, ht := by decide },
  { original := ⟨30753, by norm_num⟩, p := 360457, hp := Block30720.hp360457, r := 239632, t := 54896, hrt := by decide, hc1 := Block30720.hc1360457, hpExp := Block30720.hpExp360457, ht := by decide },
  { original := ⟨30754, by norm_num⟩, p := 360497, hp := Block30720.hp360497, r := 160029, t := 2191, hrt := by decide, hc1 := Block30720.hc1360497, hpExp := Block30720.hpExp360497, ht := by decide },
  { original := ⟨30755, by norm_num⟩, p := 360497, hp := Block30720.hp360497, r := 198206, t := 222344, hrt := by decide, hc1 := Block30720.hc1360497, hpExp := Block30720.hpExp360497, ht := by decide },
  { original := ⟨30756, by norm_num⟩, p := 360497, hp := Block30720.hp360497, r := 207900, t := 135962, hrt := by decide, hc1 := Block30720.hc1360497, hpExp := Block30720.hpExp360497, ht := by decide },
  { original := ⟨30757, by norm_num⟩, p := 360509, hp := Block30720.hp360509, r := 167591, t := 209674, hrt := by decide, hc1 := Block30720.hc1360509, hpExp := Block30720.hpExp360509, ht := by decide },
  { original := ⟨30758, by norm_num⟩, p := 360511, hp := Block30720.hp360511, r := 47291, t := 351064, hrt := by decide, hc1 := Block30720.hc1360511, hpExp := Block30720.hpExp360511, ht := by decide },
  { original := ⟨30759, by norm_num⟩, p := 360511, hp := Block30720.hp360511, r := 292549, t := 198097, hrt := by decide, hc1 := Block30720.hc1360511, hpExp := Block30720.hpExp360511, ht := by decide },
  { original := ⟨30760, by norm_num⟩, p := 360511, hp := Block30720.hp360511, r := 333153, t := 171861, hrt := by decide, hc1 := Block30720.hc1360511, hpExp := Block30720.hpExp360511, ht := by decide },
  { original := ⟨30761, by norm_num⟩, p := 360541, hp := Block30720.hp360541, r := 355476, t := 98011, hrt := by decide, hc1 := Block30720.hc1360541, hpExp := Block30720.hpExp360541, ht := by decide },
  { original := ⟨30762, by norm_num⟩, p := 360551, hp := Block30720.hp360551, r := 270293, t := 114760, hrt := by decide, hc1 := Block30720.hc1360551, hpExp := Block30720.hpExp360551, ht := by decide },
  { original := ⟨30763, by norm_num⟩, p := 360611, hp := Block30720.hp360611, r := 115333, t := 60600, hrt := by decide, hc1 := Block30720.hc1360611, hpExp := Block30720.hpExp360611, ht := by decide },
  { original := ⟨30764, by norm_num⟩, p := 360637, hp := Block30720.hp360637, r := 291238, t := 340877, hrt := by decide, hc1 := Block30720.hc1360637, hpExp := Block30720.hpExp360637, ht := by decide },
  { original := ⟨30765, by norm_num⟩, p := 360649, hp := Block30720.hp360649, r := 98287, t := 36678, hrt := by decide, hc1 := Block30720.hc1360649, hpExp := Block30720.hpExp360649, ht := by decide },
  { original := ⟨30766, by norm_num⟩, p := 360749, hp := Block30720.hp360749, r := 117193, t := 99038, hrt := by decide, hc1 := Block30720.hc1360749, hpExp := Block30720.hpExp360749, ht := by decide },
  { original := ⟨30767, by norm_num⟩, p := 360749, hp := Block30720.hp360749, r := 182494, t := 107723, hrt := by decide, hc1 := Block30720.hc1360749, hpExp := Block30720.hpExp360749, ht := by decide },
  { original := ⟨30768, by norm_num⟩, p := 360749, hp := Block30720.hp360749, r := 333467, t := 153988, hrt := by decide, hc1 := Block30720.hc1360749, hpExp := Block30720.hpExp360749, ht := by decide },
  { original := ⟨30769, by norm_num⟩, p := 360769, hp := Block30720.hp360769, r := 56739, t := 330117, hrt := by decide, hc1 := Block30720.hc1360769, hpExp := Block30720.hpExp360769, ht := by decide },
  { original := ⟨30770, by norm_num⟩, p := 360769, hp := Block30720.hp360769, r := 199767, t := 357655, hrt := by decide, hc1 := Block30720.hc1360769, hpExp := Block30720.hpExp360769, ht := by decide },
  { original := ⟨30771, by norm_num⟩, p := 360769, hp := Block30720.hp360769, r := 288108, t := 33766, hrt := by decide, hc1 := Block30720.hc1360769, hpExp := Block30720.hpExp360769, ht := by decide },
  { original := ⟨30772, by norm_num⟩, p := 360779, hp := Block30720.hp360779, r := 179863, t := 287374, hrt := by decide, hc1 := Block30720.hc1360779, hpExp := Block30720.hpExp360779, ht := by decide },
  { original := ⟨30773, by norm_num⟩, p := 360781, hp := Block30720.hp360781, r := 102808, t := 164108, hrt := by decide, hc1 := Block30720.hc1360781, hpExp := Block30720.hpExp360781, ht := by decide },
  { original := ⟨30774, by norm_num⟩, p := 360823, hp := Block30720.hp360823, r := 253741, t := 88742, hrt := by decide, hc1 := Block30720.hc1360823, hpExp := Block30720.hpExp360823, ht := by decide },
  { original := ⟨30775, by norm_num⟩, p := 360851, hp := Block30720.hp360851, r := 207493, t := 283506, hrt := by decide, hc1 := Block30720.hc1360851, hpExp := Block30720.hpExp360851, ht := by decide },
  { original := ⟨30776, by norm_num⟩, p := 360863, hp := Block30720.hp360863, r := 77720, t := 88301, hrt := by decide, hc1 := Block30720.hc1360863, hpExp := Block30720.hpExp360863, ht := by decide },
  { original := ⟨30777, by norm_num⟩, p := 360869, hp := Block30720.hp360869, r := 204277, t := 104662, hrt := by decide, hc1 := Block30720.hc1360869, hpExp := Block30720.hpExp360869, ht := by decide },
  { original := ⟨30778, by norm_num⟩, p := 360869, hp := Block30720.hp360869, r := 213767, t := 344806, hrt := by decide, hc1 := Block30720.hc1360869, hpExp := Block30720.hpExp360869, ht := by decide },
  { original := ⟨30779, by norm_num⟩, p := 360869, hp := Block30720.hp360869, r := 352084, t := 272270, hrt := by decide, hc1 := Block30720.hc1360869, hpExp := Block30720.hpExp360869, ht := by decide },
  { original := ⟨30780, by norm_num⟩, p := 360901, hp := Block30720.hp360901, r := 314873, t := 104512, hrt := by decide, hc1 := Block30720.hc1360901, hpExp := Block30720.hpExp360901, ht := by decide },
  { original := ⟨30781, by norm_num⟩, p := 360907, hp := Block30720.hp360907, r := 41796, t := 163121, hrt := by decide, hc1 := Block30720.hc1360907, hpExp := Block30720.hpExp360907, ht := by decide },
  { original := ⟨30782, by norm_num⟩, p := 360947, hp := Block30720.hp360947, r := 309425, t := 77912, hrt := by decide, hc1 := Block30720.hc1360947, hpExp := Block30720.hpExp360947, ht := by decide },
  { original := ⟨30783, by norm_num⟩, p := 360953, hp := Block30720.hp360953, r := 271250, t := 326167, hrt := by decide, hc1 := Block30720.hc1360953, hpExp := Block30720.hpExp360953, ht := by decide },
  { original := ⟨30784, by norm_num⟩, p := 360973, hp := Block30720.hp360973, r := 133015, t := 312365, hrt := by decide, hc1 := Block30720.hc1360973, hpExp := Block30720.hpExp360973, ht := by decide },
  { original := ⟨30785, by norm_num⟩, p := 360973, hp := Block30720.hp360973, r := 261542, t := 177195, hrt := by decide, hc1 := Block30720.hc1360973, hpExp := Block30720.hpExp360973, ht := by decide },
  { original := ⟨30786, by norm_num⟩, p := 360973, hp := Block30720.hp360973, r := 297241, t := 232386, hrt := by decide, hc1 := Block30720.hc1360973, hpExp := Block30720.hpExp360973, ht := by decide },
  { original := ⟨30787, by norm_num⟩, p := 360977, hp := Block30720.hp360977, r := 166962, t := 49682, hrt := by decide, hc1 := Block30720.hc1360977, hpExp := Block30720.hpExp360977, ht := by decide },
  { original := ⟨30788, by norm_num⟩, p := 360979, hp := Block30720.hp360979, r := 49038, t := 151711, hrt := by decide, hc1 := Block30720.hc1360979, hpExp := Block30720.hpExp360979, ht := by decide },
  { original := ⟨30789, by norm_num⟩, p := 360989, hp := Block30720.hp360989, r := 109250, t := 308071, hrt := by decide, hc1 := Block30720.hc1360989, hpExp := Block30720.hpExp360989, ht := by decide },
  { original := ⟨30790, by norm_num⟩, p := 361001, hp := Block30720.hp361001, r := 24270, t := 190928, hrt := by decide, hc1 := Block30720.hc1361001, hpExp := Block30720.hpExp361001, ht := by decide },
  { original := ⟨30791, by norm_num⟩, p := 361001, hp := Block30720.hp361001, r := 87080, t := 182887, hrt := by decide, hc1 := Block30720.hc1361001, hpExp := Block30720.hpExp361001, ht := by decide },
  { original := ⟨30792, by norm_num⟩, p := 361001, hp := Block30720.hp361001, r := 120873, t := 348187, hrt := by decide, hc1 := Block30720.hc1361001, hpExp := Block30720.hpExp361001, ht := by decide },
  { original := ⟨30793, by norm_num⟩, p := 361003, hp := Block30720.hp361003, r := 347988, t := 271026, hrt := by decide, hc1 := Block30720.hc1361003, hpExp := Block30720.hpExp361003, ht := by decide },
  { original := ⟨30794, by norm_num⟩, p := 361033, hp := Block30720.hp361033, r := 243135, t := 227947, hrt := by decide, hc1 := Block30720.hc1361033, hpExp := Block30720.hpExp361033, ht := by decide },
  { original := ⟨30795, by norm_num⟩, p := 361033, hp := Block30720.hp361033, r := 251665, t := 78620, hrt := by decide, hc1 := Block30720.hc1361033, hpExp := Block30720.hpExp361033, ht := by decide },
  { original := ⟨30796, by norm_num⟩, p := 361033, hp := Block30720.hp361033, r := 349111, t := 54466, hrt := by decide, hc1 := Block30720.hc1361033, hpExp := Block30720.hpExp361033, ht := by decide },
  { original := ⟨30797, by norm_num⟩, p := 361091, hp := Block30720.hp361091, r := 28462, t := 54677, hrt := by decide, hc1 := Block30720.hc1361091, hpExp := Block30720.hpExp361091, ht := by decide },
  { original := ⟨30798, by norm_num⟩, p := 361111, hp := Block30720.hp361111, r := 39032, t := 146356, hrt := by decide, hc1 := Block30720.hc1361111, hpExp := Block30720.hpExp361111, ht := by decide },
  { original := ⟨30799, by norm_num⟩, p := 361111, hp := Block30720.hp361111, r := 106439, t := 166577, hrt := by decide, hc1 := Block30720.hc1361111, hpExp := Block30720.hpExp361111, ht := by decide },
  { original := ⟨30800, by norm_num⟩, p := 361111, hp := Block30720.hp361111, r := 202623, t := 48178, hrt := by decide, hc1 := Block30720.hc1361111, hpExp := Block30720.hpExp361111, ht := by decide },
  { original := ⟨30801, by norm_num⟩, p := 361159, hp := Block30720.hp361159, r := 344501, t := 276199, hrt := by decide, hc1 := Block30720.hc1361159, hpExp := Block30720.hpExp361159, ht := by decide },
  { original := ⟨30802, by norm_num⟩, p := 361183, hp := Block30720.hp361183, r := 114540, t := 331444, hrt := by decide, hc1 := Block30720.hc1361183, hpExp := Block30720.hpExp361183, ht := by decide },
  { original := ⟨30803, by norm_num⟩, p := 361211, hp := Block30720.hp361211, r := 266477, t := 263339, hrt := by decide, hc1 := Block30720.hc1361211, hpExp := Block30720.hpExp361211, ht := by decide },
  { original := ⟨30804, by norm_num⟩, p := 361217, hp := Block30720.hp361217, r := 14850, t := 118593, hrt := by decide, hc1 := Block30720.hc1361217, hpExp := Block30720.hpExp361217, ht := by decide },
  { original := ⟨30805, by norm_num⟩, p := 361219, hp := Block30720.hp361219, r := 181637, t := 174647, hrt := by decide, hc1 := Block30720.hc1361219, hpExp := Block30720.hpExp361219, ht := by decide },
  { original := ⟨30806, by norm_num⟩, p := 361223, hp := Block30720.hp361223, r := 10086, t := 329279, hrt := by decide, hc1 := Block30720.hc1361223, hpExp := Block30720.hpExp361223, ht := by decide },
  { original := ⟨30807, by norm_num⟩, p := 361223, hp := Block30720.hp361223, r := 272363, t := 65953, hrt := by decide, hc1 := Block30720.hc1361223, hpExp := Block30720.hpExp361223, ht := by decide },
  { original := ⟨30808, by norm_num⟩, p := 361223, hp := Block30720.hp361223, r := 346239, t := 327214, hrt := by decide, hc1 := Block30720.hc1361223, hpExp := Block30720.hpExp361223, ht := by decide },
  { original := ⟨30809, by norm_num⟩, p := 361237, hp := Block30720.hp361237, r := 357736, t := 312066, hrt := by decide, hc1 := Block30720.hc1361237, hpExp := Block30720.hpExp361237, ht := by decide },
  { original := ⟨30810, by norm_num⟩, p := 361241, hp := Block30720.hp361241, r := 1238, t := 115166, hrt := by decide, hc1 := Block30720.hc1361241, hpExp := Block30720.hpExp361241, ht := by decide },
  { original := ⟨30811, by norm_num⟩, p := 361241, hp := Block30720.hp361241, r := 102955, t := 276571, hrt := by decide, hc1 := Block30720.hc1361241, hpExp := Block30720.hpExp361241, ht := by decide },
  { original := ⟨30812, by norm_num⟩, p := 361241, hp := Block30720.hp361241, r := 352271, t := 330745, hrt := by decide, hc1 := Block30720.hc1361241, hpExp := Block30720.hpExp361241, ht := by decide },
  { original := ⟨30813, by norm_num⟩, p := 361271, hp := Block30720.hp361271, r := 252084, t := 161278, hrt := by decide, hc1 := Block30720.hc1361271, hpExp := Block30720.hpExp361271, ht := by decide },
  { original := ⟨30814, by norm_num⟩, p := 361271, hp := Block30720.hp361271, r := 257557, t := 198234, hrt := by decide, hc1 := Block30720.hc1361271, hpExp := Block30720.hpExp361271, ht := by decide },
  { original := ⟨30815, by norm_num⟩, p := 361271, hp := Block30720.hp361271, r := 296235, t := 1759, hrt := by decide, hc1 := Block30720.hc1361271, hpExp := Block30720.hpExp361271, ht := by decide },
  { original := ⟨30816, by norm_num⟩, p := 361279, hp := Block30720.hp361279, r := 94035, t := 75819, hrt := by decide, hc1 := Block30720.hc1361279, hpExp := Block30720.hpExp361279, ht := by decide },
  { original := ⟨30817, by norm_num⟩, p := 361321, hp := Block30720.hp361321, r := 60683, t := 222011, hrt := by decide, hc1 := Block30720.hc1361321, hpExp := Block30720.hpExp361321, ht := by decide },
  { original := ⟨30818, by norm_num⟩, p := 361321, hp := Block30720.hp361321, r := 150432, t := 116864, hrt := by decide, hc1 := Block30720.hc1361321, hpExp := Block30720.hpExp361321, ht := by decide },
  { original := ⟨30819, by norm_num⟩, p := 361321, hp := Block30720.hp361321, r := 233975, t := 22446, hrt := by decide, hc1 := Block30720.hc1361321, hpExp := Block30720.hpExp361321, ht := by decide },
  { original := ⟨30820, by norm_num⟩, p := 361337, hp := Block30720.hp361337, r := 61567, t := 3505, hrt := by decide, hc1 := Block30720.hc1361337, hpExp := Block30720.hpExp361337, ht := by decide },
  { original := ⟨30821, by norm_num⟩, p := 361351, hp := Block30720.hp361351, r := 252934, t := 338021, hrt := by decide, hc1 := Block30720.hc1361351, hpExp := Block30720.hpExp361351, ht := by decide },
  { original := ⟨30822, by norm_num⟩, p := 361357, hp := Block30720.hp361357, r := 145490, t := 145048, hrt := by decide, hc1 := Block30720.hc1361357, hpExp := Block30720.hpExp361357, ht := by decide },
  { original := ⟨30823, by norm_num⟩, p := 361363, hp := Block30720.hp361363, r := 41478, t := 110060, hrt := by decide, hc1 := Block30720.hc1361363, hpExp := Block30720.hpExp361363, ht := by decide },
  { original := ⟨30824, by norm_num⟩, p := 361373, hp := Block30720.hp361373, r := 101814, t := 106542, hrt := by decide, hc1 := Block30720.hc1361373, hpExp := Block30720.hpExp361373, ht := by decide },
  { original := ⟨30825, by norm_num⟩, p := 361373, hp := Block30720.hp361373, r := 156852, t := 136633, hrt := by decide, hc1 := Block30720.hc1361373, hpExp := Block30720.hpExp361373, ht := by decide },
  { original := ⟨30826, by norm_num⟩, p := 361373, hp := Block30720.hp361373, r := 166307, t := 118198, hrt := by decide, hc1 := Block30720.hc1361373, hpExp := Block30720.hpExp361373, ht := by decide },
  { original := ⟨30827, by norm_num⟩, p := 361411, hp := Block30720.hp361411, r := 21293, t := 93241, hrt := by decide, hc1 := Block30720.hc1361411, hpExp := Block30720.hpExp361411, ht := by decide },
  { original := ⟨30828, by norm_num⟩, p := 361411, hp := Block30720.hp361411, r := 281422, t := 119704, hrt := by decide, hc1 := Block30720.hc1361411, hpExp := Block30720.hpExp361411, ht := by decide },
  { original := ⟨30829, by norm_num⟩, p := 361411, hp := Block30720.hp361411, r := 345334, t := 148466, hrt := by decide, hc1 := Block30720.hc1361411, hpExp := Block30720.hpExp361411, ht := by decide },
  { original := ⟨30830, by norm_num⟩, p := 361421, hp := Block30720.hp361421, r := 93312, t := 127867, hrt := by decide, hc1 := Block30720.hc1361421, hpExp := Block30720.hpExp361421, ht := by decide },
  { original := ⟨30831, by norm_num⟩, p := 361433, hp := Block30720.hp361433, r := 200323, t := 106119, hrt := by decide, hc1 := Block30720.hc1361433, hpExp := Block30720.hpExp361433, ht := by decide },
  { original := ⟨30832, by norm_num⟩, p := 361441, hp := Block30720.hp361441, r := 282744, t := 226508, hrt := by decide, hc1 := Block30720.hc1361441, hpExp := Block30720.hpExp361441, ht := by decide },
  { original := ⟨30833, by norm_num⟩, p := 361447, hp := Block30720.hp361447, r := 77314, t := 86200, hrt := by decide, hc1 := Block30720.hc1361447, hpExp := Block30720.hpExp361447, ht := by decide },
  { original := ⟨30834, by norm_num⟩, p := 361447, hp := Block30720.hp361447, r := 283979, t := 243036, hrt := by decide, hc1 := Block30720.hc1361447, hpExp := Block30720.hpExp361447, ht := by decide },
  { original := ⟨30835, by norm_num⟩, p := 361447, hp := Block30720.hp361447, r := 291638, t := 32211, hrt := by decide, hc1 := Block30720.hc1361447, hpExp := Block30720.hpExp361447, ht := by decide },
  { original := ⟨30836, by norm_num⟩, p := 361451, hp := Block30720.hp361451, r := 245670, t := 551, hrt := by decide, hc1 := Block30720.hc1361451, hpExp := Block30720.hpExp361451, ht := by decide },
  { original := ⟨30837, by norm_num⟩, p := 361463, hp := Block30720.hp361463, r := 248314, t := 32194, hrt := by decide, hc1 := Block30720.hc1361463, hpExp := Block30720.hpExp361463, ht := by decide },
  { original := ⟨30838, by norm_num⟩, p := 361469, hp := Block30720.hp361469, r := 181049, t := 221709, hrt := by decide, hc1 := Block30720.hc1361469, hpExp := Block30720.hpExp361469, ht := by decide },
  { original := ⟨30839, by norm_num⟩, p := 361511, hp := Block30720.hp361511, r := 126441, t := 306727, hrt := by decide, hc1 := Block30720.hc1361511, hpExp := Block30720.hpExp361511, ht := by decide },
  { original := ⟨30840, by norm_num⟩, p := 361523, hp := Block30720.hp361523, r := 35422, t := 203025, hrt := by decide, hc1 := Block30720.hc1361523, hpExp := Block30720.hpExp361523, ht := by decide },
  { original := ⟨30841, by norm_num⟩, p := 361523, hp := Block30720.hp361523, r := 283831, t := 91895, hrt := by decide, hc1 := Block30720.hc1361523, hpExp := Block30720.hpExp361523, ht := by decide },
  { original := ⟨30842, by norm_num⟩, p := 361523, hp := Block30720.hp361523, r := 295258, t := 66603, hrt := by decide, hc1 := Block30720.hc1361523, hpExp := Block30720.hpExp361523, ht := by decide },
  { original := ⟨30843, by norm_num⟩, p := 361531, hp := Block30720.hp361531, r := 220665, t := 124143, hrt := by decide, hc1 := Block30720.hc1361531, hpExp := Block30720.hpExp361531, ht := by decide },
  { original := ⟨30844, by norm_num⟩, p := 361577, hp := Block30720.hp361577, r := 175248, t := 127724, hrt := by decide, hc1 := Block30720.hc1361577, hpExp := Block30720.hpExp361577, ht := by decide },
  { original := ⟨30845, by norm_num⟩, p := 361637, hp := Block30720.hp361637, r := 124383, t := 287561, hrt := by decide, hc1 := Block30720.hc1361637, hpExp := Block30720.hpExp361637, ht := by decide },
  { original := ⟨30846, by norm_num⟩, p := 361643, hp := Block30720.hp361643, r := 256922, t := 88040, hrt := by decide, hc1 := Block30720.hc1361643, hpExp := Block30720.hpExp361643, ht := by decide },
  { original := ⟨30847, by norm_num⟩, p := 361649, hp := Block30720.hp361649, r := 330092, t := 184734, hrt := by decide, hc1 := Block30720.hc1361649, hpExp := Block30720.hpExp361649, ht := by decide },
  { original := ⟨30848, by norm_num⟩, p := 361663, hp := Block30720.hp361663, r := 39950, t := 339332, hrt := by decide, hc1 := Block30720.hc1361663, hpExp := Block30720.hpExp361663, ht := by decide },
  { original := ⟨30849, by norm_num⟩, p := 361679, hp := Block30720.hp361679, r := 24747, t := 45868, hrt := by decide, hc1 := Block30720.hc1361679, hpExp := Block30720.hpExp361679, ht := by decide },
  { original := ⟨30850, by norm_num⟩, p := 361679, hp := Block30720.hp361679, r := 84560, t := 95173, hrt := by decide, hc1 := Block30720.hc1361679, hpExp := Block30720.hpExp361679, ht := by decide },
  { original := ⟨30851, by norm_num⟩, p := 361679, hp := Block30720.hp361679, r := 231006, t := 220638, hrt := by decide, hc1 := Block30720.hc1361679, hpExp := Block30720.hpExp361679, ht := by decide },
  { original := ⟨30852, by norm_num⟩, p := 361687, hp := Block30720.hp361687, r := 201770, t := 265945, hrt := by decide, hc1 := Block30720.hc1361687, hpExp := Block30720.hpExp361687, ht := by decide },
  { original := ⟨30853, by norm_num⟩, p := 361723, hp := Block30720.hp361723, r := 322273, t := 111094, hrt := by decide, hc1 := Block30720.hc1361723, hpExp := Block30720.hpExp361723, ht := by decide },
  { original := ⟨30854, by norm_num⟩, p := 361727, hp := Block30720.hp361727, r := 106916, t := 322811, hrt := by decide, hc1 := Block30720.hc1361727, hpExp := Block30720.hpExp361727, ht := by decide },
  { original := ⟨30855, by norm_num⟩, p := 361763, hp := Block30720.hp361763, r := 136899, t := 217093, hrt := by decide, hc1 := Block30720.hc1361763, hpExp := Block30720.hpExp361763, ht := by decide },
  { original := ⟨30856, by norm_num⟩, p := 361789, hp := Block30720.hp361789, r := 63214, t := 165748, hrt := by decide, hc1 := Block30720.hc1361789, hpExp := Block30720.hpExp361789, ht := by decide },
  { original := ⟨30857, by norm_num⟩, p := 361793, hp := Block30720.hp361793, r := 101089, t := 19829, hrt := by decide, hc1 := Block30720.hc1361793, hpExp := Block30720.hpExp361793, ht := by decide },
  { original := ⟨30858, by norm_num⟩, p := 361793, hp := Block30720.hp361793, r := 278920, t := 155930, hrt := by decide, hc1 := Block30720.hc1361793, hpExp := Block30720.hpExp361793, ht := by decide },
  { original := ⟨30859, by norm_num⟩, p := 361793, hp := Block30720.hp361793, r := 360417, t := 186034, hrt := by decide, hc1 := Block30720.hc1361793, hpExp := Block30720.hpExp361793, ht := by decide },
  { original := ⟨30860, by norm_num⟩, p := 361807, hp := Block30720.hp361807, r := 136823, t := 159508, hrt := by decide, hc1 := Block30720.hc1361807, hpExp := Block30720.hpExp361807, ht := by decide },
  { original := ⟨30861, by norm_num⟩, p := 361843, hp := Block30720.hp361843, r := 85163, t := 353489, hrt := by decide, hc1 := Block30720.hc1361843, hpExp := Block30720.hpExp361843, ht := by decide },
  { original := ⟨30862, by norm_num⟩, p := 361843, hp := Block30720.hp361843, r := 300962, t := 64191, hrt := by decide, hc1 := Block30720.hc1361843, hpExp := Block30720.hpExp361843, ht := by decide },
  { original := ⟨30863, by norm_num⟩, p := 361843, hp := Block30720.hp361843, r := 318772, t := 306006, hrt := by decide, hc1 := Block30720.hc1361843, hpExp := Block30720.hpExp361843, ht := by decide },
  { original := ⟨30864, by norm_num⟩, p := 361871, hp := Block30720.hp361871, r := 282681, t := 341324, hrt := by decide, hc1 := Block30720.hc1361871, hpExp := Block30720.hpExp361871, ht := by decide },
  { original := ⟨30865, by norm_num⟩, p := 361873, hp := Block30720.hp361873, r := 184388, t := 175840, hrt := by decide, hc1 := Block30720.hc1361873, hpExp := Block30720.hpExp361873, ht := by decide },
  { original := ⟨30866, by norm_num⟩, p := 361901, hp := Block30720.hp361901, r := 163723, t := 249353, hrt := by decide, hc1 := Block30720.hc1361901, hpExp := Block30720.hpExp361901, ht := by decide },
  { original := ⟨30867, by norm_num⟩, p := 361901, hp := Block30720.hp361901, r := 248655, t := 300071, hrt := by decide, hc1 := Block30720.hc1361901, hpExp := Block30720.hpExp361901, ht := by decide },
  { original := ⟨30868, by norm_num⟩, p := 361901, hp := Block30720.hp361901, r := 329144, t := 174378, hrt := by decide, hc1 := Block30720.hc1361901, hpExp := Block30720.hpExp361901, ht := by decide },
  { original := ⟨30869, by norm_num⟩, p := 361903, hp := Block30720.hp361903, r := 101238, t := 249063, hrt := by decide, hc1 := Block30720.hc1361903, hpExp := Block30720.hpExp361903, ht := by decide },
  { original := ⟨30870, by norm_num⟩, p := 361909, hp := Block30720.hp361909, r := 80438, t := 361030, hrt := by decide, hc1 := Block30720.hc1361909, hpExp := Block30720.hpExp361909, ht := by decide },
  { original := ⟨30871, by norm_num⟩, p := 361927, hp := Block30720.hp361927, r := 18565, t := 212334, hrt := by decide, hc1 := Block30720.hc1361927, hpExp := Block30720.hpExp361927, ht := by decide },
  { original := ⟨30872, by norm_num⟩, p := 361927, hp := Block30720.hp361927, r := 48220, t := 340779, hrt := by decide, hc1 := Block30720.hc1361927, hpExp := Block30720.hpExp361927, ht := by decide },
  { original := ⟨30873, by norm_num⟩, p := 361927, hp := Block30720.hp361927, r := 360872, t := 170741, hrt := by decide, hc1 := Block30720.hc1361927, hpExp := Block30720.hpExp361927, ht := by decide },
  { original := ⟨30874, by norm_num⟩, p := 361943, hp := Block30720.hp361943, r := 104451, t := 157610, hrt := by decide, hc1 := Block30720.hc1361943, hpExp := Block30720.hpExp361943, ht := by decide },
  { original := ⟨30875, by norm_num⟩, p := 361961, hp := Block30720.hp361961, r := 308362, t := 219471, hrt := by decide, hc1 := Block30720.hc1361961, hpExp := Block30720.hpExp361961, ht := by decide },
  { original := ⟨30876, by norm_num⟩, p := 361967, hp := Block30720.hp361967, r := 187535, t := 17252, hrt := by decide, hc1 := Block30720.hc1361967, hpExp := Block30720.hpExp361967, ht := by decide },
  { original := ⟨30877, by norm_num⟩, p := 361973, hp := Block30720.hp361973, r := 40237, t := 280390, hrt := by decide, hc1 := Block30720.hc1361973, hpExp := Block30720.hpExp361973, ht := by decide },
  { original := ⟨30878, by norm_num⟩, p := 361979, hp := Block30720.hp361979, r := 127773, t := 286672, hrt := by decide, hc1 := Block30720.hc1361979, hpExp := Block30720.hpExp361979, ht := by decide },
  { original := ⟨30879, by norm_num⟩, p := 361993, hp := Block30720.hp361993, r := 58402, t := 294827, hrt := by decide, hc1 := Block30720.hc1361993, hpExp := Block30720.hpExp361993, ht := by decide },
  { original := ⟨30880, by norm_num⟩, p := 362003, hp := Block30720.hp362003, r := 239900, t := 295022, hrt := by decide, hc1 := Block30720.hc1362003, hpExp := Block30720.hpExp362003, ht := by decide },
  { original := ⟨30881, by norm_num⟩, p := 362027, hp := Block30720.hp362027, r := 159357, t := 153880, hrt := by decide, hc1 := Block30720.hc1362027, hpExp := Block30720.hpExp362027, ht := by decide },
  { original := ⟨30882, by norm_num⟩, p := 362059, hp := Block30720.hp362059, r := 105741, t := 247852, hrt := by decide, hc1 := Block30720.hc1362059, hpExp := Block30720.hpExp362059, ht := by decide },
  { original := ⟨30883, by norm_num⟩, p := 362069, hp := Block30720.hp362069, r := 131794, t := 230894, hrt := by decide, hc1 := Block30720.hc1362069, hpExp := Block30720.hpExp362069, ht := by decide },
  { original := ⟨30884, by norm_num⟩, p := 362093, hp := Block30720.hp362093, r := 139594, t := 305202, hrt := by decide, hc1 := Block30720.hc1362093, hpExp := Block30720.hpExp362093, ht := by decide },
  { original := ⟨30885, by norm_num⟩, p := 362099, hp := Block30720.hp362099, r := 57646, t := 132304, hrt := by decide, hc1 := Block30720.hc1362099, hpExp := Block30720.hpExp362099, ht := by decide },
  { original := ⟨30886, by norm_num⟩, p := 362099, hp := Block30720.hp362099, r := 204308, t := 128865, hrt := by decide, hc1 := Block30720.hc1362099, hpExp := Block30720.hpExp362099, ht := by decide },
  { original := ⟨30887, by norm_num⟩, p := 362099, hp := Block30720.hp362099, r := 336196, t := 100930, hrt := by decide, hc1 := Block30720.hc1362099, hpExp := Block30720.hpExp362099, ht := by decide },
  { original := ⟨30888, by norm_num⟩, p := 362107, hp := Block30720.hp362107, r := 183361, t := 113532, hrt := by decide, hc1 := Block30720.hc1362107, hpExp := Block30720.hpExp362107, ht := by decide },
  { original := ⟨30889, by norm_num⟩, p := 362137, hp := Block30720.hp362137, r := 21320, t := 102264, hrt := by decide, hc1 := Block30720.hc1362137, hpExp := Block30720.hpExp362137, ht := by decide },
  { original := ⟨30890, by norm_num⟩, p := 362137, hp := Block30720.hp362137, r := 74131, t := 16549, hrt := by decide, hc1 := Block30720.hc1362137, hpExp := Block30720.hpExp362137, ht := by decide },
  { original := ⟨30891, by norm_num⟩, p := 362137, hp := Block30720.hp362137, r := 257234, t := 243324, hrt := by decide, hc1 := Block30720.hc1362137, hpExp := Block30720.hpExp362137, ht := by decide },
  { original := ⟨30892, by norm_num⟩, p := 362143, hp := Block30720.hp362143, r := 43049, t := 311425, hrt := by decide, hc1 := Block30720.hc1362143, hpExp := Block30720.hpExp362143, ht := by decide },
  { original := ⟨30893, by norm_num⟩, p := 362147, hp := Block30720.hp362147, r := 232663, t := 114882, hrt := by decide, hc1 := Block30720.hc1362147, hpExp := Block30720.hpExp362147, ht := by decide },
  { original := ⟨30894, by norm_num⟩, p := 362161, hp := Block30720.hp362161, r := 273389, t := 342758, hrt := by decide, hc1 := Block30720.hc1362161, hpExp := Block30720.hpExp362161, ht := by decide },
  { original := ⟨30895, by norm_num⟩, p := 362177, hp := Block30720.hp362177, r := 42497, t := 174650, hrt := by decide, hc1 := Block30720.hc1362177, hpExp := Block30720.hpExp362177, ht := by decide },
  { original := ⟨30896, by norm_num⟩, p := 362177, hp := Block30720.hp362177, r := 246615, t := 100850, hrt := by decide, hc1 := Block30720.hc1362177, hpExp := Block30720.hpExp362177, ht := by decide },
  { original := ⟨30897, by norm_num⟩, p := 362177, hp := Block30720.hp362177, r := 296700, t := 86677, hrt := by decide, hc1 := Block30720.hc1362177, hpExp := Block30720.hpExp362177, ht := by decide },
  { original := ⟨30898, by norm_num⟩, p := 362203, hp := Block30720.hp362203, r := 344720, t := 356739, hrt := by decide, hc1 := Block30720.hc1362203, hpExp := Block30720.hpExp362203, ht := by decide },
  { original := ⟨30899, by norm_num⟩, p := 362213, hp := Block30720.hp362213, r := 72552, t := 112462, hrt := by decide, hc1 := Block30720.hc1362213, hpExp := Block30720.hpExp362213, ht := by decide },
  { original := ⟨30900, by norm_num⟩, p := 362213, hp := Block30720.hp362213, r := 240691, t := 123817, hrt := by decide, hc1 := Block30720.hc1362213, hpExp := Block30720.hpExp362213, ht := by decide },
  { original := ⟨30901, by norm_num⟩, p := 362213, hp := Block30720.hp362213, r := 305022, t := 125934, hrt := by decide, hc1 := Block30720.hc1362213, hpExp := Block30720.hpExp362213, ht := by decide },
  { original := ⟨30902, by norm_num⟩, p := 362221, hp := Block30720.hp362221, r := 209334, t := 20742, hrt := by decide, hc1 := Block30720.hc1362221, hpExp := Block30720.hpExp362221, ht := by decide },
  { original := ⟨30903, by norm_num⟩, p := 362237, hp := Block30720.hp362237, r := 92868, t := 9287, hrt := by decide, hc1 := Block30720.hc1362237, hpExp := Block30720.hpExp362237, ht := by decide },
  { original := ⟨30904, by norm_num⟩, p := 362281, hp := Block30720.hp362281, r := 55989, t := 76103, hrt := by decide, hc1 := Block30720.hc1362281, hpExp := Block30720.hpExp362281, ht := by decide },
  { original := ⟨30905, by norm_num⟩, p := 362281, hp := Block30720.hp362281, r := 156905, t := 207885, hrt := by decide, hc1 := Block30720.hc1362281, hpExp := Block30720.hpExp362281, ht := by decide },
  { original := ⟨30906, by norm_num⟩, p := 362281, hp := Block30720.hp362281, r := 171528, t := 78293, hrt := by decide, hc1 := Block30720.hc1362281, hpExp := Block30720.hpExp362281, ht := by decide },
  { original := ⟨30907, by norm_num⟩, p := 362291, hp := Block30720.hp362291, r := 176435, t := 258767, hrt := by decide, hc1 := Block30720.hc1362291, hpExp := Block30720.hpExp362291, ht := by decide },
  { original := ⟨30908, by norm_num⟩, p := 362293, hp := Block30720.hp362293, r := 53090, t := 223731, hrt := by decide, hc1 := Block30720.hc1362293, hpExp := Block30720.hpExp362293, ht := by decide },
  { original := ⟨30909, by norm_num⟩, p := 362293, hp := Block30720.hp362293, r := 189779, t := 325627, hrt := by decide, hc1 := Block30720.hc1362293, hpExp := Block30720.hpExp362293, ht := by decide },
  { original := ⟨30910, by norm_num⟩, p := 362293, hp := Block30720.hp362293, r := 311389, t := 175228, hrt := by decide, hc1 := Block30720.hc1362293, hpExp := Block30720.hpExp362293, ht := by decide },
  { original := ⟨30911, by norm_num⟩, p := 362309, hp := Block30720.hp362309, r := 249293, t := 354072, hrt := by decide, hc1 := Block30720.hc1362309, hpExp := Block30720.hpExp362309, ht := by decide },
  { original := ⟨30912, by norm_num⟩, p := 362333, hp := Block30720.hp362333, r := 269179, t := 249617, hrt := by decide, hc1 := Block30720.hc1362333, hpExp := Block30720.hpExp362333, ht := by decide },
  { original := ⟨30913, by norm_num⟩, p := 362347, hp := Block30720.hp362347, r := 356334, t := 18802, hrt := by decide, hc1 := Block30720.hc1362347, hpExp := Block30720.hpExp362347, ht := by decide },
  { original := ⟨30914, by norm_num⟩, p := 362357, hp := Block30720.hp362357, r := 64858, t := 358094, hrt := by decide, hc1 := Block30720.hc1362357, hpExp := Block30720.hpExp362357, ht := by decide },
  { original := ⟨30915, by norm_num⟩, p := 362363, hp := Block30720.hp362363, r := 202350, t := 151513, hrt := by decide, hc1 := Block30720.hc1362363, hpExp := Block30720.hpExp362363, ht := by decide },
  { original := ⟨30916, by norm_num⟩, p := 362381, hp := Block30720.hp362381, r := 253061, t := 19395, hrt := by decide, hc1 := Block30720.hc1362381, hpExp := Block30720.hpExp362381, ht := by decide },
  { original := ⟨30917, by norm_num⟩, p := 362381, hp := Block30720.hp362381, r := 324017, t := 136022, hrt := by decide, hc1 := Block30720.hc1362381, hpExp := Block30720.hpExp362381, ht := by decide },
  { original := ⟨30918, by norm_num⟩, p := 362381, hp := Block30720.hp362381, r := 341516, t := 206964, hrt := by decide, hc1 := Block30720.hc1362381, hpExp := Block30720.hpExp362381, ht := by decide },
  { original := ⟨30919, by norm_num⟩, p := 362393, hp := Block30720.hp362393, r := 356240, t := 324392, hrt := by decide, hc1 := Block30720.hc1362393, hpExp := Block30720.hpExp362393, ht := by decide },
  { original := ⟨30920, by norm_num⟩, p := 362429, hp := Block30720.hp362429, r := 103044, t := 77558, hrt := by decide, hc1 := Block30720.hc1362429, hpExp := Block30720.hpExp362429, ht := by decide },
  { original := ⟨30921, by norm_num⟩, p := 362431, hp := Block30720.hp362431, r := 296529, t := 297576, hrt := by decide, hc1 := Block30720.hc1362431, hpExp := Block30720.hpExp362431, ht := by decide },
  { original := ⟨30922, by norm_num⟩, p := 362443, hp := Block30720.hp362443, r := 14288, t := 13427, hrt := by decide, hc1 := Block30720.hc1362443, hpExp := Block30720.hpExp362443, ht := by decide },
  { original := ⟨30923, by norm_num⟩, p := 362449, hp := Block30720.hp362449, r := 230336, t := 41487, hrt := by decide, hc1 := Block30720.hc1362449, hpExp := Block30720.hpExp362449, ht := by decide },
  { original := ⟨30924, by norm_num⟩, p := 362473, hp := Block30720.hp362473, r := 99897, t := 44097, hrt := by decide, hc1 := Block30720.hc1362473, hpExp := Block30720.hpExp362473, ht := by decide },
  { original := ⟨30925, by norm_num⟩, p := 362521, hp := Block30720.hp362521, r := 93008, t := 301695, hrt := by decide, hc1 := Block30720.hc1362521, hpExp := Block30720.hpExp362521, ht := by decide },
  { original := ⟨30926, by norm_num⟩, p := 362521, hp := Block30720.hp362521, r := 219352, t := 265748, hrt := by decide, hc1 := Block30720.hc1362521, hpExp := Block30720.hpExp362521, ht := by decide },
  { original := ⟨30927, by norm_num⟩, p := 362521, hp := Block30720.hp362521, r := 314115, t := 157599, hrt := by decide, hc1 := Block30720.hc1362521, hpExp := Block30720.hpExp362521, ht := by decide },
  { original := ⟨30928, by norm_num⟩, p := 362581, hp := Block30720.hp362581, r := 36366, t := 110642, hrt := by decide, hc1 := Block30720.hc1362581, hpExp := Block30720.hpExp362581, ht := by decide },
  { original := ⟨30929, by norm_num⟩, p := 362599, hp := Block30720.hp362599, r := 305499, t := 202505, hrt := by decide, hc1 := Block30720.hc1362599, hpExp := Block30720.hpExp362599, ht := by decide },
  { original := ⟨30930, by norm_num⟩, p := 362633, hp := Block30720.hp362633, r := 124051, t := 313240, hrt := by decide, hc1 := Block30720.hc1362633, hpExp := Block30720.hpExp362633, ht := by decide },
  { original := ⟨30931, by norm_num⟩, p := 362657, hp := Block30720.hp362657, r := 21945, t := 258376, hrt := by decide, hc1 := Block30720.hc1362657, hpExp := Block30720.hpExp362657, ht := by decide },
  { original := ⟨30932, by norm_num⟩, p := 362693, hp := Block30720.hp362693, r := 98857, t := 9195, hrt := by decide, hc1 := Block30720.hc1362693, hpExp := Block30720.hpExp362693, ht := by decide },
  { original := ⟨30933, by norm_num⟩, p := 362693, hp := Block30720.hp362693, r := 243687, t := 277350, hrt := by decide, hc1 := Block30720.hc1362693, hpExp := Block30720.hpExp362693, ht := by decide },
  { original := ⟨30934, by norm_num⟩, p := 362693, hp := Block30720.hp362693, r := 350148, t := 76148, hrt := by decide, hc1 := Block30720.hc1362693, hpExp := Block30720.hpExp362693, ht := by decide },
  { original := ⟨30935, by norm_num⟩, p := 362707, hp := Block30720.hp362707, r := 236129, t := 280432, hrt := by decide, hc1 := Block30720.hc1362707, hpExp := Block30720.hpExp362707, ht := by decide },
  { original := ⟨30936, by norm_num⟩, p := 362723, hp := Block30720.hp362723, r := 72470, t := 97656, hrt := by decide, hc1 := Block30720.hc1362723, hpExp := Block30720.hpExp362723, ht := by decide },
  { original := ⟨30937, by norm_num⟩, p := 362741, hp := Block30720.hp362741, r := 737, t := 123348, hrt := by decide, hc1 := Block30720.hc1362741, hpExp := Block30720.hpExp362741, ht := by decide },
  { original := ⟨30938, by norm_num⟩, p := 362759, hp := Block30720.hp362759, r := 345774, t := 3082, hrt := by decide, hc1 := Block30720.hc1362759, hpExp := Block30720.hpExp362759, ht := by decide },
  { original := ⟨30939, by norm_num⟩, p := 362801, hp := Block30720.hp362801, r := 319797, t := 58781, hrt := by decide, hc1 := Block30720.hc1362801, hpExp := Block30720.hpExp362801, ht := by decide },
  { original := ⟨30940, by norm_num⟩, p := 362863, hp := Block30720.hp362863, r := 34524, t := 64847, hrt := by decide, hc1 := Block30720.hc1362863, hpExp := Block30720.hpExp362863, ht := by decide },
  { original := ⟨30941, by norm_num⟩, p := 362863, hp := Block30720.hp362863, r := 60727, t := 86283, hrt := by decide, hc1 := Block30720.hc1362863, hpExp := Block30720.hpExp362863, ht := by decide },
  { original := ⟨30942, by norm_num⟩, p := 362863, hp := Block30720.hp362863, r := 172128, t := 211733, hrt := by decide, hc1 := Block30720.hc1362863, hpExp := Block30720.hpExp362863, ht := by decide },
  { original := ⟨30943, by norm_num⟩, p := 362911, hp := Block30720.hp362911, r := 345272, t := 150936, hrt := by decide, hc1 := Block30720.hc1362911, hpExp := Block30720.hpExp362911, ht := by decide },
  { original := ⟨30944, by norm_num⟩, p := 362927, hp := Block30720.hp362927, r := 193428, t := 297075, hrt := by decide, hc1 := Block30720.hc1362927, hpExp := Block30720.hpExp362927, ht := by decide },
  { original := ⟨30945, by norm_num⟩, p := 362927, hp := Block30720.hp362927, r := 300856, t := 241306, hrt := by decide, hc1 := Block30720.hc1362927, hpExp := Block30720.hpExp362927, ht := by decide },
  { original := ⟨30946, by norm_num⟩, p := 362927, hp := Block30720.hp362927, r := 336647, t := 187473, hrt := by decide, hc1 := Block30720.hc1362927, hpExp := Block30720.hpExp362927, ht := by decide },
  { original := ⟨30947, by norm_num⟩, p := 362969, hp := Block30720.hp362969, r := 119919, t := 183043, hrt := by decide, hc1 := Block30720.hc1362969, hpExp := Block30720.hpExp362969, ht := by decide },
  { original := ⟨30948, by norm_num⟩, p := 362987, hp := Block30720.hp362987, r := 108490, t := 227831, hrt := by decide, hc1 := Block30720.hc1362987, hpExp := Block30720.hpExp362987, ht := by decide },
  { original := ⟨30949, by norm_num⟩, p := 363017, hp := Block30720.hp363017, r := 44166, t := 37002, hrt := by decide, hc1 := Block30720.hc1363017, hpExp := Block30720.hpExp363017, ht := by decide },
  { original := ⟨30950, by norm_num⟩, p := 363017, hp := Block30720.hp363017, r := 224087, t := 152521, hrt := by decide, hc1 := Block30720.hc1363017, hpExp := Block30720.hpExp363017, ht := by decide },
  { original := ⟨30951, by norm_num⟩, p := 363017, hp := Block30720.hp363017, r := 334859, t := 173494, hrt := by decide, hc1 := Block30720.hc1363017, hpExp := Block30720.hpExp363017, ht := by decide },
  { original := ⟨30952, by norm_num⟩, p := 363019, hp := Block30720.hp363019, r := 38466, t := 255085, hrt := by decide, hc1 := Block30720.hc1363019, hpExp := Block30720.hpExp363019, ht := by decide },
  { original := ⟨30953, by norm_num⟩, p := 363043, hp := Block30720.hp363043, r := 139897, t := 213755, hrt := by decide, hc1 := Block30720.hc1363043, hpExp := Block30720.hpExp363043, ht := by decide },
  { original := ⟨30954, by norm_num⟩, p := 363047, hp := Block30720.hp363047, r := 210469, t := 240572, hrt := by decide, hc1 := Block30720.hc1363047, hpExp := Block30720.hpExp363047, ht := by decide },
  { original := ⟨30955, by norm_num⟩, p := 363059, hp := Block30720.hp363059, r := 202384, t := 57988, hrt := by decide, hc1 := Block30720.hc1363059, hpExp := Block30720.hpExp363059, ht := by decide },
  { original := ⟨30956, by norm_num⟩, p := 363061, hp := Block30720.hp363061, r := 173543, t := 283617, hrt := by decide, hc1 := Block30720.hc1363061, hpExp := Block30720.hpExp363061, ht := by decide },
  { original := ⟨30957, by norm_num⟩, p := 363061, hp := Block30720.hp363061, r := 257783, t := 181253, hrt := by decide, hc1 := Block30720.hc1363061, hpExp := Block30720.hpExp363061, ht := by decide },
  { original := ⟨30958, by norm_num⟩, p := 363061, hp := Block30720.hp363061, r := 344076, t := 261252, hrt := by decide, hc1 := Block30720.hc1363061, hpExp := Block30720.hpExp363061, ht := by decide },
  { original := ⟨30959, by norm_num⟩, p := 363119, hp := Block30720.hp363119, r := 323787, t := 188163, hrt := by decide, hc1 := Block30720.hc1363119, hpExp := Block30720.hpExp363119, ht := by decide },
  { original := ⟨30960, by norm_num⟩, p := 363151, hp := Block30720.hp363151, r := 278295, t := 276730, hrt := by decide, hc1 := Block30720.hc1363151, hpExp := Block30720.hpExp363151, ht := by decide },
  { original := ⟨30961, by norm_num⟩, p := 363161, hp := Block30720.hp363161, r := 97581, t := 93507, hrt := by decide, hc1 := Block30720.hc1363161, hpExp := Block30720.hpExp363161, ht := by decide },
  { original := ⟨30962, by norm_num⟩, p := 363161, hp := Block30720.hp363161, r := 138239, t := 48991, hrt := by decide, hc1 := Block30720.hc1363161, hpExp := Block30720.hpExp363161, ht := by decide },
  { original := ⟨30963, by norm_num⟩, p := 363161, hp := Block30720.hp363161, r := 346205, t := 220663, hrt := by decide, hc1 := Block30720.hc1363161, hpExp := Block30720.hpExp363161, ht := by decide },
  { original := ⟨30964, by norm_num⟩, p := 363173, hp := Block30720.hp363173, r := 714, t := 264706, hrt := by decide, hc1 := Block30720.hc1363173, hpExp := Block30720.hpExp363173, ht := by decide },
  { original := ⟨30965, by norm_num⟩, p := 363179, hp := Block30720.hp363179, r := 87733, t := 69297, hrt := by decide, hc1 := Block30720.hc1363179, hpExp := Block30720.hpExp363179, ht := by decide },
  { original := ⟨30966, by norm_num⟩, p := 363179, hp := Block30720.hp363179, r := 305803, t := 93226, hrt := by decide, hc1 := Block30720.hc1363179, hpExp := Block30720.hpExp363179, ht := by decide },
  { original := ⟨30967, by norm_num⟩, p := 363179, hp := Block30720.hp363179, r := 357878, t := 200656, hrt := by decide, hc1 := Block30720.hc1363179, hpExp := Block30720.hpExp363179, ht := by decide },
  { original := ⟨30968, by norm_num⟩, p := 363199, hp := Block30720.hp363199, r := 145124, t := 94032, hrt := by decide, hc1 := Block30720.hc1363199, hpExp := Block30720.hpExp363199, ht := by decide },
  { original := ⟨30969, by norm_num⟩, p := 363211, hp := Block30720.hp363211, r := 358794, t := 174277, hrt := by decide, hc1 := Block30720.hc1363211, hpExp := Block30720.hpExp363211, ht := by decide },
  { original := ⟨30970, by norm_num⟩, p := 363217, hp := Block30720.hp363217, r := 57572, t := 323043, hrt := by decide, hc1 := Block30720.hc1363217, hpExp := Block30720.hpExp363217, ht := by decide },
  { original := ⟨30971, by norm_num⟩, p := 363257, hp := Block30720.hp363257, r := 241918, t := 165162, hrt := by decide, hc1 := Block30720.hc1363257, hpExp := Block30720.hpExp363257, ht := by decide },
  { original := ⟨30972, by norm_num⟩, p := 363269, hp := Block30720.hp363269, r := 224343, t := 81806, hrt := by decide, hc1 := Block30720.hc1363269, hpExp := Block30720.hpExp363269, ht := by decide },
  { original := ⟨30973, by norm_num⟩, p := 363313, hp := Block30720.hp363313, r := 265471, t := 67332, hrt := by decide, hc1 := Block30720.hc1363313, hpExp := Block30720.hpExp363313, ht := by decide },
  { original := ⟨30974, by norm_num⟩, p := 363329, hp := Block30720.hp363329, r := 51210, t := 183289, hrt := by decide, hc1 := Block30720.hc1363329, hpExp := Block30720.hpExp363329, ht := by decide },
  { original := ⟨30975, by norm_num⟩, p := 363343, hp := Block30720.hp363343, r := 59462, t := 38714, hrt := by decide, hc1 := Block30720.hc1363343, hpExp := Block30720.hpExp363343, ht := by decide },
  { original := ⟨30976, by norm_num⟩, p := 363343, hp := Block30720.hp363343, r := 70705, t := 100670, hrt := by decide, hc1 := Block30720.hc1363343, hpExp := Block30720.hpExp363343, ht := by decide },
  { original := ⟨30977, by norm_num⟩, p := 363343, hp := Block30720.hp363343, r := 209096, t := 223959, hrt := by decide, hc1 := Block30720.hc1363343, hpExp := Block30720.hpExp363343, ht := by decide },
  { original := ⟨30978, by norm_num⟩, p := 363359, hp := Block30720.hp363359, r := 348897, t := 190370, hrt := by decide, hc1 := Block30720.hc1363359, hpExp := Block30720.hpExp363359, ht := by decide },
  { original := ⟨30979, by norm_num⟩, p := 363361, hp := Block30720.hp363361, r := 95294, t := 172841, hrt := by decide, hc1 := Block30720.hc1363361, hpExp := Block30720.hpExp363361, ht := by decide },
  { original := ⟨30980, by norm_num⟩, p := 363367, hp := Block30720.hp363367, r := 24, t := 228662, hrt := by decide, hc1 := Block30720.hc1363367, hpExp := Block30720.hpExp363367, ht := by decide },
  { original := ⟨30981, by norm_num⟩, p := 363371, hp := Block30720.hp363371, r := 172504, t := 42220, hrt := by decide, hc1 := Block30720.hc1363371, hpExp := Block30720.hpExp363371, ht := by decide },
  { original := ⟨30982, by norm_num⟩, p := 363401, hp := Block30720.hp363401, r := 138165, t := 53963, hrt := by decide, hc1 := Block30720.hc1363401, hpExp := Block30720.hpExp363401, ht := by decide },
  { original := ⟨30983, by norm_num⟩, p := 363439, hp := Block30720.hp363439, r := 153043, t := 273007, hrt := by decide, hc1 := Block30720.hc1363439, hpExp := Block30720.hpExp363439, ht := by decide },
  { original := ⟨30984, by norm_num⟩, p := 363463, hp := Block30720.hp363463, r := 233667, t := 198377, hrt := by decide, hc1 := Block30720.hc1363463, hpExp := Block30720.hpExp363463, ht := by decide },
  { original := ⟨30985, by norm_num⟩, p := 363491, hp := Block30720.hp363491, r := 103474, t := 29238, hrt := by decide, hc1 := Block30720.hc1363491, hpExp := Block30720.hpExp363491, ht := by decide },
  { original := ⟨30986, by norm_num⟩, p := 363497, hp := Block30720.hp363497, r := 63987, t := 240289, hrt := by decide, hc1 := Block30720.hc1363497, hpExp := Block30720.hpExp363497, ht := by decide },
  { original := ⟨30987, by norm_num⟩, p := 363523, hp := Block30720.hp363523, r := 103698, t := 30251, hrt := by decide, hc1 := Block30720.hc1363523, hpExp := Block30720.hpExp363523, ht := by decide },
  { original := ⟨30988, by norm_num⟩, p := 363523, hp := Block30720.hp363523, r := 154356, t := 82416, hrt := by decide, hc1 := Block30720.hc1363523, hpExp := Block30720.hpExp363523, ht := by decide },
  { original := ⟨30989, by norm_num⟩, p := 363523, hp := Block30720.hp363523, r := 283609, t := 250856, hrt := by decide, hc1 := Block30720.hc1363523, hpExp := Block30720.hpExp363523, ht := by decide },
  { original := ⟨30990, by norm_num⟩, p := 363529, hp := Block30720.hp363529, r := 237370, t := 308673, hrt := by decide, hc1 := Block30720.hc1363529, hpExp := Block30720.hpExp363529, ht := by decide },
  { original := ⟨30991, by norm_num⟩, p := 363533, hp := Block30720.hp363533, r := 201596, t := 241066, hrt := by decide, hc1 := Block30720.hc1363533, hpExp := Block30720.hpExp363533, ht := by decide },
  { original := ⟨30992, by norm_num⟩, p := 363541, hp := Block30720.hp363541, r := 127684, t := 52820, hrt := by decide, hc1 := Block30720.hc1363541, hpExp := Block30720.hpExp363541, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime30720 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert30720 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert30720_original : CertSeq 30720 cert30720 := by intro i; fin_cases i <;> rfl

theorem cert30720_rawRoot (i : Fin 256) : rawEval (cert30720 i).p (cert30720 i).r = 0 := by
  exact cert_rawRoot (cert30720 i)

@[simp] theorem prime30720_absNorm (i : Fin 256) :
    (prime30720 i).asIdeal.absNorm = (cert30720 i).p := by
  simp [prime30720]

@[simp] theorem prime30720_inertiaDeg (i : Fin 256) :
    (prime30720 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime30720]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert30720_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert30720_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime30720_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime30720_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
