import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block23296
theorem hp266089 : Nat.Prime 266089 := by norm_num
theorem hc1266089 : (K28Cubic.c1 : ZMod 266089) ≠ 0 := by decide
theorem hpExp266089 : ¬ 266089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266093 : Nat.Prime 266093 := by norm_num
theorem hc1266093 : (K28Cubic.c1 : ZMod 266093) ≠ 0 := by decide
theorem hpExp266093 : ¬ 266093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266099 : Nat.Prime 266099 := by norm_num
theorem hc1266099 : (K28Cubic.c1 : ZMod 266099) ≠ 0 := by decide
theorem hpExp266099 : ¬ 266099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266111 : Nat.Prime 266111 := by norm_num
theorem hc1266111 : (K28Cubic.c1 : ZMod 266111) ≠ 0 := by decide
theorem hpExp266111 : ¬ 266111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266117 : Nat.Prime 266117 := by norm_num
theorem hc1266117 : (K28Cubic.c1 : ZMod 266117) ≠ 0 := by decide
theorem hpExp266117 : ¬ 266117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266159 : Nat.Prime 266159 := by norm_num
theorem hc1266159 : (K28Cubic.c1 : ZMod 266159) ≠ 0 := by decide
theorem hpExp266159 : ¬ 266159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266183 : Nat.Prime 266183 := by norm_num
theorem hc1266183 : (K28Cubic.c1 : ZMod 266183) ≠ 0 := by decide
theorem hpExp266183 : ¬ 266183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266221 : Nat.Prime 266221 := by norm_num
theorem hc1266221 : (K28Cubic.c1 : ZMod 266221) ≠ 0 := by decide
theorem hpExp266221 : ¬ 266221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266239 : Nat.Prime 266239 := by norm_num
theorem hc1266239 : (K28Cubic.c1 : ZMod 266239) ≠ 0 := by decide
theorem hpExp266239 : ¬ 266239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266261 : Nat.Prime 266261 := by norm_num
theorem hc1266261 : (K28Cubic.c1 : ZMod 266261) ≠ 0 := by decide
theorem hpExp266261 : ¬ 266261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266269 : Nat.Prime 266269 := by norm_num
theorem hc1266269 : (K28Cubic.c1 : ZMod 266269) ≠ 0 := by decide
theorem hpExp266269 : ¬ 266269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266281 : Nat.Prime 266281 := by norm_num
theorem hc1266281 : (K28Cubic.c1 : ZMod 266281) ≠ 0 := by decide
theorem hpExp266281 : ¬ 266281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266293 : Nat.Prime 266293 := by norm_num
theorem hc1266293 : (K28Cubic.c1 : ZMod 266293) ≠ 0 := by decide
theorem hpExp266293 : ¬ 266293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266297 : Nat.Prime 266297 := by norm_num
theorem hc1266297 : (K28Cubic.c1 : ZMod 266297) ≠ 0 := by decide
theorem hpExp266297 : ¬ 266297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266333 : Nat.Prime 266333 := by norm_num
theorem hc1266333 : (K28Cubic.c1 : ZMod 266333) ≠ 0 := by decide
theorem hpExp266333 : ¬ 266333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266353 : Nat.Prime 266353 := by norm_num
theorem hc1266353 : (K28Cubic.c1 : ZMod 266353) ≠ 0 := by decide
theorem hpExp266353 : ¬ 266353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266359 : Nat.Prime 266359 := by norm_num
theorem hc1266359 : (K28Cubic.c1 : ZMod 266359) ≠ 0 := by decide
theorem hpExp266359 : ¬ 266359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266369 : Nat.Prime 266369 := by norm_num
theorem hc1266369 : (K28Cubic.c1 : ZMod 266369) ≠ 0 := by decide
theorem hpExp266369 : ¬ 266369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266381 : Nat.Prime 266381 := by norm_num
theorem hc1266381 : (K28Cubic.c1 : ZMod 266381) ≠ 0 := by decide
theorem hpExp266381 : ¬ 266381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266401 : Nat.Prime 266401 := by norm_num
theorem hc1266401 : (K28Cubic.c1 : ZMod 266401) ≠ 0 := by decide
theorem hpExp266401 : ¬ 266401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266411 : Nat.Prime 266411 := by norm_num
theorem hc1266411 : (K28Cubic.c1 : ZMod 266411) ≠ 0 := by decide
theorem hpExp266411 : ¬ 266411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266447 : Nat.Prime 266447 := by norm_num
theorem hc1266447 : (K28Cubic.c1 : ZMod 266447) ≠ 0 := by decide
theorem hpExp266447 : ¬ 266447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266489 : Nat.Prime 266489 := by norm_num
theorem hc1266489 : (K28Cubic.c1 : ZMod 266489) ≠ 0 := by decide
theorem hpExp266489 : ¬ 266489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266491 : Nat.Prime 266491 := by norm_num
theorem hc1266491 : (K28Cubic.c1 : ZMod 266491) ≠ 0 := by decide
theorem hpExp266491 : ¬ 266491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266549 : Nat.Prime 266549 := by norm_num
theorem hc1266549 : (K28Cubic.c1 : ZMod 266549) ≠ 0 := by decide
theorem hpExp266549 : ¬ 266549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266587 : Nat.Prime 266587 := by norm_num
theorem hc1266587 : (K28Cubic.c1 : ZMod 266587) ≠ 0 := by decide
theorem hpExp266587 : ¬ 266587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266663 : Nat.Prime 266663 := by norm_num
theorem hc1266663 : (K28Cubic.c1 : ZMod 266663) ≠ 0 := by decide
theorem hpExp266663 : ¬ 266663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266671 : Nat.Prime 266671 := by norm_num
theorem hc1266671 : (K28Cubic.c1 : ZMod 266671) ≠ 0 := by decide
theorem hpExp266671 : ¬ 266671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266677 : Nat.Prime 266677 := by norm_num
theorem hc1266677 : (K28Cubic.c1 : ZMod 266677) ≠ 0 := by decide
theorem hpExp266677 : ¬ 266677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266681 : Nat.Prime 266681 := by norm_num
theorem hc1266681 : (K28Cubic.c1 : ZMod 266681) ≠ 0 := by decide
theorem hpExp266681 : ¬ 266681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266683 : Nat.Prime 266683 := by norm_num
theorem hc1266683 : (K28Cubic.c1 : ZMod 266683) ≠ 0 := by decide
theorem hpExp266683 : ¬ 266683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266689 : Nat.Prime 266689 := by norm_num
theorem hc1266689 : (K28Cubic.c1 : ZMod 266689) ≠ 0 := by decide
theorem hpExp266689 : ¬ 266689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266759 : Nat.Prime 266759 := by norm_num
theorem hc1266759 : (K28Cubic.c1 : ZMod 266759) ≠ 0 := by decide
theorem hpExp266759 : ¬ 266759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266767 : Nat.Prime 266767 := by norm_num
theorem hc1266767 : (K28Cubic.c1 : ZMod 266767) ≠ 0 := by decide
theorem hpExp266767 : ¬ 266767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266797 : Nat.Prime 266797 := by norm_num
theorem hc1266797 : (K28Cubic.c1 : ZMod 266797) ≠ 0 := by decide
theorem hpExp266797 : ¬ 266797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266801 : Nat.Prime 266801 := by norm_num
theorem hc1266801 : (K28Cubic.c1 : ZMod 266801) ≠ 0 := by decide
theorem hpExp266801 : ¬ 266801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266821 : Nat.Prime 266821 := by norm_num
theorem hc1266821 : (K28Cubic.c1 : ZMod 266821) ≠ 0 := by decide
theorem hpExp266821 : ¬ 266821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266839 : Nat.Prime 266839 := by norm_num
theorem hc1266839 : (K28Cubic.c1 : ZMod 266839) ≠ 0 := by decide
theorem hpExp266839 : ¬ 266839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266863 : Nat.Prime 266863 := by norm_num
theorem hc1266863 : (K28Cubic.c1 : ZMod 266863) ≠ 0 := by decide
theorem hpExp266863 : ¬ 266863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266891 : Nat.Prime 266891 := by norm_num
theorem hc1266891 : (K28Cubic.c1 : ZMod 266891) ≠ 0 := by decide
theorem hpExp266891 : ¬ 266891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266897 : Nat.Prime 266897 := by norm_num
theorem hc1266897 : (K28Cubic.c1 : ZMod 266897) ≠ 0 := by decide
theorem hpExp266897 : ¬ 266897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266909 : Nat.Prime 266909 := by norm_num
theorem hc1266909 : (K28Cubic.c1 : ZMod 266909) ≠ 0 := by decide
theorem hpExp266909 : ¬ 266909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266921 : Nat.Prime 266921 := by norm_num
theorem hc1266921 : (K28Cubic.c1 : ZMod 266921) ≠ 0 := by decide
theorem hpExp266921 : ¬ 266921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266933 : Nat.Prime 266933 := by norm_num
theorem hc1266933 : (K28Cubic.c1 : ZMod 266933) ≠ 0 := by decide
theorem hpExp266933 : ¬ 266933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266947 : Nat.Prime 266947 := by norm_num
theorem hc1266947 : (K28Cubic.c1 : ZMod 266947) ≠ 0 := by decide
theorem hpExp266947 : ¬ 266947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266953 : Nat.Prime 266953 := by norm_num
theorem hc1266953 : (K28Cubic.c1 : ZMod 266953) ≠ 0 := by decide
theorem hpExp266953 : ¬ 266953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266957 : Nat.Prime 266957 := by norm_num
theorem hc1266957 : (K28Cubic.c1 : ZMod 266957) ≠ 0 := by decide
theorem hpExp266957 : ¬ 266957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266971 : Nat.Prime 266971 := by norm_num
theorem hc1266971 : (K28Cubic.c1 : ZMod 266971) ≠ 0 := by decide
theorem hpExp266971 : ¬ 266971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266977 : Nat.Prime 266977 := by norm_num
theorem hc1266977 : (K28Cubic.c1 : ZMod 266977) ≠ 0 := by decide
theorem hpExp266977 : ¬ 266977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266993 : Nat.Prime 266993 := by norm_num
theorem hc1266993 : (K28Cubic.c1 : ZMod 266993) ≠ 0 := by decide
theorem hpExp266993 : ¬ 266993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266999 : Nat.Prime 266999 := by norm_num
theorem hc1266999 : (K28Cubic.c1 : ZMod 266999) ≠ 0 := by decide
theorem hpExp266999 : ¬ 266999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267037 : Nat.Prime 267037 := by norm_num
theorem hc1267037 : (K28Cubic.c1 : ZMod 267037) ≠ 0 := by decide
theorem hpExp267037 : ¬ 267037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267049 : Nat.Prime 267049 := by norm_num
theorem hc1267049 : (K28Cubic.c1 : ZMod 267049) ≠ 0 := by decide
theorem hpExp267049 : ¬ 267049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267133 : Nat.Prime 267133 := by norm_num
theorem hc1267133 : (K28Cubic.c1 : ZMod 267133) ≠ 0 := by decide
theorem hpExp267133 : ¬ 267133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267139 : Nat.Prime 267139 := by norm_num
theorem hc1267139 : (K28Cubic.c1 : ZMod 267139) ≠ 0 := by decide
theorem hpExp267139 : ¬ 267139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267143 : Nat.Prime 267143 := by norm_num
theorem hc1267143 : (K28Cubic.c1 : ZMod 267143) ≠ 0 := by decide
theorem hpExp267143 : ¬ 267143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267193 : Nat.Prime 267193 := by norm_num
theorem hc1267193 : (K28Cubic.c1 : ZMod 267193) ≠ 0 := by decide
theorem hpExp267193 : ¬ 267193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267199 : Nat.Prime 267199 := by norm_num
theorem hc1267199 : (K28Cubic.c1 : ZMod 267199) ≠ 0 := by decide
theorem hpExp267199 : ¬ 267199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267217 : Nat.Prime 267217 := by norm_num
theorem hc1267217 : (K28Cubic.c1 : ZMod 267217) ≠ 0 := by decide
theorem hpExp267217 : ¬ 267217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267229 : Nat.Prime 267229 := by norm_num
theorem hc1267229 : (K28Cubic.c1 : ZMod 267229) ≠ 0 := by decide
theorem hpExp267229 : ¬ 267229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267233 : Nat.Prime 267233 := by norm_num
theorem hc1267233 : (K28Cubic.c1 : ZMod 267233) ≠ 0 := by decide
theorem hpExp267233 : ¬ 267233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267259 : Nat.Prime 267259 := by norm_num
theorem hc1267259 : (K28Cubic.c1 : ZMod 267259) ≠ 0 := by decide
theorem hpExp267259 : ¬ 267259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267271 : Nat.Prime 267271 := by norm_num
theorem hc1267271 : (K28Cubic.c1 : ZMod 267271) ≠ 0 := by decide
theorem hpExp267271 : ¬ 267271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267299 : Nat.Prime 267299 := by norm_num
theorem hc1267299 : (K28Cubic.c1 : ZMod 267299) ≠ 0 := by decide
theorem hpExp267299 : ¬ 267299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267307 : Nat.Prime 267307 := by norm_num
theorem hc1267307 : (K28Cubic.c1 : ZMod 267307) ≠ 0 := by decide
theorem hpExp267307 : ¬ 267307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267317 : Nat.Prime 267317 := by norm_num
theorem hc1267317 : (K28Cubic.c1 : ZMod 267317) ≠ 0 := by decide
theorem hpExp267317 : ¬ 267317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267341 : Nat.Prime 267341 := by norm_num
theorem hc1267341 : (K28Cubic.c1 : ZMod 267341) ≠ 0 := by decide
theorem hpExp267341 : ¬ 267341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267353 : Nat.Prime 267353 := by norm_num
theorem hc1267353 : (K28Cubic.c1 : ZMod 267353) ≠ 0 := by decide
theorem hpExp267353 : ¬ 267353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267373 : Nat.Prime 267373 := by norm_num
theorem hc1267373 : (K28Cubic.c1 : ZMod 267373) ≠ 0 := by decide
theorem hpExp267373 : ¬ 267373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267389 : Nat.Prime 267389 := by norm_num
theorem hc1267389 : (K28Cubic.c1 : ZMod 267389) ≠ 0 := by decide
theorem hpExp267389 : ¬ 267389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267391 : Nat.Prime 267391 := by norm_num
theorem hc1267391 : (K28Cubic.c1 : ZMod 267391) ≠ 0 := by decide
theorem hpExp267391 : ¬ 267391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267413 : Nat.Prime 267413 := by norm_num
theorem hc1267413 : (K28Cubic.c1 : ZMod 267413) ≠ 0 := by decide
theorem hpExp267413 : ¬ 267413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267419 : Nat.Prime 267419 := by norm_num
theorem hc1267419 : (K28Cubic.c1 : ZMod 267419) ≠ 0 := by decide
theorem hpExp267419 : ¬ 267419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267431 : Nat.Prime 267431 := by norm_num
theorem hc1267431 : (K28Cubic.c1 : ZMod 267431) ≠ 0 := by decide
theorem hpExp267431 : ¬ 267431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267433 : Nat.Prime 267433 := by norm_num
theorem hc1267433 : (K28Cubic.c1 : ZMod 267433) ≠ 0 := by decide
theorem hpExp267433 : ¬ 267433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267469 : Nat.Prime 267469 := by norm_num
theorem hc1267469 : (K28Cubic.c1 : ZMod 267469) ≠ 0 := by decide
theorem hpExp267469 : ¬ 267469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267479 : Nat.Prime 267479 := by norm_num
theorem hc1267479 : (K28Cubic.c1 : ZMod 267479) ≠ 0 := by decide
theorem hpExp267479 : ¬ 267479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267481 : Nat.Prime 267481 := by norm_num
theorem hc1267481 : (K28Cubic.c1 : ZMod 267481) ≠ 0 := by decide
theorem hpExp267481 : ¬ 267481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267511 : Nat.Prime 267511 := by norm_num
theorem hc1267511 : (K28Cubic.c1 : ZMod 267511) ≠ 0 := by decide
theorem hpExp267511 : ¬ 267511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267517 : Nat.Prime 267517 := by norm_num
theorem hc1267517 : (K28Cubic.c1 : ZMod 267517) ≠ 0 := by decide
theorem hpExp267517 : ¬ 267517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267521 : Nat.Prime 267521 := by norm_num
theorem hc1267521 : (K28Cubic.c1 : ZMod 267521) ≠ 0 := by decide
theorem hpExp267521 : ¬ 267521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267551 : Nat.Prime 267551 := by norm_num
theorem hc1267551 : (K28Cubic.c1 : ZMod 267551) ≠ 0 := by decide
theorem hpExp267551 : ¬ 267551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267569 : Nat.Prime 267569 := by norm_num
theorem hc1267569 : (K28Cubic.c1 : ZMod 267569) ≠ 0 := by decide
theorem hpExp267569 : ¬ 267569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267581 : Nat.Prime 267581 := by norm_num
theorem hc1267581 : (K28Cubic.c1 : ZMod 267581) ≠ 0 := by decide
theorem hpExp267581 : ¬ 267581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267587 : Nat.Prime 267587 := by norm_num
theorem hc1267587 : (K28Cubic.c1 : ZMod 267587) ≠ 0 := by decide
theorem hpExp267587 : ¬ 267587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267601 : Nat.Prime 267601 := by norm_num
theorem hc1267601 : (K28Cubic.c1 : ZMod 267601) ≠ 0 := by decide
theorem hpExp267601 : ¬ 267601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267611 : Nat.Prime 267611 := by norm_num
theorem hc1267611 : (K28Cubic.c1 : ZMod 267611) ≠ 0 := by decide
theorem hpExp267611 : ¬ 267611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267613 : Nat.Prime 267613 := by norm_num
theorem hc1267613 : (K28Cubic.c1 : ZMod 267613) ≠ 0 := by decide
theorem hpExp267613 : ¬ 267613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267629 : Nat.Prime 267629 := by norm_num
theorem hc1267629 : (K28Cubic.c1 : ZMod 267629) ≠ 0 := by decide
theorem hpExp267629 : ¬ 267629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267643 : Nat.Prime 267643 := by norm_num
theorem hc1267643 : (K28Cubic.c1 : ZMod 267643) ≠ 0 := by decide
theorem hpExp267643 : ¬ 267643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267649 : Nat.Prime 267649 := by norm_num
theorem hc1267649 : (K28Cubic.c1 : ZMod 267649) ≠ 0 := by decide
theorem hpExp267649 : ¬ 267649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267661 : Nat.Prime 267661 := by norm_num
theorem hc1267661 : (K28Cubic.c1 : ZMod 267661) ≠ 0 := by decide
theorem hpExp267661 : ¬ 267661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267667 : Nat.Prime 267667 := by norm_num
theorem hc1267667 : (K28Cubic.c1 : ZMod 267667) ≠ 0 := by decide
theorem hpExp267667 : ¬ 267667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267677 : Nat.Prime 267677 := by norm_num
theorem hc1267677 : (K28Cubic.c1 : ZMod 267677) ≠ 0 := by decide
theorem hpExp267677 : ¬ 267677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267679 : Nat.Prime 267679 := by norm_num
theorem hc1267679 : (K28Cubic.c1 : ZMod 267679) ≠ 0 := by decide
theorem hpExp267679 : ¬ 267679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267721 : Nat.Prime 267721 := by norm_num
theorem hc1267721 : (K28Cubic.c1 : ZMod 267721) ≠ 0 := by decide
theorem hpExp267721 : ¬ 267721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267727 : Nat.Prime 267727 := by norm_num
theorem hc1267727 : (K28Cubic.c1 : ZMod 267727) ≠ 0 := by decide
theorem hpExp267727 : ¬ 267727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267737 : Nat.Prime 267737 := by norm_num
theorem hc1267737 : (K28Cubic.c1 : ZMod 267737) ≠ 0 := by decide
theorem hpExp267737 : ¬ 267737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267763 : Nat.Prime 267763 := by norm_num
theorem hc1267763 : (K28Cubic.c1 : ZMod 267763) ≠ 0 := by decide
theorem hpExp267763 : ¬ 267763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267781 : Nat.Prime 267781 := by norm_num
theorem hc1267781 : (K28Cubic.c1 : ZMod 267781) ≠ 0 := by decide
theorem hpExp267781 : ¬ 267781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267803 : Nat.Prime 267803 := by norm_num
theorem hc1267803 : (K28Cubic.c1 : ZMod 267803) ≠ 0 := by decide
theorem hpExp267803 : ¬ 267803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267811 : Nat.Prime 267811 := by norm_num
theorem hc1267811 : (K28Cubic.c1 : ZMod 267811) ≠ 0 := by decide
theorem hpExp267811 : ¬ 267811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267829 : Nat.Prime 267829 := by norm_num
theorem hc1267829 : (K28Cubic.c1 : ZMod 267829) ≠ 0 := by decide
theorem hpExp267829 : ¬ 267829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267833 : Nat.Prime 267833 := by norm_num
theorem hc1267833 : (K28Cubic.c1 : ZMod 267833) ≠ 0 := by decide
theorem hpExp267833 : ¬ 267833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267857 : Nat.Prime 267857 := by norm_num
theorem hc1267857 : (K28Cubic.c1 : ZMod 267857) ≠ 0 := by decide
theorem hpExp267857 : ¬ 267857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267877 : Nat.Prime 267877 := by norm_num
theorem hc1267877 : (K28Cubic.c1 : ZMod 267877) ≠ 0 := by decide
theorem hpExp267877 : ¬ 267877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267887 : Nat.Prime 267887 := by norm_num
theorem hc1267887 : (K28Cubic.c1 : ZMod 267887) ≠ 0 := by decide
theorem hpExp267887 : ¬ 267887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267893 : Nat.Prime 267893 := by norm_num
theorem hc1267893 : (K28Cubic.c1 : ZMod 267893) ≠ 0 := by decide
theorem hpExp267893 : ¬ 267893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267899 : Nat.Prime 267899 := by norm_num
theorem hc1267899 : (K28Cubic.c1 : ZMod 267899) ≠ 0 := by decide
theorem hpExp267899 : ¬ 267899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267907 : Nat.Prime 267907 := by norm_num
theorem hc1267907 : (K28Cubic.c1 : ZMod 267907) ≠ 0 := by decide
theorem hpExp267907 : ¬ 267907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267913 : Nat.Prime 267913 := by norm_num
theorem hc1267913 : (K28Cubic.c1 : ZMod 267913) ≠ 0 := by decide
theorem hpExp267913 : ¬ 267913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267929 : Nat.Prime 267929 := by norm_num
theorem hc1267929 : (K28Cubic.c1 : ZMod 267929) ≠ 0 := by decide
theorem hpExp267929 : ¬ 267929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267959 : Nat.Prime 267959 := by norm_num
theorem hc1267959 : (K28Cubic.c1 : ZMod 267959) ≠ 0 := by decide
theorem hpExp267959 : ¬ 267959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp267961 : Nat.Prime 267961 := by norm_num
theorem hc1267961 : (K28Cubic.c1 : ZMod 267961) ≠ 0 := by decide
theorem hpExp267961 : ¬ 267961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 267961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268013 : Nat.Prime 268013 := by norm_num
theorem hc1268013 : (K28Cubic.c1 : ZMod 268013) ≠ 0 := by decide
theorem hpExp268013 : ¬ 268013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268043 : Nat.Prime 268043 := by norm_num
theorem hc1268043 : (K28Cubic.c1 : ZMod 268043) ≠ 0 := by decide
theorem hpExp268043 : ¬ 268043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268049 : Nat.Prime 268049 := by norm_num
theorem hc1268049 : (K28Cubic.c1 : ZMod 268049) ≠ 0 := by decide
theorem hpExp268049 : ¬ 268049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268063 : Nat.Prime 268063 := by norm_num
theorem hc1268063 : (K28Cubic.c1 : ZMod 268063) ≠ 0 := by decide
theorem hpExp268063 : ¬ 268063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268091 : Nat.Prime 268091 := by norm_num
theorem hc1268091 : (K28Cubic.c1 : ZMod 268091) ≠ 0 := by decide
theorem hpExp268091 : ¬ 268091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268133 : Nat.Prime 268133 := by norm_num
theorem hc1268133 : (K28Cubic.c1 : ZMod 268133) ≠ 0 := by decide
theorem hpExp268133 : ¬ 268133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268153 : Nat.Prime 268153 := by norm_num
theorem hc1268153 : (K28Cubic.c1 : ZMod 268153) ≠ 0 := by decide
theorem hpExp268153 : ¬ 268153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268171 : Nat.Prime 268171 := by norm_num
theorem hc1268171 : (K28Cubic.c1 : ZMod 268171) ≠ 0 := by decide
theorem hpExp268171 : ¬ 268171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268189 : Nat.Prime 268189 := by norm_num
theorem hc1268189 : (K28Cubic.c1 : ZMod 268189) ≠ 0 := by decide
theorem hpExp268189 : ¬ 268189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268199 : Nat.Prime 268199 := by norm_num
theorem hc1268199 : (K28Cubic.c1 : ZMod 268199) ≠ 0 := by decide
theorem hpExp268199 : ¬ 268199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268207 : Nat.Prime 268207 := by norm_num
theorem hc1268207 : (K28Cubic.c1 : ZMod 268207) ≠ 0 := by decide
theorem hpExp268207 : ¬ 268207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268211 : Nat.Prime 268211 := by norm_num
theorem hc1268211 : (K28Cubic.c1 : ZMod 268211) ≠ 0 := by decide
theorem hpExp268211 : ¬ 268211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268237 : Nat.Prime 268237 := by norm_num
theorem hc1268237 : (K28Cubic.c1 : ZMod 268237) ≠ 0 := by decide
theorem hpExp268237 : ¬ 268237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268253 : Nat.Prime 268253 := by norm_num
theorem hc1268253 : (K28Cubic.c1 : ZMod 268253) ≠ 0 := by decide
theorem hpExp268253 : ¬ 268253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268283 : Nat.Prime 268283 := by norm_num
theorem hc1268283 : (K28Cubic.c1 : ZMod 268283) ≠ 0 := by decide
theorem hpExp268283 : ¬ 268283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268291 : Nat.Prime 268291 := by norm_num
theorem hc1268291 : (K28Cubic.c1 : ZMod 268291) ≠ 0 := by decide
theorem hpExp268291 : ¬ 268291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268403 : Nat.Prime 268403 := by norm_num
theorem hc1268403 : (K28Cubic.c1 : ZMod 268403) ≠ 0 := by decide
theorem hpExp268403 : ¬ 268403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268439 : Nat.Prime 268439 := by norm_num
theorem hc1268439 : (K28Cubic.c1 : ZMod 268439) ≠ 0 := by decide
theorem hpExp268439 : ¬ 268439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268459 : Nat.Prime 268459 := by norm_num
theorem hc1268459 : (K28Cubic.c1 : ZMod 268459) ≠ 0 := by decide
theorem hpExp268459 : ¬ 268459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268487 : Nat.Prime 268487 := by norm_num
theorem hc1268487 : (K28Cubic.c1 : ZMod 268487) ≠ 0 := by decide
theorem hpExp268487 : ¬ 268487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268501 : Nat.Prime 268501 := by norm_num
theorem hc1268501 : (K28Cubic.c1 : ZMod 268501) ≠ 0 := by decide
theorem hpExp268501 : ¬ 268501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268507 : Nat.Prime 268507 := by norm_num
theorem hc1268507 : (K28Cubic.c1 : ZMod 268507) ≠ 0 := by decide
theorem hpExp268507 : ¬ 268507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268517 : Nat.Prime 268517 := by norm_num
theorem hc1268517 : (K28Cubic.c1 : ZMod 268517) ≠ 0 := by decide
theorem hpExp268517 : ¬ 268517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268519 : Nat.Prime 268519 := by norm_num
theorem hc1268519 : (K28Cubic.c1 : ZMod 268519) ≠ 0 := by decide
theorem hpExp268519 : ¬ 268519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268537 : Nat.Prime 268537 := by norm_num
theorem hc1268537 : (K28Cubic.c1 : ZMod 268537) ≠ 0 := by decide
theorem hpExp268537 : ¬ 268537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268547 : Nat.Prime 268547 := by norm_num
theorem hc1268547 : (K28Cubic.c1 : ZMod 268547) ≠ 0 := by decide
theorem hpExp268547 : ¬ 268547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268573 : Nat.Prime 268573 := by norm_num
theorem hc1268573 : (K28Cubic.c1 : ZMod 268573) ≠ 0 := by decide
theorem hpExp268573 : ¬ 268573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268613 : Nat.Prime 268613 := by norm_num
theorem hc1268613 : (K28Cubic.c1 : ZMod 268613) ≠ 0 := by decide
theorem hpExp268613 : ¬ 268613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268637 : Nat.Prime 268637 := by norm_num
theorem hc1268637 : (K28Cubic.c1 : ZMod 268637) ≠ 0 := by decide
theorem hpExp268637 : ¬ 268637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268643 : Nat.Prime 268643 := by norm_num
theorem hc1268643 : (K28Cubic.c1 : ZMod 268643) ≠ 0 := by decide
theorem hpExp268643 : ¬ 268643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268661 : Nat.Prime 268661 := by norm_num
theorem hc1268661 : (K28Cubic.c1 : ZMod 268661) ≠ 0 := by decide
theorem hpExp268661 : ¬ 268661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268693 : Nat.Prime 268693 := by norm_num
theorem hc1268693 : (K28Cubic.c1 : ZMod 268693) ≠ 0 := by decide
theorem hpExp268693 : ¬ 268693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268721 : Nat.Prime 268721 := by norm_num
theorem hc1268721 : (K28Cubic.c1 : ZMod 268721) ≠ 0 := by decide
theorem hpExp268721 : ¬ 268721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268733 : Nat.Prime 268733 := by norm_num
theorem hc1268733 : (K28Cubic.c1 : ZMod 268733) ≠ 0 := by decide
theorem hpExp268733 : ¬ 268733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268747 : Nat.Prime 268747 := by norm_num
theorem hc1268747 : (K28Cubic.c1 : ZMod 268747) ≠ 0 := by decide
theorem hpExp268747 : ¬ 268747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268757 : Nat.Prime 268757 := by norm_num
theorem hc1268757 : (K28Cubic.c1 : ZMod 268757) ≠ 0 := by decide
theorem hpExp268757 : ¬ 268757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268759 : Nat.Prime 268759 := by norm_num
theorem hc1268759 : (K28Cubic.c1 : ZMod 268759) ≠ 0 := by decide
theorem hpExp268759 : ¬ 268759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268771 : Nat.Prime 268771 := by norm_num
theorem hc1268771 : (K28Cubic.c1 : ZMod 268771) ≠ 0 := by decide
theorem hpExp268771 : ¬ 268771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268777 : Nat.Prime 268777 := by norm_num
theorem hc1268777 : (K28Cubic.c1 : ZMod 268777) ≠ 0 := by decide
theorem hpExp268777 : ¬ 268777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268781 : Nat.Prime 268781 := by norm_num
theorem hc1268781 : (K28Cubic.c1 : ZMod 268781) ≠ 0 := by decide
theorem hpExp268781 : ¬ 268781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268783 : Nat.Prime 268783 := by norm_num
theorem hc1268783 : (K28Cubic.c1 : ZMod 268783) ≠ 0 := by decide
theorem hpExp268783 : ¬ 268783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268789 : Nat.Prime 268789 := by norm_num
theorem hc1268789 : (K28Cubic.c1 : ZMod 268789) ≠ 0 := by decide
theorem hpExp268789 : ¬ 268789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268813 : Nat.Prime 268813 := by norm_num
theorem hc1268813 : (K28Cubic.c1 : ZMod 268813) ≠ 0 := by decide
theorem hpExp268813 : ¬ 268813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268817 : Nat.Prime 268817 := by norm_num
theorem hc1268817 : (K28Cubic.c1 : ZMod 268817) ≠ 0 := by decide
theorem hpExp268817 : ¬ 268817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268819 : Nat.Prime 268819 := by norm_num
theorem hc1268819 : (K28Cubic.c1 : ZMod 268819) ≠ 0 := by decide
theorem hpExp268819 : ¬ 268819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268823 : Nat.Prime 268823 := by norm_num
theorem hc1268823 : (K28Cubic.c1 : ZMod 268823) ≠ 0 := by decide
theorem hpExp268823 : ¬ 268823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268841 : Nat.Prime 268841 := by norm_num
theorem hc1268841 : (K28Cubic.c1 : ZMod 268841) ≠ 0 := by decide
theorem hpExp268841 : ¬ 268841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268861 : Nat.Prime 268861 := by norm_num
theorem hc1268861 : (K28Cubic.c1 : ZMod 268861) ≠ 0 := by decide
theorem hpExp268861 : ¬ 268861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268883 : Nat.Prime 268883 := by norm_num
theorem hc1268883 : (K28Cubic.c1 : ZMod 268883) ≠ 0 := by decide
theorem hpExp268883 : ¬ 268883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268897 : Nat.Prime 268897 := by norm_num
theorem hc1268897 : (K28Cubic.c1 : ZMod 268897) ≠ 0 := by decide
theorem hpExp268897 : ¬ 268897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268909 : Nat.Prime 268909 := by norm_num
theorem hc1268909 : (K28Cubic.c1 : ZMod 268909) ≠ 0 := by decide
theorem hpExp268909 : ¬ 268909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268921 : Nat.Prime 268921 := by norm_num
theorem hc1268921 : (K28Cubic.c1 : ZMod 268921) ≠ 0 := by decide
theorem hpExp268921 : ¬ 268921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268937 : Nat.Prime 268937 := by norm_num
theorem hc1268937 : (K28Cubic.c1 : ZMod 268937) ≠ 0 := by decide
theorem hpExp268937 : ¬ 268937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268973 : Nat.Prime 268973 := by norm_num
theorem hc1268973 : (K28Cubic.c1 : ZMod 268973) ≠ 0 := by decide
theorem hpExp268973 : ¬ 268973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268979 : Nat.Prime 268979 := by norm_num
theorem hc1268979 : (K28Cubic.c1 : ZMod 268979) ≠ 0 := by decide
theorem hpExp268979 : ¬ 268979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268993 : Nat.Prime 268993 := by norm_num
theorem hc1268993 : (K28Cubic.c1 : ZMod 268993) ≠ 0 := by decide
theorem hpExp268993 : ¬ 268993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268997 : Nat.Prime 268997 := by norm_num
theorem hc1268997 : (K28Cubic.c1 : ZMod 268997) ≠ 0 := by decide
theorem hpExp268997 : ¬ 268997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp268999 : Nat.Prime 268999 := by norm_num
theorem hc1268999 : (K28Cubic.c1 : ZMod 268999) ≠ 0 := by decide
theorem hpExp268999 : ¬ 268999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 268999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269039 : Nat.Prime 269039 := by norm_num
theorem hc1269039 : (K28Cubic.c1 : ZMod 269039) ≠ 0 := by decide
theorem hpExp269039 : ¬ 269039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269057 : Nat.Prime 269057 := by norm_num
theorem hc1269057 : (K28Cubic.c1 : ZMod 269057) ≠ 0 := by decide
theorem hpExp269057 : ¬ 269057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp269063 : Nat.Prime 269063 := by norm_num
theorem hc1269063 : (K28Cubic.c1 : ZMod 269063) ≠ 0 := by decide
theorem hpExp269063 : ¬ 269063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block23296

/-- Raw-root certificates 23296 through 23551; original columns are stored explicitly. -/
def cert23296 : Fin 256 → RootCert := ![
  { original := ⟨23313, by norm_num⟩, p := 266089, hp := Block23296.hp266089, r := 156028, t := 137887, hrt := by decide, hc1 := Block23296.hc1266089, hpExp := Block23296.hpExp266089, ht := by decide },
  { original := ⟨23314, by norm_num⟩, p := 266093, hp := Block23296.hp266093, r := 153585, t := 232442, hrt := by decide, hc1 := Block23296.hc1266093, hpExp := Block23296.hpExp266093, ht := by decide },
  { original := ⟨23315, by norm_num⟩, p := 266093, hp := Block23296.hp266093, r := 154804, t := 14383, hrt := by decide, hc1 := Block23296.hc1266093, hpExp := Block23296.hpExp266093, ht := by decide },
  { original := ⟨23316, by norm_num⟩, p := 266093, hp := Block23296.hp266093, r := 199118, t := 19268, hrt := by decide, hc1 := Block23296.hc1266093, hpExp := Block23296.hpExp266093, ht := by decide },
  { original := ⟨23317, by norm_num⟩, p := 266099, hp := Block23296.hp266099, r := 127520, t := 3309, hrt := by decide, hc1 := Block23296.hc1266099, hpExp := Block23296.hpExp266099, ht := by decide },
  { original := ⟨23318, by norm_num⟩, p := 266111, hp := Block23296.hp266111, r := 141965, t := 87252, hrt := by decide, hc1 := Block23296.hc1266111, hpExp := Block23296.hpExp266111, ht := by decide },
  { original := ⟨23319, by norm_num⟩, p := 266117, hp := Block23296.hp266117, r := 220768, t := 167335, hrt := by decide, hc1 := Block23296.hc1266117, hpExp := Block23296.hpExp266117, ht := by decide },
  { original := ⟨23320, by norm_num⟩, p := 266159, hp := Block23296.hp266159, r := 156268, t := 194103, hrt := by decide, hc1 := Block23296.hc1266159, hpExp := Block23296.hpExp266159, ht := by decide },
  { original := ⟨23321, by norm_num⟩, p := 266183, hp := Block23296.hp266183, r := 35960, t := 231318, hrt := by decide, hc1 := Block23296.hc1266183, hpExp := Block23296.hpExp266183, ht := by decide },
  { original := ⟨23322, by norm_num⟩, p := 266183, hp := Block23296.hp266183, r := 191351, t := 163759, hrt := by decide, hc1 := Block23296.hc1266183, hpExp := Block23296.hpExp266183, ht := by decide },
  { original := ⟨23323, by norm_num⟩, p := 266183, hp := Block23296.hp266183, r := 194773, t := 137289, hrt := by decide, hc1 := Block23296.hc1266183, hpExp := Block23296.hpExp266183, ht := by decide },
  { original := ⟨23324, by norm_num⟩, p := 266221, hp := Block23296.hp266221, r := 26495, t := 139668, hrt := by decide, hc1 := Block23296.hc1266221, hpExp := Block23296.hpExp266221, ht := by decide },
  { original := ⟨23325, by norm_num⟩, p := 266239, hp := Block23296.hp266239, r := 247914, t := 264789, hrt := by decide, hc1 := Block23296.hc1266239, hpExp := Block23296.hpExp266239, ht := by decide },
  { original := ⟨23326, by norm_num⟩, p := 266261, hp := Block23296.hp266261, r := 182062, t := 244231, hrt := by decide, hc1 := Block23296.hc1266261, hpExp := Block23296.hpExp266261, ht := by decide },
  { original := ⟨23327, by norm_num⟩, p := 266269, hp := Block23296.hp266269, r := 3311, t := 112612, hrt := by decide, hc1 := Block23296.hc1266269, hpExp := Block23296.hpExp266269, ht := by decide },
  { original := ⟨23328, by norm_num⟩, p := 266269, hp := Block23296.hp266269, r := 87798, t := 63197, hrt := by decide, hc1 := Block23296.hc1266269, hpExp := Block23296.hpExp266269, ht := by decide },
  { original := ⟨23329, by norm_num⟩, p := 266269, hp := Block23296.hp266269, r := 214283, t := 90460, hrt := by decide, hc1 := Block23296.hc1266269, hpExp := Block23296.hpExp266269, ht := by decide },
  { original := ⟨23330, by norm_num⟩, p := 266281, hp := Block23296.hp266281, r := 130044, t := 64777, hrt := by decide, hc1 := Block23296.hc1266281, hpExp := Block23296.hpExp266281, ht := by decide },
  { original := ⟨23331, by norm_num⟩, p := 266281, hp := Block23296.hp266281, r := 149863, t := 115321, hrt := by decide, hc1 := Block23296.hc1266281, hpExp := Block23296.hpExp266281, ht := by decide },
  { original := ⟨23332, by norm_num⟩, p := 266281, hp := Block23296.hp266281, r := 246364, t := 86183, hrt := by decide, hc1 := Block23296.hc1266281, hpExp := Block23296.hpExp266281, ht := by decide },
  { original := ⟨23333, by norm_num⟩, p := 266293, hp := Block23296.hp266293, r := 190282, t := 66330, hrt := by decide, hc1 := Block23296.hc1266293, hpExp := Block23296.hpExp266293, ht := by decide },
  { original := ⟨23334, by norm_num⟩, p := 266297, hp := Block23296.hp266297, r := 132142, t := 31265, hrt := by decide, hc1 := Block23296.hc1266297, hpExp := Block23296.hpExp266297, ht := by decide },
  { original := ⟨23335, by norm_num⟩, p := 266333, hp := Block23296.hp266333, r := 189649, t := 97614, hrt := by decide, hc1 := Block23296.hc1266333, hpExp := Block23296.hpExp266333, ht := by decide },
  { original := ⟨23336, by norm_num⟩, p := 266353, hp := Block23296.hp266353, r := 132500, t := 64054, hrt := by decide, hc1 := Block23296.hc1266353, hpExp := Block23296.hpExp266353, ht := by decide },
  { original := ⟨23337, by norm_num⟩, p := 266359, hp := Block23296.hp266359, r := 219243, t := 215859, hrt := by decide, hc1 := Block23296.hc1266359, hpExp := Block23296.hpExp266359, ht := by decide },
  { original := ⟨23338, by norm_num⟩, p := 266369, hp := Block23296.hp266369, r := 75547, t := 32501, hrt := by decide, hc1 := Block23296.hc1266369, hpExp := Block23296.hpExp266369, ht := by decide },
  { original := ⟨23339, by norm_num⟩, p := 266369, hp := Block23296.hp266369, r := 108350, t := 28194, hrt := by decide, hc1 := Block23296.hc1266369, hpExp := Block23296.hpExp266369, ht := by decide },
  { original := ⟨23340, by norm_num⟩, p := 266369, hp := Block23296.hp266369, r := 126815, t := 205674, hrt := by decide, hc1 := Block23296.hc1266369, hpExp := Block23296.hpExp266369, ht := by decide },
  { original := ⟨23341, by norm_num⟩, p := 266381, hp := Block23296.hp266381, r := 131872, t := 116289, hrt := by decide, hc1 := Block23296.hc1266381, hpExp := Block23296.hpExp266381, ht := by decide },
  { original := ⟨23342, by norm_num⟩, p := 266401, hp := Block23296.hp266401, r := 3780, t := 236110, hrt := by decide, hc1 := Block23296.hc1266401, hpExp := Block23296.hpExp266401, ht := by decide },
  { original := ⟨23343, by norm_num⟩, p := 266411, hp := Block23296.hp266411, r := 55107, t := 85210, hrt := by decide, hc1 := Block23296.hc1266411, hpExp := Block23296.hpExp266411, ht := by decide },
  { original := ⟨23344, by norm_num⟩, p := 266447, hp := Block23296.hp266447, r := 87197, t := 33655, hrt := by decide, hc1 := Block23296.hc1266447, hpExp := Block23296.hpExp266447, ht := by decide },
  { original := ⟨23345, by norm_num⟩, p := 266489, hp := Block23296.hp266489, r := 86481, t := 249534, hrt := by decide, hc1 := Block23296.hc1266489, hpExp := Block23296.hpExp266489, ht := by decide },
  { original := ⟨23346, by norm_num⟩, p := 266489, hp := Block23296.hp266489, r := 242848, t := 227661, hrt := by decide, hc1 := Block23296.hc1266489, hpExp := Block23296.hpExp266489, ht := by decide },
  { original := ⟨23347, by norm_num⟩, p := 266489, hp := Block23296.hp266489, r := 251186, t := 55783, hrt := by decide, hc1 := Block23296.hc1266489, hpExp := Block23296.hpExp266489, ht := by decide },
  { original := ⟨23348, by norm_num⟩, p := 266491, hp := Block23296.hp266491, r := 90203, t := 189309, hrt := by decide, hc1 := Block23296.hc1266491, hpExp := Block23296.hpExp266491, ht := by decide },
  { original := ⟨23349, by norm_num⟩, p := 266549, hp := Block23296.hp266549, r := 101968, t := 163261, hrt := by decide, hc1 := Block23296.hc1266549, hpExp := Block23296.hpExp266549, ht := by decide },
  { original := ⟨23350, by norm_num⟩, p := 266587, hp := Block23296.hp266587, r := 226386, t := 208185, hrt := by decide, hc1 := Block23296.hc1266587, hpExp := Block23296.hpExp266587, ht := by decide },
  { original := ⟨23351, by norm_num⟩, p := 266663, hp := Block23296.hp266663, r := 33195, t := 259279, hrt := by decide, hc1 := Block23296.hc1266663, hpExp := Block23296.hpExp266663, ht := by decide },
  { original := ⟨23352, by norm_num⟩, p := 266671, hp := Block23296.hp266671, r := 4532, t := 200280, hrt := by decide, hc1 := Block23296.hc1266671, hpExp := Block23296.hpExp266671, ht := by decide },
  { original := ⟨23353, by norm_num⟩, p := 266677, hp := Block23296.hp266677, r := 90839, t := 213894, hrt := by decide, hc1 := Block23296.hc1266677, hpExp := Block23296.hpExp266677, ht := by decide },
  { original := ⟨23354, by norm_num⟩, p := 266677, hp := Block23296.hp266677, r := 154065, t := 2219, hrt := by decide, hc1 := Block23296.hc1266677, hpExp := Block23296.hpExp266677, ht := by decide },
  { original := ⟨23355, by norm_num⟩, p := 266677, hp := Block23296.hp266677, r := 249086, t := 50564, hrt := by decide, hc1 := Block23296.hc1266677, hpExp := Block23296.hpExp266677, ht := by decide },
  { original := ⟨23356, by norm_num⟩, p := 266681, hp := Block23296.hp266681, r := 27766, t := 28458, hrt := by decide, hc1 := Block23296.hc1266681, hpExp := Block23296.hpExp266681, ht := by decide },
  { original := ⟨23357, by norm_num⟩, p := 266681, hp := Block23296.hp266681, r := 65308, t := 29061, hrt := by decide, hc1 := Block23296.hc1266681, hpExp := Block23296.hpExp266681, ht := by decide },
  { original := ⟨23358, by norm_num⟩, p := 266681, hp := Block23296.hp266681, r := 247388, t := 209162, hrt := by decide, hc1 := Block23296.hc1266681, hpExp := Block23296.hpExp266681, ht := by decide },
  { original := ⟨23359, by norm_num⟩, p := 266683, hp := Block23296.hp266683, r := 173306, t := 110670, hrt := by decide, hc1 := Block23296.hc1266683, hpExp := Block23296.hpExp266683, ht := by decide },
  { original := ⟨23360, by norm_num⟩, p := 266689, hp := Block23296.hp266689, r := 29882, t := 10694, hrt := by decide, hc1 := Block23296.hc1266689, hpExp := Block23296.hpExp266689, ht := by decide },
  { original := ⟨23361, by norm_num⟩, p := 266759, hp := Block23296.hp266759, r := 680, t := 36520, hrt := by decide, hc1 := Block23296.hc1266759, hpExp := Block23296.hpExp266759, ht := by decide },
  { original := ⟨23362, by norm_num⟩, p := 266759, hp := Block23296.hp266759, r := 79017, t := 185283, hrt := by decide, hc1 := Block23296.hc1266759, hpExp := Block23296.hpExp266759, ht := by decide },
  { original := ⟨23363, by norm_num⟩, p := 266759, hp := Block23296.hp266759, r := 147734, t := 44956, hrt := by decide, hc1 := Block23296.hc1266759, hpExp := Block23296.hpExp266759, ht := by decide },
  { original := ⟨23364, by norm_num⟩, p := 266767, hp := Block23296.hp266767, r := 53174, t := 153319, hrt := by decide, hc1 := Block23296.hc1266767, hpExp := Block23296.hpExp266767, ht := by decide },
  { original := ⟨23365, by norm_num⟩, p := 266797, hp := Block23296.hp266797, r := 118070, t := 252176, hrt := by decide, hc1 := Block23296.hc1266797, hpExp := Block23296.hpExp266797, ht := by decide },
  { original := ⟨23366, by norm_num⟩, p := 266797, hp := Block23296.hp266797, r := 150283, t := 73388, hrt := by decide, hc1 := Block23296.hc1266797, hpExp := Block23296.hpExp266797, ht := by decide },
  { original := ⟨23367, by norm_num⟩, p := 266797, hp := Block23296.hp266797, r := 168013, t := 208030, hrt := by decide, hc1 := Block23296.hc1266797, hpExp := Block23296.hpExp266797, ht := by decide },
  { original := ⟨23368, by norm_num⟩, p := 266801, hp := Block23296.hp266801, r := 6897, t := 91124, hrt := by decide, hc1 := Block23296.hc1266801, hpExp := Block23296.hpExp266801, ht := by decide },
  { original := ⟨23369, by norm_num⟩, p := 266821, hp := Block23296.hp266821, r := 16101, t := 43265, hrt := by decide, hc1 := Block23296.hc1266821, hpExp := Block23296.hpExp266821, ht := by decide },
  { original := ⟨23370, by norm_num⟩, p := 266839, hp := Block23296.hp266839, r := 73708, t := 144714, hrt := by decide, hc1 := Block23296.hc1266839, hpExp := Block23296.hpExp266839, ht := by decide },
  { original := ⟨23371, by norm_num⟩, p := 266839, hp := Block23296.hp266839, r := 228678, t := 244658, hrt := by decide, hc1 := Block23296.hc1266839, hpExp := Block23296.hpExp266839, ht := by decide },
  { original := ⟨23372, by norm_num⟩, p := 266839, hp := Block23296.hp266839, r := 250847, t := 144306, hrt := by decide, hc1 := Block23296.hc1266839, hpExp := Block23296.hpExp266839, ht := by decide },
  { original := ⟨23373, by norm_num⟩, p := 266863, hp := Block23296.hp266863, r := 88672, t := 231092, hrt := by decide, hc1 := Block23296.hc1266863, hpExp := Block23296.hpExp266863, ht := by decide },
  { original := ⟨23374, by norm_num⟩, p := 266863, hp := Block23296.hp266863, r := 124319, t := 241396, hrt := by decide, hc1 := Block23296.hc1266863, hpExp := Block23296.hpExp266863, ht := by decide },
  { original := ⟨23375, by norm_num⟩, p := 266863, hp := Block23296.hp266863, r := 209601, t := 61238, hrt := by decide, hc1 := Block23296.hc1266863, hpExp := Block23296.hpExp266863, ht := by decide },
  { original := ⟨23376, by norm_num⟩, p := 266891, hp := Block23296.hp266891, r := 132238, t := 207199, hrt := by decide, hc1 := Block23296.hc1266891, hpExp := Block23296.hpExp266891, ht := by decide },
  { original := ⟨23377, by norm_num⟩, p := 266897, hp := Block23296.hp266897, r := 36405, t := 247593, hrt := by decide, hc1 := Block23296.hc1266897, hpExp := Block23296.hpExp266897, ht := by decide },
  { original := ⟨23378, by norm_num⟩, p := 266897, hp := Block23296.hp266897, r := 155939, t := 36987, hrt := by decide, hc1 := Block23296.hc1266897, hpExp := Block23296.hpExp266897, ht := by decide },
  { original := ⟨23379, by norm_num⟩, p := 266897, hp := Block23296.hp266897, r := 219811, t := 249214, hrt := by decide, hc1 := Block23296.hc1266897, hpExp := Block23296.hpExp266897, ht := by decide },
  { original := ⟨23380, by norm_num⟩, p := 266909, hp := Block23296.hp266909, r := 196480, t := 185900, hrt := by decide, hc1 := Block23296.hc1266909, hpExp := Block23296.hpExp266909, ht := by decide },
  { original := ⟨23381, by norm_num⟩, p := 266921, hp := Block23296.hp266921, r := 118987, t := 20553, hrt := by decide, hc1 := Block23296.hc1266921, hpExp := Block23296.hpExp266921, ht := by decide },
  { original := ⟨23382, by norm_num⟩, p := 266933, hp := Block23296.hp266933, r := 82292, t := 237626, hrt := by decide, hc1 := Block23296.hc1266933, hpExp := Block23296.hpExp266933, ht := by decide },
  { original := ⟨23383, by norm_num⟩, p := 266947, hp := Block23296.hp266947, r := 154095, t := 194189, hrt := by decide, hc1 := Block23296.hc1266947, hpExp := Block23296.hpExp266947, ht := by decide },
  { original := ⟨23384, by norm_num⟩, p := 266947, hp := Block23296.hp266947, r := 203152, t := 221084, hrt := by decide, hc1 := Block23296.hc1266947, hpExp := Block23296.hpExp266947, ht := by decide },
  { original := ⟨23385, by norm_num⟩, p := 266947, hp := Block23296.hp266947, r := 230629, t := 118621, hrt := by decide, hc1 := Block23296.hc1266947, hpExp := Block23296.hpExp266947, ht := by decide },
  { original := ⟨23386, by norm_num⟩, p := 266953, hp := Block23296.hp266953, r := 74971, t := 259098, hrt := by decide, hc1 := Block23296.hc1266953, hpExp := Block23296.hpExp266953, ht := by decide },
  { original := ⟨23387, by norm_num⟩, p := 266957, hp := Block23296.hp266957, r := 238915, t := 53736, hrt := by decide, hc1 := Block23296.hc1266957, hpExp := Block23296.hpExp266957, ht := by decide },
  { original := ⟨23388, by norm_num⟩, p := 266971, hp := Block23296.hp266971, r := 110043, t := 143280, hrt := by decide, hc1 := Block23296.hc1266971, hpExp := Block23296.hpExp266971, ht := by decide },
  { original := ⟨23389, by norm_num⟩, p := 266977, hp := Block23296.hp266977, r := 24328, t := 38541, hrt := by decide, hc1 := Block23296.hc1266977, hpExp := Block23296.hpExp266977, ht := by decide },
  { original := ⟨23390, by norm_num⟩, p := 266993, hp := Block23296.hp266993, r := 43853, t := 125876, hrt := by decide, hc1 := Block23296.hc1266993, hpExp := Block23296.hpExp266993, ht := by decide },
  { original := ⟨23391, by norm_num⟩, p := 266999, hp := Block23296.hp266999, r := 114437, t := 246262, hrt := by decide, hc1 := Block23296.hc1266999, hpExp := Block23296.hpExp266999, ht := by decide },
  { original := ⟨23392, by norm_num⟩, p := 267037, hp := Block23296.hp267037, r := 205008, t := 266039, hrt := by decide, hc1 := Block23296.hc1267037, hpExp := Block23296.hpExp267037, ht := by decide },
  { original := ⟨23393, by norm_num⟩, p := 267049, hp := Block23296.hp267049, r := 15467, t := 3191, hrt := by decide, hc1 := Block23296.hc1267049, hpExp := Block23296.hpExp267049, ht := by decide },
  { original := ⟨23394, by norm_num⟩, p := 267133, hp := Block23296.hp267133, r := 93237, t := 237578, hrt := by decide, hc1 := Block23296.hc1267133, hpExp := Block23296.hpExp267133, ht := by decide },
  { original := ⟨23395, by norm_num⟩, p := 267139, hp := Block23296.hp267139, r := 182411, t := 83035, hrt := by decide, hc1 := Block23296.hc1267139, hpExp := Block23296.hpExp267139, ht := by decide },
  { original := ⟨23396, by norm_num⟩, p := 267143, hp := Block23296.hp267143, r := 125306, t := 57413, hrt := by decide, hc1 := Block23296.hc1267143, hpExp := Block23296.hpExp267143, ht := by decide },
  { original := ⟨23397, by norm_num⟩, p := 267143, hp := Block23296.hp267143, r := 173638, t := 46570, hrt := by decide, hc1 := Block23296.hc1267143, hpExp := Block23296.hpExp267143, ht := by decide },
  { original := ⟨23398, by norm_num⟩, p := 267143, hp := Block23296.hp267143, r := 231938, t := 163160, hrt := by decide, hc1 := Block23296.hc1267143, hpExp := Block23296.hpExp267143, ht := by decide },
  { original := ⟨23399, by norm_num⟩, p := 267193, hp := Block23296.hp267193, r := 184780, t := 233641, hrt := by decide, hc1 := Block23296.hc1267193, hpExp := Block23296.hpExp267193, ht := by decide },
  { original := ⟨23400, by norm_num⟩, p := 267199, hp := Block23296.hp267199, r := 35730, t := 74241, hrt := by decide, hc1 := Block23296.hc1267199, hpExp := Block23296.hpExp267199, ht := by decide },
  { original := ⟨23401, by norm_num⟩, p := 267217, hp := Block23296.hp267217, r := 57343, t := 24432, hrt := by decide, hc1 := Block23296.hc1267217, hpExp := Block23296.hpExp267217, ht := by decide },
  { original := ⟨23402, by norm_num⟩, p := 267229, hp := Block23296.hp267229, r := 45260, t := 105918, hrt := by decide, hc1 := Block23296.hc1267229, hpExp := Block23296.hpExp267229, ht := by decide },
  { original := ⟨23403, by norm_num⟩, p := 267233, hp := Block23296.hp267233, r := 205744, t := 143119, hrt := by decide, hc1 := Block23296.hc1267233, hpExp := Block23296.hpExp267233, ht := by decide },
  { original := ⟨23404, by norm_num⟩, p := 267259, hp := Block23296.hp267259, r := 236944, t := 105038, hrt := by decide, hc1 := Block23296.hc1267259, hpExp := Block23296.hpExp267259, ht := by decide },
  { original := ⟨23405, by norm_num⟩, p := 267271, hp := Block23296.hp267271, r := 189417, t := 15393, hrt := by decide, hc1 := Block23296.hc1267271, hpExp := Block23296.hpExp267271, ht := by decide },
  { original := ⟨23406, by norm_num⟩, p := 267299, hp := Block23296.hp267299, r := 85270, t := 258340, hrt := by decide, hc1 := Block23296.hc1267299, hpExp := Block23296.hpExp267299, ht := by decide },
  { original := ⟨23407, by norm_num⟩, p := 267299, hp := Block23296.hp267299, r := 223697, t := 104014, hrt := by decide, hc1 := Block23296.hc1267299, hpExp := Block23296.hpExp267299, ht := by decide },
  { original := ⟨23408, by norm_num⟩, p := 267299, hp := Block23296.hp267299, r := 236586, t := 172244, hrt := by decide, hc1 := Block23296.hc1267299, hpExp := Block23296.hpExp267299, ht := by decide },
  { original := ⟨23409, by norm_num⟩, p := 267307, hp := Block23296.hp267307, r := 258244, t := 56801, hrt := by decide, hc1 := Block23296.hc1267307, hpExp := Block23296.hpExp267307, ht := by decide },
  { original := ⟨23410, by norm_num⟩, p := 267317, hp := Block23296.hp267317, r := 224274, t := 128588, hrt := by decide, hc1 := Block23296.hc1267317, hpExp := Block23296.hpExp267317, ht := by decide },
  { original := ⟨23411, by norm_num⟩, p := 267341, hp := Block23296.hp267341, r := 40440, t := 126598, hrt := by decide, hc1 := Block23296.hc1267341, hpExp := Block23296.hpExp267341, ht := by decide },
  { original := ⟨23412, by norm_num⟩, p := 267341, hp := Block23296.hp267341, r := 100738, t := 154998, hrt := by decide, hc1 := Block23296.hc1267341, hpExp := Block23296.hpExp267341, ht := by decide },
  { original := ⟨23413, by norm_num⟩, p := 267341, hp := Block23296.hp267341, r := 123890, t := 253086, hrt := by decide, hc1 := Block23296.hc1267341, hpExp := Block23296.hpExp267341, ht := by decide },
  { original := ⟨23414, by norm_num⟩, p := 267353, hp := Block23296.hp267353, r := 87051, t := 170600, hrt := by decide, hc1 := Block23296.hc1267353, hpExp := Block23296.hpExp267353, ht := by decide },
  { original := ⟨23415, by norm_num⟩, p := 267373, hp := Block23296.hp267373, r := 20850, t := 133893, hrt := by decide, hc1 := Block23296.hc1267373, hpExp := Block23296.hpExp267373, ht := by decide },
  { original := ⟨23416, by norm_num⟩, p := 267389, hp := Block23296.hp267389, r := 38545, t := 119452, hrt := by decide, hc1 := Block23296.hc1267389, hpExp := Block23296.hpExp267389, ht := by decide },
  { original := ⟨23417, by norm_num⟩, p := 267391, hp := Block23296.hp267391, r := 150576, t := 167084, hrt := by decide, hc1 := Block23296.hc1267391, hpExp := Block23296.hpExp267391, ht := by decide },
  { original := ⟨23418, by norm_num⟩, p := 267413, hp := Block23296.hp267413, r := 151079, t := 30741, hrt := by decide, hc1 := Block23296.hc1267413, hpExp := Block23296.hpExp267413, ht := by decide },
  { original := ⟨23419, by norm_num⟩, p := 267413, hp := Block23296.hp267413, r := 259978, t := 232291, hrt := by decide, hc1 := Block23296.hc1267413, hpExp := Block23296.hpExp267413, ht := by decide },
  { original := ⟨23420, by norm_num⟩, p := 267413, hp := Block23296.hp267413, r := 263385, t := 4381, hrt := by decide, hc1 := Block23296.hc1267413, hpExp := Block23296.hpExp267413, ht := by decide },
  { original := ⟨23421, by norm_num⟩, p := 267419, hp := Block23296.hp267419, r := 204420, t := 27061, hrt := by decide, hc1 := Block23296.hc1267419, hpExp := Block23296.hpExp267419, ht := by decide },
  { original := ⟨23422, by norm_num⟩, p := 267431, hp := Block23296.hp267431, r := 92729, t := 167352, hrt := by decide, hc1 := Block23296.hc1267431, hpExp := Block23296.hpExp267431, ht := by decide },
  { original := ⟨23423, by norm_num⟩, p := 267431, hp := Block23296.hp267431, r := 193108, t := 266633, hrt := by decide, hc1 := Block23296.hc1267431, hpExp := Block23296.hpExp267431, ht := by decide },
  { original := ⟨23424, by norm_num⟩, p := 267431, hp := Block23296.hp267431, r := 231138, t := 100877, hrt := by decide, hc1 := Block23296.hc1267431, hpExp := Block23296.hpExp267431, ht := by decide },
  { original := ⟨23425, by norm_num⟩, p := 267433, hp := Block23296.hp267433, r := 243760, t := 133061, hrt := by decide, hc1 := Block23296.hc1267433, hpExp := Block23296.hpExp267433, ht := by decide },
  { original := ⟨23426, by norm_num⟩, p := 267469, hp := Block23296.hp267469, r := 53129, t := 48129, hrt := by decide, hc1 := Block23296.hc1267469, hpExp := Block23296.hpExp267469, ht := by decide },
  { original := ⟨23427, by norm_num⟩, p := 267469, hp := Block23296.hp267469, r := 73213, t := 171034, hrt := by decide, hc1 := Block23296.hc1267469, hpExp := Block23296.hpExp267469, ht := by decide },
  { original := ⟨23428, by norm_num⟩, p := 267469, hp := Block23296.hp267469, r := 98974, t := 48306, hrt := by decide, hc1 := Block23296.hc1267469, hpExp := Block23296.hpExp267469, ht := by decide },
  { original := ⟨23429, by norm_num⟩, p := 267479, hp := Block23296.hp267479, r := 266254, t := 192351, hrt := by decide, hc1 := Block23296.hc1267479, hpExp := Block23296.hpExp267479, ht := by decide },
  { original := ⟨23430, by norm_num⟩, p := 267481, hp := Block23296.hp267481, r := 43237, t := 230331, hrt := by decide, hc1 := Block23296.hc1267481, hpExp := Block23296.hpExp267481, ht := by decide },
  { original := ⟨23431, by norm_num⟩, p := 267481, hp := Block23296.hp267481, r := 198447, t := 52509, hrt := by decide, hc1 := Block23296.hc1267481, hpExp := Block23296.hpExp267481, ht := by decide },
  { original := ⟨23432, by norm_num⟩, p := 267481, hp := Block23296.hp267481, r := 205531, t := 252122, hrt := by decide, hc1 := Block23296.hc1267481, hpExp := Block23296.hpExp267481, ht := by decide },
  { original := ⟨23433, by norm_num⟩, p := 267511, hp := Block23296.hp267511, r := 11675, t := 87784, hrt := by decide, hc1 := Block23296.hc1267511, hpExp := Block23296.hpExp267511, ht := by decide },
  { original := ⟨23434, by norm_num⟩, p := 267517, hp := Block23296.hp267517, r := 135244, t := 44558, hrt := by decide, hc1 := Block23296.hc1267517, hpExp := Block23296.hpExp267517, ht := by decide },
  { original := ⟨23435, by norm_num⟩, p := 267521, hp := Block23296.hp267521, r := 102544, t := 224149, hrt := by decide, hc1 := Block23296.hc1267521, hpExp := Block23296.hpExp267521, ht := by decide },
  { original := ⟨23436, by norm_num⟩, p := 267521, hp := Block23296.hp267521, r := 103327, t := 194147, hrt := by decide, hc1 := Block23296.hc1267521, hpExp := Block23296.hpExp267521, ht := by decide },
  { original := ⟨23437, by norm_num⟩, p := 267521, hp := Block23296.hp267521, r := 180132, t := 116746, hrt := by decide, hc1 := Block23296.hc1267521, hpExp := Block23296.hpExp267521, ht := by decide },
  { original := ⟨23438, by norm_num⟩, p := 267551, hp := Block23296.hp267551, r := 171127, t := 70065, hrt := by decide, hc1 := Block23296.hc1267551, hpExp := Block23296.hpExp267551, ht := by decide },
  { original := ⟨23439, by norm_num⟩, p := 267569, hp := Block23296.hp267569, r := 102261, t := 217230, hrt := by decide, hc1 := Block23296.hc1267569, hpExp := Block23296.hpExp267569, ht := by decide },
  { original := ⟨23440, by norm_num⟩, p := 267581, hp := Block23296.hp267581, r := 13606, t := 33194, hrt := by decide, hc1 := Block23296.hc1267581, hpExp := Block23296.hpExp267581, ht := by decide },
  { original := ⟨23441, by norm_num⟩, p := 267581, hp := Block23296.hp267581, r := 167958, t := 115186, hrt := by decide, hc1 := Block23296.hc1267581, hpExp := Block23296.hpExp267581, ht := by decide },
  { original := ⟨23442, by norm_num⟩, p := 267581, hp := Block23296.hp267581, r := 258827, t := 119201, hrt := by decide, hc1 := Block23296.hc1267581, hpExp := Block23296.hpExp267581, ht := by decide },
  { original := ⟨23443, by norm_num⟩, p := 267587, hp := Block23296.hp267587, r := 34430, t := 159937, hrt := by decide, hc1 := Block23296.hc1267587, hpExp := Block23296.hpExp267587, ht := by decide },
  { original := ⟨23444, by norm_num⟩, p := 267587, hp := Block23296.hp267587, r := 63533, t := 162228, hrt := by decide, hc1 := Block23296.hc1267587, hpExp := Block23296.hpExp267587, ht := by decide },
  { original := ⟨23445, by norm_num⟩, p := 267587, hp := Block23296.hp267587, r := 189441, t := 213009, hrt := by decide, hc1 := Block23296.hc1267587, hpExp := Block23296.hpExp267587, ht := by decide },
  { original := ⟨23446, by norm_num⟩, p := 267601, hp := Block23296.hp267601, r := 120942, t := 209033, hrt := by decide, hc1 := Block23296.hc1267601, hpExp := Block23296.hpExp267601, ht := by decide },
  { original := ⟨23447, by norm_num⟩, p := 267611, hp := Block23296.hp267611, r := 168118, t := 138769, hrt := by decide, hc1 := Block23296.hc1267611, hpExp := Block23296.hpExp267611, ht := by decide },
  { original := ⟨23448, by norm_num⟩, p := 267613, hp := Block23296.hp267613, r := 198290, t := 207877, hrt := by decide, hc1 := Block23296.hc1267613, hpExp := Block23296.hpExp267613, ht := by decide },
  { original := ⟨23449, by norm_num⟩, p := 267613, hp := Block23296.hp267613, r := 203071, t := 239547, hrt := by decide, hc1 := Block23296.hc1267613, hpExp := Block23296.hpExp267613, ht := by decide },
  { original := ⟨23450, by norm_num⟩, p := 267613, hp := Block23296.hp267613, r := 204964, t := 87802, hrt := by decide, hc1 := Block23296.hc1267613, hpExp := Block23296.hpExp267613, ht := by decide },
  { original := ⟨23451, by norm_num⟩, p := 267629, hp := Block23296.hp267629, r := 215658, t := 147817, hrt := by decide, hc1 := Block23296.hc1267629, hpExp := Block23296.hpExp267629, ht := by decide },
  { original := ⟨23452, by norm_num⟩, p := 267643, hp := Block23296.hp267643, r := 176322, t := 266705, hrt := by decide, hc1 := Block23296.hc1267643, hpExp := Block23296.hpExp267643, ht := by decide },
  { original := ⟨23453, by norm_num⟩, p := 267649, hp := Block23296.hp267649, r := 138644, t := 151621, hrt := by decide, hc1 := Block23296.hc1267649, hpExp := Block23296.hpExp267649, ht := by decide },
  { original := ⟨23454, by norm_num⟩, p := 267661, hp := Block23296.hp267661, r := 181980, t := 228648, hrt := by decide, hc1 := Block23296.hc1267661, hpExp := Block23296.hpExp267661, ht := by decide },
  { original := ⟨23455, by norm_num⟩, p := 267667, hp := Block23296.hp267667, r := 48215, t := 125092, hrt := by decide, hc1 := Block23296.hc1267667, hpExp := Block23296.hpExp267667, ht := by decide },
  { original := ⟨23456, by norm_num⟩, p := 267667, hp := Block23296.hp267667, r := 99366, t := 128255, hrt := by decide, hc1 := Block23296.hc1267667, hpExp := Block23296.hpExp267667, ht := by decide },
  { original := ⟨23457, by norm_num⟩, p := 267667, hp := Block23296.hp267667, r := 201600, t := 14320, hrt := by decide, hc1 := Block23296.hc1267667, hpExp := Block23296.hpExp267667, ht := by decide },
  { original := ⟨23458, by norm_num⟩, p := 267677, hp := Block23296.hp267677, r := 198892, t := 102216, hrt := by decide, hc1 := Block23296.hc1267677, hpExp := Block23296.hpExp267677, ht := by decide },
  { original := ⟨23459, by norm_num⟩, p := 267679, hp := Block23296.hp267679, r := 19964, t := 96740, hrt := by decide, hc1 := Block23296.hc1267679, hpExp := Block23296.hpExp267679, ht := by decide },
  { original := ⟨23460, by norm_num⟩, p := 267679, hp := Block23296.hp267679, r := 32805, t := 38505, hrt := by decide, hc1 := Block23296.hc1267679, hpExp := Block23296.hpExp267679, ht := by decide },
  { original := ⟨23461, by norm_num⟩, p := 267679, hp := Block23296.hp267679, r := 262494, t := 132434, hrt := by decide, hc1 := Block23296.hc1267679, hpExp := Block23296.hpExp267679, ht := by decide },
  { original := ⟨23462, by norm_num⟩, p := 267721, hp := Block23296.hp267721, r := 26872, t := 53800, hrt := by decide, hc1 := Block23296.hc1267721, hpExp := Block23296.hpExp267721, ht := by decide },
  { original := ⟨23463, by norm_num⟩, p := 267727, hp := Block23296.hp267727, r := 86095, t := 215647, hrt := by decide, hc1 := Block23296.hc1267727, hpExp := Block23296.hpExp267727, ht := by decide },
  { original := ⟨23464, by norm_num⟩, p := 267737, hp := Block23296.hp267737, r := 245004, t := 188896, hrt := by decide, hc1 := Block23296.hc1267737, hpExp := Block23296.hpExp267737, ht := by decide },
  { original := ⟨23465, by norm_num⟩, p := 267763, hp := Block23296.hp267763, r := 94831, t := 185084, hrt := by decide, hc1 := Block23296.hc1267763, hpExp := Block23296.hpExp267763, ht := by decide },
  { original := ⟨23466, by norm_num⟩, p := 267781, hp := Block23296.hp267781, r := 52669, t := 181190, hrt := by decide, hc1 := Block23296.hc1267781, hpExp := Block23296.hpExp267781, ht := by decide },
  { original := ⟨23467, by norm_num⟩, p := 267781, hp := Block23296.hp267781, r := 115923, t := 35649, hrt := by decide, hc1 := Block23296.hc1267781, hpExp := Block23296.hpExp267781, ht := by decide },
  { original := ⟨23468, by norm_num⟩, p := 267781, hp := Block23296.hp267781, r := 132726, t := 50942, hrt := by decide, hc1 := Block23296.hc1267781, hpExp := Block23296.hpExp267781, ht := by decide },
  { original := ⟨23469, by norm_num⟩, p := 267803, hp := Block23296.hp267803, r := 49094, t := 147775, hrt := by decide, hc1 := Block23296.hc1267803, hpExp := Block23296.hpExp267803, ht := by decide },
  { original := ⟨23470, by norm_num⟩, p := 267811, hp := Block23296.hp267811, r := 71563, t := 241921, hrt := by decide, hc1 := Block23296.hc1267811, hpExp := Block23296.hpExp267811, ht := by decide },
  { original := ⟨23471, by norm_num⟩, p := 267829, hp := Block23296.hp267829, r := 148694, t := 248559, hrt := by decide, hc1 := Block23296.hc1267829, hpExp := Block23296.hpExp267829, ht := by decide },
  { original := ⟨23472, by norm_num⟩, p := 267829, hp := Block23296.hp267829, r := 208575, t := 222016, hrt := by decide, hc1 := Block23296.hc1267829, hpExp := Block23296.hpExp267829, ht := by decide },
  { original := ⟨23473, by norm_num⟩, p := 267829, hp := Block23296.hp267829, r := 231843, t := 65083, hrt := by decide, hc1 := Block23296.hc1267829, hpExp := Block23296.hpExp267829, ht := by decide },
  { original := ⟨23474, by norm_num⟩, p := 267833, hp := Block23296.hp267833, r := 185509, t := 14976, hrt := by decide, hc1 := Block23296.hc1267833, hpExp := Block23296.hpExp267833, ht := by decide },
  { original := ⟨23475, by norm_num⟩, p := 267857, hp := Block23296.hp267857, r := 264599, t := 83321, hrt := by decide, hc1 := Block23296.hc1267857, hpExp := Block23296.hpExp267857, ht := by decide },
  { original := ⟨23476, by norm_num⟩, p := 267877, hp := Block23296.hp267877, r := 122000, t := 196712, hrt := by decide, hc1 := Block23296.hc1267877, hpExp := Block23296.hpExp267877, ht := by decide },
  { original := ⟨23477, by norm_num⟩, p := 267887, hp := Block23296.hp267887, r := 158019, t := 123569, hrt := by decide, hc1 := Block23296.hc1267887, hpExp := Block23296.hpExp267887, ht := by decide },
  { original := ⟨23478, by norm_num⟩, p := 267887, hp := Block23296.hp267887, r := 164339, t := 249370, hrt := by decide, hc1 := Block23296.hc1267887, hpExp := Block23296.hpExp267887, ht := by decide },
  { original := ⟨23479, by norm_num⟩, p := 267887, hp := Block23296.hp267887, r := 231752, t := 162835, hrt := by decide, hc1 := Block23296.hc1267887, hpExp := Block23296.hpExp267887, ht := by decide },
  { original := ⟨23480, by norm_num⟩, p := 267893, hp := Block23296.hp267893, r := 16816, t := 88959, hrt := by decide, hc1 := Block23296.hc1267893, hpExp := Block23296.hpExp267893, ht := by decide },
  { original := ⟨23481, by norm_num⟩, p := 267899, hp := Block23296.hp267899, r := 95130, t := 222740, hrt := by decide, hc1 := Block23296.hc1267899, hpExp := Block23296.hpExp267899, ht := by decide },
  { original := ⟨23482, by norm_num⟩, p := 267899, hp := Block23296.hp267899, r := 184200, t := 66682, hrt := by decide, hc1 := Block23296.hc1267899, hpExp := Block23296.hpExp267899, ht := by decide },
  { original := ⟨23483, by norm_num⟩, p := 267899, hp := Block23296.hp267899, r := 255936, t := 246376, hrt := by decide, hc1 := Block23296.hc1267899, hpExp := Block23296.hpExp267899, ht := by decide },
  { original := ⟨23484, by norm_num⟩, p := 267907, hp := Block23296.hp267907, r := 163167, t := 77057, hrt := by decide, hc1 := Block23296.hc1267907, hpExp := Block23296.hpExp267907, ht := by decide },
  { original := ⟨23485, by norm_num⟩, p := 267913, hp := Block23296.hp267913, r := 107047, t := 147364, hrt := by decide, hc1 := Block23296.hc1267913, hpExp := Block23296.hpExp267913, ht := by decide },
  { original := ⟨23486, by norm_num⟩, p := 267929, hp := Block23296.hp267929, r := 267419, t := 192589, hrt := by decide, hc1 := Block23296.hc1267929, hpExp := Block23296.hpExp267929, ht := by decide },
  { original := ⟨23487, by norm_num⟩, p := 267959, hp := Block23296.hp267959, r := 66621, t := 27892, hrt := by decide, hc1 := Block23296.hc1267959, hpExp := Block23296.hpExp267959, ht := by decide },
  { original := ⟨23488, by norm_num⟩, p := 267959, hp := Block23296.hp267959, r := 214383, t := 148533, hrt := by decide, hc1 := Block23296.hc1267959, hpExp := Block23296.hpExp267959, ht := by decide },
  { original := ⟨23489, by norm_num⟩, p := 267959, hp := Block23296.hp267959, r := 245034, t := 91534, hrt := by decide, hc1 := Block23296.hc1267959, hpExp := Block23296.hpExp267959, ht := by decide },
  { original := ⟨23490, by norm_num⟩, p := 267961, hp := Block23296.hp267961, r := 128254, t := 1501, hrt := by decide, hc1 := Block23296.hc1267961, hpExp := Block23296.hpExp267961, ht := by decide },
  { original := ⟨23491, by norm_num⟩, p := 268013, hp := Block23296.hp268013, r := 44808, t := 13412, hrt := by decide, hc1 := Block23296.hc1268013, hpExp := Block23296.hpExp268013, ht := by decide },
  { original := ⟨23492, by norm_num⟩, p := 268043, hp := Block23296.hp268043, r := 171193, t := 111639, hrt := by decide, hc1 := Block23296.hc1268043, hpExp := Block23296.hpExp268043, ht := by decide },
  { original := ⟨23493, by norm_num⟩, p := 268049, hp := Block23296.hp268049, r := 62309, t := 206029, hrt := by decide, hc1 := Block23296.hc1268049, hpExp := Block23296.hpExp268049, ht := by decide },
  { original := ⟨23494, by norm_num⟩, p := 268063, hp := Block23296.hp268063, r := 9404, t := 230243, hrt := by decide, hc1 := Block23296.hc1268063, hpExp := Block23296.hpExp268063, ht := by decide },
  { original := ⟨23495, by norm_num⟩, p := 268091, hp := Block23296.hp268091, r := 224305, t := 31051, hrt := by decide, hc1 := Block23296.hc1268091, hpExp := Block23296.hpExp268091, ht := by decide },
  { original := ⟨23496, by norm_num⟩, p := 268133, hp := Block23296.hp268133, r := 172855, t := 66115, hrt := by decide, hc1 := Block23296.hc1268133, hpExp := Block23296.hpExp268133, ht := by decide },
  { original := ⟨23497, by norm_num⟩, p := 268153, hp := Block23296.hp268153, r := 207661, t := 69120, hrt := by decide, hc1 := Block23296.hc1268153, hpExp := Block23296.hpExp268153, ht := by decide },
  { original := ⟨23498, by norm_num⟩, p := 268171, hp := Block23296.hp268171, r := 53458, t := 128463, hrt := by decide, hc1 := Block23296.hc1268171, hpExp := Block23296.hpExp268171, ht := by decide },
  { original := ⟨23499, by norm_num⟩, p := 268189, hp := Block23296.hp268189, r := 24199, t := 119596, hrt := by decide, hc1 := Block23296.hc1268189, hpExp := Block23296.hpExp268189, ht := by decide },
  { original := ⟨23500, by norm_num⟩, p := 268199, hp := Block23296.hp268199, r := 9174, t := 222310, hrt := by decide, hc1 := Block23296.hc1268199, hpExp := Block23296.hpExp268199, ht := by decide },
  { original := ⟨23501, by norm_num⟩, p := 268207, hp := Block23296.hp268207, r := 243342, t := 75453, hrt := by decide, hc1 := Block23296.hc1268207, hpExp := Block23296.hpExp268207, ht := by decide },
  { original := ⟨23502, by norm_num⟩, p := 268211, hp := Block23296.hp268211, r := 175415, t := 91068, hrt := by decide, hc1 := Block23296.hc1268211, hpExp := Block23296.hpExp268211, ht := by decide },
  { original := ⟨23503, by norm_num⟩, p := 268237, hp := Block23296.hp268237, r := 134667, t := 124345, hrt := by decide, hc1 := Block23296.hc1268237, hpExp := Block23296.hpExp268237, ht := by decide },
  { original := ⟨23504, by norm_num⟩, p := 268253, hp := Block23296.hp268253, r := 126899, t := 62495, hrt := by decide, hc1 := Block23296.hc1268253, hpExp := Block23296.hpExp268253, ht := by decide },
  { original := ⟨23505, by norm_num⟩, p := 268283, hp := Block23296.hp268283, r := 63810, t := 45321, hrt := by decide, hc1 := Block23296.hc1268283, hpExp := Block23296.hpExp268283, ht := by decide },
  { original := ⟨23506, by norm_num⟩, p := 268291, hp := Block23296.hp268291, r := 130951, t := 89077, hrt := by decide, hc1 := Block23296.hc1268291, hpExp := Block23296.hpExp268291, ht := by decide },
  { original := ⟨23507, by norm_num⟩, p := 268403, hp := Block23296.hp268403, r := 154897, t := 199063, hrt := by decide, hc1 := Block23296.hc1268403, hpExp := Block23296.hpExp268403, ht := by decide },
  { original := ⟨23508, by norm_num⟩, p := 268439, hp := Block23296.hp268439, r := 42832, t := 98854, hrt := by decide, hc1 := Block23296.hc1268439, hpExp := Block23296.hpExp268439, ht := by decide },
  { original := ⟨23509, by norm_num⟩, p := 268459, hp := Block23296.hp268459, r := 46707, t := 250255, hrt := by decide, hc1 := Block23296.hc1268459, hpExp := Block23296.hpExp268459, ht := by decide },
  { original := ⟨23510, by norm_num⟩, p := 268487, hp := Block23296.hp268487, r := 4197, t := 12196, hrt := by decide, hc1 := Block23296.hc1268487, hpExp := Block23296.hpExp268487, ht := by decide },
  { original := ⟨23511, by norm_num⟩, p := 268487, hp := Block23296.hp268487, r := 188164, t := 107662, hrt := by decide, hc1 := Block23296.hc1268487, hpExp := Block23296.hpExp268487, ht := by decide },
  { original := ⟨23512, by norm_num⟩, p := 268487, hp := Block23296.hp268487, r := 259766, t := 148629, hrt := by decide, hc1 := Block23296.hc1268487, hpExp := Block23296.hpExp268487, ht := by decide },
  { original := ⟨23513, by norm_num⟩, p := 268501, hp := Block23296.hp268501, r := 168745, t := 210394, hrt := by decide, hc1 := Block23296.hc1268501, hpExp := Block23296.hpExp268501, ht := by decide },
  { original := ⟨23514, by norm_num⟩, p := 268507, hp := Block23296.hp268507, r := 85984, t := 97580, hrt := by decide, hc1 := Block23296.hc1268507, hpExp := Block23296.hpExp268507, ht := by decide },
  { original := ⟨23515, by norm_num⟩, p := 268517, hp := Block23296.hp268517, r := 157716, t := 33702, hrt := by decide, hc1 := Block23296.hc1268517, hpExp := Block23296.hpExp268517, ht := by decide },
  { original := ⟨23516, by norm_num⟩, p := 268519, hp := Block23296.hp268519, r := 215589, t := 9940, hrt := by decide, hc1 := Block23296.hc1268519, hpExp := Block23296.hpExp268519, ht := by decide },
  { original := ⟨23517, by norm_num⟩, p := 268537, hp := Block23296.hp268537, r := 103914, t := 119523, hrt := by decide, hc1 := Block23296.hc1268537, hpExp := Block23296.hpExp268537, ht := by decide },
  { original := ⟨23518, by norm_num⟩, p := 268547, hp := Block23296.hp268547, r := 176220, t := 134622, hrt := by decide, hc1 := Block23296.hc1268547, hpExp := Block23296.hpExp268547, ht := by decide },
  { original := ⟨23519, by norm_num⟩, p := 268573, hp := Block23296.hp268573, r := 195754, t := 146450, hrt := by decide, hc1 := Block23296.hc1268573, hpExp := Block23296.hpExp268573, ht := by decide },
  { original := ⟨23520, by norm_num⟩, p := 268613, hp := Block23296.hp268613, r := 103503, t := 94226, hrt := by decide, hc1 := Block23296.hc1268613, hpExp := Block23296.hpExp268613, ht := by decide },
  { original := ⟨23521, by norm_num⟩, p := 268637, hp := Block23296.hp268637, r := 213349, t := 222361, hrt := by decide, hc1 := Block23296.hc1268637, hpExp := Block23296.hpExp268637, ht := by decide },
  { original := ⟨23522, by norm_num⟩, p := 268643, hp := Block23296.hp268643, r := 76547, t := 98728, hrt := by decide, hc1 := Block23296.hc1268643, hpExp := Block23296.hpExp268643, ht := by decide },
  { original := ⟨23523, by norm_num⟩, p := 268643, hp := Block23296.hp268643, r := 212368, t := 227251, hrt := by decide, hc1 := Block23296.hc1268643, hpExp := Block23296.hpExp268643, ht := by decide },
  { original := ⟨23524, by norm_num⟩, p := 268643, hp := Block23296.hp268643, r := 218298, t := 211307, hrt := by decide, hc1 := Block23296.hc1268643, hpExp := Block23296.hpExp268643, ht := by decide },
  { original := ⟨23525, by norm_num⟩, p := 268661, hp := Block23296.hp268661, r := 73799, t := 158660, hrt := by decide, hc1 := Block23296.hc1268661, hpExp := Block23296.hpExp268661, ht := by decide },
  { original := ⟨23526, by norm_num⟩, p := 268693, hp := Block23296.hp268693, r := 184802, t := 257672, hrt := by decide, hc1 := Block23296.hc1268693, hpExp := Block23296.hpExp268693, ht := by decide },
  { original := ⟨23527, by norm_num⟩, p := 268693, hp := Block23296.hp268693, r := 195434, t := 247872, hrt := by decide, hc1 := Block23296.hc1268693, hpExp := Block23296.hpExp268693, ht := by decide },
  { original := ⟨23528, by norm_num⟩, p := 268693, hp := Block23296.hp268693, r := 267492, t := 31842, hrt := by decide, hc1 := Block23296.hc1268693, hpExp := Block23296.hpExp268693, ht := by decide },
  { original := ⟨23529, by norm_num⟩, p := 268721, hp := Block23296.hp268721, r := 82816, t := 14616, hrt := by decide, hc1 := Block23296.hc1268721, hpExp := Block23296.hpExp268721, ht := by decide },
  { original := ⟨23530, by norm_num⟩, p := 268733, hp := Block23296.hp268733, r := 60619, t := 50642, hrt := by decide, hc1 := Block23296.hc1268733, hpExp := Block23296.hpExp268733, ht := by decide },
  { original := ⟨23531, by norm_num⟩, p := 268733, hp := Block23296.hp268733, r := 70539, t := 23400, hrt := by decide, hc1 := Block23296.hc1268733, hpExp := Block23296.hpExp268733, ht := by decide },
  { original := ⟨23532, by norm_num⟩, p := 268733, hp := Block23296.hp268733, r := 252078, t := 194691, hrt := by decide, hc1 := Block23296.hc1268733, hpExp := Block23296.hpExp268733, ht := by decide },
  { original := ⟨23533, by norm_num⟩, p := 268747, hp := Block23296.hp268747, r := 14390, t := 85659, hrt := by decide, hc1 := Block23296.hc1268747, hpExp := Block23296.hpExp268747, ht := by decide },
  { original := ⟨23534, by norm_num⟩, p := 268747, hp := Block23296.hp268747, r := 124814, t := 251038, hrt := by decide, hc1 := Block23296.hc1268747, hpExp := Block23296.hpExp268747, ht := by decide },
  { original := ⟨23535, by norm_num⟩, p := 268747, hp := Block23296.hp268747, r := 164757, t := 200797, hrt := by decide, hc1 := Block23296.hc1268747, hpExp := Block23296.hpExp268747, ht := by decide },
  { original := ⟨23536, by norm_num⟩, p := 268757, hp := Block23296.hp268757, r := 257122, t := 232238, hrt := by decide, hc1 := Block23296.hc1268757, hpExp := Block23296.hpExp268757, ht := by decide },
  { original := ⟨23537, by norm_num⟩, p := 268759, hp := Block23296.hp268759, r := 230590, t := 120573, hrt := by decide, hc1 := Block23296.hc1268759, hpExp := Block23296.hpExp268759, ht := by decide },
  { original := ⟨23538, by norm_num⟩, p := 268771, hp := Block23296.hp268771, r := 173267, t := 65189, hrt := by decide, hc1 := Block23296.hc1268771, hpExp := Block23296.hpExp268771, ht := by decide },
  { original := ⟨23539, by norm_num⟩, p := 268777, hp := Block23296.hp268777, r := 221403, t := 50575, hrt := by decide, hc1 := Block23296.hc1268777, hpExp := Block23296.hpExp268777, ht := by decide },
  { original := ⟨23540, by norm_num⟩, p := 268781, hp := Block23296.hp268781, r := 207169, t := 102685, hrt := by decide, hc1 := Block23296.hc1268781, hpExp := Block23296.hpExp268781, ht := by decide },
  { original := ⟨23541, by norm_num⟩, p := 268783, hp := Block23296.hp268783, r := 244947, t := 7913, hrt := by decide, hc1 := Block23296.hc1268783, hpExp := Block23296.hpExp268783, ht := by decide },
  { original := ⟨23542, by norm_num⟩, p := 268789, hp := Block23296.hp268789, r := 42314, t := 247166, hrt := by decide, hc1 := Block23296.hc1268789, hpExp := Block23296.hpExp268789, ht := by decide },
  { original := ⟨23543, by norm_num⟩, p := 268789, hp := Block23296.hp268789, r := 128127, t := 227297, hrt := by decide, hc1 := Block23296.hc1268789, hpExp := Block23296.hpExp268789, ht := by decide },
  { original := ⟨23544, by norm_num⟩, p := 268789, hp := Block23296.hp268789, r := 258394, t := 63115, hrt := by decide, hc1 := Block23296.hc1268789, hpExp := Block23296.hpExp268789, ht := by decide },
  { original := ⟨23545, by norm_num⟩, p := 268813, hp := Block23296.hp268813, r := 119777, t := 261601, hrt := by decide, hc1 := Block23296.hc1268813, hpExp := Block23296.hpExp268813, ht := by decide },
  { original := ⟨23546, by norm_num⟩, p := 268817, hp := Block23296.hp268817, r := 197129, t := 63139, hrt := by decide, hc1 := Block23296.hc1268817, hpExp := Block23296.hpExp268817, ht := by decide },
  { original := ⟨23547, by norm_num⟩, p := 268819, hp := Block23296.hp268819, r := 182206, t := 153317, hrt := by decide, hc1 := Block23296.hc1268819, hpExp := Block23296.hpExp268819, ht := by decide },
  { original := ⟨23548, by norm_num⟩, p := 268823, hp := Block23296.hp268823, r := 252198, t := 24077, hrt := by decide, hc1 := Block23296.hc1268823, hpExp := Block23296.hpExp268823, ht := by decide },
  { original := ⟨23549, by norm_num⟩, p := 268841, hp := Block23296.hp268841, r := 52931, t := 4900, hrt := by decide, hc1 := Block23296.hc1268841, hpExp := Block23296.hpExp268841, ht := by decide },
  { original := ⟨23550, by norm_num⟩, p := 268861, hp := Block23296.hp268861, r := 163894, t := 185148, hrt := by decide, hc1 := Block23296.hc1268861, hpExp := Block23296.hpExp268861, ht := by decide },
  { original := ⟨23551, by norm_num⟩, p := 268883, hp := Block23296.hp268883, r := 18154, t := 167633, hrt := by decide, hc1 := Block23296.hc1268883, hpExp := Block23296.hpExp268883, ht := by decide },
  { original := ⟨23552, by norm_num⟩, p := 268883, hp := Block23296.hp268883, r := 222882, t := 34851, hrt := by decide, hc1 := Block23296.hc1268883, hpExp := Block23296.hpExp268883, ht := by decide },
  { original := ⟨23553, by norm_num⟩, p := 268883, hp := Block23296.hp268883, r := 259290, t := 66399, hrt := by decide, hc1 := Block23296.hc1268883, hpExp := Block23296.hpExp268883, ht := by decide },
  { original := ⟨23554, by norm_num⟩, p := 268897, hp := Block23296.hp268897, r := 112765, t := 117072, hrt := by decide, hc1 := Block23296.hc1268897, hpExp := Block23296.hpExp268897, ht := by decide },
  { original := ⟨23555, by norm_num⟩, p := 268909, hp := Block23296.hp268909, r := 101067, t := 106477, hrt := by decide, hc1 := Block23296.hc1268909, hpExp := Block23296.hpExp268909, ht := by decide },
  { original := ⟨23556, by norm_num⟩, p := 268921, hp := Block23296.hp268921, r := 231718, t := 135591, hrt := by decide, hc1 := Block23296.hc1268921, hpExp := Block23296.hpExp268921, ht := by decide },
  { original := ⟨23557, by norm_num⟩, p := 268937, hp := Block23296.hp268937, r := 115407, t := 262937, hrt := by decide, hc1 := Block23296.hc1268937, hpExp := Block23296.hpExp268937, ht := by decide },
  { original := ⟨23558, by norm_num⟩, p := 268973, hp := Block23296.hp268973, r := 209187, t := 264074, hrt := by decide, hc1 := Block23296.hc1268973, hpExp := Block23296.hpExp268973, ht := by decide },
  { original := ⟨23559, by norm_num⟩, p := 268979, hp := Block23296.hp268979, r := 109975, t := 193972, hrt := by decide, hc1 := Block23296.hc1268979, hpExp := Block23296.hpExp268979, ht := by decide },
  { original := ⟨23560, by norm_num⟩, p := 268993, hp := Block23296.hp268993, r := 123602, t := 171016, hrt := by decide, hc1 := Block23296.hc1268993, hpExp := Block23296.hpExp268993, ht := by decide },
  { original := ⟨23561, by norm_num⟩, p := 268997, hp := Block23296.hp268997, r := 15174, t := 71199, hrt := by decide, hc1 := Block23296.hc1268997, hpExp := Block23296.hpExp268997, ht := by decide },
  { original := ⟨23562, by norm_num⟩, p := 268997, hp := Block23296.hp268997, r := 99869, t := 223381, hrt := by decide, hc1 := Block23296.hc1268997, hpExp := Block23296.hpExp268997, ht := by decide },
  { original := ⟨23563, by norm_num⟩, p := 268997, hp := Block23296.hp268997, r := 204731, t := 243414, hrt := by decide, hc1 := Block23296.hc1268997, hpExp := Block23296.hpExp268997, ht := by decide },
  { original := ⟨23564, by norm_num⟩, p := 268999, hp := Block23296.hp268999, r := 60495, t := 182601, hrt := by decide, hc1 := Block23296.hc1268999, hpExp := Block23296.hpExp268999, ht := by decide },
  { original := ⟨23565, by norm_num⟩, p := 269039, hp := Block23296.hp269039, r := 100613, t := 163627, hrt := by decide, hc1 := Block23296.hc1269039, hpExp := Block23296.hpExp269039, ht := by decide },
  { original := ⟨23566, by norm_num⟩, p := 269057, hp := Block23296.hp269057, r := 119629, t := 248626, hrt := by decide, hc1 := Block23296.hc1269057, hpExp := Block23296.hpExp269057, ht := by decide },
  { original := ⟨23567, by norm_num⟩, p := 269063, hp := Block23296.hp269063, r := 25310, t := 215491, hrt := by decide, hc1 := Block23296.hc1269063, hpExp := Block23296.hpExp269063, ht := by decide },
  { original := ⟨23568, by norm_num⟩, p := 269063, hp := Block23296.hp269063, r := 164540, t := 79602, hrt := by decide, hc1 := Block23296.hc1269063, hpExp := Block23296.hpExp269063, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime23296 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert23296 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert23296_original : CertSeq 23296 cert23296 := by intro i; fin_cases i <;> rfl

theorem cert23296_rawRoot (i : Fin 256) : rawEval (cert23296 i).p (cert23296 i).r = 0 := by
  exact cert_rawRoot (cert23296 i)

@[simp] theorem prime23296_absNorm (i : Fin 256) :
    (prime23296 i).asIdeal.absNorm = (cert23296 i).p := by
  simp [prime23296]

@[simp] theorem prime23296_inertiaDeg (i : Fin 256) :
    (prime23296 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime23296]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert23296_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert23296_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime23296_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime23296_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
