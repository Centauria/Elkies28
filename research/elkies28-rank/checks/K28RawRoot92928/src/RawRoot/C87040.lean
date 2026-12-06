import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block87040
theorem hp1119359 : Nat.Prime 1119359 := by norm_num
theorem hc11119359 : (K28Cubic.c1 : ZMod 1119359) ≠ 0 := by decide
theorem hpExp1119359 : ¬ 1119359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119389 : Nat.Prime 1119389 := by norm_num
theorem hc11119389 : (K28Cubic.c1 : ZMod 1119389) ≠ 0 := by decide
theorem hpExp1119389 : ¬ 1119389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119397 : Nat.Prime 1119397 := by norm_num
theorem hc11119397 : (K28Cubic.c1 : ZMod 1119397) ≠ 0 := by decide
theorem hpExp1119397 : ¬ 1119397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119403 : Nat.Prime 1119403 := by norm_num
theorem hc11119403 : (K28Cubic.c1 : ZMod 1119403) ≠ 0 := by decide
theorem hpExp1119403 : ¬ 1119403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119449 : Nat.Prime 1119449 := by norm_num
theorem hc11119449 : (K28Cubic.c1 : ZMod 1119449) ≠ 0 := by decide
theorem hpExp1119449 : ¬ 1119449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119523 : Nat.Prime 1119523 := by norm_num
theorem hc11119523 : (K28Cubic.c1 : ZMod 1119523) ≠ 0 := by decide
theorem hpExp1119523 : ¬ 1119523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119557 : Nat.Prime 1119557 := by norm_num
theorem hc11119557 : (K28Cubic.c1 : ZMod 1119557) ≠ 0 := by decide
theorem hpExp1119557 : ¬ 1119557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119577 : Nat.Prime 1119577 := by norm_num
theorem hc11119577 : (K28Cubic.c1 : ZMod 1119577) ≠ 0 := by decide
theorem hpExp1119577 : ¬ 1119577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119607 : Nat.Prime 1119607 := by norm_num
theorem hc11119607 : (K28Cubic.c1 : ZMod 1119607) ≠ 0 := by decide
theorem hpExp1119607 : ¬ 1119607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119611 : Nat.Prime 1119611 := by norm_num
theorem hc11119611 : (K28Cubic.c1 : ZMod 1119611) ≠ 0 := by decide
theorem hpExp1119611 : ¬ 1119611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119649 : Nat.Prime 1119649 := by norm_num
theorem hc11119649 : (K28Cubic.c1 : ZMod 1119649) ≠ 0 := by decide
theorem hpExp1119649 : ¬ 1119649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119653 : Nat.Prime 1119653 := by norm_num
theorem hc11119653 : (K28Cubic.c1 : ZMod 1119653) ≠ 0 := by decide
theorem hpExp1119653 : ¬ 1119653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119659 : Nat.Prime 1119659 := by norm_num
theorem hc11119659 : (K28Cubic.c1 : ZMod 1119659) ≠ 0 := by decide
theorem hpExp1119659 : ¬ 1119659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119697 : Nat.Prime 1119697 := by norm_num
theorem hc11119697 : (K28Cubic.c1 : ZMod 1119697) ≠ 0 := by decide
theorem hpExp1119697 : ¬ 1119697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119707 : Nat.Prime 1119707 := by norm_num
theorem hc11119707 : (K28Cubic.c1 : ZMod 1119707) ≠ 0 := by decide
theorem hpExp1119707 : ¬ 1119707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119733 : Nat.Prime 1119733 := by norm_num
theorem hc11119733 : (K28Cubic.c1 : ZMod 1119733) ≠ 0 := by decide
theorem hpExp1119733 : ¬ 1119733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119737 : Nat.Prime 1119737 := by norm_num
theorem hc11119737 : (K28Cubic.c1 : ZMod 1119737) ≠ 0 := by decide
theorem hpExp1119737 : ¬ 1119737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119793 : Nat.Prime 1119793 := by norm_num
theorem hc11119793 : (K28Cubic.c1 : ZMod 1119793) ≠ 0 := by decide
theorem hpExp1119793 : ¬ 1119793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119799 : Nat.Prime 1119799 := by norm_num
theorem hc11119799 : (K28Cubic.c1 : ZMod 1119799) ≠ 0 := by decide
theorem hpExp1119799 : ¬ 1119799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119817 : Nat.Prime 1119817 := by norm_num
theorem hc11119817 : (K28Cubic.c1 : ZMod 1119817) ≠ 0 := by decide
theorem hpExp1119817 : ¬ 1119817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119823 : Nat.Prime 1119823 := by norm_num
theorem hc11119823 : (K28Cubic.c1 : ZMod 1119823) ≠ 0 := by decide
theorem hpExp1119823 : ¬ 1119823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119857 : Nat.Prime 1119857 := by norm_num
theorem hc11119857 : (K28Cubic.c1 : ZMod 1119857) ≠ 0 := by decide
theorem hpExp1119857 : ¬ 1119857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119863 : Nat.Prime 1119863 := by norm_num
theorem hc11119863 : (K28Cubic.c1 : ZMod 1119863) ≠ 0 := by decide
theorem hpExp1119863 : ¬ 1119863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119871 : Nat.Prime 1119871 := by norm_num
theorem hc11119871 : (K28Cubic.c1 : ZMod 1119871) ≠ 0 := by decide
theorem hpExp1119871 : ¬ 1119871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119907 : Nat.Prime 1119907 := by norm_num
theorem hc11119907 : (K28Cubic.c1 : ZMod 1119907) ≠ 0 := by decide
theorem hpExp1119907 : ¬ 1119907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119913 : Nat.Prime 1119913 := by norm_num
theorem hc11119913 : (K28Cubic.c1 : ZMod 1119913) ≠ 0 := by decide
theorem hpExp1119913 : ¬ 1119913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119947 : Nat.Prime 1119947 := by norm_num
theorem hc11119947 : (K28Cubic.c1 : ZMod 1119947) ≠ 0 := by decide
theorem hpExp1119947 : ¬ 1119947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1119959 : Nat.Prime 1119959 := by norm_num
theorem hc11119959 : (K28Cubic.c1 : ZMod 1119959) ≠ 0 := by decide
theorem hpExp1119959 : ¬ 1119959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1119959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120001 : Nat.Prime 1120001 := by norm_num
theorem hc11120001 : (K28Cubic.c1 : ZMod 1120001) ≠ 0 := by decide
theorem hpExp1120001 : ¬ 1120001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120019 : Nat.Prime 1120019 := by norm_num
theorem hc11120019 : (K28Cubic.c1 : ZMod 1120019) ≠ 0 := by decide
theorem hpExp1120019 : ¬ 1120019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120051 : Nat.Prime 1120051 := by norm_num
theorem hc11120051 : (K28Cubic.c1 : ZMod 1120051) ≠ 0 := by decide
theorem hpExp1120051 : ¬ 1120051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120073 : Nat.Prime 1120073 := by norm_num
theorem hc11120073 : (K28Cubic.c1 : ZMod 1120073) ≠ 0 := by decide
theorem hpExp1120073 : ¬ 1120073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120081 : Nat.Prime 1120081 := by norm_num
theorem hc11120081 : (K28Cubic.c1 : ZMod 1120081) ≠ 0 := by decide
theorem hpExp1120081 : ¬ 1120081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120121 : Nat.Prime 1120121 := by norm_num
theorem hc11120121 : (K28Cubic.c1 : ZMod 1120121) ≠ 0 := by decide
theorem hpExp1120121 : ¬ 1120121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120157 : Nat.Prime 1120157 := by norm_num
theorem hc11120157 : (K28Cubic.c1 : ZMod 1120157) ≠ 0 := by decide
theorem hpExp1120157 : ¬ 1120157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120159 : Nat.Prime 1120159 := by norm_num
theorem hc11120159 : (K28Cubic.c1 : ZMod 1120159) ≠ 0 := by decide
theorem hpExp1120159 : ¬ 1120159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120187 : Nat.Prime 1120187 := by norm_num
theorem hc11120187 : (K28Cubic.c1 : ZMod 1120187) ≠ 0 := by decide
theorem hpExp1120187 : ¬ 1120187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120211 : Nat.Prime 1120211 := by norm_num
theorem hc11120211 : (K28Cubic.c1 : ZMod 1120211) ≠ 0 := by decide
theorem hpExp1120211 : ¬ 1120211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120237 : Nat.Prime 1120237 := by norm_num
theorem hc11120237 : (K28Cubic.c1 : ZMod 1120237) ≠ 0 := by decide
theorem hpExp1120237 : ¬ 1120237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120271 : Nat.Prime 1120271 := by norm_num
theorem hc11120271 : (K28Cubic.c1 : ZMod 1120271) ≠ 0 := by decide
theorem hpExp1120271 : ¬ 1120271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120289 : Nat.Prime 1120289 := by norm_num
theorem hc11120289 : (K28Cubic.c1 : ZMod 1120289) ≠ 0 := by decide
theorem hpExp1120289 : ¬ 1120289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120303 : Nat.Prime 1120303 := by norm_num
theorem hc11120303 : (K28Cubic.c1 : ZMod 1120303) ≠ 0 := by decide
theorem hpExp1120303 : ¬ 1120303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120313 : Nat.Prime 1120313 := by norm_num
theorem hc11120313 : (K28Cubic.c1 : ZMod 1120313) ≠ 0 := by decide
theorem hpExp1120313 : ¬ 1120313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120319 : Nat.Prime 1120319 := by norm_num
theorem hc11120319 : (K28Cubic.c1 : ZMod 1120319) ≠ 0 := by decide
theorem hpExp1120319 : ¬ 1120319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120321 : Nat.Prime 1120321 := by norm_num
theorem hc11120321 : (K28Cubic.c1 : ZMod 1120321) ≠ 0 := by decide
theorem hpExp1120321 : ¬ 1120321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120337 : Nat.Prime 1120337 := by norm_num
theorem hc11120337 : (K28Cubic.c1 : ZMod 1120337) ≠ 0 := by decide
theorem hpExp1120337 : ¬ 1120337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120349 : Nat.Prime 1120349 := by norm_num
theorem hc11120349 : (K28Cubic.c1 : ZMod 1120349) ≠ 0 := by decide
theorem hpExp1120349 : ¬ 1120349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120363 : Nat.Prime 1120363 := by norm_num
theorem hc11120363 : (K28Cubic.c1 : ZMod 1120363) ≠ 0 := by decide
theorem hpExp1120363 : ¬ 1120363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120369 : Nat.Prime 1120369 := by norm_num
theorem hc11120369 : (K28Cubic.c1 : ZMod 1120369) ≠ 0 := by decide
theorem hpExp1120369 : ¬ 1120369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120391 : Nat.Prime 1120391 := by norm_num
theorem hc11120391 : (K28Cubic.c1 : ZMod 1120391) ≠ 0 := by decide
theorem hpExp1120391 : ¬ 1120391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120423 : Nat.Prime 1120423 := by norm_num
theorem hc11120423 : (K28Cubic.c1 : ZMod 1120423) ≠ 0 := by decide
theorem hpExp1120423 : ¬ 1120423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120429 : Nat.Prime 1120429 := by norm_num
theorem hc11120429 : (K28Cubic.c1 : ZMod 1120429) ≠ 0 := by decide
theorem hpExp1120429 : ¬ 1120429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120499 : Nat.Prime 1120499 := by norm_num
theorem hc11120499 : (K28Cubic.c1 : ZMod 1120499) ≠ 0 := by decide
theorem hpExp1120499 : ¬ 1120499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120501 : Nat.Prime 1120501 := by norm_num
theorem hc11120501 : (K28Cubic.c1 : ZMod 1120501) ≠ 0 := by decide
theorem hpExp1120501 : ¬ 1120501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120507 : Nat.Prime 1120507 := by norm_num
theorem hc11120507 : (K28Cubic.c1 : ZMod 1120507) ≠ 0 := by decide
theorem hpExp1120507 : ¬ 1120507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120513 : Nat.Prime 1120513 := by norm_num
theorem hc11120513 : (K28Cubic.c1 : ZMod 1120513) ≠ 0 := by decide
theorem hpExp1120513 : ¬ 1120513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120519 : Nat.Prime 1120519 := by norm_num
theorem hc11120519 : (K28Cubic.c1 : ZMod 1120519) ≠ 0 := by decide
theorem hpExp1120519 : ¬ 1120519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120529 : Nat.Prime 1120529 := by norm_num
theorem hc11120529 : (K28Cubic.c1 : ZMod 1120529) ≠ 0 := by decide
theorem hpExp1120529 : ¬ 1120529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120541 : Nat.Prime 1120541 := by norm_num
theorem hc11120541 : (K28Cubic.c1 : ZMod 1120541) ≠ 0 := by decide
theorem hpExp1120541 : ¬ 1120541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120543 : Nat.Prime 1120543 := by norm_num
theorem hc11120543 : (K28Cubic.c1 : ZMod 1120543) ≠ 0 := by decide
theorem hpExp1120543 : ¬ 1120543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120547 : Nat.Prime 1120547 := by norm_num
theorem hc11120547 : (K28Cubic.c1 : ZMod 1120547) ≠ 0 := by decide
theorem hpExp1120547 : ¬ 1120547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120549 : Nat.Prime 1120549 := by norm_num
theorem hc11120549 : (K28Cubic.c1 : ZMod 1120549) ≠ 0 := by decide
theorem hpExp1120549 : ¬ 1120549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120591 : Nat.Prime 1120591 := by norm_num
theorem hc11120591 : (K28Cubic.c1 : ZMod 1120591) ≠ 0 := by decide
theorem hpExp1120591 : ¬ 1120591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120607 : Nat.Prime 1120607 := by norm_num
theorem hc11120607 : (K28Cubic.c1 : ZMod 1120607) ≠ 0 := by decide
theorem hpExp1120607 : ¬ 1120607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120633 : Nat.Prime 1120633 := by norm_num
theorem hc11120633 : (K28Cubic.c1 : ZMod 1120633) ≠ 0 := by decide
theorem hpExp1120633 : ¬ 1120633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120649 : Nat.Prime 1120649 := by norm_num
theorem hc11120649 : (K28Cubic.c1 : ZMod 1120649) ≠ 0 := by decide
theorem hpExp1120649 : ¬ 1120649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120663 : Nat.Prime 1120663 := by norm_num
theorem hc11120663 : (K28Cubic.c1 : ZMod 1120663) ≠ 0 := by decide
theorem hpExp1120663 : ¬ 1120663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120667 : Nat.Prime 1120667 := by norm_num
theorem hc11120667 : (K28Cubic.c1 : ZMod 1120667) ≠ 0 := by decide
theorem hpExp1120667 : ¬ 1120667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120673 : Nat.Prime 1120673 := by norm_num
theorem hc11120673 : (K28Cubic.c1 : ZMod 1120673) ≠ 0 := by decide
theorem hpExp1120673 : ¬ 1120673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120687 : Nat.Prime 1120687 := by norm_num
theorem hc11120687 : (K28Cubic.c1 : ZMod 1120687) ≠ 0 := by decide
theorem hpExp1120687 : ¬ 1120687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120711 : Nat.Prime 1120711 := by norm_num
theorem hc11120711 : (K28Cubic.c1 : ZMod 1120711) ≠ 0 := by decide
theorem hpExp1120711 : ¬ 1120711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120727 : Nat.Prime 1120727 := by norm_num
theorem hc11120727 : (K28Cubic.c1 : ZMod 1120727) ≠ 0 := by decide
theorem hpExp1120727 : ¬ 1120727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120739 : Nat.Prime 1120739 := by norm_num
theorem hc11120739 : (K28Cubic.c1 : ZMod 1120739) ≠ 0 := by decide
theorem hpExp1120739 : ¬ 1120739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120747 : Nat.Prime 1120747 := by norm_num
theorem hc11120747 : (K28Cubic.c1 : ZMod 1120747) ≠ 0 := by decide
theorem hpExp1120747 : ¬ 1120747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120771 : Nat.Prime 1120771 := by norm_num
theorem hc11120771 : (K28Cubic.c1 : ZMod 1120771) ≠ 0 := by decide
theorem hpExp1120771 : ¬ 1120771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120781 : Nat.Prime 1120781 := by norm_num
theorem hc11120781 : (K28Cubic.c1 : ZMod 1120781) ≠ 0 := by decide
theorem hpExp1120781 : ¬ 1120781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120783 : Nat.Prime 1120783 := by norm_num
theorem hc11120783 : (K28Cubic.c1 : ZMod 1120783) ≠ 0 := by decide
theorem hpExp1120783 : ¬ 1120783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120787 : Nat.Prime 1120787 := by norm_num
theorem hc11120787 : (K28Cubic.c1 : ZMod 1120787) ≠ 0 := by decide
theorem hpExp1120787 : ¬ 1120787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120799 : Nat.Prime 1120799 := by norm_num
theorem hc11120799 : (K28Cubic.c1 : ZMod 1120799) ≠ 0 := by decide
theorem hpExp1120799 : ¬ 1120799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120807 : Nat.Prime 1120807 := by norm_num
theorem hc11120807 : (K28Cubic.c1 : ZMod 1120807) ≠ 0 := by decide
theorem hpExp1120807 : ¬ 1120807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120811 : Nat.Prime 1120811 := by norm_num
theorem hc11120811 : (K28Cubic.c1 : ZMod 1120811) ≠ 0 := by decide
theorem hpExp1120811 : ¬ 1120811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120849 : Nat.Prime 1120849 := by norm_num
theorem hc11120849 : (K28Cubic.c1 : ZMod 1120849) ≠ 0 := by decide
theorem hpExp1120849 : ¬ 1120849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120883 : Nat.Prime 1120883 := by norm_num
theorem hc11120883 : (K28Cubic.c1 : ZMod 1120883) ≠ 0 := by decide
theorem hpExp1120883 : ¬ 1120883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120901 : Nat.Prime 1120901 := by norm_num
theorem hc11120901 : (K28Cubic.c1 : ZMod 1120901) ≠ 0 := by decide
theorem hpExp1120901 : ¬ 1120901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120907 : Nat.Prime 1120907 := by norm_num
theorem hc11120907 : (K28Cubic.c1 : ZMod 1120907) ≠ 0 := by decide
theorem hpExp1120907 : ¬ 1120907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120957 : Nat.Prime 1120957 := by norm_num
theorem hc11120957 : (K28Cubic.c1 : ZMod 1120957) ≠ 0 := by decide
theorem hpExp1120957 : ¬ 1120957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120969 : Nat.Prime 1120969 := by norm_num
theorem hc11120969 : (K28Cubic.c1 : ZMod 1120969) ≠ 0 := by decide
theorem hpExp1120969 : ¬ 1120969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1120993 : Nat.Prime 1120993 := by norm_num
theorem hc11120993 : (K28Cubic.c1 : ZMod 1120993) ≠ 0 := by decide
theorem hpExp1120993 : ¬ 1120993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1120993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121011 : Nat.Prime 1121011 := by norm_num
theorem hc11121011 : (K28Cubic.c1 : ZMod 1121011) ≠ 0 := by decide
theorem hpExp1121011 : ¬ 1121011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121033 : Nat.Prime 1121033 := by norm_num
theorem hc11121033 : (K28Cubic.c1 : ZMod 1121033) ≠ 0 := by decide
theorem hpExp1121033 : ¬ 1121033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121051 : Nat.Prime 1121051 := by norm_num
theorem hc11121051 : (K28Cubic.c1 : ZMod 1121051) ≠ 0 := by decide
theorem hpExp1121051 : ¬ 1121051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121093 : Nat.Prime 1121093 := by norm_num
theorem hc11121093 : (K28Cubic.c1 : ZMod 1121093) ≠ 0 := by decide
theorem hpExp1121093 : ¬ 1121093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121143 : Nat.Prime 1121143 := by norm_num
theorem hc11121143 : (K28Cubic.c1 : ZMod 1121143) ≠ 0 := by decide
theorem hpExp1121143 : ¬ 1121143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121147 : Nat.Prime 1121147 := by norm_num
theorem hc11121147 : (K28Cubic.c1 : ZMod 1121147) ≠ 0 := by decide
theorem hpExp1121147 : ¬ 1121147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121179 : Nat.Prime 1121179 := by norm_num
theorem hc11121179 : (K28Cubic.c1 : ZMod 1121179) ≠ 0 := by decide
theorem hpExp1121179 : ¬ 1121179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121189 : Nat.Prime 1121189 := by norm_num
theorem hc11121189 : (K28Cubic.c1 : ZMod 1121189) ≠ 0 := by decide
theorem hpExp1121189 : ¬ 1121189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121191 : Nat.Prime 1121191 := by norm_num
theorem hc11121191 : (K28Cubic.c1 : ZMod 1121191) ≠ 0 := by decide
theorem hpExp1121191 : ¬ 1121191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121249 : Nat.Prime 1121249 := by norm_num
theorem hc11121249 : (K28Cubic.c1 : ZMod 1121249) ≠ 0 := by decide
theorem hpExp1121249 : ¬ 1121249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121257 : Nat.Prime 1121257 := by norm_num
theorem hc11121257 : (K28Cubic.c1 : ZMod 1121257) ≠ 0 := by decide
theorem hpExp1121257 : ¬ 1121257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121297 : Nat.Prime 1121297 := by norm_num
theorem hc11121297 : (K28Cubic.c1 : ZMod 1121297) ≠ 0 := by decide
theorem hpExp1121297 : ¬ 1121297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121317 : Nat.Prime 1121317 := by norm_num
theorem hc11121317 : (K28Cubic.c1 : ZMod 1121317) ≠ 0 := by decide
theorem hpExp1121317 : ¬ 1121317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121347 : Nat.Prime 1121347 := by norm_num
theorem hc11121347 : (K28Cubic.c1 : ZMod 1121347) ≠ 0 := by decide
theorem hpExp1121347 : ¬ 1121347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121357 : Nat.Prime 1121357 := by norm_num
theorem hc11121357 : (K28Cubic.c1 : ZMod 1121357) ≠ 0 := by decide
theorem hpExp1121357 : ¬ 1121357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121369 : Nat.Prime 1121369 := by norm_num
theorem hc11121369 : (K28Cubic.c1 : ZMod 1121369) ≠ 0 := by decide
theorem hpExp1121369 : ¬ 1121369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121383 : Nat.Prime 1121383 := by norm_num
theorem hc11121383 : (K28Cubic.c1 : ZMod 1121383) ≠ 0 := by decide
theorem hpExp1121383 : ¬ 1121383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121389 : Nat.Prime 1121389 := by norm_num
theorem hc11121389 : (K28Cubic.c1 : ZMod 1121389) ≠ 0 := by decide
theorem hpExp1121389 : ¬ 1121389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121423 : Nat.Prime 1121423 := by norm_num
theorem hc11121423 : (K28Cubic.c1 : ZMod 1121423) ≠ 0 := by decide
theorem hpExp1121423 : ¬ 1121423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121431 : Nat.Prime 1121431 := by norm_num
theorem hc11121431 : (K28Cubic.c1 : ZMod 1121431) ≠ 0 := by decide
theorem hpExp1121431 : ¬ 1121431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121447 : Nat.Prime 1121447 := by norm_num
theorem hc11121447 : (K28Cubic.c1 : ZMod 1121447) ≠ 0 := by decide
theorem hpExp1121447 : ¬ 1121447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121453 : Nat.Prime 1121453 := by norm_num
theorem hc11121453 : (K28Cubic.c1 : ZMod 1121453) ≠ 0 := by decide
theorem hpExp1121453 : ¬ 1121453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121509 : Nat.Prime 1121509 := by norm_num
theorem hc11121509 : (K28Cubic.c1 : ZMod 1121509) ≠ 0 := by decide
theorem hpExp1121509 : ¬ 1121509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121539 : Nat.Prime 1121539 := by norm_num
theorem hc11121539 : (K28Cubic.c1 : ZMod 1121539) ≠ 0 := by decide
theorem hpExp1121539 : ¬ 1121539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121543 : Nat.Prime 1121543 := by norm_num
theorem hc11121543 : (K28Cubic.c1 : ZMod 1121543) ≠ 0 := by decide
theorem hpExp1121543 : ¬ 1121543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121557 : Nat.Prime 1121557 := by norm_num
theorem hc11121557 : (K28Cubic.c1 : ZMod 1121557) ≠ 0 := by decide
theorem hpExp1121557 : ¬ 1121557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121621 : Nat.Prime 1121621 := by norm_num
theorem hc11121621 : (K28Cubic.c1 : ZMod 1121621) ≠ 0 := by decide
theorem hpExp1121621 : ¬ 1121621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121629 : Nat.Prime 1121629 := by norm_num
theorem hc11121629 : (K28Cubic.c1 : ZMod 1121629) ≠ 0 := by decide
theorem hpExp1121629 : ¬ 1121629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121671 : Nat.Prime 1121671 := by norm_num
theorem hc11121671 : (K28Cubic.c1 : ZMod 1121671) ≠ 0 := by decide
theorem hpExp1121671 : ¬ 1121671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121689 : Nat.Prime 1121689 := by norm_num
theorem hc11121689 : (K28Cubic.c1 : ZMod 1121689) ≠ 0 := by decide
theorem hpExp1121689 : ¬ 1121689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121693 : Nat.Prime 1121693 := by norm_num
theorem hc11121693 : (K28Cubic.c1 : ZMod 1121693) ≠ 0 := by decide
theorem hpExp1121693 : ¬ 1121693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121707 : Nat.Prime 1121707 := by norm_num
theorem hc11121707 : (K28Cubic.c1 : ZMod 1121707) ≠ 0 := by decide
theorem hpExp1121707 : ¬ 1121707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121737 : Nat.Prime 1121737 := by norm_num
theorem hc11121737 : (K28Cubic.c1 : ZMod 1121737) ≠ 0 := by decide
theorem hpExp1121737 : ¬ 1121737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121831 : Nat.Prime 1121831 := by norm_num
theorem hc11121831 : (K28Cubic.c1 : ZMod 1121831) ≠ 0 := by decide
theorem hpExp1121831 : ¬ 1121831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121837 : Nat.Prime 1121837 := by norm_num
theorem hc11121837 : (K28Cubic.c1 : ZMod 1121837) ≠ 0 := by decide
theorem hpExp1121837 : ¬ 1121837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121867 : Nat.Prime 1121867 := by norm_num
theorem hc11121867 : (K28Cubic.c1 : ZMod 1121867) ≠ 0 := by decide
theorem hpExp1121867 : ¬ 1121867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1121899 : Nat.Prime 1121899 := by norm_num
theorem hc11121899 : (K28Cubic.c1 : ZMod 1121899) ≠ 0 := by decide
theorem hpExp1121899 : ¬ 1121899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1121899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122001 : Nat.Prime 1122001 := by norm_num
theorem hc11122001 : (K28Cubic.c1 : ZMod 1122001) ≠ 0 := by decide
theorem hpExp1122001 : ¬ 1122001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122029 : Nat.Prime 1122029 := by norm_num
theorem hc11122029 : (K28Cubic.c1 : ZMod 1122029) ≠ 0 := by decide
theorem hpExp1122029 : ¬ 1122029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122053 : Nat.Prime 1122053 := by norm_num
theorem hc11122053 : (K28Cubic.c1 : ZMod 1122053) ≠ 0 := by decide
theorem hpExp1122053 : ¬ 1122053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122071 : Nat.Prime 1122071 := by norm_num
theorem hc11122071 : (K28Cubic.c1 : ZMod 1122071) ≠ 0 := by decide
theorem hpExp1122071 : ¬ 1122071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122089 : Nat.Prime 1122089 := by norm_num
theorem hc11122089 : (K28Cubic.c1 : ZMod 1122089) ≠ 0 := by decide
theorem hpExp1122089 : ¬ 1122089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122091 : Nat.Prime 1122091 := by norm_num
theorem hc11122091 : (K28Cubic.c1 : ZMod 1122091) ≠ 0 := by decide
theorem hpExp1122091 : ¬ 1122091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122131 : Nat.Prime 1122131 := by norm_num
theorem hc11122131 : (K28Cubic.c1 : ZMod 1122131) ≠ 0 := by decide
theorem hpExp1122131 : ¬ 1122131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122133 : Nat.Prime 1122133 := by norm_num
theorem hc11122133 : (K28Cubic.c1 : ZMod 1122133) ≠ 0 := by decide
theorem hpExp1122133 : ¬ 1122133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122139 : Nat.Prime 1122139 := by norm_num
theorem hc11122139 : (K28Cubic.c1 : ZMod 1122139) ≠ 0 := by decide
theorem hpExp1122139 : ¬ 1122139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122179 : Nat.Prime 1122179 := by norm_num
theorem hc11122179 : (K28Cubic.c1 : ZMod 1122179) ≠ 0 := by decide
theorem hpExp1122179 : ¬ 1122179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122181 : Nat.Prime 1122181 := by norm_num
theorem hc11122181 : (K28Cubic.c1 : ZMod 1122181) ≠ 0 := by decide
theorem hpExp1122181 : ¬ 1122181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122263 : Nat.Prime 1122263 := by norm_num
theorem hc11122263 : (K28Cubic.c1 : ZMod 1122263) ≠ 0 := by decide
theorem hpExp1122263 : ¬ 1122263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122281 : Nat.Prime 1122281 := by norm_num
theorem hc11122281 : (K28Cubic.c1 : ZMod 1122281) ≠ 0 := by decide
theorem hpExp1122281 : ¬ 1122281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122283 : Nat.Prime 1122283 := by norm_num
theorem hc11122283 : (K28Cubic.c1 : ZMod 1122283) ≠ 0 := by decide
theorem hpExp1122283 : ¬ 1122283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122287 : Nat.Prime 1122287 := by norm_num
theorem hc11122287 : (K28Cubic.c1 : ZMod 1122287) ≠ 0 := by decide
theorem hpExp1122287 : ¬ 1122287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122367 : Nat.Prime 1122367 := by norm_num
theorem hc11122367 : (K28Cubic.c1 : ZMod 1122367) ≠ 0 := by decide
theorem hpExp1122367 : ¬ 1122367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122371 : Nat.Prime 1122371 := by norm_num
theorem hc11122371 : (K28Cubic.c1 : ZMod 1122371) ≠ 0 := by decide
theorem hpExp1122371 : ¬ 1122371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122389 : Nat.Prime 1122389 := by norm_num
theorem hc11122389 : (K28Cubic.c1 : ZMod 1122389) ≠ 0 := by decide
theorem hpExp1122389 : ¬ 1122389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122419 : Nat.Prime 1122419 := by norm_num
theorem hc11122419 : (K28Cubic.c1 : ZMod 1122419) ≠ 0 := by decide
theorem hpExp1122419 : ¬ 1122419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122427 : Nat.Prime 1122427 := by norm_num
theorem hc11122427 : (K28Cubic.c1 : ZMod 1122427) ≠ 0 := by decide
theorem hpExp1122427 : ¬ 1122427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122431 : Nat.Prime 1122431 := by norm_num
theorem hc11122431 : (K28Cubic.c1 : ZMod 1122431) ≠ 0 := by decide
theorem hpExp1122431 : ¬ 1122431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122437 : Nat.Prime 1122437 := by norm_num
theorem hc11122437 : (K28Cubic.c1 : ZMod 1122437) ≠ 0 := by decide
theorem hpExp1122437 : ¬ 1122437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122467 : Nat.Prime 1122467 := by norm_num
theorem hc11122467 : (K28Cubic.c1 : ZMod 1122467) ≠ 0 := by decide
theorem hpExp1122467 : ¬ 1122467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122481 : Nat.Prime 1122481 := by norm_num
theorem hc11122481 : (K28Cubic.c1 : ZMod 1122481) ≠ 0 := by decide
theorem hpExp1122481 : ¬ 1122481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122491 : Nat.Prime 1122491 := by norm_num
theorem hc11122491 : (K28Cubic.c1 : ZMod 1122491) ≠ 0 := by decide
theorem hpExp1122491 : ¬ 1122491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122529 : Nat.Prime 1122529 := by norm_num
theorem hc11122529 : (K28Cubic.c1 : ZMod 1122529) ≠ 0 := by decide
theorem hpExp1122529 : ¬ 1122529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122533 : Nat.Prime 1122533 := by norm_num
theorem hc11122533 : (K28Cubic.c1 : ZMod 1122533) ≠ 0 := by decide
theorem hpExp1122533 : ¬ 1122533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122551 : Nat.Prime 1122551 := by norm_num
theorem hc11122551 : (K28Cubic.c1 : ZMod 1122551) ≠ 0 := by decide
theorem hpExp1122551 : ¬ 1122551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122571 : Nat.Prime 1122571 := by norm_num
theorem hc11122571 : (K28Cubic.c1 : ZMod 1122571) ≠ 0 := by decide
theorem hpExp1122571 : ¬ 1122571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122587 : Nat.Prime 1122587 := by norm_num
theorem hc11122587 : (K28Cubic.c1 : ZMod 1122587) ≠ 0 := by decide
theorem hpExp1122587 : ¬ 1122587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122623 : Nat.Prime 1122623 := by norm_num
theorem hc11122623 : (K28Cubic.c1 : ZMod 1122623) ≠ 0 := by decide
theorem hpExp1122623 : ¬ 1122623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122643 : Nat.Prime 1122643 := by norm_num
theorem hc11122643 : (K28Cubic.c1 : ZMod 1122643) ≠ 0 := by decide
theorem hpExp1122643 : ¬ 1122643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122647 : Nat.Prime 1122647 := by norm_num
theorem hc11122647 : (K28Cubic.c1 : ZMod 1122647) ≠ 0 := by decide
theorem hpExp1122647 : ¬ 1122647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122659 : Nat.Prime 1122659 := by norm_num
theorem hc11122659 : (K28Cubic.c1 : ZMod 1122659) ≠ 0 := by decide
theorem hpExp1122659 : ¬ 1122659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122679 : Nat.Prime 1122679 := by norm_num
theorem hc11122679 : (K28Cubic.c1 : ZMod 1122679) ≠ 0 := by decide
theorem hpExp1122679 : ¬ 1122679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122721 : Nat.Prime 1122721 := by norm_num
theorem hc11122721 : (K28Cubic.c1 : ZMod 1122721) ≠ 0 := by decide
theorem hpExp1122721 : ¬ 1122721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122739 : Nat.Prime 1122739 := by norm_num
theorem hc11122739 : (K28Cubic.c1 : ZMod 1122739) ≠ 0 := by decide
theorem hpExp1122739 : ¬ 1122739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122757 : Nat.Prime 1122757 := by norm_num
theorem hc11122757 : (K28Cubic.c1 : ZMod 1122757) ≠ 0 := by decide
theorem hpExp1122757 : ¬ 1122757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122857 : Nat.Prime 1122857 := by norm_num
theorem hc11122857 : (K28Cubic.c1 : ZMod 1122857) ≠ 0 := by decide
theorem hpExp1122857 : ¬ 1122857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122887 : Nat.Prime 1122887 := by norm_num
theorem hc11122887 : (K28Cubic.c1 : ZMod 1122887) ≠ 0 := by decide
theorem hpExp1122887 : ¬ 1122887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122941 : Nat.Prime 1122941 := by norm_num
theorem hc11122941 : (K28Cubic.c1 : ZMod 1122941) ≠ 0 := by decide
theorem hpExp1122941 : ¬ 1122941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1122997 : Nat.Prime 1122997 := by norm_num
theorem hc11122997 : (K28Cubic.c1 : ZMod 1122997) ≠ 0 := by decide
theorem hpExp1122997 : ¬ 1122997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1122997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123079 : Nat.Prime 1123079 := by norm_num
theorem hc11123079 : (K28Cubic.c1 : ZMod 1123079) ≠ 0 := by decide
theorem hpExp1123079 : ¬ 1123079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123093 : Nat.Prime 1123093 := by norm_num
theorem hc11123093 : (K28Cubic.c1 : ZMod 1123093) ≠ 0 := by decide
theorem hpExp1123093 : ¬ 1123093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123127 : Nat.Prime 1123127 := by norm_num
theorem hc11123127 : (K28Cubic.c1 : ZMod 1123127) ≠ 0 := by decide
theorem hpExp1123127 : ¬ 1123127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123181 : Nat.Prime 1123181 := by norm_num
theorem hc11123181 : (K28Cubic.c1 : ZMod 1123181) ≠ 0 := by decide
theorem hpExp1123181 : ¬ 1123181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123189 : Nat.Prime 1123189 := by norm_num
theorem hc11123189 : (K28Cubic.c1 : ZMod 1123189) ≠ 0 := by decide
theorem hpExp1123189 : ¬ 1123189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123211 : Nat.Prime 1123211 := by norm_num
theorem hc11123211 : (K28Cubic.c1 : ZMod 1123211) ≠ 0 := by decide
theorem hpExp1123211 : ¬ 1123211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123219 : Nat.Prime 1123219 := by norm_num
theorem hc11123219 : (K28Cubic.c1 : ZMod 1123219) ≠ 0 := by decide
theorem hpExp1123219 : ¬ 1123219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123247 : Nat.Prime 1123247 := by norm_num
theorem hc11123247 : (K28Cubic.c1 : ZMod 1123247) ≠ 0 := by decide
theorem hpExp1123247 : ¬ 1123247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123267 : Nat.Prime 1123267 := by norm_num
theorem hc11123267 : (K28Cubic.c1 : ZMod 1123267) ≠ 0 := by decide
theorem hpExp1123267 : ¬ 1123267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123279 : Nat.Prime 1123279 := by norm_num
theorem hc11123279 : (K28Cubic.c1 : ZMod 1123279) ≠ 0 := by decide
theorem hpExp1123279 : ¬ 1123279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123303 : Nat.Prime 1123303 := by norm_num
theorem hc11123303 : (K28Cubic.c1 : ZMod 1123303) ≠ 0 := by decide
theorem hpExp1123303 : ¬ 1123303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123307 : Nat.Prime 1123307 := by norm_num
theorem hc11123307 : (K28Cubic.c1 : ZMod 1123307) ≠ 0 := by decide
theorem hpExp1123307 : ¬ 1123307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123319 : Nat.Prime 1123319 := by norm_num
theorem hc11123319 : (K28Cubic.c1 : ZMod 1123319) ≠ 0 := by decide
theorem hpExp1123319 : ¬ 1123319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123327 : Nat.Prime 1123327 := by norm_num
theorem hc11123327 : (K28Cubic.c1 : ZMod 1123327) ≠ 0 := by decide
theorem hpExp1123327 : ¬ 1123327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1123361 : Nat.Prime 1123361 := by norm_num
theorem hc11123361 : (K28Cubic.c1 : ZMod 1123361) ≠ 0 := by decide
theorem hpExp1123361 : ¬ 1123361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block87040

/-- Raw-root certificates 87040 through 87295; original columns are stored explicitly. -/
def cert87040 : Fin 256 → RootCert := ![
  { original := ⟨87057, by norm_num⟩, p := 1119359, hp := Block87040.hp1119359, r := 768309, t := 200051, hrt := by decide, hc1 := Block87040.hc11119359, hpExp := Block87040.hpExp1119359, ht := by decide },
  { original := ⟨87058, by norm_num⟩, p := 1119389, hp := Block87040.hp1119389, r := 347934, t := 641418, hrt := by decide, hc1 := Block87040.hc11119389, hpExp := Block87040.hpExp1119389, ht := by decide },
  { original := ⟨87059, by norm_num⟩, p := 1119397, hp := Block87040.hp1119397, r := 53406, t := 1095926, hrt := by decide, hc1 := Block87040.hc11119397, hpExp := Block87040.hpExp1119397, ht := by decide },
  { original := ⟨87060, by norm_num⟩, p := 1119397, hp := Block87040.hp1119397, r := 533709, t := 790305, hrt := by decide, hc1 := Block87040.hc11119397, hpExp := Block87040.hpExp1119397, ht := by decide },
  { original := ⟨87061, by norm_num⟩, p := 1119397, hp := Block87040.hp1119397, r := 982046, t := 352563, hrt := by decide, hc1 := Block87040.hc11119397, hpExp := Block87040.hpExp1119397, ht := by decide },
  { original := ⟨87062, by norm_num⟩, p := 1119403, hp := Block87040.hp1119403, r := 168850, t := 45285, hrt := by decide, hc1 := Block87040.hc11119403, hpExp := Block87040.hpExp1119403, ht := by decide },
  { original := ⟨87063, by norm_num⟩, p := 1119449, hp := Block87040.hp1119449, r := 648887, t := 12243, hrt := by decide, hc1 := Block87040.hc11119449, hpExp := Block87040.hpExp1119449, ht := by decide },
  { original := ⟨87064, by norm_num⟩, p := 1119449, hp := Block87040.hp1119449, r := 735192, t := 581662, hrt := by decide, hc1 := Block87040.hc11119449, hpExp := Block87040.hpExp1119449, ht := by decide },
  { original := ⟨87065, by norm_num⟩, p := 1119449, hp := Block87040.hp1119449, r := 790218, t := 525544, hrt := by decide, hc1 := Block87040.hc11119449, hpExp := Block87040.hpExp1119449, ht := by decide },
  { original := ⟨87066, by norm_num⟩, p := 1119523, hp := Block87040.hp1119523, r := 940862, t := 1070236, hrt := by decide, hc1 := Block87040.hc11119523, hpExp := Block87040.hpExp1119523, ht := by decide },
  { original := ⟨87067, by norm_num⟩, p := 1119557, hp := Block87040.hp1119557, r := 439818, t := 925589, hrt := by decide, hc1 := Block87040.hc11119557, hpExp := Block87040.hpExp1119557, ht := by decide },
  { original := ⟨87068, by norm_num⟩, p := 1119557, hp := Block87040.hp1119557, r := 732492, t := 338362, hrt := by decide, hc1 := Block87040.hc11119557, hpExp := Block87040.hpExp1119557, ht := by decide },
  { original := ⟨87069, by norm_num⟩, p := 1119557, hp := Block87040.hp1119557, r := 792116, t := 975163, hrt := by decide, hc1 := Block87040.hc11119557, hpExp := Block87040.hpExp1119557, ht := by decide },
  { original := ⟨87070, by norm_num⟩, p := 1119577, hp := Block87040.hp1119577, r := 719819, t := 977288, hrt := by decide, hc1 := Block87040.hc11119577, hpExp := Block87040.hpExp1119577, ht := by decide },
  { original := ⟨87071, by norm_num⟩, p := 1119607, hp := Block87040.hp1119607, r := 50442, t := 562759, hrt := by decide, hc1 := Block87040.hc11119607, hpExp := Block87040.hpExp1119607, ht := by decide },
  { original := ⟨87072, by norm_num⟩, p := 1119611, hp := Block87040.hp1119611, r := 491775, t := 419031, hrt := by decide, hc1 := Block87040.hc11119611, hpExp := Block87040.hpExp1119611, ht := by decide },
  { original := ⟨87073, by norm_num⟩, p := 1119649, hp := Block87040.hp1119649, r := 930764, t := 1058348, hrt := by decide, hc1 := Block87040.hc11119649, hpExp := Block87040.hpExp1119649, ht := by decide },
  { original := ⟨87074, by norm_num⟩, p := 1119653, hp := Block87040.hp1119653, r := 530623, t := 636419, hrt := by decide, hc1 := Block87040.hc11119653, hpExp := Block87040.hpExp1119653, ht := by decide },
  { original := ⟨87075, by norm_num⟩, p := 1119659, hp := Block87040.hp1119659, r := 207189, t := 128542, hrt := by decide, hc1 := Block87040.hc11119659, hpExp := Block87040.hpExp1119659, ht := by decide },
  { original := ⟨87076, by norm_num⟩, p := 1119697, hp := Block87040.hp1119697, r := 756072, t := 795355, hrt := by decide, hc1 := Block87040.hc11119697, hpExp := Block87040.hpExp1119697, ht := by decide },
  { original := ⟨87077, by norm_num⟩, p := 1119707, hp := Block87040.hp1119707, r := 285858, t := 752444, hrt := by decide, hc1 := Block87040.hc11119707, hpExp := Block87040.hpExp1119707, ht := by decide },
  { original := ⟨87078, by norm_num⟩, p := 1119733, hp := Block87040.hp1119733, r := 968165, t := 1100995, hrt := by decide, hc1 := Block87040.hc11119733, hpExp := Block87040.hpExp1119733, ht := by decide },
  { original := ⟨87079, by norm_num⟩, p := 1119737, hp := Block87040.hp1119737, r := 295307, t := 518725, hrt := by decide, hc1 := Block87040.hc11119737, hpExp := Block87040.hpExp1119737, ht := by decide },
  { original := ⟨87080, by norm_num⟩, p := 1119793, hp := Block87040.hp1119793, r := 327996, t := 547671, hrt := by decide, hc1 := Block87040.hc11119793, hpExp := Block87040.hpExp1119793, ht := by decide },
  { original := ⟨87081, by norm_num⟩, p := 1119793, hp := Block87040.hp1119793, r := 632132, t := 732733, hrt := by decide, hc1 := Block87040.hc11119793, hpExp := Block87040.hpExp1119793, ht := by decide },
  { original := ⟨87082, by norm_num⟩, p := 1119793, hp := Block87040.hp1119793, r := 884646, t := 959182, hrt := by decide, hc1 := Block87040.hc11119793, hpExp := Block87040.hpExp1119793, ht := by decide },
  { original := ⟨87083, by norm_num⟩, p := 1119799, hp := Block87040.hp1119799, r := 794904, t := 612206, hrt := by decide, hc1 := Block87040.hc11119799, hpExp := Block87040.hpExp1119799, ht := by decide },
  { original := ⟨87084, by norm_num⟩, p := 1119817, hp := Block87040.hp1119817, r := 448945, t := 874500, hrt := by decide, hc1 := Block87040.hc11119817, hpExp := Block87040.hpExp1119817, ht := by decide },
  { original := ⟨87085, by norm_num⟩, p := 1119823, hp := Block87040.hp1119823, r := 27198, t := 570945, hrt := by decide, hc1 := Block87040.hc11119823, hpExp := Block87040.hpExp1119823, ht := by decide },
  { original := ⟨87086, by norm_num⟩, p := 1119857, hp := Block87040.hp1119857, r := 979991, t := 617632, hrt := by decide, hc1 := Block87040.hc11119857, hpExp := Block87040.hpExp1119857, ht := by decide },
  { original := ⟨87087, by norm_num⟩, p := 1119863, hp := Block87040.hp1119863, r := 810196, t := 353628, hrt := by decide, hc1 := Block87040.hc11119863, hpExp := Block87040.hpExp1119863, ht := by decide },
  { original := ⟨87088, by norm_num⟩, p := 1119871, hp := Block87040.hp1119871, r := 968715, t := 415476, hrt := by decide, hc1 := Block87040.hc11119871, hpExp := Block87040.hpExp1119871, ht := by decide },
  { original := ⟨87089, by norm_num⟩, p := 1119907, hp := Block87040.hp1119907, r := 812534, t := 649009, hrt := by decide, hc1 := Block87040.hc11119907, hpExp := Block87040.hpExp1119907, ht := by decide },
  { original := ⟨87090, by norm_num⟩, p := 1119913, hp := Block87040.hp1119913, r := 70095, t := 270516, hrt := by decide, hc1 := Block87040.hc11119913, hpExp := Block87040.hpExp1119913, ht := by decide },
  { original := ⟨87091, by norm_num⟩, p := 1119913, hp := Block87040.hp1119913, r := 358159, t := 678322, hrt := by decide, hc1 := Block87040.hc11119913, hpExp := Block87040.hpExp1119913, ht := by decide },
  { original := ⟨87092, by norm_num⟩, p := 1119913, hp := Block87040.hp1119913, r := 767863, t := 171075, hrt := by decide, hc1 := Block87040.hc11119913, hpExp := Block87040.hpExp1119913, ht := by decide },
  { original := ⟨87093, by norm_num⟩, p := 1119947, hp := Block87040.hp1119947, r := 380433, t := 469854, hrt := by decide, hc1 := Block87040.hc11119947, hpExp := Block87040.hpExp1119947, ht := by decide },
  { original := ⟨87094, by norm_num⟩, p := 1119959, hp := Block87040.hp1119959, r := 1059640, t := 743728, hrt := by decide, hc1 := Block87040.hc11119959, hpExp := Block87040.hpExp1119959, ht := by decide },
  { original := ⟨87095, by norm_num⟩, p := 1120001, hp := Block87040.hp1120001, r := 604904, t := 660509, hrt := by decide, hc1 := Block87040.hc11120001, hpExp := Block87040.hpExp1120001, ht := by decide },
  { original := ⟨87096, by norm_num⟩, p := 1120019, hp := Block87040.hp1120019, r := 1057660, t := 733418, hrt := by decide, hc1 := Block87040.hc11120019, hpExp := Block87040.hpExp1120019, ht := by decide },
  { original := ⟨87097, by norm_num⟩, p := 1120051, hp := Block87040.hp1120051, r := 430208, t := 752862, hrt := by decide, hc1 := Block87040.hc11120051, hpExp := Block87040.hpExp1120051, ht := by decide },
  { original := ⟨87098, by norm_num⟩, p := 1120073, hp := Block87040.hp1120073, r := 1106218, t := 717183, hrt := by decide, hc1 := Block87040.hc11120073, hpExp := Block87040.hpExp1120073, ht := by decide },
  { original := ⟨87099, by norm_num⟩, p := 1120081, hp := Block87040.hp1120081, r := 406773, t := 571332, hrt := by decide, hc1 := Block87040.hc11120081, hpExp := Block87040.hpExp1120081, ht := by decide },
  { original := ⟨87100, by norm_num⟩, p := 1120121, hp := Block87040.hp1120121, r := 8386, t := 576334, hrt := by decide, hc1 := Block87040.hc11120121, hpExp := Block87040.hpExp1120121, ht := by decide },
  { original := ⟨87101, by norm_num⟩, p := 1120157, hp := Block87040.hp1120157, r := 268545, t := 8505, hrt := by decide, hc1 := Block87040.hc11120157, hpExp := Block87040.hpExp1120157, ht := by decide },
  { original := ⟨87102, by norm_num⟩, p := 1120159, hp := Block87040.hp1120159, r := 1045374, t := 799771, hrt := by decide, hc1 := Block87040.hc11120159, hpExp := Block87040.hpExp1120159, ht := by decide },
  { original := ⟨87103, by norm_num⟩, p := 1120187, hp := Block87040.hp1120187, r := 723066, t := 163503, hrt := by decide, hc1 := Block87040.hc11120187, hpExp := Block87040.hpExp1120187, ht := by decide },
  { original := ⟨87104, by norm_num⟩, p := 1120211, hp := Block87040.hp1120211, r := 595016, t := 313532, hrt := by decide, hc1 := Block87040.hc11120211, hpExp := Block87040.hpExp1120211, ht := by decide },
  { original := ⟨87105, by norm_num⟩, p := 1120237, hp := Block87040.hp1120237, r := 613065, t := 566377, hrt := by decide, hc1 := Block87040.hc11120237, hpExp := Block87040.hpExp1120237, ht := by decide },
  { original := ⟨87106, by norm_num⟩, p := 1120271, hp := Block87040.hp1120271, r := 511603, t := 308041, hrt := by decide, hc1 := Block87040.hc11120271, hpExp := Block87040.hpExp1120271, ht := by decide },
  { original := ⟨87107, by norm_num⟩, p := 1120289, hp := Block87040.hp1120289, r := 704752, t := 182784, hrt := by decide, hc1 := Block87040.hc11120289, hpExp := Block87040.hpExp1120289, ht := by decide },
  { original := ⟨87108, by norm_num⟩, p := 1120303, hp := Block87040.hp1120303, r := 96798, t := 1095032, hrt := by decide, hc1 := Block87040.hc11120303, hpExp := Block87040.hpExp1120303, ht := by decide },
  { original := ⟨87109, by norm_num⟩, p := 1120313, hp := Block87040.hp1120313, r := 551553, t := 907505, hrt := by decide, hc1 := Block87040.hc11120313, hpExp := Block87040.hpExp1120313, ht := by decide },
  { original := ⟨87110, by norm_num⟩, p := 1120313, hp := Block87040.hp1120313, r := 568487, t := 567817, hrt := by decide, hc1 := Block87040.hc11120313, hpExp := Block87040.hpExp1120313, ht := by decide },
  { original := ⟨87111, by norm_num⟩, p := 1120313, hp := Block87040.hp1120313, r := 955287, t := 765304, hrt := by decide, hc1 := Block87040.hc11120313, hpExp := Block87040.hpExp1120313, ht := by decide },
  { original := ⟨87112, by norm_num⟩, p := 1120319, hp := Block87040.hp1120319, r := 124492, t := 284183, hrt := by decide, hc1 := Block87040.hc11120319, hpExp := Block87040.hpExp1120319, ht := by decide },
  { original := ⟨87113, by norm_num⟩, p := 1120319, hp := Block87040.hp1120319, r := 573131, t := 112543, hrt := by decide, hc1 := Block87040.hc11120319, hpExp := Block87040.hpExp1120319, ht := by decide },
  { original := ⟨87114, by norm_num⟩, p := 1120319, hp := Block87040.hp1120319, r := 595265, t := 723593, hrt := by decide, hc1 := Block87040.hc11120319, hpExp := Block87040.hpExp1120319, ht := by decide },
  { original := ⟨87115, by norm_num⟩, p := 1120321, hp := Block87040.hp1120321, r := 703448, t := 1061038, hrt := by decide, hc1 := Block87040.hc11120321, hpExp := Block87040.hpExp1120321, ht := by decide },
  { original := ⟨87116, by norm_num⟩, p := 1120337, hp := Block87040.hp1120337, r := 161575, t := 596314, hrt := by decide, hc1 := Block87040.hc11120337, hpExp := Block87040.hpExp1120337, ht := by decide },
  { original := ⟨87117, by norm_num⟩, p := 1120349, hp := Block87040.hp1120349, r := 187382, t := 601860, hrt := by decide, hc1 := Block87040.hc11120349, hpExp := Block87040.hpExp1120349, ht := by decide },
  { original := ⟨87118, by norm_num⟩, p := 1120363, hp := Block87040.hp1120363, r := 379136, t := 729971, hrt := by decide, hc1 := Block87040.hc11120363, hpExp := Block87040.hpExp1120363, ht := by decide },
  { original := ⟨87119, by norm_num⟩, p := 1120369, hp := Block87040.hp1120369, r := 20587, t := 927429, hrt := by decide, hc1 := Block87040.hc11120369, hpExp := Block87040.hpExp1120369, ht := by decide },
  { original := ⟨87120, by norm_num⟩, p := 1120391, hp := Block87040.hp1120391, r := 1031622, t := 633993, hrt := by decide, hc1 := Block87040.hc11120391, hpExp := Block87040.hpExp1120391, ht := by decide },
  { original := ⟨87121, by norm_num⟩, p := 1120423, hp := Block87040.hp1120423, r := 923778, t := 957718, hrt := by decide, hc1 := Block87040.hc11120423, hpExp := Block87040.hpExp1120423, ht := by decide },
  { original := ⟨87122, by norm_num⟩, p := 1120429, hp := Block87040.hp1120429, r := 921988, t := 467992, hrt := by decide, hc1 := Block87040.hc11120429, hpExp := Block87040.hpExp1120429, ht := by decide },
  { original := ⟨87123, by norm_num⟩, p := 1120499, hp := Block87040.hp1120499, r := 622974, t := 941307, hrt := by decide, hc1 := Block87040.hc11120499, hpExp := Block87040.hpExp1120499, ht := by decide },
  { original := ⟨87124, by norm_num⟩, p := 1120501, hp := Block87040.hp1120501, r := 479387, t := 247476, hrt := by decide, hc1 := Block87040.hc11120501, hpExp := Block87040.hpExp1120501, ht := by decide },
  { original := ⟨87125, by norm_num⟩, p := 1120501, hp := Block87040.hp1120501, r := 809152, t := 106023, hrt := by decide, hc1 := Block87040.hc11120501, hpExp := Block87040.hpExp1120501, ht := by decide },
  { original := ⟨87126, by norm_num⟩, p := 1120501, hp := Block87040.hp1120501, r := 921041, t := 767002, hrt := by decide, hc1 := Block87040.hc11120501, hpExp := Block87040.hpExp1120501, ht := by decide },
  { original := ⟨87127, by norm_num⟩, p := 1120507, hp := Block87040.hp1120507, r := 86285, t := 183689, hrt := by decide, hc1 := Block87040.hc11120507, hpExp := Block87040.hpExp1120507, ht := by decide },
  { original := ⟨87128, by norm_num⟩, p := 1120507, hp := Block87040.hp1120507, r := 379051, t := 981397, hrt := by decide, hc1 := Block87040.hc11120507, hpExp := Block87040.hpExp1120507, ht := by decide },
  { original := ⟨87129, by norm_num⟩, p := 1120507, hp := Block87040.hp1120507, r := 744449, t := 1075928, hrt := by decide, hc1 := Block87040.hc11120507, hpExp := Block87040.hpExp1120507, ht := by decide },
  { original := ⟨87130, by norm_num⟩, p := 1120513, hp := Block87040.hp1120513, r := 186102, t := 660468, hrt := by decide, hc1 := Block87040.hc11120513, hpExp := Block87040.hpExp1120513, ht := by decide },
  { original := ⟨87131, by norm_num⟩, p := 1120519, hp := Block87040.hp1120519, r := 320413, t := 230523, hrt := by decide, hc1 := Block87040.hc11120519, hpExp := Block87040.hpExp1120519, ht := by decide },
  { original := ⟨87132, by norm_num⟩, p := 1120529, hp := Block87040.hp1120529, r := 1035439, t := 748755, hrt := by decide, hc1 := Block87040.hc11120529, hpExp := Block87040.hpExp1120529, ht := by decide },
  { original := ⟨87133, by norm_num⟩, p := 1120541, hp := Block87040.hp1120541, r := 268809, t := 462675, hrt := by decide, hc1 := Block87040.hc11120541, hpExp := Block87040.hpExp1120541, ht := by decide },
  { original := ⟨87134, by norm_num⟩, p := 1120543, hp := Block87040.hp1120543, r := 61973, t := 950684, hrt := by decide, hc1 := Block87040.hc11120543, hpExp := Block87040.hpExp1120543, ht := by decide },
  { original := ⟨87135, by norm_num⟩, p := 1120547, hp := Block87040.hp1120547, r := 40637, t := 426428, hrt := by decide, hc1 := Block87040.hc11120547, hpExp := Block87040.hpExp1120547, ht := by decide },
  { original := ⟨87136, by norm_num⟩, p := 1120549, hp := Block87040.hp1120549, r := 117467, t := 357122, hrt := by decide, hc1 := Block87040.hc11120549, hpExp := Block87040.hpExp1120549, ht := by decide },
  { original := ⟨87137, by norm_num⟩, p := 1120591, hp := Block87040.hp1120591, r := 795222, t := 508817, hrt := by decide, hc1 := Block87040.hc11120591, hpExp := Block87040.hpExp1120591, ht := by decide },
  { original := ⟨87138, by norm_num⟩, p := 1120607, hp := Block87040.hp1120607, r := 718868, t := 993309, hrt := by decide, hc1 := Block87040.hc11120607, hpExp := Block87040.hpExp1120607, ht := by decide },
  { original := ⟨87139, by norm_num⟩, p := 1120633, hp := Block87040.hp1120633, r := 286479, t := 475519, hrt := by decide, hc1 := Block87040.hc11120633, hpExp := Block87040.hpExp1120633, ht := by decide },
  { original := ⟨87140, by norm_num⟩, p := 1120633, hp := Block87040.hp1120633, r := 524775, t := 436814, hrt := by decide, hc1 := Block87040.hc11120633, hpExp := Block87040.hpExp1120633, ht := by decide },
  { original := ⟨87141, by norm_num⟩, p := 1120633, hp := Block87040.hp1120633, r := 1022311, t := 208300, hrt := by decide, hc1 := Block87040.hc11120633, hpExp := Block87040.hpExp1120633, ht := by decide },
  { original := ⟨87142, by norm_num⟩, p := 1120649, hp := Block87040.hp1120649, r := 1010502, t := 929861, hrt := by decide, hc1 := Block87040.hc11120649, hpExp := Block87040.hpExp1120649, ht := by decide },
  { original := ⟨87143, by norm_num⟩, p := 1120663, hp := Block87040.hp1120663, r := 792631, t := 536727, hrt := by decide, hc1 := Block87040.hc11120663, hpExp := Block87040.hpExp1120663, ht := by decide },
  { original := ⟨87144, by norm_num⟩, p := 1120667, hp := Block87040.hp1120667, r := 1077526, t := 647733, hrt := by decide, hc1 := Block87040.hc11120667, hpExp := Block87040.hpExp1120667, ht := by decide },
  { original := ⟨87145, by norm_num⟩, p := 1120673, hp := Block87040.hp1120673, r := 516760, t := 1086869, hrt := by decide, hc1 := Block87040.hc11120673, hpExp := Block87040.hpExp1120673, ht := by decide },
  { original := ⟨87146, by norm_num⟩, p := 1120687, hp := Block87040.hp1120687, r := 269860, t := 404573, hrt := by decide, hc1 := Block87040.hc11120687, hpExp := Block87040.hpExp1120687, ht := by decide },
  { original := ⟨87147, by norm_num⟩, p := 1120711, hp := Block87040.hp1120711, r := 1025240, t := 479656, hrt := by decide, hc1 := Block87040.hc11120711, hpExp := Block87040.hpExp1120711, ht := by decide },
  { original := ⟨87148, by norm_num⟩, p := 1120727, hp := Block87040.hp1120727, r := 590850, t := 323460, hrt := by decide, hc1 := Block87040.hc11120727, hpExp := Block87040.hpExp1120727, ht := by decide },
  { original := ⟨87149, by norm_num⟩, p := 1120739, hp := Block87040.hp1120739, r := 83672, t := 24010, hrt := by decide, hc1 := Block87040.hc11120739, hpExp := Block87040.hpExp1120739, ht := by decide },
  { original := ⟨87150, by norm_num⟩, p := 1120747, hp := Block87040.hp1120747, r := 883322, t := 255318, hrt := by decide, hc1 := Block87040.hc11120747, hpExp := Block87040.hpExp1120747, ht := by decide },
  { original := ⟨87151, by norm_num⟩, p := 1120771, hp := Block87040.hp1120771, r := 782563, t := 1048544, hrt := by decide, hc1 := Block87040.hc11120771, hpExp := Block87040.hpExp1120771, ht := by decide },
  { original := ⟨87152, by norm_num⟩, p := 1120771, hp := Block87040.hp1120771, r := 943681, t := 548837, hrt := by decide, hc1 := Block87040.hc11120771, hpExp := Block87040.hpExp1120771, ht := by decide },
  { original := ⟨87153, by norm_num⟩, p := 1120771, hp := Block87040.hp1120771, r := 1088582, t := 644161, hrt := by decide, hc1 := Block87040.hc11120771, hpExp := Block87040.hpExp1120771, ht := by decide },
  { original := ⟨87154, by norm_num⟩, p := 1120781, hp := Block87040.hp1120781, r := 488831, t := 252765, hrt := by decide, hc1 := Block87040.hc11120781, hpExp := Block87040.hpExp1120781, ht := by decide },
  { original := ⟨87155, by norm_num⟩, p := 1120783, hp := Block87040.hp1120783, r := 56374, t := 689559, hrt := by decide, hc1 := Block87040.hc11120783, hpExp := Block87040.hpExp1120783, ht := by decide },
  { original := ⟨87156, by norm_num⟩, p := 1120787, hp := Block87040.hp1120787, r := 839367, t := 102056, hrt := by decide, hc1 := Block87040.hc11120787, hpExp := Block87040.hpExp1120787, ht := by decide },
  { original := ⟨87157, by norm_num⟩, p := 1120799, hp := Block87040.hp1120799, r := 477030, t := 858951, hrt := by decide, hc1 := Block87040.hc11120799, hpExp := Block87040.hpExp1120799, ht := by decide },
  { original := ⟨87158, by norm_num⟩, p := 1120807, hp := Block87040.hp1120807, r := 487506, t := 27271, hrt := by decide, hc1 := Block87040.hc11120807, hpExp := Block87040.hpExp1120807, ht := by decide },
  { original := ⟨87159, by norm_num⟩, p := 1120811, hp := Block87040.hp1120811, r := 533279, t := 851149, hrt := by decide, hc1 := Block87040.hc11120811, hpExp := Block87040.hpExp1120811, ht := by decide },
  { original := ⟨87160, by norm_num⟩, p := 1120849, hp := Block87040.hp1120849, r := 764744, t := 508382, hrt := by decide, hc1 := Block87040.hc11120849, hpExp := Block87040.hpExp1120849, ht := by decide },
  { original := ⟨87161, by norm_num⟩, p := 1120883, hp := Block87040.hp1120883, r := 396774, t := 430665, hrt := by decide, hc1 := Block87040.hc11120883, hpExp := Block87040.hpExp1120883, ht := by decide },
  { original := ⟨87162, by norm_num⟩, p := 1120901, hp := Block87040.hp1120901, r := 978282, t := 528517, hrt := by decide, hc1 := Block87040.hc11120901, hpExp := Block87040.hpExp1120901, ht := by decide },
  { original := ⟨87163, by norm_num⟩, p := 1120907, hp := Block87040.hp1120907, r := 570432, t := 87054, hrt := by decide, hc1 := Block87040.hc11120907, hpExp := Block87040.hpExp1120907, ht := by decide },
  { original := ⟨87164, by norm_num⟩, p := 1120957, hp := Block87040.hp1120957, r := 254413, t := 714654, hrt := by decide, hc1 := Block87040.hc11120957, hpExp := Block87040.hpExp1120957, ht := by decide },
  { original := ⟨87165, by norm_num⟩, p := 1120957, hp := Block87040.hp1120957, r := 794096, t := 395251, hrt := by decide, hc1 := Block87040.hc11120957, hpExp := Block87040.hpExp1120957, ht := by decide },
  { original := ⟨87166, by norm_num⟩, p := 1120957, hp := Block87040.hp1120957, r := 864178, t := 11052, hrt := by decide, hc1 := Block87040.hc11120957, hpExp := Block87040.hpExp1120957, ht := by decide },
  { original := ⟨87167, by norm_num⟩, p := 1120969, hp := Block87040.hp1120969, r := 380478, t := 1055384, hrt := by decide, hc1 := Block87040.hc11120969, hpExp := Block87040.hpExp1120969, ht := by decide },
  { original := ⟨87168, by norm_num⟩, p := 1120969, hp := Block87040.hp1120969, r := 419771, t := 1039268, hrt := by decide, hc1 := Block87040.hc11120969, hpExp := Block87040.hpExp1120969, ht := by decide },
  { original := ⟨87169, by norm_num⟩, p := 1120969, hp := Block87040.hp1120969, r := 705535, t := 147286, hrt := by decide, hc1 := Block87040.hc11120969, hpExp := Block87040.hpExp1120969, ht := by decide },
  { original := ⟨87170, by norm_num⟩, p := 1120993, hp := Block87040.hp1120993, r := 278382, t := 447457, hrt := by decide, hc1 := Block87040.hc11120993, hpExp := Block87040.hpExp1120993, ht := by decide },
  { original := ⟨87171, by norm_num⟩, p := 1120993, hp := Block87040.hp1120993, r := 661186, t := 515688, hrt := by decide, hc1 := Block87040.hc11120993, hpExp := Block87040.hpExp1120993, ht := by decide },
  { original := ⟨87172, by norm_num⟩, p := 1120993, hp := Block87040.hp1120993, r := 918872, t := 157848, hrt := by decide, hc1 := Block87040.hc11120993, hpExp := Block87040.hpExp1120993, ht := by decide },
  { original := ⟨87173, by norm_num⟩, p := 1121011, hp := Block87040.hp1121011, r := 700390, t := 919317, hrt := by decide, hc1 := Block87040.hc11121011, hpExp := Block87040.hpExp1121011, ht := by decide },
  { original := ⟨87174, by norm_num⟩, p := 1121033, hp := Block87040.hp1121033, r := 377129, t := 875781, hrt := by decide, hc1 := Block87040.hc11121033, hpExp := Block87040.hpExp1121033, ht := by decide },
  { original := ⟨87175, by norm_num⟩, p := 1121033, hp := Block87040.hp1121033, r := 734944, t := 939799, hrt := by decide, hc1 := Block87040.hc11121033, hpExp := Block87040.hpExp1121033, ht := by decide },
  { original := ⟨87176, by norm_num⟩, p := 1121033, hp := Block87040.hp1121033, r := 1059393, t := 426486, hrt := by decide, hc1 := Block87040.hc11121033, hpExp := Block87040.hpExp1121033, ht := by decide },
  { original := ⟨87177, by norm_num⟩, p := 1121051, hp := Block87040.hp1121051, r := 82262, t := 420974, hrt := by decide, hc1 := Block87040.hc11121051, hpExp := Block87040.hpExp1121051, ht := by decide },
  { original := ⟨87178, by norm_num⟩, p := 1121093, hp := Block87040.hp1121093, r := 857118, t := 29370, hrt := by decide, hc1 := Block87040.hc11121093, hpExp := Block87040.hpExp1121093, ht := by decide },
  { original := ⟨87179, by norm_num⟩, p := 1121143, hp := Block87040.hp1121143, r := 205647, t := 900880, hrt := by decide, hc1 := Block87040.hc11121143, hpExp := Block87040.hpExp1121143, ht := by decide },
  { original := ⟨87180, by norm_num⟩, p := 1121147, hp := Block87040.hp1121147, r := 491694, t := 164110, hrt := by decide, hc1 := Block87040.hc11121147, hpExp := Block87040.hpExp1121147, ht := by decide },
  { original := ⟨87181, by norm_num⟩, p := 1121179, hp := Block87040.hp1121179, r := 259121, t := 532585, hrt := by decide, hc1 := Block87040.hc11121179, hpExp := Block87040.hpExp1121179, ht := by decide },
  { original := ⟨87182, by norm_num⟩, p := 1121189, hp := Block87040.hp1121189, r := 678850, t := 556197, hrt := by decide, hc1 := Block87040.hc11121189, hpExp := Block87040.hpExp1121189, ht := by decide },
  { original := ⟨87183, by norm_num⟩, p := 1121191, hp := Block87040.hp1121191, r := 59476, t := 1085790, hrt := by decide, hc1 := Block87040.hc11121191, hpExp := Block87040.hpExp1121191, ht := by decide },
  { original := ⟨87184, by norm_num⟩, p := 1121191, hp := Block87040.hp1121191, r := 148815, t := 382850, hrt := by decide, hc1 := Block87040.hc11121191, hpExp := Block87040.hpExp1121191, ht := by decide },
  { original := ⟨87185, by norm_num⟩, p := 1121191, hp := Block87040.hp1121191, r := 306275, t := 773742, hrt := by decide, hc1 := Block87040.hc11121191, hpExp := Block87040.hpExp1121191, ht := by decide },
  { original := ⟨87186, by norm_num⟩, p := 1121249, hp := Block87040.hp1121249, r := 865649, t := 1064328, hrt := by decide, hc1 := Block87040.hc11121249, hpExp := Block87040.hpExp1121249, ht := by decide },
  { original := ⟨87187, by norm_num⟩, p := 1121257, hp := Block87040.hp1121257, r := 641299, t := 382402, hrt := by decide, hc1 := Block87040.hc11121257, hpExp := Block87040.hpExp1121257, ht := by decide },
  { original := ⟨87188, by norm_num⟩, p := 1121257, hp := Block87040.hp1121257, r := 723745, t := 658318, hrt := by decide, hc1 := Block87040.hc11121257, hpExp := Block87040.hpExp1121257, ht := by decide },
  { original := ⟨87189, by norm_num⟩, p := 1121257, hp := Block87040.hp1121257, r := 1070765, t := 80537, hrt := by decide, hc1 := Block87040.hc11121257, hpExp := Block87040.hpExp1121257, ht := by decide },
  { original := ⟨87190, by norm_num⟩, p := 1121297, hp := Block87040.hp1121297, r := 772223, t := 153070, hrt := by decide, hc1 := Block87040.hc11121297, hpExp := Block87040.hpExp1121297, ht := by decide },
  { original := ⟨87191, by norm_num⟩, p := 1121317, hp := Block87040.hp1121317, r := 369876, t := 334305, hrt := by decide, hc1 := Block87040.hc11121317, hpExp := Block87040.hpExp1121317, ht := by decide },
  { original := ⟨87192, by norm_num⟩, p := 1121347, hp := Block87040.hp1121347, r := 629981, t := 747467, hrt := by decide, hc1 := Block87040.hc11121347, hpExp := Block87040.hpExp1121347, ht := by decide },
  { original := ⟨87193, by norm_num⟩, p := 1121357, hp := Block87040.hp1121357, r := 206643, t := 518544, hrt := by decide, hc1 := Block87040.hc11121357, hpExp := Block87040.hpExp1121357, ht := by decide },
  { original := ⟨87194, by norm_num⟩, p := 1121369, hp := Block87040.hp1121369, r := 380701, t := 995554, hrt := by decide, hc1 := Block87040.hc11121369, hpExp := Block87040.hpExp1121369, ht := by decide },
  { original := ⟨87195, by norm_num⟩, p := 1121383, hp := Block87040.hp1121383, r := 948622, t := 399385, hrt := by decide, hc1 := Block87040.hc11121383, hpExp := Block87040.hpExp1121383, ht := by decide },
  { original := ⟨87196, by norm_num⟩, p := 1121389, hp := Block87040.hp1121389, r := 998244, t := 886557, hrt := by decide, hc1 := Block87040.hc11121389, hpExp := Block87040.hpExp1121389, ht := by decide },
  { original := ⟨87197, by norm_num⟩, p := 1121423, hp := Block87040.hp1121423, r := 401217, t := 978174, hrt := by decide, hc1 := Block87040.hc11121423, hpExp := Block87040.hpExp1121423, ht := by decide },
  { original := ⟨87198, by norm_num⟩, p := 1121423, hp := Block87040.hp1121423, r := 1069708, t := 917278, hrt := by decide, hc1 := Block87040.hc11121423, hpExp := Block87040.hpExp1121423, ht := by decide },
  { original := ⟨87199, by norm_num⟩, p := 1121423, hp := Block87040.hp1121423, r := 1087190, t := 347394, hrt := by decide, hc1 := Block87040.hc11121423, hpExp := Block87040.hpExp1121423, ht := by decide },
  { original := ⟨87200, by norm_num⟩, p := 1121431, hp := Block87040.hp1121431, r := 306469, t := 945333, hrt := by decide, hc1 := Block87040.hc11121431, hpExp := Block87040.hpExp1121431, ht := by decide },
  { original := ⟨87201, by norm_num⟩, p := 1121447, hp := Block87040.hp1121447, r := 306048, t := 258978, hrt := by decide, hc1 := Block87040.hc11121447, hpExp := Block87040.hpExp1121447, ht := by decide },
  { original := ⟨87202, by norm_num⟩, p := 1121453, hp := Block87040.hp1121453, r := 492714, t := 972181, hrt := by decide, hc1 := Block87040.hc11121453, hpExp := Block87040.hpExp1121453, ht := by decide },
  { original := ⟨87203, by norm_num⟩, p := 1121509, hp := Block87040.hp1121509, r := 592298, t := 668318, hrt := by decide, hc1 := Block87040.hc11121509, hpExp := Block87040.hpExp1121509, ht := by decide },
  { original := ⟨87204, by norm_num⟩, p := 1121539, hp := Block87040.hp1121539, r := 122042, t := 994181, hrt := by decide, hc1 := Block87040.hc11121539, hpExp := Block87040.hpExp1121539, ht := by decide },
  { original := ⟨87205, by norm_num⟩, p := 1121543, hp := Block87040.hp1121543, r := 631778, t := 263944, hrt := by decide, hc1 := Block87040.hc11121543, hpExp := Block87040.hpExp1121543, ht := by decide },
  { original := ⟨87206, by norm_num⟩, p := 1121557, hp := Block87040.hp1121557, r := 893955, t := 75489, hrt := by decide, hc1 := Block87040.hc11121557, hpExp := Block87040.hpExp1121557, ht := by decide },
  { original := ⟨87207, by norm_num⟩, p := 1121621, hp := Block87040.hp1121621, r := 1081052, t := 273944, hrt := by decide, hc1 := Block87040.hc11121621, hpExp := Block87040.hpExp1121621, ht := by decide },
  { original := ⟨87208, by norm_num⟩, p := 1121629, hp := Block87040.hp1121629, r := 521435, t := 273992, hrt := by decide, hc1 := Block87040.hc11121629, hpExp := Block87040.hpExp1121629, ht := by decide },
  { original := ⟨87209, by norm_num⟩, p := 1121671, hp := Block87040.hp1121671, r := 1102633, t := 730632, hrt := by decide, hc1 := Block87040.hc11121671, hpExp := Block87040.hpExp1121671, ht := by decide },
  { original := ⟨87210, by norm_num⟩, p := 1121689, hp := Block87040.hp1121689, r := 557724, t := 220752, hrt := by decide, hc1 := Block87040.hc11121689, hpExp := Block87040.hpExp1121689, ht := by decide },
  { original := ⟨87211, by norm_num⟩, p := 1121689, hp := Block87040.hp1121689, r := 933365, t := 769736, hrt := by decide, hc1 := Block87040.hc11121689, hpExp := Block87040.hpExp1121689, ht := by decide },
  { original := ⟨87212, by norm_num⟩, p := 1121689, hp := Block87040.hp1121689, r := 1062285, t := 131201, hrt := by decide, hc1 := Block87040.hc11121689, hpExp := Block87040.hpExp1121689, ht := by decide },
  { original := ⟨87213, by norm_num⟩, p := 1121693, hp := Block87040.hp1121693, r := 7409, t := 513241, hrt := by decide, hc1 := Block87040.hc11121693, hpExp := Block87040.hpExp1121693, ht := by decide },
  { original := ⟨87214, by norm_num⟩, p := 1121693, hp := Block87040.hp1121693, r := 503641, t := 110081, hrt := by decide, hc1 := Block87040.hc11121693, hpExp := Block87040.hpExp1121693, ht := by decide },
  { original := ⟨87215, by norm_num⟩, p := 1121693, hp := Block87040.hp1121693, r := 959881, t := 498371, hrt := by decide, hc1 := Block87040.hc11121693, hpExp := Block87040.hpExp1121693, ht := by decide },
  { original := ⟨87216, by norm_num⟩, p := 1121707, hp := Block87040.hp1121707, r := 1102816, t := 812250, hrt := by decide, hc1 := Block87040.hc11121707, hpExp := Block87040.hpExp1121707, ht := by decide },
  { original := ⟨87217, by norm_num⟩, p := 1121737, hp := Block87040.hp1121737, r := 358100, t := 517559, hrt := by decide, hc1 := Block87040.hc11121737, hpExp := Block87040.hpExp1121737, ht := by decide },
  { original := ⟨87218, by norm_num⟩, p := 1121831, hp := Block87040.hp1121831, r := 514931, t := 716788, hrt := by decide, hc1 := Block87040.hc11121831, hpExp := Block87040.hpExp1121831, ht := by decide },
  { original := ⟨87219, by norm_num⟩, p := 1121837, hp := Block87040.hp1121837, r := 68737, t := 317177, hrt := by decide, hc1 := Block87040.hc11121837, hpExp := Block87040.hpExp1121837, ht := by decide },
  { original := ⟨87220, by norm_num⟩, p := 1121867, hp := Block87040.hp1121867, r := 6735, t := 644877, hrt := by decide, hc1 := Block87040.hc11121867, hpExp := Block87040.hpExp1121867, ht := by decide },
  { original := ⟨87221, by norm_num⟩, p := 1121867, hp := Block87040.hp1121867, r := 325786, t := 1080910, hrt := by decide, hc1 := Block87040.hc11121867, hpExp := Block87040.hpExp1121867, ht := by decide },
  { original := ⟨87222, by norm_num⟩, p := 1121867, hp := Block87040.hp1121867, r := 650728, t := 517947, hrt := by decide, hc1 := Block87040.hc11121867, hpExp := Block87040.hpExp1121867, ht := by decide },
  { original := ⟨87223, by norm_num⟩, p := 1121899, hp := Block87040.hp1121899, r := 517018, t := 702396, hrt := by decide, hc1 := Block87040.hc11121899, hpExp := Block87040.hpExp1121899, ht := by decide },
  { original := ⟨87224, by norm_num⟩, p := 1122001, hp := Block87040.hp1122001, r := 193618, t := 965188, hrt := by decide, hc1 := Block87040.hc11122001, hpExp := Block87040.hpExp1122001, ht := by decide },
  { original := ⟨87225, by norm_num⟩, p := 1122029, hp := Block87040.hp1122029, r := 103834, t := 511457, hrt := by decide, hc1 := Block87040.hc11122029, hpExp := Block87040.hpExp1122029, ht := by decide },
  { original := ⟨87226, by norm_num⟩, p := 1122029, hp := Block87040.hp1122029, r := 330619, t := 417092, hrt := by decide, hc1 := Block87040.hc11122029, hpExp := Block87040.hpExp1122029, ht := by decide },
  { original := ⟨87227, by norm_num⟩, p := 1122029, hp := Block87040.hp1122029, r := 971109, t := 193480, hrt := by decide, hc1 := Block87040.hc11122029, hpExp := Block87040.hpExp1122029, ht := by decide },
  { original := ⟨87228, by norm_num⟩, p := 1122053, hp := Block87040.hp1122053, r := 1091108, t := 549217, hrt := by decide, hc1 := Block87040.hc11122053, hpExp := Block87040.hpExp1122053, ht := by decide },
  { original := ⟨87229, by norm_num⟩, p := 1122071, hp := Block87040.hp1122071, r := 299355, t := 885005, hrt := by decide, hc1 := Block87040.hc11122071, hpExp := Block87040.hpExp1122071, ht := by decide },
  { original := ⟨87230, by norm_num⟩, p := 1122071, hp := Block87040.hp1122071, r := 689368, t := 706914, hrt := by decide, hc1 := Block87040.hc11122071, hpExp := Block87040.hpExp1122071, ht := by decide },
  { original := ⟨87231, by norm_num⟩, p := 1122071, hp := Block87040.hp1122071, r := 976148, t := 652223, hrt := by decide, hc1 := Block87040.hc11122071, hpExp := Block87040.hpExp1122071, ht := by decide },
  { original := ⟨87232, by norm_num⟩, p := 1122089, hp := Block87040.hp1122089, r := 116896, t := 1039395, hrt := by decide, hc1 := Block87040.hc11122089, hpExp := Block87040.hpExp1122089, ht := by decide },
  { original := ⟨87233, by norm_num⟩, p := 1122091, hp := Block87040.hp1122091, r := 676983, t := 729566, hrt := by decide, hc1 := Block87040.hc11122091, hpExp := Block87040.hpExp1122091, ht := by decide },
  { original := ⟨87234, by norm_num⟩, p := 1122131, hp := Block87040.hp1122131, r := 366035, t := 274499, hrt := by decide, hc1 := Block87040.hc11122131, hpExp := Block87040.hpExp1122131, ht := by decide },
  { original := ⟨87235, by norm_num⟩, p := 1122133, hp := Block87040.hp1122133, r := 841852, t := 728878, hrt := by decide, hc1 := Block87040.hc11122133, hpExp := Block87040.hpExp1122133, ht := by decide },
  { original := ⟨87236, by norm_num⟩, p := 1122139, hp := Block87040.hp1122139, r := 362977, t := 434629, hrt := by decide, hc1 := Block87040.hc11122139, hpExp := Block87040.hpExp1122139, ht := by decide },
  { original := ⟨87237, by norm_num⟩, p := 1122179, hp := Block87040.hp1122179, r := 1021982, t := 732983, hrt := by decide, hc1 := Block87040.hc11122179, hpExp := Block87040.hpExp1122179, ht := by decide },
  { original := ⟨87238, by norm_num⟩, p := 1122181, hp := Block87040.hp1122181, r := 160996, t := 245770, hrt := by decide, hc1 := Block87040.hc11122181, hpExp := Block87040.hpExp1122181, ht := by decide },
  { original := ⟨87239, by norm_num⟩, p := 1122263, hp := Block87040.hp1122263, r := 47823, t := 635404, hrt := by decide, hc1 := Block87040.hc11122263, hpExp := Block87040.hpExp1122263, ht := by decide },
  { original := ⟨87240, by norm_num⟩, p := 1122263, hp := Block87040.hp1122263, r := 159975, t := 510085, hrt := by decide, hc1 := Block87040.hc11122263, hpExp := Block87040.hpExp1122263, ht := by decide },
  { original := ⟨87241, by norm_num⟩, p := 1122263, hp := Block87040.hp1122263, r := 1108961, t := 1099037, hrt := by decide, hc1 := Block87040.hc11122263, hpExp := Block87040.hpExp1122263, ht := by decide },
  { original := ⟨87242, by norm_num⟩, p := 1122281, hp := Block87040.hp1122281, r := 957691, t := 918663, hrt := by decide, hc1 := Block87040.hc11122281, hpExp := Block87040.hpExp1122281, ht := by decide },
  { original := ⟨87243, by norm_num⟩, p := 1122283, hp := Block87040.hp1122283, r := 937100, t := 1035523, hrt := by decide, hc1 := Block87040.hc11122283, hpExp := Block87040.hpExp1122283, ht := by decide },
  { original := ⟨87244, by norm_num⟩, p := 1122287, hp := Block87040.hp1122287, r := 954487, t := 230557, hrt := by decide, hc1 := Block87040.hc11122287, hpExp := Block87040.hpExp1122287, ht := by decide },
  { original := ⟨87245, by norm_num⟩, p := 1122367, hp := Block87040.hp1122367, r := 886496, t := 278748, hrt := by decide, hc1 := Block87040.hc11122367, hpExp := Block87040.hpExp1122367, ht := by decide },
  { original := ⟨87246, by norm_num⟩, p := 1122371, hp := Block87040.hp1122371, r := 199099, t := 459702, hrt := by decide, hc1 := Block87040.hc11122371, hpExp := Block87040.hpExp1122371, ht := by decide },
  { original := ⟨87247, by norm_num⟩, p := 1122389, hp := Block87040.hp1122389, r := 361797, t := 800007, hrt := by decide, hc1 := Block87040.hc11122389, hpExp := Block87040.hpExp1122389, ht := by decide },
  { original := ⟨87248, by norm_num⟩, p := 1122389, hp := Block87040.hp1122389, r := 398426, t := 327548, hrt := by decide, hc1 := Block87040.hc11122389, hpExp := Block87040.hpExp1122389, ht := by decide },
  { original := ⟨87249, by norm_num⟩, p := 1122389, hp := Block87040.hp1122389, r := 498236, t := 1117223, hrt := by decide, hc1 := Block87040.hc11122389, hpExp := Block87040.hpExp1122389, ht := by decide },
  { original := ⟨87250, by norm_num⟩, p := 1122419, hp := Block87040.hp1122419, r := 92722, t := 567879, hrt := by decide, hc1 := Block87040.hc11122419, hpExp := Block87040.hpExp1122419, ht := by decide },
  { original := ⟨87251, by norm_num⟩, p := 1122419, hp := Block87040.hp1122419, r := 150456, t := 860352, hrt := by decide, hc1 := Block87040.hc11122419, hpExp := Block87040.hpExp1122419, ht := by decide },
  { original := ⟨87252, by norm_num⟩, p := 1122419, hp := Block87040.hp1122419, r := 471332, t := 816607, hrt := by decide, hc1 := Block87040.hc11122419, hpExp := Block87040.hpExp1122419, ht := by decide },
  { original := ⟨87253, by norm_num⟩, p := 1122427, hp := Block87040.hp1122427, r := 169315, t := 111610, hrt := by decide, hc1 := Block87040.hc11122427, hpExp := Block87040.hpExp1122427, ht := by decide },
  { original := ⟨87254, by norm_num⟩, p := 1122431, hp := Block87040.hp1122431, r := 61705, t := 659878, hrt := by decide, hc1 := Block87040.hc11122431, hpExp := Block87040.hpExp1122431, ht := by decide },
  { original := ⟨87255, by norm_num⟩, p := 1122437, hp := Block87040.hp1122437, r := 213498, t := 421043, hrt := by decide, hc1 := Block87040.hc11122437, hpExp := Block87040.hpExp1122437, ht := by decide },
  { original := ⟨87256, by norm_num⟩, p := 1122437, hp := Block87040.hp1122437, r := 267612, t := 80881, hrt := by decide, hc1 := Block87040.hc11122437, hpExp := Block87040.hpExp1122437, ht := by decide },
  { original := ⟨87257, by norm_num⟩, p := 1122437, hp := Block87040.hp1122437, r := 882242, t := 620513, hrt := by decide, hc1 := Block87040.hc11122437, hpExp := Block87040.hpExp1122437, ht := by decide },
  { original := ⟨87258, by norm_num⟩, p := 1122467, hp := Block87040.hp1122467, r := 992020, t := 55007, hrt := by decide, hc1 := Block87040.hc11122467, hpExp := Block87040.hpExp1122467, ht := by decide },
  { original := ⟨87259, by norm_num⟩, p := 1122481, hp := Block87040.hp1122481, r := 225149, t := 152392, hrt := by decide, hc1 := Block87040.hc11122481, hpExp := Block87040.hpExp1122481, ht := by decide },
  { original := ⟨87260, by norm_num⟩, p := 1122481, hp := Block87040.hp1122481, r := 447639, t := 1109792, hrt := by decide, hc1 := Block87040.hc11122481, hpExp := Block87040.hpExp1122481, ht := by decide },
  { original := ⟨87261, by norm_num⟩, p := 1122481, hp := Block87040.hp1122481, r := 562870, t := 982778, hrt := by decide, hc1 := Block87040.hc11122481, hpExp := Block87040.hpExp1122481, ht := by decide },
  { original := ⟨87262, by norm_num⟩, p := 1122491, hp := Block87040.hp1122491, r := 938705, t := 769851, hrt := by decide, hc1 := Block87040.hc11122491, hpExp := Block87040.hpExp1122491, ht := by decide },
  { original := ⟨87263, by norm_num⟩, p := 1122529, hp := Block87040.hp1122529, r := 326778, t := 1084479, hrt := by decide, hc1 := Block87040.hc11122529, hpExp := Block87040.hpExp1122529, ht := by decide },
  { original := ⟨87264, by norm_num⟩, p := 1122529, hp := Block87040.hp1122529, r := 669938, t := 765585, hrt := by decide, hc1 := Block87040.hc11122529, hpExp := Block87040.hpExp1122529, ht := by decide },
  { original := ⟨87265, by norm_num⟩, p := 1122529, hp := Block87040.hp1122529, r := 1094890, t := 394994, hrt := by decide, hc1 := Block87040.hc11122529, hpExp := Block87040.hpExp1122529, ht := by decide },
  { original := ⟨87266, by norm_num⟩, p := 1122533, hp := Block87040.hp1122533, r := 404428, t := 28791, hrt := by decide, hc1 := Block87040.hc11122533, hpExp := Block87040.hpExp1122533, ht := by decide },
  { original := ⟨87267, by norm_num⟩, p := 1122533, hp := Block87040.hp1122533, r := 756159, t := 994054, hrt := by decide, hc1 := Block87040.hc11122533, hpExp := Block87040.hpExp1122533, ht := by decide },
  { original := ⟨87268, by norm_num⟩, p := 1122533, hp := Block87040.hp1122533, r := 1048629, t := 99688, hrt := by decide, hc1 := Block87040.hc11122533, hpExp := Block87040.hpExp1122533, ht := by decide },
  { original := ⟨87269, by norm_num⟩, p := 1122551, hp := Block87040.hp1122551, r := 536286, t := 714427, hrt := by decide, hc1 := Block87040.hc11122551, hpExp := Block87040.hpExp1122551, ht := by decide },
  { original := ⟨87270, by norm_num⟩, p := 1122571, hp := Block87040.hp1122571, r := 652085, t := 449506, hrt := by decide, hc1 := Block87040.hc11122571, hpExp := Block87040.hpExp1122571, ht := by decide },
  { original := ⟨87271, by norm_num⟩, p := 1122587, hp := Block87040.hp1122587, r := 1110596, t := 557931, hrt := by decide, hc1 := Block87040.hc11122587, hpExp := Block87040.hpExp1122587, ht := by decide },
  { original := ⟨87272, by norm_num⟩, p := 1122623, hp := Block87040.hp1122623, r := 873018, t := 465515, hrt := by decide, hc1 := Block87040.hc11122623, hpExp := Block87040.hpExp1122623, ht := by decide },
  { original := ⟨87273, by norm_num⟩, p := 1122643, hp := Block87040.hp1122643, r := 181780, t := 699925, hrt := by decide, hc1 := Block87040.hc11122643, hpExp := Block87040.hpExp1122643, ht := by decide },
  { original := ⟨87274, by norm_num⟩, p := 1122647, hp := Block87040.hp1122647, r := 199843, t := 736006, hrt := by decide, hc1 := Block87040.hc11122647, hpExp := Block87040.hpExp1122647, ht := by decide },
  { original := ⟨87275, by norm_num⟩, p := 1122647, hp := Block87040.hp1122647, r := 684117, t := 70889, hrt := by decide, hc1 := Block87040.hc11122647, hpExp := Block87040.hpExp1122647, ht := by decide },
  { original := ⟨87276, by norm_num⟩, p := 1122647, hp := Block87040.hp1122647, r := 839339, t := 315752, hrt := by decide, hc1 := Block87040.hc11122647, hpExp := Block87040.hpExp1122647, ht := by decide },
  { original := ⟨87277, by norm_num⟩, p := 1122659, hp := Block87040.hp1122659, r := 1119354, t := 988483, hrt := by decide, hc1 := Block87040.hc11122659, hpExp := Block87040.hpExp1122659, ht := by decide },
  { original := ⟨87278, by norm_num⟩, p := 1122679, hp := Block87040.hp1122679, r := 790250, t := 132717, hrt := by decide, hc1 := Block87040.hc11122679, hpExp := Block87040.hpExp1122679, ht := by decide },
  { original := ⟨87279, by norm_num⟩, p := 1122721, hp := Block87040.hp1122721, r := 696878, t := 854260, hrt := by decide, hc1 := Block87040.hc11122721, hpExp := Block87040.hpExp1122721, ht := by decide },
  { original := ⟨87280, by norm_num⟩, p := 1122721, hp := Block87040.hp1122721, r := 1069806, t := 255510, hrt := by decide, hc1 := Block87040.hc11122721, hpExp := Block87040.hpExp1122721, ht := by decide },
  { original := ⟨87281, by norm_num⟩, p := 1122721, hp := Block87040.hp1122721, r := 1095509, t := 12951, hrt := by decide, hc1 := Block87040.hc11122721, hpExp := Block87040.hpExp1122721, ht := by decide },
  { original := ⟨87282, by norm_num⟩, p := 1122739, hp := Block87040.hp1122739, r := 502945, t := 200122, hrt := by decide, hc1 := Block87040.hc11122739, hpExp := Block87040.hpExp1122739, ht := by decide },
  { original := ⟨87283, by norm_num⟩, p := 1122757, hp := Block87040.hp1122757, r := 757470, t := 823931, hrt := by decide, hc1 := Block87040.hc11122757, hpExp := Block87040.hpExp1122757, ht := by decide },
  { original := ⟨87284, by norm_num⟩, p := 1122857, hp := Block87040.hp1122857, r := 670850, t := 332420, hrt := by decide, hc1 := Block87040.hc11122857, hpExp := Block87040.hpExp1122857, ht := by decide },
  { original := ⟨87285, by norm_num⟩, p := 1122857, hp := Block87040.hp1122857, r := 755178, t := 611790, hrt := by decide, hc1 := Block87040.hc11122857, hpExp := Block87040.hpExp1122857, ht := by decide },
  { original := ⟨87286, by norm_num⟩, p := 1122857, hp := Block87040.hp1122857, r := 1077893, t := 178647, hrt := by decide, hc1 := Block87040.hc11122857, hpExp := Block87040.hpExp1122857, ht := by decide },
  { original := ⟨87287, by norm_num⟩, p := 1122887, hp := Block87040.hp1122887, r := 889926, t := 333526, hrt := by decide, hc1 := Block87040.hc11122887, hpExp := Block87040.hpExp1122887, ht := by decide },
  { original := ⟨87288, by norm_num⟩, p := 1122941, hp := Block87040.hp1122941, r := 281687, t := 655243, hrt := by decide, hc1 := Block87040.hc11122941, hpExp := Block87040.hpExp1122941, ht := by decide },
  { original := ⟨87289, by norm_num⟩, p := 1122941, hp := Block87040.hp1122941, r := 755056, t := 486158, hrt := by decide, hc1 := Block87040.hc11122941, hpExp := Block87040.hpExp1122941, ht := by decide },
  { original := ⟨87290, by norm_num⟩, p := 1122941, hp := Block87040.hp1122941, r := 929766, t := 1104481, hrt := by decide, hc1 := Block87040.hc11122941, hpExp := Block87040.hpExp1122941, ht := by decide },
  { original := ⟨87291, by norm_num⟩, p := 1122997, hp := Block87040.hp1122997, r := 780273, t := 827870, hrt := by decide, hc1 := Block87040.hc11122997, hpExp := Block87040.hpExp1122997, ht := by decide },
  { original := ⟨87292, by norm_num⟩, p := 1123079, hp := Block87040.hp1123079, r := 49651, t := 763577, hrt := by decide, hc1 := Block87040.hc11123079, hpExp := Block87040.hpExp1123079, ht := by decide },
  { original := ⟨87293, by norm_num⟩, p := 1123093, hp := Block87040.hp1123093, r := 132707, t := 745001, hrt := by decide, hc1 := Block87040.hc11123093, hpExp := Block87040.hpExp1123093, ht := by decide },
  { original := ⟨87294, by norm_num⟩, p := 1123127, hp := Block87040.hp1123127, r := 974303, t := 168003, hrt := by decide, hc1 := Block87040.hc11123127, hpExp := Block87040.hpExp1123127, ht := by decide },
  { original := ⟨87295, by norm_num⟩, p := 1123181, hp := Block87040.hp1123181, r := 459713, t := 30719, hrt := by decide, hc1 := Block87040.hc11123181, hpExp := Block87040.hpExp1123181, ht := by decide },
  { original := ⟨87296, by norm_num⟩, p := 1123189, hp := Block87040.hp1123189, r := 404733, t := 554525, hrt := by decide, hc1 := Block87040.hc11123189, hpExp := Block87040.hpExp1123189, ht := by decide },
  { original := ⟨87297, by norm_num⟩, p := 1123211, hp := Block87040.hp1123211, r := 455393, t := 3516, hrt := by decide, hc1 := Block87040.hc11123211, hpExp := Block87040.hpExp1123211, ht := by decide },
  { original := ⟨87298, by norm_num⟩, p := 1123219, hp := Block87040.hp1123219, r := 265828, t := 493226, hrt := by decide, hc1 := Block87040.hc11123219, hpExp := Block87040.hpExp1123219, ht := by decide },
  { original := ⟨87299, by norm_num⟩, p := 1123247, hp := Block87040.hp1123247, r := 107454, t := 904646, hrt := by decide, hc1 := Block87040.hc11123247, hpExp := Block87040.hpExp1123247, ht := by decide },
  { original := ⟨87300, by norm_num⟩, p := 1123267, hp := Block87040.hp1123267, r := 330656, t := 236167, hrt := by decide, hc1 := Block87040.hc11123267, hpExp := Block87040.hpExp1123267, ht := by decide },
  { original := ⟨87301, by norm_num⟩, p := 1123267, hp := Block87040.hp1123267, r := 437288, t := 883188, hrt := by decide, hc1 := Block87040.hc11123267, hpExp := Block87040.hpExp1123267, ht := by decide },
  { original := ⟨87302, by norm_num⟩, p := 1123267, hp := Block87040.hp1123267, r := 479563, t := 3912, hrt := by decide, hc1 := Block87040.hc11123267, hpExp := Block87040.hpExp1123267, ht := by decide },
  { original := ⟨87303, by norm_num⟩, p := 1123279, hp := Block87040.hp1123279, r := 96757, t := 563699, hrt := by decide, hc1 := Block87040.hc11123279, hpExp := Block87040.hpExp1123279, ht := by decide },
  { original := ⟨87304, by norm_num⟩, p := 1123303, hp := Block87040.hp1123303, r := 39873, t := 485252, hrt := by decide, hc1 := Block87040.hc11123303, hpExp := Block87040.hpExp1123303, ht := by decide },
  { original := ⟨87305, by norm_num⟩, p := 1123307, hp := Block87040.hp1123307, r := 1019834, t := 494360, hrt := by decide, hc1 := Block87040.hc11123307, hpExp := Block87040.hpExp1123307, ht := by decide },
  { original := ⟨87306, by norm_num⟩, p := 1123319, hp := Block87040.hp1123319, r := 38197, t := 925888, hrt := by decide, hc1 := Block87040.hc11123319, hpExp := Block87040.hpExp1123319, ht := by decide },
  { original := ⟨87307, by norm_num⟩, p := 1123319, hp := Block87040.hp1123319, r := 454494, t := 641077, hrt := by decide, hc1 := Block87040.hc11123319, hpExp := Block87040.hpExp1123319, ht := by decide },
  { original := ⟨87308, by norm_num⟩, p := 1123319, hp := Block87040.hp1123319, r := 1050751, t := 679673, hrt := by decide, hc1 := Block87040.hc11123319, hpExp := Block87040.hpExp1123319, ht := by decide },
  { original := ⟨87309, by norm_num⟩, p := 1123327, hp := Block87040.hp1123327, r := 81783, t := 320668, hrt := by decide, hc1 := Block87040.hc11123327, hpExp := Block87040.hpExp1123327, ht := by decide },
  { original := ⟨87310, by norm_num⟩, p := 1123327, hp := Block87040.hp1123327, r := 578764, t := 66976, hrt := by decide, hc1 := Block87040.hc11123327, hpExp := Block87040.hpExp1123327, ht := by decide },
  { original := ⟨87311, by norm_num⟩, p := 1123327, hp := Block87040.hp1123327, r := 750392, t := 735683, hrt := by decide, hc1 := Block87040.hc11123327, hpExp := Block87040.hpExp1123327, ht := by decide },
  { original := ⟨87312, by norm_num⟩, p := 1123361, hp := Block87040.hp1123361, r := 838487, t := 1051063, hrt := by decide, hc1 := Block87040.hc11123361, hpExp := Block87040.hpExp1123361, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime87040 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert87040 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert87040_original : CertSeq 87040 cert87040 := by intro i; fin_cases i <;> rfl

theorem cert87040_rawRoot (i : Fin 256) : rawEval (cert87040 i).p (cert87040 i).r = 0 := by
  exact cert_rawRoot (cert87040 i)

@[simp] theorem prime87040_absNorm (i : Fin 256) :
    (prime87040 i).asIdeal.absNorm = (cert87040 i).p := by
  simp [prime87040]

@[simp] theorem prime87040_inertiaDeg (i : Fin 256) :
    (prime87040 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime87040]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert87040_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert87040_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime87040_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime87040_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
