import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block36352
theorem hp433319 : Nat.Prime 433319 := by norm_num
theorem hc1433319 : (K28Cubic.c1 : ZMod 433319) ≠ 0 := by decide
theorem hpExp433319 : ¬ 433319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433337 : Nat.Prime 433337 := by norm_num
theorem hc1433337 : (K28Cubic.c1 : ZMod 433337) ≠ 0 := by decide
theorem hpExp433337 : ¬ 433337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433357 : Nat.Prime 433357 := by norm_num
theorem hc1433357 : (K28Cubic.c1 : ZMod 433357) ≠ 0 := by decide
theorem hpExp433357 : ¬ 433357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433361 : Nat.Prime 433361 := by norm_num
theorem hc1433361 : (K28Cubic.c1 : ZMod 433361) ≠ 0 := by decide
theorem hpExp433361 : ¬ 433361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433369 : Nat.Prime 433369 := by norm_num
theorem hc1433369 : (K28Cubic.c1 : ZMod 433369) ≠ 0 := by decide
theorem hpExp433369 : ¬ 433369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433393 : Nat.Prime 433393 := by norm_num
theorem hc1433393 : (K28Cubic.c1 : ZMod 433393) ≠ 0 := by decide
theorem hpExp433393 : ¬ 433393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433399 : Nat.Prime 433399 := by norm_num
theorem hc1433399 : (K28Cubic.c1 : ZMod 433399) ≠ 0 := by decide
theorem hpExp433399 : ¬ 433399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433421 : Nat.Prime 433421 := by norm_num
theorem hc1433421 : (K28Cubic.c1 : ZMod 433421) ≠ 0 := by decide
theorem hpExp433421 : ¬ 433421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433439 : Nat.Prime 433439 := by norm_num
theorem hc1433439 : (K28Cubic.c1 : ZMod 433439) ≠ 0 := by decide
theorem hpExp433439 : ¬ 433439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433453 : Nat.Prime 433453 := by norm_num
theorem hc1433453 : (K28Cubic.c1 : ZMod 433453) ≠ 0 := by decide
theorem hpExp433453 : ¬ 433453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433501 : Nat.Prime 433501 := by norm_num
theorem hc1433501 : (K28Cubic.c1 : ZMod 433501) ≠ 0 := by decide
theorem hpExp433501 : ¬ 433501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433507 : Nat.Prime 433507 := by norm_num
theorem hc1433507 : (K28Cubic.c1 : ZMod 433507) ≠ 0 := by decide
theorem hpExp433507 : ¬ 433507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433513 : Nat.Prime 433513 := by norm_num
theorem hc1433513 : (K28Cubic.c1 : ZMod 433513) ≠ 0 := by decide
theorem hpExp433513 : ¬ 433513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433549 : Nat.Prime 433549 := by norm_num
theorem hc1433549 : (K28Cubic.c1 : ZMod 433549) ≠ 0 := by decide
theorem hpExp433549 : ¬ 433549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433571 : Nat.Prime 433571 := by norm_num
theorem hc1433571 : (K28Cubic.c1 : ZMod 433571) ≠ 0 := by decide
theorem hpExp433571 : ¬ 433571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433607 : Nat.Prime 433607 := by norm_num
theorem hc1433607 : (K28Cubic.c1 : ZMod 433607) ≠ 0 := by decide
theorem hpExp433607 : ¬ 433607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433627 : Nat.Prime 433627 := by norm_num
theorem hc1433627 : (K28Cubic.c1 : ZMod 433627) ≠ 0 := by decide
theorem hpExp433627 : ¬ 433627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433633 : Nat.Prime 433633 := by norm_num
theorem hc1433633 : (K28Cubic.c1 : ZMod 433633) ≠ 0 := by decide
theorem hpExp433633 : ¬ 433633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433639 : Nat.Prime 433639 := by norm_num
theorem hc1433639 : (K28Cubic.c1 : ZMod 433639) ≠ 0 := by decide
theorem hpExp433639 : ¬ 433639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433651 : Nat.Prime 433651 := by norm_num
theorem hc1433651 : (K28Cubic.c1 : ZMod 433651) ≠ 0 := by decide
theorem hpExp433651 : ¬ 433651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433661 : Nat.Prime 433661 := by norm_num
theorem hc1433661 : (K28Cubic.c1 : ZMod 433661) ≠ 0 := by decide
theorem hpExp433661 : ¬ 433661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433663 : Nat.Prime 433663 := by norm_num
theorem hc1433663 : (K28Cubic.c1 : ZMod 433663) ≠ 0 := by decide
theorem hpExp433663 : ¬ 433663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433673 : Nat.Prime 433673 := by norm_num
theorem hc1433673 : (K28Cubic.c1 : ZMod 433673) ≠ 0 := by decide
theorem hpExp433673 : ¬ 433673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433681 : Nat.Prime 433681 := by norm_num
theorem hc1433681 : (K28Cubic.c1 : ZMod 433681) ≠ 0 := by decide
theorem hpExp433681 : ¬ 433681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433723 : Nat.Prime 433723 := by norm_num
theorem hc1433723 : (K28Cubic.c1 : ZMod 433723) ≠ 0 := by decide
theorem hpExp433723 : ¬ 433723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433759 : Nat.Prime 433759 := by norm_num
theorem hc1433759 : (K28Cubic.c1 : ZMod 433759) ≠ 0 := by decide
theorem hpExp433759 : ¬ 433759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433777 : Nat.Prime 433777 := by norm_num
theorem hc1433777 : (K28Cubic.c1 : ZMod 433777) ≠ 0 := by decide
theorem hpExp433777 : ¬ 433777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433781 : Nat.Prime 433781 := by norm_num
theorem hc1433781 : (K28Cubic.c1 : ZMod 433781) ≠ 0 := by decide
theorem hpExp433781 : ¬ 433781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433787 : Nat.Prime 433787 := by norm_num
theorem hc1433787 : (K28Cubic.c1 : ZMod 433787) ≠ 0 := by decide
theorem hpExp433787 : ¬ 433787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433859 : Nat.Prime 433859 := by norm_num
theorem hc1433859 : (K28Cubic.c1 : ZMod 433859) ≠ 0 := by decide
theorem hpExp433859 : ¬ 433859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433861 : Nat.Prime 433861 := by norm_num
theorem hc1433861 : (K28Cubic.c1 : ZMod 433861) ≠ 0 := by decide
theorem hpExp433861 : ¬ 433861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433877 : Nat.Prime 433877 := by norm_num
theorem hc1433877 : (K28Cubic.c1 : ZMod 433877) ≠ 0 := by decide
theorem hpExp433877 : ¬ 433877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433883 : Nat.Prime 433883 := by norm_num
theorem hc1433883 : (K28Cubic.c1 : ZMod 433883) ≠ 0 := by decide
theorem hpExp433883 : ¬ 433883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433889 : Nat.Prime 433889 := by norm_num
theorem hc1433889 : (K28Cubic.c1 : ZMod 433889) ≠ 0 := by decide
theorem hpExp433889 : ¬ 433889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433931 : Nat.Prime 433931 := by norm_num
theorem hc1433931 : (K28Cubic.c1 : ZMod 433931) ≠ 0 := by decide
theorem hpExp433931 : ¬ 433931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433963 : Nat.Prime 433963 := by norm_num
theorem hc1433963 : (K28Cubic.c1 : ZMod 433963) ≠ 0 := by decide
theorem hpExp433963 : ¬ 433963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434011 : Nat.Prime 434011 := by norm_num
theorem hc1434011 : (K28Cubic.c1 : ZMod 434011) ≠ 0 := by decide
theorem hpExp434011 : ¬ 434011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434039 : Nat.Prime 434039 := by norm_num
theorem hc1434039 : (K28Cubic.c1 : ZMod 434039) ≠ 0 := by decide
theorem hpExp434039 : ¬ 434039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434081 : Nat.Prime 434081 := by norm_num
theorem hc1434081 : (K28Cubic.c1 : ZMod 434081) ≠ 0 := by decide
theorem hpExp434081 : ¬ 434081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434107 : Nat.Prime 434107 := by norm_num
theorem hc1434107 : (K28Cubic.c1 : ZMod 434107) ≠ 0 := by decide
theorem hpExp434107 : ¬ 434107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434111 : Nat.Prime 434111 := by norm_num
theorem hc1434111 : (K28Cubic.c1 : ZMod 434111) ≠ 0 := by decide
theorem hpExp434111 : ¬ 434111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434113 : Nat.Prime 434113 := by norm_num
theorem hc1434113 : (K28Cubic.c1 : ZMod 434113) ≠ 0 := by decide
theorem hpExp434113 : ¬ 434113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434117 : Nat.Prime 434117 := by norm_num
theorem hc1434117 : (K28Cubic.c1 : ZMod 434117) ≠ 0 := by decide
theorem hpExp434117 : ¬ 434117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434167 : Nat.Prime 434167 := by norm_num
theorem hc1434167 : (K28Cubic.c1 : ZMod 434167) ≠ 0 := by decide
theorem hpExp434167 : ¬ 434167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434179 : Nat.Prime 434179 := by norm_num
theorem hc1434179 : (K28Cubic.c1 : ZMod 434179) ≠ 0 := by decide
theorem hpExp434179 : ¬ 434179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434191 : Nat.Prime 434191 := by norm_num
theorem hc1434191 : (K28Cubic.c1 : ZMod 434191) ≠ 0 := by decide
theorem hpExp434191 : ¬ 434191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434201 : Nat.Prime 434201 := by norm_num
theorem hc1434201 : (K28Cubic.c1 : ZMod 434201) ≠ 0 := by decide
theorem hpExp434201 : ¬ 434201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434209 : Nat.Prime 434209 := by norm_num
theorem hc1434209 : (K28Cubic.c1 : ZMod 434209) ≠ 0 := by decide
theorem hpExp434209 : ¬ 434209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434221 : Nat.Prime 434221 := by norm_num
theorem hc1434221 : (K28Cubic.c1 : ZMod 434221) ≠ 0 := by decide
theorem hpExp434221 : ¬ 434221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434237 : Nat.Prime 434237 := by norm_num
theorem hc1434237 : (K28Cubic.c1 : ZMod 434237) ≠ 0 := by decide
theorem hpExp434237 : ¬ 434237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434243 : Nat.Prime 434243 := by norm_num
theorem hc1434243 : (K28Cubic.c1 : ZMod 434243) ≠ 0 := by decide
theorem hpExp434243 : ¬ 434243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434249 : Nat.Prime 434249 := by norm_num
theorem hc1434249 : (K28Cubic.c1 : ZMod 434249) ≠ 0 := by decide
theorem hpExp434249 : ¬ 434249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434261 : Nat.Prime 434261 := by norm_num
theorem hc1434261 : (K28Cubic.c1 : ZMod 434261) ≠ 0 := by decide
theorem hpExp434261 : ¬ 434261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434267 : Nat.Prime 434267 := by norm_num
theorem hc1434267 : (K28Cubic.c1 : ZMod 434267) ≠ 0 := by decide
theorem hpExp434267 : ¬ 434267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434293 : Nat.Prime 434293 := by norm_num
theorem hc1434293 : (K28Cubic.c1 : ZMod 434293) ≠ 0 := by decide
theorem hpExp434293 : ¬ 434293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434297 : Nat.Prime 434297 := by norm_num
theorem hc1434297 : (K28Cubic.c1 : ZMod 434297) ≠ 0 := by decide
theorem hpExp434297 : ¬ 434297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434303 : Nat.Prime 434303 := by norm_num
theorem hc1434303 : (K28Cubic.c1 : ZMod 434303) ≠ 0 := by decide
theorem hpExp434303 : ¬ 434303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434353 : Nat.Prime 434353 := by norm_num
theorem hc1434353 : (K28Cubic.c1 : ZMod 434353) ≠ 0 := by decide
theorem hpExp434353 : ¬ 434353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434363 : Nat.Prime 434363 := by norm_num
theorem hc1434363 : (K28Cubic.c1 : ZMod 434363) ≠ 0 := by decide
theorem hpExp434363 : ¬ 434363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434383 : Nat.Prime 434383 := by norm_num
theorem hc1434383 : (K28Cubic.c1 : ZMod 434383) ≠ 0 := by decide
theorem hpExp434383 : ¬ 434383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434387 : Nat.Prime 434387 := by norm_num
theorem hc1434387 : (K28Cubic.c1 : ZMod 434387) ≠ 0 := by decide
theorem hpExp434387 : ¬ 434387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434389 : Nat.Prime 434389 := by norm_num
theorem hc1434389 : (K28Cubic.c1 : ZMod 434389) ≠ 0 := by decide
theorem hpExp434389 : ¬ 434389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434407 : Nat.Prime 434407 := by norm_num
theorem hc1434407 : (K28Cubic.c1 : ZMod 434407) ≠ 0 := by decide
theorem hpExp434407 : ¬ 434407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434411 : Nat.Prime 434411 := by norm_num
theorem hc1434411 : (K28Cubic.c1 : ZMod 434411) ≠ 0 := by decide
theorem hpExp434411 : ¬ 434411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434431 : Nat.Prime 434431 := by norm_num
theorem hc1434431 : (K28Cubic.c1 : ZMod 434431) ≠ 0 := by decide
theorem hpExp434431 : ¬ 434431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434459 : Nat.Prime 434459 := by norm_num
theorem hc1434459 : (K28Cubic.c1 : ZMod 434459) ≠ 0 := by decide
theorem hpExp434459 : ¬ 434459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434461 : Nat.Prime 434461 := by norm_num
theorem hc1434461 : (K28Cubic.c1 : ZMod 434461) ≠ 0 := by decide
theorem hpExp434461 : ¬ 434461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434471 : Nat.Prime 434471 := by norm_num
theorem hc1434471 : (K28Cubic.c1 : ZMod 434471) ≠ 0 := by decide
theorem hpExp434471 : ¬ 434471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434521 : Nat.Prime 434521 := by norm_num
theorem hc1434521 : (K28Cubic.c1 : ZMod 434521) ≠ 0 := by decide
theorem hpExp434521 : ¬ 434521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434563 : Nat.Prime 434563 := by norm_num
theorem hc1434563 : (K28Cubic.c1 : ZMod 434563) ≠ 0 := by decide
theorem hpExp434563 : ¬ 434563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434573 : Nat.Prime 434573 := by norm_num
theorem hc1434573 : (K28Cubic.c1 : ZMod 434573) ≠ 0 := by decide
theorem hpExp434573 : ¬ 434573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434593 : Nat.Prime 434593 := by norm_num
theorem hc1434593 : (K28Cubic.c1 : ZMod 434593) ≠ 0 := by decide
theorem hpExp434593 : ¬ 434593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434597 : Nat.Prime 434597 := by norm_num
theorem hc1434597 : (K28Cubic.c1 : ZMod 434597) ≠ 0 := by decide
theorem hpExp434597 : ¬ 434597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434611 : Nat.Prime 434611 := by norm_num
theorem hc1434611 : (K28Cubic.c1 : ZMod 434611) ≠ 0 := by decide
theorem hpExp434611 : ¬ 434611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434659 : Nat.Prime 434659 := by norm_num
theorem hc1434659 : (K28Cubic.c1 : ZMod 434659) ≠ 0 := by decide
theorem hpExp434659 : ¬ 434659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434683 : Nat.Prime 434683 := by norm_num
theorem hc1434683 : (K28Cubic.c1 : ZMod 434683) ≠ 0 := by decide
theorem hpExp434683 : ¬ 434683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434689 : Nat.Prime 434689 := by norm_num
theorem hc1434689 : (K28Cubic.c1 : ZMod 434689) ≠ 0 := by decide
theorem hpExp434689 : ¬ 434689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434717 : Nat.Prime 434717 := by norm_num
theorem hc1434717 : (K28Cubic.c1 : ZMod 434717) ≠ 0 := by decide
theorem hpExp434717 : ¬ 434717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434761 : Nat.Prime 434761 := by norm_num
theorem hc1434761 : (K28Cubic.c1 : ZMod 434761) ≠ 0 := by decide
theorem hpExp434761 : ¬ 434761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434783 : Nat.Prime 434783 := by norm_num
theorem hc1434783 : (K28Cubic.c1 : ZMod 434783) ≠ 0 := by decide
theorem hpExp434783 : ¬ 434783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434803 : Nat.Prime 434803 := by norm_num
theorem hc1434803 : (K28Cubic.c1 : ZMod 434803) ≠ 0 := by decide
theorem hpExp434803 : ¬ 434803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434807 : Nat.Prime 434807 := by norm_num
theorem hc1434807 : (K28Cubic.c1 : ZMod 434807) ≠ 0 := by decide
theorem hpExp434807 : ¬ 434807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434813 : Nat.Prime 434813 := by norm_num
theorem hc1434813 : (K28Cubic.c1 : ZMod 434813) ≠ 0 := by decide
theorem hpExp434813 : ¬ 434813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434821 : Nat.Prime 434821 := by norm_num
theorem hc1434821 : (K28Cubic.c1 : ZMod 434821) ≠ 0 := by decide
theorem hpExp434821 : ¬ 434821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434827 : Nat.Prime 434827 := by norm_num
theorem hc1434827 : (K28Cubic.c1 : ZMod 434827) ≠ 0 := by decide
theorem hpExp434827 : ¬ 434827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434831 : Nat.Prime 434831 := by norm_num
theorem hc1434831 : (K28Cubic.c1 : ZMod 434831) ≠ 0 := by decide
theorem hpExp434831 : ¬ 434831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434839 : Nat.Prime 434839 := by norm_num
theorem hc1434839 : (K28Cubic.c1 : ZMod 434839) ≠ 0 := by decide
theorem hpExp434839 : ¬ 434839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434849 : Nat.Prime 434849 := by norm_num
theorem hc1434849 : (K28Cubic.c1 : ZMod 434849) ≠ 0 := by decide
theorem hpExp434849 : ¬ 434849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434857 : Nat.Prime 434857 := by norm_num
theorem hc1434857 : (K28Cubic.c1 : ZMod 434857) ≠ 0 := by decide
theorem hpExp434857 : ¬ 434857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434881 : Nat.Prime 434881 := by norm_num
theorem hc1434881 : (K28Cubic.c1 : ZMod 434881) ≠ 0 := by decide
theorem hpExp434881 : ¬ 434881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434909 : Nat.Prime 434909 := by norm_num
theorem hc1434909 : (K28Cubic.c1 : ZMod 434909) ≠ 0 := by decide
theorem hpExp434909 : ¬ 434909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434923 : Nat.Prime 434923 := by norm_num
theorem hc1434923 : (K28Cubic.c1 : ZMod 434923) ≠ 0 := by decide
theorem hpExp434923 : ¬ 434923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434927 : Nat.Prime 434927 := by norm_num
theorem hc1434927 : (K28Cubic.c1 : ZMod 434927) ≠ 0 := by decide
theorem hpExp434927 : ¬ 434927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434933 : Nat.Prime 434933 := by norm_num
theorem hc1434933 : (K28Cubic.c1 : ZMod 434933) ≠ 0 := by decide
theorem hpExp434933 : ¬ 434933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434939 : Nat.Prime 434939 := by norm_num
theorem hc1434939 : (K28Cubic.c1 : ZMod 434939) ≠ 0 := by decide
theorem hpExp434939 : ¬ 434939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434947 : Nat.Prime 434947 := by norm_num
theorem hc1434947 : (K28Cubic.c1 : ZMod 434947) ≠ 0 := by decide
theorem hpExp434947 : ¬ 434947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434977 : Nat.Prime 434977 := by norm_num
theorem hc1434977 : (K28Cubic.c1 : ZMod 434977) ≠ 0 := by decide
theorem hpExp434977 : ¬ 434977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434981 : Nat.Prime 434981 := by norm_num
theorem hc1434981 : (K28Cubic.c1 : ZMod 434981) ≠ 0 := by decide
theorem hpExp434981 : ¬ 434981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp434989 : Nat.Prime 434989 := by norm_num
theorem hc1434989 : (K28Cubic.c1 : ZMod 434989) ≠ 0 := by decide
theorem hpExp434989 : ¬ 434989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 434989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435041 : Nat.Prime 435041 := by norm_num
theorem hc1435041 : (K28Cubic.c1 : ZMod 435041) ≠ 0 := by decide
theorem hpExp435041 : ¬ 435041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435059 : Nat.Prime 435059 := by norm_num
theorem hc1435059 : (K28Cubic.c1 : ZMod 435059) ≠ 0 := by decide
theorem hpExp435059 : ¬ 435059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435103 : Nat.Prime 435103 := by norm_num
theorem hc1435103 : (K28Cubic.c1 : ZMod 435103) ≠ 0 := by decide
theorem hpExp435103 : ¬ 435103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435107 : Nat.Prime 435107 := by norm_num
theorem hc1435107 : (K28Cubic.c1 : ZMod 435107) ≠ 0 := by decide
theorem hpExp435107 : ¬ 435107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435139 : Nat.Prime 435139 := by norm_num
theorem hc1435139 : (K28Cubic.c1 : ZMod 435139) ≠ 0 := by decide
theorem hpExp435139 : ¬ 435139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435143 : Nat.Prime 435143 := by norm_num
theorem hc1435143 : (K28Cubic.c1 : ZMod 435143) ≠ 0 := by decide
theorem hpExp435143 : ¬ 435143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435151 : Nat.Prime 435151 := by norm_num
theorem hc1435151 : (K28Cubic.c1 : ZMod 435151) ≠ 0 := by decide
theorem hpExp435151 : ¬ 435151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435179 : Nat.Prime 435179 := by norm_num
theorem hc1435179 : (K28Cubic.c1 : ZMod 435179) ≠ 0 := by decide
theorem hpExp435179 : ¬ 435179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435181 : Nat.Prime 435181 := by norm_num
theorem hc1435181 : (K28Cubic.c1 : ZMod 435181) ≠ 0 := by decide
theorem hpExp435181 : ¬ 435181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435187 : Nat.Prime 435187 := by norm_num
theorem hc1435187 : (K28Cubic.c1 : ZMod 435187) ≠ 0 := by decide
theorem hpExp435187 : ¬ 435187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435191 : Nat.Prime 435191 := by norm_num
theorem hc1435191 : (K28Cubic.c1 : ZMod 435191) ≠ 0 := by decide
theorem hpExp435191 : ¬ 435191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435221 : Nat.Prime 435221 := by norm_num
theorem hc1435221 : (K28Cubic.c1 : ZMod 435221) ≠ 0 := by decide
theorem hpExp435221 : ¬ 435221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435247 : Nat.Prime 435247 := by norm_num
theorem hc1435247 : (K28Cubic.c1 : ZMod 435247) ≠ 0 := by decide
theorem hpExp435247 : ¬ 435247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435257 : Nat.Prime 435257 := by norm_num
theorem hc1435257 : (K28Cubic.c1 : ZMod 435257) ≠ 0 := by decide
theorem hpExp435257 : ¬ 435257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435277 : Nat.Prime 435277 := by norm_num
theorem hc1435277 : (K28Cubic.c1 : ZMod 435277) ≠ 0 := by decide
theorem hpExp435277 : ¬ 435277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435283 : Nat.Prime 435283 := by norm_num
theorem hc1435283 : (K28Cubic.c1 : ZMod 435283) ≠ 0 := by decide
theorem hpExp435283 : ¬ 435283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435287 : Nat.Prime 435287 := by norm_num
theorem hc1435287 : (K28Cubic.c1 : ZMod 435287) ≠ 0 := by decide
theorem hpExp435287 : ¬ 435287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435307 : Nat.Prime 435307 := by norm_num
theorem hc1435307 : (K28Cubic.c1 : ZMod 435307) ≠ 0 := by decide
theorem hpExp435307 : ¬ 435307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435317 : Nat.Prime 435317 := by norm_num
theorem hc1435317 : (K28Cubic.c1 : ZMod 435317) ≠ 0 := by decide
theorem hpExp435317 : ¬ 435317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435349 : Nat.Prime 435349 := by norm_num
theorem hc1435349 : (K28Cubic.c1 : ZMod 435349) ≠ 0 := by decide
theorem hpExp435349 : ¬ 435349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435359 : Nat.Prime 435359 := by norm_num
theorem hc1435359 : (K28Cubic.c1 : ZMod 435359) ≠ 0 := by decide
theorem hpExp435359 : ¬ 435359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435401 : Nat.Prime 435401 := by norm_num
theorem hc1435401 : (K28Cubic.c1 : ZMod 435401) ≠ 0 := by decide
theorem hpExp435401 : ¬ 435401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435419 : Nat.Prime 435419 := by norm_num
theorem hc1435419 : (K28Cubic.c1 : ZMod 435419) ≠ 0 := by decide
theorem hpExp435419 : ¬ 435419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435427 : Nat.Prime 435427 := by norm_num
theorem hc1435427 : (K28Cubic.c1 : ZMod 435427) ≠ 0 := by decide
theorem hpExp435427 : ¬ 435427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435439 : Nat.Prime 435439 := by norm_num
theorem hc1435439 : (K28Cubic.c1 : ZMod 435439) ≠ 0 := by decide
theorem hpExp435439 : ¬ 435439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435481 : Nat.Prime 435481 := by norm_num
theorem hc1435481 : (K28Cubic.c1 : ZMod 435481) ≠ 0 := by decide
theorem hpExp435481 : ¬ 435481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435503 : Nat.Prime 435503 := by norm_num
theorem hc1435503 : (K28Cubic.c1 : ZMod 435503) ≠ 0 := by decide
theorem hpExp435503 : ¬ 435503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435529 : Nat.Prime 435529 := by norm_num
theorem hc1435529 : (K28Cubic.c1 : ZMod 435529) ≠ 0 := by decide
theorem hpExp435529 : ¬ 435529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435541 : Nat.Prime 435541 := by norm_num
theorem hc1435541 : (K28Cubic.c1 : ZMod 435541) ≠ 0 := by decide
theorem hpExp435541 : ¬ 435541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435553 : Nat.Prime 435553 := by norm_num
theorem hc1435553 : (K28Cubic.c1 : ZMod 435553) ≠ 0 := by decide
theorem hpExp435553 : ¬ 435553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435559 : Nat.Prime 435559 := by norm_num
theorem hc1435559 : (K28Cubic.c1 : ZMod 435559) ≠ 0 := by decide
theorem hpExp435559 : ¬ 435559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435569 : Nat.Prime 435569 := by norm_num
theorem hc1435569 : (K28Cubic.c1 : ZMod 435569) ≠ 0 := by decide
theorem hpExp435569 : ¬ 435569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435571 : Nat.Prime 435571 := by norm_num
theorem hc1435571 : (K28Cubic.c1 : ZMod 435571) ≠ 0 := by decide
theorem hpExp435571 : ¬ 435571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435577 : Nat.Prime 435577 := by norm_num
theorem hc1435577 : (K28Cubic.c1 : ZMod 435577) ≠ 0 := by decide
theorem hpExp435577 : ¬ 435577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435583 : Nat.Prime 435583 := by norm_num
theorem hc1435583 : (K28Cubic.c1 : ZMod 435583) ≠ 0 := by decide
theorem hpExp435583 : ¬ 435583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435593 : Nat.Prime 435593 := by norm_num
theorem hc1435593 : (K28Cubic.c1 : ZMod 435593) ≠ 0 := by decide
theorem hpExp435593 : ¬ 435593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435619 : Nat.Prime 435619 := by norm_num
theorem hc1435619 : (K28Cubic.c1 : ZMod 435619) ≠ 0 := by decide
theorem hpExp435619 : ¬ 435619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435623 : Nat.Prime 435623 := by norm_num
theorem hc1435623 : (K28Cubic.c1 : ZMod 435623) ≠ 0 := by decide
theorem hpExp435623 : ¬ 435623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435641 : Nat.Prime 435641 := by norm_num
theorem hc1435641 : (K28Cubic.c1 : ZMod 435641) ≠ 0 := by decide
theorem hpExp435641 : ¬ 435641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435647 : Nat.Prime 435647 := by norm_num
theorem hc1435647 : (K28Cubic.c1 : ZMod 435647) ≠ 0 := by decide
theorem hpExp435647 : ¬ 435647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435649 : Nat.Prime 435649 := by norm_num
theorem hc1435649 : (K28Cubic.c1 : ZMod 435649) ≠ 0 := by decide
theorem hpExp435649 : ¬ 435649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435679 : Nat.Prime 435679 := by norm_num
theorem hc1435679 : (K28Cubic.c1 : ZMod 435679) ≠ 0 := by decide
theorem hpExp435679 : ¬ 435679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435709 : Nat.Prime 435709 := by norm_num
theorem hc1435709 : (K28Cubic.c1 : ZMod 435709) ≠ 0 := by decide
theorem hpExp435709 : ¬ 435709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435733 : Nat.Prime 435733 := by norm_num
theorem hc1435733 : (K28Cubic.c1 : ZMod 435733) ≠ 0 := by decide
theorem hpExp435733 : ¬ 435733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435769 : Nat.Prime 435769 := by norm_num
theorem hc1435769 : (K28Cubic.c1 : ZMod 435769) ≠ 0 := by decide
theorem hpExp435769 : ¬ 435769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435779 : Nat.Prime 435779 := by norm_num
theorem hc1435779 : (K28Cubic.c1 : ZMod 435779) ≠ 0 := by decide
theorem hpExp435779 : ¬ 435779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435839 : Nat.Prime 435839 := by norm_num
theorem hc1435839 : (K28Cubic.c1 : ZMod 435839) ≠ 0 := by decide
theorem hpExp435839 : ¬ 435839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435859 : Nat.Prime 435859 := by norm_num
theorem hc1435859 : (K28Cubic.c1 : ZMod 435859) ≠ 0 := by decide
theorem hpExp435859 : ¬ 435859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435881 : Nat.Prime 435881 := by norm_num
theorem hc1435881 : (K28Cubic.c1 : ZMod 435881) ≠ 0 := by decide
theorem hpExp435881 : ¬ 435881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435889 : Nat.Prime 435889 := by norm_num
theorem hc1435889 : (K28Cubic.c1 : ZMod 435889) ≠ 0 := by decide
theorem hpExp435889 : ¬ 435889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435893 : Nat.Prime 435893 := by norm_num
theorem hc1435893 : (K28Cubic.c1 : ZMod 435893) ≠ 0 := by decide
theorem hpExp435893 : ¬ 435893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435913 : Nat.Prime 435913 := by norm_num
theorem hc1435913 : (K28Cubic.c1 : ZMod 435913) ≠ 0 := by decide
theorem hpExp435913 : ¬ 435913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435923 : Nat.Prime 435923 := by norm_num
theorem hc1435923 : (K28Cubic.c1 : ZMod 435923) ≠ 0 := by decide
theorem hpExp435923 : ¬ 435923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435947 : Nat.Prime 435947 := by norm_num
theorem hc1435947 : (K28Cubic.c1 : ZMod 435947) ≠ 0 := by decide
theorem hpExp435947 : ¬ 435947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435949 : Nat.Prime 435949 := by norm_num
theorem hc1435949 : (K28Cubic.c1 : ZMod 435949) ≠ 0 := by decide
theorem hpExp435949 : ¬ 435949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp435973 : Nat.Prime 435973 := by norm_num
theorem hc1435973 : (K28Cubic.c1 : ZMod 435973) ≠ 0 := by decide
theorem hpExp435973 : ¬ 435973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 435973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436013 : Nat.Prime 436013 := by norm_num
theorem hc1436013 : (K28Cubic.c1 : ZMod 436013) ≠ 0 := by decide
theorem hpExp436013 : ¬ 436013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436061 : Nat.Prime 436061 := by norm_num
theorem hc1436061 : (K28Cubic.c1 : ZMod 436061) ≠ 0 := by decide
theorem hpExp436061 : ¬ 436061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436081 : Nat.Prime 436081 := by norm_num
theorem hc1436081 : (K28Cubic.c1 : ZMod 436081) ≠ 0 := by decide
theorem hpExp436081 : ¬ 436081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436087 : Nat.Prime 436087 := by norm_num
theorem hc1436087 : (K28Cubic.c1 : ZMod 436087) ≠ 0 := by decide
theorem hpExp436087 : ¬ 436087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436097 : Nat.Prime 436097 := by norm_num
theorem hc1436097 : (K28Cubic.c1 : ZMod 436097) ≠ 0 := by decide
theorem hpExp436097 : ¬ 436097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436127 : Nat.Prime 436127 := by norm_num
theorem hc1436127 : (K28Cubic.c1 : ZMod 436127) ≠ 0 := by decide
theorem hpExp436127 : ¬ 436127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436147 : Nat.Prime 436147 := by norm_num
theorem hc1436147 : (K28Cubic.c1 : ZMod 436147) ≠ 0 := by decide
theorem hpExp436147 : ¬ 436147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436151 : Nat.Prime 436151 := by norm_num
theorem hc1436151 : (K28Cubic.c1 : ZMod 436151) ≠ 0 := by decide
theorem hpExp436151 : ¬ 436151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436279 : Nat.Prime 436279 := by norm_num
theorem hc1436279 : (K28Cubic.c1 : ZMod 436279) ≠ 0 := by decide
theorem hpExp436279 : ¬ 436279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436283 : Nat.Prime 436283 := by norm_num
theorem hc1436283 : (K28Cubic.c1 : ZMod 436283) ≠ 0 := by decide
theorem hpExp436283 : ¬ 436283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block36352

/-- Raw-root certificates 36352 through 36607; original columns are stored explicitly. -/
def cert36352 : Fin 256 → RootCert := ![
  { original := ⟨36369, by norm_num⟩, p := 433319, hp := Block36352.hp433319, r := 223932, t := 92051, hrt := by decide, hc1 := Block36352.hc1433319, hpExp := Block36352.hpExp433319, ht := by decide },
  { original := ⟨36370, by norm_num⟩, p := 433319, hp := Block36352.hp433319, r := 420910, t := 56792, hrt := by decide, hc1 := Block36352.hc1433319, hpExp := Block36352.hpExp433319, ht := by decide },
  { original := ⟨36371, by norm_num⟩, p := 433337, hp := Block36352.hp433337, r := 426555, t := 405454, hrt := by decide, hc1 := Block36352.hc1433337, hpExp := Block36352.hpExp433337, ht := by decide },
  { original := ⟨36372, by norm_num⟩, p := 433357, hp := Block36352.hp433357, r := 222490, t := 390179, hrt := by decide, hc1 := Block36352.hc1433357, hpExp := Block36352.hpExp433357, ht := by decide },
  { original := ⟨36373, by norm_num⟩, p := 433357, hp := Block36352.hp433357, r := 248461, t := 359607, hrt := by decide, hc1 := Block36352.hc1433357, hpExp := Block36352.hpExp433357, ht := by decide },
  { original := ⟨36374, by norm_num⟩, p := 433357, hp := Block36352.hp433357, r := 343585, t := 116928, hrt := by decide, hc1 := Block36352.hc1433357, hpExp := Block36352.hpExp433357, ht := by decide },
  { original := ⟨36375, by norm_num⟩, p := 433361, hp := Block36352.hp433361, r := 202588, t := 323882, hrt := by decide, hc1 := Block36352.hc1433361, hpExp := Block36352.hpExp433361, ht := by decide },
  { original := ⟨36376, by norm_num⟩, p := 433369, hp := Block36352.hp433369, r := 168799, t := 295258, hrt := by decide, hc1 := Block36352.hc1433369, hpExp := Block36352.hpExp433369, ht := by decide },
  { original := ⟨36377, by norm_num⟩, p := 433369, hp := Block36352.hp433369, r := 312300, t := 64285, hrt := by decide, hc1 := Block36352.hc1433369, hpExp := Block36352.hpExp433369, ht := by decide },
  { original := ⟨36378, by norm_num⟩, p := 433369, hp := Block36352.hp433369, r := 362957, t := 73826, hrt := by decide, hc1 := Block36352.hc1433369, hpExp := Block36352.hpExp433369, ht := by decide },
  { original := ⟨36379, by norm_num⟩, p := 433393, hp := Block36352.hp433393, r := 51452, t := 216038, hrt := by decide, hc1 := Block36352.hc1433393, hpExp := Block36352.hpExp433393, ht := by decide },
  { original := ⟨36380, by norm_num⟩, p := 433399, hp := Block36352.hp433399, r := 19709, t := 106589, hrt := by decide, hc1 := Block36352.hc1433399, hpExp := Block36352.hpExp433399, ht := by decide },
  { original := ⟨36381, by norm_num⟩, p := 433399, hp := Block36352.hp433399, r := 233652, t := 35268, hrt := by decide, hc1 := Block36352.hc1433399, hpExp := Block36352.hpExp433399, ht := by decide },
  { original := ⟨36382, by norm_num⟩, p := 433399, hp := Block36352.hp433399, r := 327276, t := 291542, hrt := by decide, hc1 := Block36352.hc1433399, hpExp := Block36352.hpExp433399, ht := by decide },
  { original := ⟨36383, by norm_num⟩, p := 433421, hp := Block36352.hp433421, r := 356048, t := 191608, hrt := by decide, hc1 := Block36352.hc1433421, hpExp := Block36352.hpExp433421, ht := by decide },
  { original := ⟨36384, by norm_num⟩, p := 433439, hp := Block36352.hp433439, r := 142048, t := 256233, hrt := by decide, hc1 := Block36352.hc1433439, hpExp := Block36352.hpExp433439, ht := by decide },
  { original := ⟨36385, by norm_num⟩, p := 433453, hp := Block36352.hp433453, r := 88036, t := 203167, hrt := by decide, hc1 := Block36352.hc1433453, hpExp := Block36352.hpExp433453, ht := by decide },
  { original := ⟨36386, by norm_num⟩, p := 433453, hp := Block36352.hp433453, r := 200830, t := 204860, hrt := by decide, hc1 := Block36352.hc1433453, hpExp := Block36352.hpExp433453, ht := by decide },
  { original := ⟨36387, by norm_num⟩, p := 433453, hp := Block36352.hp433453, r := 412136, t := 25426, hrt := by decide, hc1 := Block36352.hc1433453, hpExp := Block36352.hpExp433453, ht := by decide },
  { original := ⟨36388, by norm_num⟩, p := 433501, hp := Block36352.hp433501, r := 186334, t := 392146, hrt := by decide, hc1 := Block36352.hc1433501, hpExp := Block36352.hpExp433501, ht := by decide },
  { original := ⟨36389, by norm_num⟩, p := 433507, hp := Block36352.hp433507, r := 425327, t := 156754, hrt := by decide, hc1 := Block36352.hc1433507, hpExp := Block36352.hpExp433507, ht := by decide },
  { original := ⟨36390, by norm_num⟩, p := 433513, hp := Block36352.hp433513, r := 93471, t := 235442, hrt := by decide, hc1 := Block36352.hc1433513, hpExp := Block36352.hpExp433513, ht := by decide },
  { original := ⟨36391, by norm_num⟩, p := 433549, hp := Block36352.hp433549, r := 424317, t := 433406, hrt := by decide, hc1 := Block36352.hc1433549, hpExp := Block36352.hpExp433549, ht := by decide },
  { original := ⟨36392, by norm_num⟩, p := 433571, hp := Block36352.hp433571, r := 282497, t := 397502, hrt := by decide, hc1 := Block36352.hc1433571, hpExp := Block36352.hpExp433571, ht := by decide },
  { original := ⟨36393, by norm_num⟩, p := 433607, hp := Block36352.hp433607, r := 247898, t := 252706, hrt := by decide, hc1 := Block36352.hc1433607, hpExp := Block36352.hpExp433607, ht := by decide },
  { original := ⟨36394, by norm_num⟩, p := 433627, hp := Block36352.hp433627, r := 128104, t := 62042, hrt := by decide, hc1 := Block36352.hc1433627, hpExp := Block36352.hpExp433627, ht := by decide },
  { original := ⟨36395, by norm_num⟩, p := 433627, hp := Block36352.hp433627, r := 192690, t := 4662, hrt := by decide, hc1 := Block36352.hc1433627, hpExp := Block36352.hpExp433627, ht := by decide },
  { original := ⟨36396, by norm_num⟩, p := 433627, hp := Block36352.hp433627, r := 363341, t := 366923, hrt := by decide, hc1 := Block36352.hc1433627, hpExp := Block36352.hpExp433627, ht := by decide },
  { original := ⟨36397, by norm_num⟩, p := 433633, hp := Block36352.hp433633, r := 255351, t := 319941, hrt := by decide, hc1 := Block36352.hc1433633, hpExp := Block36352.hpExp433633, ht := by decide },
  { original := ⟨36398, by norm_num⟩, p := 433639, hp := Block36352.hp433639, r := 31028, t := 44634, hrt := by decide, hc1 := Block36352.hc1433639, hpExp := Block36352.hpExp433639, ht := by decide },
  { original := ⟨36399, by norm_num⟩, p := 433639, hp := Block36352.hp433639, r := 247248, t := 37035, hrt := by decide, hc1 := Block36352.hc1433639, hpExp := Block36352.hpExp433639, ht := by decide },
  { original := ⟨36400, by norm_num⟩, p := 433639, hp := Block36352.hp433639, r := 360973, t := 351970, hrt := by decide, hc1 := Block36352.hc1433639, hpExp := Block36352.hpExp433639, ht := by decide },
  { original := ⟨36401, by norm_num⟩, p := 433651, hp := Block36352.hp433651, r := 239159, t := 48157, hrt := by decide, hc1 := Block36352.hc1433651, hpExp := Block36352.hpExp433651, ht := by decide },
  { original := ⟨36402, by norm_num⟩, p := 433661, hp := Block36352.hp433661, r := 113197, t := 82562, hrt := by decide, hc1 := Block36352.hc1433661, hpExp := Block36352.hpExp433661, ht := by decide },
  { original := ⟨36403, by norm_num⟩, p := 433663, hp := Block36352.hp433663, r := 106243, t := 326040, hrt := by decide, hc1 := Block36352.hc1433663, hpExp := Block36352.hpExp433663, ht := by decide },
  { original := ⟨36404, by norm_num⟩, p := 433673, hp := Block36352.hp433673, r := 209628, t := 112829, hrt := by decide, hc1 := Block36352.hc1433673, hpExp := Block36352.hpExp433673, ht := by decide },
  { original := ⟨36405, by norm_num⟩, p := 433681, hp := Block36352.hp433681, r := 191183, t := 192244, hrt := by decide, hc1 := Block36352.hc1433681, hpExp := Block36352.hpExp433681, ht := by decide },
  { original := ⟨36406, by norm_num⟩, p := 433723, hp := Block36352.hp433723, r := 123186, t := 362359, hrt := by decide, hc1 := Block36352.hc1433723, hpExp := Block36352.hpExp433723, ht := by decide },
  { original := ⟨36407, by norm_num⟩, p := 433759, hp := Block36352.hp433759, r := 352734, t := 102600, hrt := by decide, hc1 := Block36352.hc1433759, hpExp := Block36352.hpExp433759, ht := by decide },
  { original := ⟨36408, by norm_num⟩, p := 433777, hp := Block36352.hp433777, r := 207999, t := 317446, hrt := by decide, hc1 := Block36352.hc1433777, hpExp := Block36352.hpExp433777, ht := by decide },
  { original := ⟨36409, by norm_num⟩, p := 433781, hp := Block36352.hp433781, r := 6793, t := 330898, hrt := by decide, hc1 := Block36352.hc1433781, hpExp := Block36352.hpExp433781, ht := by decide },
  { original := ⟨36410, by norm_num⟩, p := 433787, hp := Block36352.hp433787, r := 28585, t := 263668, hrt := by decide, hc1 := Block36352.hc1433787, hpExp := Block36352.hpExp433787, ht := by decide },
  { original := ⟨36411, by norm_num⟩, p := 433787, hp := Block36352.hp433787, r := 206185, t := 238877, hrt := by decide, hc1 := Block36352.hc1433787, hpExp := Block36352.hpExp433787, ht := by decide },
  { original := ⟨36412, by norm_num⟩, p := 433787, hp := Block36352.hp433787, r := 349267, t := 365029, hrt := by decide, hc1 := Block36352.hc1433787, hpExp := Block36352.hpExp433787, ht := by decide },
  { original := ⟨36413, by norm_num⟩, p := 433859, hp := Block36352.hp433859, r := 198869, t := 236076, hrt := by decide, hc1 := Block36352.hc1433859, hpExp := Block36352.hpExp433859, ht := by decide },
  { original := ⟨36414, by norm_num⟩, p := 433861, hp := Block36352.hp433861, r := 10912, t := 88993, hrt := by decide, hc1 := Block36352.hc1433861, hpExp := Block36352.hpExp433861, ht := by decide },
  { original := ⟨36415, by norm_num⟩, p := 433861, hp := Block36352.hp433861, r := 24913, t := 215821, hrt := by decide, hc1 := Block36352.hc1433861, hpExp := Block36352.hpExp433861, ht := by decide },
  { original := ⟨36416, by norm_num⟩, p := 433861, hp := Block36352.hp433861, r := 139942, t := 129047, hrt := by decide, hc1 := Block36352.hc1433861, hpExp := Block36352.hpExp433861, ht := by decide },
  { original := ⟨36417, by norm_num⟩, p := 433877, hp := Block36352.hp433877, r := 273623, t := 103421, hrt := by decide, hc1 := Block36352.hc1433877, hpExp := Block36352.hpExp433877, ht := by decide },
  { original := ⟨36418, by norm_num⟩, p := 433883, hp := Block36352.hp433883, r := 406432, t := 391298, hrt := by decide, hc1 := Block36352.hc1433883, hpExp := Block36352.hpExp433883, ht := by decide },
  { original := ⟨36419, by norm_num⟩, p := 433889, hp := Block36352.hp433889, r := 97689, t := 391032, hrt := by decide, hc1 := Block36352.hc1433889, hpExp := Block36352.hpExp433889, ht := by decide },
  { original := ⟨36420, by norm_num⟩, p := 433931, hp := Block36352.hp433931, r := 67135, t := 317287, hrt := by decide, hc1 := Block36352.hc1433931, hpExp := Block36352.hpExp433931, ht := by decide },
  { original := ⟨36421, by norm_num⟩, p := 433931, hp := Block36352.hp433931, r := 101913, t := 279324, hrt := by decide, hc1 := Block36352.hc1433931, hpExp := Block36352.hpExp433931, ht := by decide },
  { original := ⟨36422, by norm_num⟩, p := 433931, hp := Block36352.hp433931, r := 304105, t := 271251, hrt := by decide, hc1 := Block36352.hc1433931, hpExp := Block36352.hpExp433931, ht := by decide },
  { original := ⟨36423, by norm_num⟩, p := 433963, hp := Block36352.hp433963, r := 291324, t := 343726, hrt := by decide, hc1 := Block36352.hc1433963, hpExp := Block36352.hpExp433963, ht := by decide },
  { original := ⟨36424, by norm_num⟩, p := 434011, hp := Block36352.hp434011, r := 250885, t := 273712, hrt := by decide, hc1 := Block36352.hc1434011, hpExp := Block36352.hpExp434011, ht := by decide },
  { original := ⟨36425, by norm_num⟩, p := 434039, hp := Block36352.hp434039, r := 127396, t := 375794, hrt := by decide, hc1 := Block36352.hc1434039, hpExp := Block36352.hpExp434039, ht := by decide },
  { original := ⟨36426, by norm_num⟩, p := 434039, hp := Block36352.hp434039, r := 279187, t := 215824, hrt := by decide, hc1 := Block36352.hc1434039, hpExp := Block36352.hpExp434039, ht := by decide },
  { original := ⟨36427, by norm_num⟩, p := 434039, hp := Block36352.hp434039, r := 338142, t := 276460, hrt := by decide, hc1 := Block36352.hc1434039, hpExp := Block36352.hpExp434039, ht := by decide },
  { original := ⟨36428, by norm_num⟩, p := 434081, hp := Block36352.hp434081, r := 103071, t := 112723, hrt := by decide, hc1 := Block36352.hc1434081, hpExp := Block36352.hpExp434081, ht := by decide },
  { original := ⟨36429, by norm_num⟩, p := 434107, hp := Block36352.hp434107, r := 224169, t := 3011, hrt := by decide, hc1 := Block36352.hc1434107, hpExp := Block36352.hpExp434107, ht := by decide },
  { original := ⟨36430, by norm_num⟩, p := 434111, hp := Block36352.hp434111, r := 199984, t := 393754, hrt := by decide, hc1 := Block36352.hc1434111, hpExp := Block36352.hpExp434111, ht := by decide },
  { original := ⟨36431, by norm_num⟩, p := 434113, hp := Block36352.hp434113, r := 160298, t := 70172, hrt := by decide, hc1 := Block36352.hc1434113, hpExp := Block36352.hpExp434113, ht := by decide },
  { original := ⟨36432, by norm_num⟩, p := 434117, hp := Block36352.hp434117, r := 132100, t := 12378, hrt := by decide, hc1 := Block36352.hc1434117, hpExp := Block36352.hpExp434117, ht := by decide },
  { original := ⟨36433, by norm_num⟩, p := 434167, hp := Block36352.hp434167, r := 340823, t := 288522, hrt := by decide, hc1 := Block36352.hc1434167, hpExp := Block36352.hpExp434167, ht := by decide },
  { original := ⟨36434, by norm_num⟩, p := 434179, hp := Block36352.hp434179, r := 44659, t := 375725, hrt := by decide, hc1 := Block36352.hc1434179, hpExp := Block36352.hpExp434179, ht := by decide },
  { original := ⟨36435, by norm_num⟩, p := 434179, hp := Block36352.hp434179, r := 67999, t := 149932, hrt := by decide, hc1 := Block36352.hc1434179, hpExp := Block36352.hpExp434179, ht := by decide },
  { original := ⟨36436, by norm_num⟩, p := 434179, hp := Block36352.hp434179, r := 159284, t := 342701, hrt := by decide, hc1 := Block36352.hc1434179, hpExp := Block36352.hpExp434179, ht := by decide },
  { original := ⟨36437, by norm_num⟩, p := 434191, hp := Block36352.hp434191, r := 289457, t := 167580, hrt := by decide, hc1 := Block36352.hc1434191, hpExp := Block36352.hpExp434191, ht := by decide },
  { original := ⟨36438, by norm_num⟩, p := 434191, hp := Block36352.hp434191, r := 374816, t := 430030, hrt := by decide, hc1 := Block36352.hc1434191, hpExp := Block36352.hpExp434191, ht := by decide },
  { original := ⟨36439, by norm_num⟩, p := 434191, hp := Block36352.hp434191, r := 380909, t := 270772, hrt := by decide, hc1 := Block36352.hc1434191, hpExp := Block36352.hpExp434191, ht := by decide },
  { original := ⟨36440, by norm_num⟩, p := 434201, hp := Block36352.hp434201, r := 117960, t := 167753, hrt := by decide, hc1 := Block36352.hc1434201, hpExp := Block36352.hpExp434201, ht := by decide },
  { original := ⟨36441, by norm_num⟩, p := 434209, hp := Block36352.hp434209, r := 85395, t := 281319, hrt := by decide, hc1 := Block36352.hc1434209, hpExp := Block36352.hpExp434209, ht := by decide },
  { original := ⟨36442, by norm_num⟩, p := 434209, hp := Block36352.hp434209, r := 92344, t := 386936, hrt := by decide, hc1 := Block36352.hc1434209, hpExp := Block36352.hpExp434209, ht := by decide },
  { original := ⟨36443, by norm_num⟩, p := 434209, hp := Block36352.hp434209, r := 183961, t := 200163, hrt := by decide, hc1 := Block36352.hc1434209, hpExp := Block36352.hpExp434209, ht := by decide },
  { original := ⟨36444, by norm_num⟩, p := 434221, hp := Block36352.hp434221, r := 331964, t := 40636, hrt := by decide, hc1 := Block36352.hc1434221, hpExp := Block36352.hpExp434221, ht := by decide },
  { original := ⟨36445, by norm_num⟩, p := 434237, hp := Block36352.hp434237, r := 258914, t := 337864, hrt := by decide, hc1 := Block36352.hc1434237, hpExp := Block36352.hpExp434237, ht := by decide },
  { original := ⟨36446, by norm_num⟩, p := 434243, hp := Block36352.hp434243, r := 212405, t := 64789, hrt := by decide, hc1 := Block36352.hc1434243, hpExp := Block36352.hpExp434243, ht := by decide },
  { original := ⟨36447, by norm_num⟩, p := 434249, hp := Block36352.hp434249, r := 126849, t := 190347, hrt := by decide, hc1 := Block36352.hc1434249, hpExp := Block36352.hpExp434249, ht := by decide },
  { original := ⟨36448, by norm_num⟩, p := 434249, hp := Block36352.hp434249, r := 155938, t := 430299, hrt := by decide, hc1 := Block36352.hc1434249, hpExp := Block36352.hpExp434249, ht := by decide },
  { original := ⟨36449, by norm_num⟩, p := 434249, hp := Block36352.hp434249, r := 241027, t := 247852, hrt := by decide, hc1 := Block36352.hc1434249, hpExp := Block36352.hpExp434249, ht := by decide },
  { original := ⟨36450, by norm_num⟩, p := 434261, hp := Block36352.hp434261, r := 89097, t := 61473, hrt := by decide, hc1 := Block36352.hc1434261, hpExp := Block36352.hpExp434261, ht := by decide },
  { original := ⟨36451, by norm_num⟩, p := 434267, hp := Block36352.hp434267, r := 12846, t := 32712, hrt := by decide, hc1 := Block36352.hc1434267, hpExp := Block36352.hpExp434267, ht := by decide },
  { original := ⟨36452, by norm_num⟩, p := 434267, hp := Block36352.hp434267, r := 71408, t := 385801, hrt := by decide, hc1 := Block36352.hc1434267, hpExp := Block36352.hpExp434267, ht := by decide },
  { original := ⟨36453, by norm_num⟩, p := 434267, hp := Block36352.hp434267, r := 185513, t := 15754, hrt := by decide, hc1 := Block36352.hc1434267, hpExp := Block36352.hpExp434267, ht := by decide },
  { original := ⟨36454, by norm_num⟩, p := 434293, hp := Block36352.hp434293, r := 72260, t := 190901, hrt := by decide, hc1 := Block36352.hc1434293, hpExp := Block36352.hpExp434293, ht := by decide },
  { original := ⟨36455, by norm_num⟩, p := 434297, hp := Block36352.hp434297, r := 234108, t := 232096, hrt := by decide, hc1 := Block36352.hc1434297, hpExp := Block36352.hpExp434297, ht := by decide },
  { original := ⟨36456, by norm_num⟩, p := 434303, hp := Block36352.hp434303, r := 103173, t := 132372, hrt := by decide, hc1 := Block36352.hc1434303, hpExp := Block36352.hpExp434303, ht := by decide },
  { original := ⟨36457, by norm_num⟩, p := 434303, hp := Block36352.hp434303, r := 136222, t := 283614, hrt := by decide, hc1 := Block36352.hc1434303, hpExp := Block36352.hpExp434303, ht := by decide },
  { original := ⟨36458, by norm_num⟩, p := 434303, hp := Block36352.hp434303, r := 249060, t := 18317, hrt := by decide, hc1 := Block36352.hc1434303, hpExp := Block36352.hpExp434303, ht := by decide },
  { original := ⟨36459, by norm_num⟩, p := 434353, hp := Block36352.hp434353, r := 306118, t := 182076, hrt := by decide, hc1 := Block36352.hc1434353, hpExp := Block36352.hpExp434353, ht := by decide },
  { original := ⟨36460, by norm_num⟩, p := 434363, hp := Block36352.hp434363, r := 56776, t := 194297, hrt := by decide, hc1 := Block36352.hc1434363, hpExp := Block36352.hpExp434363, ht := by decide },
  { original := ⟨36461, by norm_num⟩, p := 434363, hp := Block36352.hp434363, r := 68068, t := 292657, hrt := by decide, hc1 := Block36352.hc1434363, hpExp := Block36352.hpExp434363, ht := by decide },
  { original := ⟨36462, by norm_num⟩, p := 434363, hp := Block36352.hp434363, r := 70968, t := 381772, hrt := by decide, hc1 := Block36352.hc1434363, hpExp := Block36352.hpExp434363, ht := by decide },
  { original := ⟨36463, by norm_num⟩, p := 434383, hp := Block36352.hp434383, r := 106839, t := 197059, hrt := by decide, hc1 := Block36352.hc1434383, hpExp := Block36352.hpExp434383, ht := by decide },
  { original := ⟨36464, by norm_num⟩, p := 434387, hp := Block36352.hp434387, r := 336232, t := 417024, hrt := by decide, hc1 := Block36352.hc1434387, hpExp := Block36352.hpExp434387, ht := by decide },
  { original := ⟨36465, by norm_num⟩, p := 434389, hp := Block36352.hp434389, r := 45081, t := 345810, hrt := by decide, hc1 := Block36352.hc1434389, hpExp := Block36352.hpExp434389, ht := by decide },
  { original := ⟨36466, by norm_num⟩, p := 434407, hp := Block36352.hp434407, r := 239731, t := 16196, hrt := by decide, hc1 := Block36352.hc1434407, hpExp := Block36352.hpExp434407, ht := by decide },
  { original := ⟨36467, by norm_num⟩, p := 434411, hp := Block36352.hp434411, r := 129490, t := 277838, hrt := by decide, hc1 := Block36352.hc1434411, hpExp := Block36352.hpExp434411, ht := by decide },
  { original := ⟨36468, by norm_num⟩, p := 434431, hp := Block36352.hp434431, r := 31857, t := 88494, hrt := by decide, hc1 := Block36352.hc1434431, hpExp := Block36352.hpExp434431, ht := by decide },
  { original := ⟨36469, by norm_num⟩, p := 434459, hp := Block36352.hp434459, r := 282546, t := 403197, hrt := by decide, hc1 := Block36352.hc1434459, hpExp := Block36352.hpExp434459, ht := by decide },
  { original := ⟨36470, by norm_num⟩, p := 434461, hp := Block36352.hp434461, r := 86342, t := 417754, hrt := by decide, hc1 := Block36352.hc1434461, hpExp := Block36352.hpExp434461, ht := by decide },
  { original := ⟨36471, by norm_num⟩, p := 434461, hp := Block36352.hp434461, r := 195315, t := 243901, hrt := by decide, hc1 := Block36352.hc1434461, hpExp := Block36352.hpExp434461, ht := by decide },
  { original := ⟨36472, by norm_num⟩, p := 434461, hp := Block36352.hp434461, r := 221064, t := 207267, hrt := by decide, hc1 := Block36352.hc1434461, hpExp := Block36352.hpExp434461, ht := by decide },
  { original := ⟨36473, by norm_num⟩, p := 434471, hp := Block36352.hp434471, r := 346149, t := 210298, hrt := by decide, hc1 := Block36352.hc1434471, hpExp := Block36352.hpExp434471, ht := by decide },
  { original := ⟨36474, by norm_num⟩, p := 434521, hp := Block36352.hp434521, r := 239147, t := 211331, hrt := by decide, hc1 := Block36352.hc1434521, hpExp := Block36352.hpExp434521, ht := by decide },
  { original := ⟨36475, by norm_num⟩, p := 434563, hp := Block36352.hp434563, r := 307956, t := 185248, hrt := by decide, hc1 := Block36352.hc1434563, hpExp := Block36352.hpExp434563, ht := by decide },
  { original := ⟨36476, by norm_num⟩, p := 434573, hp := Block36352.hp434573, r := 399510, t := 338407, hrt := by decide, hc1 := Block36352.hc1434573, hpExp := Block36352.hpExp434573, ht := by decide },
  { original := ⟨36477, by norm_num⟩, p := 434593, hp := Block36352.hp434593, r := 126289, t := 252406, hrt := by decide, hc1 := Block36352.hc1434593, hpExp := Block36352.hpExp434593, ht := by decide },
  { original := ⟨36478, by norm_num⟩, p := 434597, hp := Block36352.hp434597, r := 350415, t := 333180, hrt := by decide, hc1 := Block36352.hc1434597, hpExp := Block36352.hpExp434597, ht := by decide },
  { original := ⟨36479, by norm_num⟩, p := 434611, hp := Block36352.hp434611, r := 83436, t := 384516, hrt := by decide, hc1 := Block36352.hc1434611, hpExp := Block36352.hpExp434611, ht := by decide },
  { original := ⟨36480, by norm_num⟩, p := 434611, hp := Block36352.hp434611, r := 288934, t := 288518, hrt := by decide, hc1 := Block36352.hc1434611, hpExp := Block36352.hpExp434611, ht := by decide },
  { original := ⟨36481, by norm_num⟩, p := 434611, hp := Block36352.hp434611, r := 311392, t := 196188, hrt := by decide, hc1 := Block36352.hc1434611, hpExp := Block36352.hpExp434611, ht := by decide },
  { original := ⟨36482, by norm_num⟩, p := 434659, hp := Block36352.hp434659, r := 306907, t := 351204, hrt := by decide, hc1 := Block36352.hc1434659, hpExp := Block36352.hpExp434659, ht := by decide },
  { original := ⟨36483, by norm_num⟩, p := 434683, hp := Block36352.hp434683, r := 67860, t := 8747, hrt := by decide, hc1 := Block36352.hc1434683, hpExp := Block36352.hpExp434683, ht := by decide },
  { original := ⟨36484, by norm_num⟩, p := 434689, hp := Block36352.hp434689, r := 155815, t := 404419, hrt := by decide, hc1 := Block36352.hc1434689, hpExp := Block36352.hpExp434689, ht := by decide },
  { original := ⟨36485, by norm_num⟩, p := 434717, hp := Block36352.hp434717, r := 224900, t := 4613, hrt := by decide, hc1 := Block36352.hc1434717, hpExp := Block36352.hpExp434717, ht := by decide },
  { original := ⟨36486, by norm_num⟩, p := 434761, hp := Block36352.hp434761, r := 302332, t := 338602, hrt := by decide, hc1 := Block36352.hc1434761, hpExp := Block36352.hpExp434761, ht := by decide },
  { original := ⟨36487, by norm_num⟩, p := 434783, hp := Block36352.hp434783, r := 316639, t := 286782, hrt := by decide, hc1 := Block36352.hc1434783, hpExp := Block36352.hpExp434783, ht := by decide },
  { original := ⟨36488, by norm_num⟩, p := 434803, hp := Block36352.hp434803, r := 376187, t := 127871, hrt := by decide, hc1 := Block36352.hc1434803, hpExp := Block36352.hpExp434803, ht := by decide },
  { original := ⟨36489, by norm_num⟩, p := 434807, hp := Block36352.hp434807, r := 126285, t := 153970, hrt := by decide, hc1 := Block36352.hc1434807, hpExp := Block36352.hpExp434807, ht := by decide },
  { original := ⟨36490, by norm_num⟩, p := 434813, hp := Block36352.hp434813, r := 160485, t := 253837, hrt := by decide, hc1 := Block36352.hc1434813, hpExp := Block36352.hpExp434813, ht := by decide },
  { original := ⟨36491, by norm_num⟩, p := 434821, hp := Block36352.hp434821, r := 112430, t := 82868, hrt := by decide, hc1 := Block36352.hc1434821, hpExp := Block36352.hpExp434821, ht := by decide },
  { original := ⟨36492, by norm_num⟩, p := 434827, hp := Block36352.hp434827, r := 284570, t := 172150, hrt := by decide, hc1 := Block36352.hc1434827, hpExp := Block36352.hpExp434827, ht := by decide },
  { original := ⟨36493, by norm_num⟩, p := 434831, hp := Block36352.hp434831, r := 110265, t := 329194, hrt := by decide, hc1 := Block36352.hc1434831, hpExp := Block36352.hpExp434831, ht := by decide },
  { original := ⟨36494, by norm_num⟩, p := 434839, hp := Block36352.hp434839, r := 27446, t := 406897, hrt := by decide, hc1 := Block36352.hc1434839, hpExp := Block36352.hpExp434839, ht := by decide },
  { original := ⟨36495, by norm_num⟩, p := 434849, hp := Block36352.hp434849, r := 1014, t := 412678, hrt := by decide, hc1 := Block36352.hc1434849, hpExp := Block36352.hpExp434849, ht := by decide },
  { original := ⟨36496, by norm_num⟩, p := 434849, hp := Block36352.hp434849, r := 239299, t := 105278, hrt := by decide, hc1 := Block36352.hc1434849, hpExp := Block36352.hpExp434849, ht := by decide },
  { original := ⟨36497, by norm_num⟩, p := 434849, hp := Block36352.hp434849, r := 407219, t := 351742, hrt := by decide, hc1 := Block36352.hc1434849, hpExp := Block36352.hpExp434849, ht := by decide },
  { original := ⟨36498, by norm_num⟩, p := 434857, hp := Block36352.hp434857, r := 78157, t := 97673, hrt := by decide, hc1 := Block36352.hc1434857, hpExp := Block36352.hpExp434857, ht := by decide },
  { original := ⟨36499, by norm_num⟩, p := 434857, hp := Block36352.hp434857, r := 177014, t := 332030, hrt := by decide, hc1 := Block36352.hc1434857, hpExp := Block36352.hpExp434857, ht := by decide },
  { original := ⟨36500, by norm_num⟩, p := 434857, hp := Block36352.hp434857, r := 258202, t := 5154, hrt := by decide, hc1 := Block36352.hc1434857, hpExp := Block36352.hpExp434857, ht := by decide },
  { original := ⟨36501, by norm_num⟩, p := 434881, hp := Block36352.hp434881, r := 150639, t := 57255, hrt := by decide, hc1 := Block36352.hc1434881, hpExp := Block36352.hpExp434881, ht := by decide },
  { original := ⟨36502, by norm_num⟩, p := 434909, hp := Block36352.hp434909, r := 42712, t := 270138, hrt := by decide, hc1 := Block36352.hc1434909, hpExp := Block36352.hpExp434909, ht := by decide },
  { original := ⟨36503, by norm_num⟩, p := 434909, hp := Block36352.hp434909, r := 85004, t := 282308, hrt := by decide, hc1 := Block36352.hc1434909, hpExp := Block36352.hpExp434909, ht := by decide },
  { original := ⟨36504, by norm_num⟩, p := 434909, hp := Block36352.hp434909, r := 297196, t := 317372, hrt := by decide, hc1 := Block36352.hc1434909, hpExp := Block36352.hpExp434909, ht := by decide },
  { original := ⟨36505, by norm_num⟩, p := 434923, hp := Block36352.hp434923, r := 67720, t := 386530, hrt := by decide, hc1 := Block36352.hc1434923, hpExp := Block36352.hpExp434923, ht := by decide },
  { original := ⟨36506, by norm_num⟩, p := 434923, hp := Block36352.hp434923, r := 287563, t := 234779, hrt := by decide, hc1 := Block36352.hc1434923, hpExp := Block36352.hpExp434923, ht := by decide },
  { original := ⟨36507, by norm_num⟩, p := 434923, hp := Block36352.hp434923, r := 394978, t := 248537, hrt := by decide, hc1 := Block36352.hc1434923, hpExp := Block36352.hpExp434923, ht := by decide },
  { original := ⟨36508, by norm_num⟩, p := 434927, hp := Block36352.hp434927, r := 154021, t := 395762, hrt := by decide, hc1 := Block36352.hc1434927, hpExp := Block36352.hpExp434927, ht := by decide },
  { original := ⟨36509, by norm_num⟩, p := 434933, hp := Block36352.hp434933, r := 90417, t := 220117, hrt := by decide, hc1 := Block36352.hc1434933, hpExp := Block36352.hpExp434933, ht := by decide },
  { original := ⟨36510, by norm_num⟩, p := 434933, hp := Block36352.hp434933, r := 174965, t := 234367, hrt := by decide, hc1 := Block36352.hc1434933, hpExp := Block36352.hpExp434933, ht := by decide },
  { original := ⟨36511, by norm_num⟩, p := 434933, hp := Block36352.hp434933, r := 414501, t := 415382, hrt := by decide, hc1 := Block36352.hc1434933, hpExp := Block36352.hpExp434933, ht := by decide },
  { original := ⟨36512, by norm_num⟩, p := 434939, hp := Block36352.hp434939, r := 15125, t := 190369, hrt := by decide, hc1 := Block36352.hc1434939, hpExp := Block36352.hpExp434939, ht := by decide },
  { original := ⟨36513, by norm_num⟩, p := 434939, hp := Block36352.hp434939, r := 54191, t := 313249, hrt := by decide, hc1 := Block36352.hc1434939, hpExp := Block36352.hpExp434939, ht := by decide },
  { original := ⟨36514, by norm_num⟩, p := 434939, hp := Block36352.hp434939, r := 70216, t := 366260, hrt := by decide, hc1 := Block36352.hc1434939, hpExp := Block36352.hpExp434939, ht := by decide },
  { original := ⟨36515, by norm_num⟩, p := 434947, hp := Block36352.hp434947, r := 54771, t := 405907, hrt := by decide, hc1 := Block36352.hc1434947, hpExp := Block36352.hpExp434947, ht := by decide },
  { original := ⟨36516, by norm_num⟩, p := 434977, hp := Block36352.hp434977, r := 31696, t := 166299, hrt := by decide, hc1 := Block36352.hc1434977, hpExp := Block36352.hpExp434977, ht := by decide },
  { original := ⟨36517, by norm_num⟩, p := 434977, hp := Block36352.hp434977, r := 233752, t := 75921, hrt := by decide, hc1 := Block36352.hc1434977, hpExp := Block36352.hpExp434977, ht := by decide },
  { original := ⟨36518, by norm_num⟩, p := 434977, hp := Block36352.hp434977, r := 328629, t := 192757, hrt := by decide, hc1 := Block36352.hc1434977, hpExp := Block36352.hpExp434977, ht := by decide },
  { original := ⟨36519, by norm_num⟩, p := 434981, hp := Block36352.hp434981, r := 113306, t := 97557, hrt := by decide, hc1 := Block36352.hc1434981, hpExp := Block36352.hpExp434981, ht := by decide },
  { original := ⟨36520, by norm_num⟩, p := 434989, hp := Block36352.hp434989, r := 232991, t := 11277, hrt := by decide, hc1 := Block36352.hc1434989, hpExp := Block36352.hpExp434989, ht := by decide },
  { original := ⟨36521, by norm_num⟩, p := 435041, hp := Block36352.hp435041, r := 261478, t := 105988, hrt := by decide, hc1 := Block36352.hc1435041, hpExp := Block36352.hpExp435041, ht := by decide },
  { original := ⟨36522, by norm_num⟩, p := 435041, hp := Block36352.hp435041, r := 379838, t := 271918, hrt := by decide, hc1 := Block36352.hc1435041, hpExp := Block36352.hpExp435041, ht := by decide },
  { original := ⟨36523, by norm_num⟩, p := 435041, hp := Block36352.hp435041, r := 384229, t := 57135, hrt := by decide, hc1 := Block36352.hc1435041, hpExp := Block36352.hpExp435041, ht := by decide },
  { original := ⟨36524, by norm_num⟩, p := 435059, hp := Block36352.hp435059, r := 151983, t := 85950, hrt := by decide, hc1 := Block36352.hc1435059, hpExp := Block36352.hpExp435059, ht := by decide },
  { original := ⟨36525, by norm_num⟩, p := 435103, hp := Block36352.hp435103, r := 301743, t := 259617, hrt := by decide, hc1 := Block36352.hc1435103, hpExp := Block36352.hpExp435103, ht := by decide },
  { original := ⟨36526, by norm_num⟩, p := 435107, hp := Block36352.hp435107, r := 238317, t := 396229, hrt := by decide, hc1 := Block36352.hc1435107, hpExp := Block36352.hpExp435107, ht := by decide },
  { original := ⟨36527, by norm_num⟩, p := 435139, hp := Block36352.hp435139, r := 30620, t := 366445, hrt := by decide, hc1 := Block36352.hc1435139, hpExp := Block36352.hpExp435139, ht := by decide },
  { original := ⟨36528, by norm_num⟩, p := 435143, hp := Block36352.hp435143, r := 119686, t := 8324, hrt := by decide, hc1 := Block36352.hc1435143, hpExp := Block36352.hpExp435143, ht := by decide },
  { original := ⟨36529, by norm_num⟩, p := 435151, hp := Block36352.hp435151, r := 262567, t := 366249, hrt := by decide, hc1 := Block36352.hc1435151, hpExp := Block36352.hpExp435151, ht := by decide },
  { original := ⟨36530, by norm_num⟩, p := 435179, hp := Block36352.hp435179, r := 77584, t := 290826, hrt := by decide, hc1 := Block36352.hc1435179, hpExp := Block36352.hpExp435179, ht := by decide },
  { original := ⟨36531, by norm_num⟩, p := 435181, hp := Block36352.hp435181, r := 235872, t := 261739, hrt := by decide, hc1 := Block36352.hc1435181, hpExp := Block36352.hpExp435181, ht := by decide },
  { original := ⟨36532, by norm_num⟩, p := 435181, hp := Block36352.hp435181, r := 387233, t := 159495, hrt := by decide, hc1 := Block36352.hc1435181, hpExp := Block36352.hpExp435181, ht := by decide },
  { original := ⟨36533, by norm_num⟩, p := 435181, hp := Block36352.hp435181, r := 394023, t := 13947, hrt := by decide, hc1 := Block36352.hc1435181, hpExp := Block36352.hpExp435181, ht := by decide },
  { original := ⟨36534, by norm_num⟩, p := 435187, hp := Block36352.hp435187, r := 145651, t := 142029, hrt := by decide, hc1 := Block36352.hc1435187, hpExp := Block36352.hpExp435187, ht := by decide },
  { original := ⟨36535, by norm_num⟩, p := 435187, hp := Block36352.hp435187, r := 383020, t := 74911, hrt := by decide, hc1 := Block36352.hc1435187, hpExp := Block36352.hpExp435187, ht := by decide },
  { original := ⟨36536, by norm_num⟩, p := 435187, hp := Block36352.hp435187, r := 386642, t := 218247, hrt := by decide, hc1 := Block36352.hc1435187, hpExp := Block36352.hpExp435187, ht := by decide },
  { original := ⟨36537, by norm_num⟩, p := 435191, hp := Block36352.hp435191, r := 256963, t := 260110, hrt := by decide, hc1 := Block36352.hc1435191, hpExp := Block36352.hpExp435191, ht := by decide },
  { original := ⟨36538, by norm_num⟩, p := 435221, hp := Block36352.hp435221, r := 390455, t := 146513, hrt := by decide, hc1 := Block36352.hc1435221, hpExp := Block36352.hpExp435221, ht := by decide },
  { original := ⟨36539, by norm_num⟩, p := 435247, hp := Block36352.hp435247, r := 199466, t := 371573, hrt := by decide, hc1 := Block36352.hc1435247, hpExp := Block36352.hpExp435247, ht := by decide },
  { original := ⟨36540, by norm_num⟩, p := 435247, hp := Block36352.hp435247, r := 274442, t := 193819, hrt := by decide, hc1 := Block36352.hc1435247, hpExp := Block36352.hpExp435247, ht := by decide },
  { original := ⟨36541, by norm_num⟩, p := 435247, hp := Block36352.hp435247, r := 397793, t := 305102, hrt := by decide, hc1 := Block36352.hc1435247, hpExp := Block36352.hpExp435247, ht := by decide },
  { original := ⟨36542, by norm_num⟩, p := 435257, hp := Block36352.hp435257, r := 277163, t := 78341, hrt := by decide, hc1 := Block36352.hc1435257, hpExp := Block36352.hpExp435257, ht := by decide },
  { original := ⟨36543, by norm_num⟩, p := 435277, hp := Block36352.hp435277, r := 99021, t := 368755, hrt := by decide, hc1 := Block36352.hc1435277, hpExp := Block36352.hpExp435277, ht := by decide },
  { original := ⟨36544, by norm_num⟩, p := 435283, hp := Block36352.hp435283, r := 233279, t := 249975, hrt := by decide, hc1 := Block36352.hc1435283, hpExp := Block36352.hpExp435283, ht := by decide },
  { original := ⟨36545, by norm_num⟩, p := 435287, hp := Block36352.hp435287, r := 30120, t := 293850, hrt := by decide, hc1 := Block36352.hc1435287, hpExp := Block36352.hpExp435287, ht := by decide },
  { original := ⟨36546, by norm_num⟩, p := 435287, hp := Block36352.hp435287, r := 30494, t := 152380, hrt := by decide, hc1 := Block36352.hc1435287, hpExp := Block36352.hpExp435287, ht := by decide },
  { original := ⟨36547, by norm_num⟩, p := 435287, hp := Block36352.hp435287, r := 182567, t := 424344, hrt := by decide, hc1 := Block36352.hc1435287, hpExp := Block36352.hpExp435287, ht := by decide },
  { original := ⟨36548, by norm_num⟩, p := 435307, hp := Block36352.hp435307, r := 70225, t := 187781, hrt := by decide, hc1 := Block36352.hc1435307, hpExp := Block36352.hpExp435307, ht := by decide },
  { original := ⟨36549, by norm_num⟩, p := 435317, hp := Block36352.hp435317, r := 111598, t := 195431, hrt := by decide, hc1 := Block36352.hc1435317, hpExp := Block36352.hpExp435317, ht := by decide },
  { original := ⟨36550, by norm_num⟩, p := 435349, hp := Block36352.hp435349, r := 430329, t := 71951, hrt := by decide, hc1 := Block36352.hc1435349, hpExp := Block36352.hpExp435349, ht := by decide },
  { original := ⟨36551, by norm_num⟩, p := 435359, hp := Block36352.hp435359, r := 432934, t := 372754, hrt := by decide, hc1 := Block36352.hc1435359, hpExp := Block36352.hpExp435359, ht := by decide },
  { original := ⟨36552, by norm_num⟩, p := 435401, hp := Block36352.hp435401, r := 397956, t := 49470, hrt := by decide, hc1 := Block36352.hc1435401, hpExp := Block36352.hpExp435401, ht := by decide },
  { original := ⟨36553, by norm_num⟩, p := 435419, hp := Block36352.hp435419, r := 123747, t := 59071, hrt := by decide, hc1 := Block36352.hc1435419, hpExp := Block36352.hpExp435419, ht := by decide },
  { original := ⟨36554, by norm_num⟩, p := 435427, hp := Block36352.hp435427, r := 3199, t := 255367, hrt := by decide, hc1 := Block36352.hc1435427, hpExp := Block36352.hpExp435427, ht := by decide },
  { original := ⟨36555, by norm_num⟩, p := 435427, hp := Block36352.hp435427, r := 125930, t := 48325, hrt := by decide, hc1 := Block36352.hc1435427, hpExp := Block36352.hpExp435427, ht := by decide },
  { original := ⟨36556, by norm_num⟩, p := 435427, hp := Block36352.hp435427, r := 126817, t := 131735, hrt := by decide, hc1 := Block36352.hc1435427, hpExp := Block36352.hpExp435427, ht := by decide },
  { original := ⟨36557, by norm_num⟩, p := 435439, hp := Block36352.hp435439, r := 203410, t := 392166, hrt := by decide, hc1 := Block36352.hc1435439, hpExp := Block36352.hpExp435439, ht := by decide },
  { original := ⟨36558, by norm_num⟩, p := 435481, hp := Block36352.hp435481, r := 44421, t := 11925, hrt := by decide, hc1 := Block36352.hc1435481, hpExp := Block36352.hpExp435481, ht := by decide },
  { original := ⟨36559, by norm_num⟩, p := 435503, hp := Block36352.hp435503, r := 324305, t := 220465, hrt := by decide, hc1 := Block36352.hc1435503, hpExp := Block36352.hpExp435503, ht := by decide },
  { original := ⟨36560, by norm_num⟩, p := 435529, hp := Block36352.hp435529, r := 13407, t := 397710, hrt := by decide, hc1 := Block36352.hc1435529, hpExp := Block36352.hpExp435529, ht := by decide },
  { original := ⟨36561, by norm_num⟩, p := 435529, hp := Block36352.hp435529, r := 353691, t := 420910, hrt := by decide, hc1 := Block36352.hc1435529, hpExp := Block36352.hpExp435529, ht := by decide },
  { original := ⟨36562, by norm_num⟩, p := 435529, hp := Block36352.hp435529, r := 410393, t := 52438, hrt := by decide, hc1 := Block36352.hc1435529, hpExp := Block36352.hpExp435529, ht := by decide },
  { original := ⟨36563, by norm_num⟩, p := 435541, hp := Block36352.hp435541, r := 228477, t := 395319, hrt := by decide, hc1 := Block36352.hc1435541, hpExp := Block36352.hpExp435541, ht := by decide },
  { original := ⟨36564, by norm_num⟩, p := 435553, hp := Block36352.hp435553, r := 432775, t := 339452, hrt := by decide, hc1 := Block36352.hc1435553, hpExp := Block36352.hpExp435553, ht := by decide },
  { original := ⟨36565, by norm_num⟩, p := 435559, hp := Block36352.hp435559, r := 367360, t := 107267, hrt := by decide, hc1 := Block36352.hc1435559, hpExp := Block36352.hpExp435559, ht := by decide },
  { original := ⟨36566, by norm_num⟩, p := 435569, hp := Block36352.hp435569, r := 276392, t := 227396, hrt := by decide, hc1 := Block36352.hc1435569, hpExp := Block36352.hpExp435569, ht := by decide },
  { original := ⟨36567, by norm_num⟩, p := 435571, hp := Block36352.hp435571, r := 392183, t := 177263, hrt := by decide, hc1 := Block36352.hc1435571, hpExp := Block36352.hpExp435571, ht := by decide },
  { original := ⟨36568, by norm_num⟩, p := 435577, hp := Block36352.hp435577, r := 395303, t := 212046, hrt := by decide, hc1 := Block36352.hc1435577, hpExp := Block36352.hpExp435577, ht := by decide },
  { original := ⟨36569, by norm_num⟩, p := 435583, hp := Block36352.hp435583, r := 250106, t := 316188, hrt := by decide, hc1 := Block36352.hc1435583, hpExp := Block36352.hpExp435583, ht := by decide },
  { original := ⟨36570, by norm_num⟩, p := 435583, hp := Block36352.hp435583, r := 297754, t := 149556, hrt := by decide, hc1 := Block36352.hc1435583, hpExp := Block36352.hpExp435583, ht := by decide },
  { original := ⟨36571, by norm_num⟩, p := 435583, hp := Block36352.hp435583, r := 345714, t := 405422, hrt := by decide, hc1 := Block36352.hc1435583, hpExp := Block36352.hpExp435583, ht := by decide },
  { original := ⟨36572, by norm_num⟩, p := 435593, hp := Block36352.hp435593, r := 186065, t := 265146, hrt := by decide, hc1 := Block36352.hc1435593, hpExp := Block36352.hpExp435593, ht := by decide },
  { original := ⟨36573, by norm_num⟩, p := 435593, hp := Block36352.hp435593, r := 379477, t := 46581, hrt := by decide, hc1 := Block36352.hc1435593, hpExp := Block36352.hpExp435593, ht := by decide },
  { original := ⟨36574, by norm_num⟩, p := 435593, hp := Block36352.hp435593, r := 390765, t := 123866, hrt := by decide, hc1 := Block36352.hc1435593, hpExp := Block36352.hpExp435593, ht := by decide },
  { original := ⟨36575, by norm_num⟩, p := 435619, hp := Block36352.hp435619, r := 199518, t := 116380, hrt := by decide, hc1 := Block36352.hc1435619, hpExp := Block36352.hpExp435619, ht := by decide },
  { original := ⟨36576, by norm_num⟩, p := 435623, hp := Block36352.hp435623, r := 30613, t := 92934, hrt := by decide, hc1 := Block36352.hc1435623, hpExp := Block36352.hpExp435623, ht := by decide },
  { original := ⟨36577, by norm_num⟩, p := 435623, hp := Block36352.hp435623, r := 45101, t := 126503, hrt := by decide, hc1 := Block36352.hc1435623, hpExp := Block36352.hpExp435623, ht := by decide },
  { original := ⟨36578, by norm_num⟩, p := 435623, hp := Block36352.hp435623, r := 180706, t := 216186, hrt := by decide, hc1 := Block36352.hc1435623, hpExp := Block36352.hpExp435623, ht := by decide },
  { original := ⟨36579, by norm_num⟩, p := 435641, hp := Block36352.hp435641, r := 98980, t := 323698, hrt := by decide, hc1 := Block36352.hc1435641, hpExp := Block36352.hpExp435641, ht := by decide },
  { original := ⟨36580, by norm_num⟩, p := 435647, hp := Block36352.hp435647, r := 279205, t := 408594, hrt := by decide, hc1 := Block36352.hc1435647, hpExp := Block36352.hpExp435647, ht := by decide },
  { original := ⟨36581, by norm_num⟩, p := 435649, hp := Block36352.hp435649, r := 356804, t := 422601, hrt := by decide, hc1 := Block36352.hc1435649, hpExp := Block36352.hpExp435649, ht := by decide },
  { original := ⟨36582, by norm_num⟩, p := 435679, hp := Block36352.hp435679, r := 242641, t := 24924, hrt := by decide, hc1 := Block36352.hc1435679, hpExp := Block36352.hpExp435679, ht := by decide },
  { original := ⟨36583, by norm_num⟩, p := 435679, hp := Block36352.hp435679, r := 409229, t := 112445, hrt := by decide, hc1 := Block36352.hc1435679, hpExp := Block36352.hpExp435679, ht := by decide },
  { original := ⟨36584, by norm_num⟩, p := 435679, hp := Block36352.hp435679, r := 419295, t := 298310, hrt := by decide, hc1 := Block36352.hc1435679, hpExp := Block36352.hpExp435679, ht := by decide },
  { original := ⟨36585, by norm_num⟩, p := 435709, hp := Block36352.hp435709, r := 159744, t := 87929, hrt := by decide, hc1 := Block36352.hc1435709, hpExp := Block36352.hpExp435709, ht := by decide },
  { original := ⟨36586, by norm_num⟩, p := 435733, hp := Block36352.hp435733, r := 103743, t := 3834, hrt := by decide, hc1 := Block36352.hc1435733, hpExp := Block36352.hpExp435733, ht := by decide },
  { original := ⟨36587, by norm_num⟩, p := 435733, hp := Block36352.hp435733, r := 353896, t := 416810, hrt := by decide, hc1 := Block36352.hc1435733, hpExp := Block36352.hpExp435733, ht := by decide },
  { original := ⟨36588, by norm_num⟩, p := 435733, hp := Block36352.hp435733, r := 412368, t := 15089, hrt := by decide, hc1 := Block36352.hc1435733, hpExp := Block36352.hpExp435733, ht := by decide },
  { original := ⟨36589, by norm_num⟩, p := 435769, hp := Block36352.hp435769, r := 224168, t := 146237, hrt := by decide, hc1 := Block36352.hc1435769, hpExp := Block36352.hpExp435769, ht := by decide },
  { original := ⟨36590, by norm_num⟩, p := 435769, hp := Block36352.hp435769, r := 311901, t := 364065, hrt := by decide, hc1 := Block36352.hc1435769, hpExp := Block36352.hpExp435769, ht := by decide },
  { original := ⟨36591, by norm_num⟩, p := 435769, hp := Block36352.hp435769, r := 366354, t := 361236, hrt := by decide, hc1 := Block36352.hc1435769, hpExp := Block36352.hpExp435769, ht := by decide },
  { original := ⟨36592, by norm_num⟩, p := 435779, hp := Block36352.hp435779, r := 55192, t := 321943, hrt := by decide, hc1 := Block36352.hc1435779, hpExp := Block36352.hpExp435779, ht := by decide },
  { original := ⟨36593, by norm_num⟩, p := 435839, hp := Block36352.hp435839, r := 267240, t := 182108, hrt := by decide, hc1 := Block36352.hc1435839, hpExp := Block36352.hpExp435839, ht := by decide },
  { original := ⟨36594, by norm_num⟩, p := 435859, hp := Block36352.hp435859, r := 328373, t := 295396, hrt := by decide, hc1 := Block36352.hc1435859, hpExp := Block36352.hpExp435859, ht := by decide },
  { original := ⟨36595, by norm_num⟩, p := 435881, hp := Block36352.hp435881, r := 104464, t := 76665, hrt := by decide, hc1 := Block36352.hc1435881, hpExp := Block36352.hpExp435881, ht := by decide },
  { original := ⟨36596, by norm_num⟩, p := 435889, hp := Block36352.hp435889, r := 53966, t := 199392, hrt := by decide, hc1 := Block36352.hc1435889, hpExp := Block36352.hpExp435889, ht := by decide },
  { original := ⟨36597, by norm_num⟩, p := 435893, hp := Block36352.hp435893, r := 373486, t := 179116, hrt := by decide, hc1 := Block36352.hc1435893, hpExp := Block36352.hpExp435893, ht := by decide },
  { original := ⟨36598, by norm_num⟩, p := 435913, hp := Block36352.hp435913, r := 201787, t := 129353, hrt := by decide, hc1 := Block36352.hc1435913, hpExp := Block36352.hpExp435913, ht := by decide },
  { original := ⟨36599, by norm_num⟩, p := 435913, hp := Block36352.hp435913, r := 381089, t := 15056, hrt := by decide, hc1 := Block36352.hc1435913, hpExp := Block36352.hpExp435913, ht := by decide },
  { original := ⟨36600, by norm_num⟩, p := 435913, hp := Block36352.hp435913, r := 434933, t := 291504, hrt := by decide, hc1 := Block36352.hc1435913, hpExp := Block36352.hpExp435913, ht := by decide },
  { original := ⟨36601, by norm_num⟩, p := 435923, hp := Block36352.hp435923, r := 155130, t := 168531, hrt := by decide, hc1 := Block36352.hc1435923, hpExp := Block36352.hpExp435923, ht := by decide },
  { original := ⟨36602, by norm_num⟩, p := 435947, hp := Block36352.hp435947, r := 73414, t := 213781, hrt := by decide, hc1 := Block36352.hc1435947, hpExp := Block36352.hpExp435947, ht := by decide },
  { original := ⟨36603, by norm_num⟩, p := 435947, hp := Block36352.hp435947, r := 239771, t := 131394, hrt := by decide, hc1 := Block36352.hc1435947, hpExp := Block36352.hpExp435947, ht := by decide },
  { original := ⟨36604, by norm_num⟩, p := 435947, hp := Block36352.hp435947, r := 361619, t := 90772, hrt := by decide, hc1 := Block36352.hc1435947, hpExp := Block36352.hpExp435947, ht := by decide },
  { original := ⟨36605, by norm_num⟩, p := 435949, hp := Block36352.hp435949, r := 430059, t := 268395, hrt := by decide, hc1 := Block36352.hc1435949, hpExp := Block36352.hpExp435949, ht := by decide },
  { original := ⟨36606, by norm_num⟩, p := 435973, hp := Block36352.hp435973, r := 190905, t := 100983, hrt := by decide, hc1 := Block36352.hc1435973, hpExp := Block36352.hpExp435973, ht := by decide },
  { original := ⟨36607, by norm_num⟩, p := 436013, hp := Block36352.hp436013, r := 106290, t := 68820, hrt := by decide, hc1 := Block36352.hc1436013, hpExp := Block36352.hpExp436013, ht := by decide },
  { original := ⟨36608, by norm_num⟩, p := 436013, hp := Block36352.hp436013, r := 358767, t := 233507, hrt := by decide, hc1 := Block36352.hc1436013, hpExp := Block36352.hpExp436013, ht := by decide },
  { original := ⟨36609, by norm_num⟩, p := 436013, hp := Block36352.hp436013, r := 378660, t := 133686, hrt := by decide, hc1 := Block36352.hc1436013, hpExp := Block36352.hpExp436013, ht := by decide },
  { original := ⟨36610, by norm_num⟩, p := 436061, hp := Block36352.hp436061, r := 232767, t := 131232, hrt := by decide, hc1 := Block36352.hc1436061, hpExp := Block36352.hpExp436061, ht := by decide },
  { original := ⟨36611, by norm_num⟩, p := 436081, hp := Block36352.hp436081, r := 238408, t := 150467, hrt := by decide, hc1 := Block36352.hc1436081, hpExp := Block36352.hpExp436081, ht := by decide },
  { original := ⟨36612, by norm_num⟩, p := 436081, hp := Block36352.hp436081, r := 269935, t := 96227, hrt := by decide, hc1 := Block36352.hc1436081, hpExp := Block36352.hpExp436081, ht := by decide },
  { original := ⟨36613, by norm_num⟩, p := 436081, hp := Block36352.hp436081, r := 324806, t := 189387, hrt := by decide, hc1 := Block36352.hc1436081, hpExp := Block36352.hpExp436081, ht := by decide },
  { original := ⟨36614, by norm_num⟩, p := 436087, hp := Block36352.hp436087, r := 146582, t := 248151, hrt := by decide, hc1 := Block36352.hc1436087, hpExp := Block36352.hpExp436087, ht := by decide },
  { original := ⟨36615, by norm_num⟩, p := 436097, hp := Block36352.hp436097, r := 250952, t := 104400, hrt := by decide, hc1 := Block36352.hc1436097, hpExp := Block36352.hpExp436097, ht := by decide },
  { original := ⟨36616, by norm_num⟩, p := 436097, hp := Block36352.hp436097, r := 280207, t := 343151, hrt := by decide, hc1 := Block36352.hc1436097, hpExp := Block36352.hpExp436097, ht := by decide },
  { original := ⟨36617, by norm_num⟩, p := 436097, hp := Block36352.hp436097, r := 312000, t := 424643, hrt := by decide, hc1 := Block36352.hc1436097, hpExp := Block36352.hpExp436097, ht := by decide },
  { original := ⟨36618, by norm_num⟩, p := 436127, hp := Block36352.hp436127, r := 327757, t := 66630, hrt := by decide, hc1 := Block36352.hc1436127, hpExp := Block36352.hpExp436127, ht := by decide },
  { original := ⟨36619, by norm_num⟩, p := 436147, hp := Block36352.hp436147, r := 284852, t := 435542, hrt := by decide, hc1 := Block36352.hc1436147, hpExp := Block36352.hpExp436147, ht := by decide },
  { original := ⟨36620, by norm_num⟩, p := 436151, hp := Block36352.hp436151, r := 57588, t := 375, hrt := by decide, hc1 := Block36352.hc1436151, hpExp := Block36352.hpExp436151, ht := by decide },
  { original := ⟨36621, by norm_num⟩, p := 436279, hp := Block36352.hp436279, r := 182944, t := 252439, hrt := by decide, hc1 := Block36352.hc1436279, hpExp := Block36352.hpExp436279, ht := by decide },
  { original := ⟨36622, by norm_num⟩, p := 436279, hp := Block36352.hp436279, r := 257453, t := 257383, hrt := by decide, hc1 := Block36352.hc1436279, hpExp := Block36352.hpExp436279, ht := by decide },
  { original := ⟨36623, by norm_num⟩, p := 436279, hp := Block36352.hp436279, r := 283352, t := 362736, hrt := by decide, hc1 := Block36352.hc1436279, hpExp := Block36352.hpExp436279, ht := by decide },
  { original := ⟨36624, by norm_num⟩, p := 436283, hp := Block36352.hp436283, r := 118212, t := 167389, hrt := by decide, hc1 := Block36352.hc1436283, hpExp := Block36352.hpExp436283, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime36352 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert36352 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert36352_original : CertSeq 36352 cert36352 := by intro i; fin_cases i <;> rfl

theorem cert36352_rawRoot (i : Fin 256) : rawEval (cert36352 i).p (cert36352 i).r = 0 := by
  exact cert_rawRoot (cert36352 i)

@[simp] theorem prime36352_absNorm (i : Fin 256) :
    (prime36352 i).asIdeal.absNorm = (cert36352 i).p := by
  simp [prime36352]

@[simp] theorem prime36352_inertiaDeg (i : Fin 256) :
    (prime36352 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime36352]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert36352_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert36352_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime36352_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime36352_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
