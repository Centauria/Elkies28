import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block70144
theorem hp886427 : Nat.Prime 886427 := by norm_num
theorem hc1886427 : (K28Cubic.c1 : ZMod 886427) ≠ 0 := by decide
theorem hpExp886427 : ¬ 886427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886463 : Nat.Prime 886463 := by norm_num
theorem hc1886463 : (K28Cubic.c1 : ZMod 886463) ≠ 0 := by decide
theorem hpExp886463 : ¬ 886463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886469 : Nat.Prime 886469 := by norm_num
theorem hc1886469 : (K28Cubic.c1 : ZMod 886469) ≠ 0 := by decide
theorem hpExp886469 : ¬ 886469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886471 : Nat.Prime 886471 := by norm_num
theorem hc1886471 : (K28Cubic.c1 : ZMod 886471) ≠ 0 := by decide
theorem hpExp886471 : ¬ 886471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886493 : Nat.Prime 886493 := by norm_num
theorem hc1886493 : (K28Cubic.c1 : ZMod 886493) ≠ 0 := by decide
theorem hpExp886493 : ¬ 886493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886511 : Nat.Prime 886511 := by norm_num
theorem hc1886511 : (K28Cubic.c1 : ZMod 886511) ≠ 0 := by decide
theorem hpExp886511 : ¬ 886511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886517 : Nat.Prime 886517 := by norm_num
theorem hc1886517 : (K28Cubic.c1 : ZMod 886517) ≠ 0 := by decide
theorem hpExp886517 : ¬ 886517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886537 : Nat.Prime 886537 := by norm_num
theorem hc1886537 : (K28Cubic.c1 : ZMod 886537) ≠ 0 := by decide
theorem hpExp886537 : ¬ 886537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886541 : Nat.Prime 886541 := by norm_num
theorem hc1886541 : (K28Cubic.c1 : ZMod 886541) ≠ 0 := by decide
theorem hpExp886541 : ¬ 886541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886547 : Nat.Prime 886547 := by norm_num
theorem hc1886547 : (K28Cubic.c1 : ZMod 886547) ≠ 0 := by decide
theorem hpExp886547 : ¬ 886547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886549 : Nat.Prime 886549 := by norm_num
theorem hc1886549 : (K28Cubic.c1 : ZMod 886549) ≠ 0 := by decide
theorem hpExp886549 : ¬ 886549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886583 : Nat.Prime 886583 := by norm_num
theorem hc1886583 : (K28Cubic.c1 : ZMod 886583) ≠ 0 := by decide
theorem hpExp886583 : ¬ 886583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886609 : Nat.Prime 886609 := by norm_num
theorem hc1886609 : (K28Cubic.c1 : ZMod 886609) ≠ 0 := by decide
theorem hpExp886609 : ¬ 886609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886619 : Nat.Prime 886619 := by norm_num
theorem hc1886619 : (K28Cubic.c1 : ZMod 886619) ≠ 0 := by decide
theorem hpExp886619 : ¬ 886619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886667 : Nat.Prime 886667 := by norm_num
theorem hc1886667 : (K28Cubic.c1 : ZMod 886667) ≠ 0 := by decide
theorem hpExp886667 : ¬ 886667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886759 : Nat.Prime 886759 := by norm_num
theorem hc1886759 : (K28Cubic.c1 : ZMod 886759) ≠ 0 := by decide
theorem hpExp886759 : ¬ 886759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886777 : Nat.Prime 886777 := by norm_num
theorem hc1886777 : (K28Cubic.c1 : ZMod 886777) ≠ 0 := by decide
theorem hpExp886777 : ¬ 886777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886793 : Nat.Prime 886793 := by norm_num
theorem hc1886793 : (K28Cubic.c1 : ZMod 886793) ≠ 0 := by decide
theorem hpExp886793 : ¬ 886793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886807 : Nat.Prime 886807 := by norm_num
theorem hc1886807 : (K28Cubic.c1 : ZMod 886807) ≠ 0 := by decide
theorem hpExp886807 : ¬ 886807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886867 : Nat.Prime 886867 := by norm_num
theorem hc1886867 : (K28Cubic.c1 : ZMod 886867) ≠ 0 := by decide
theorem hpExp886867 : ¬ 886867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886909 : Nat.Prime 886909 := by norm_num
theorem hc1886909 : (K28Cubic.c1 : ZMod 886909) ≠ 0 := by decide
theorem hpExp886909 : ¬ 886909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886913 : Nat.Prime 886913 := by norm_num
theorem hc1886913 : (K28Cubic.c1 : ZMod 886913) ≠ 0 := by decide
theorem hpExp886913 : ¬ 886913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886973 : Nat.Prime 886973 := by norm_num
theorem hc1886973 : (K28Cubic.c1 : ZMod 886973) ≠ 0 := by decide
theorem hpExp886973 : ¬ 886973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886979 : Nat.Prime 886979 := by norm_num
theorem hc1886979 : (K28Cubic.c1 : ZMod 886979) ≠ 0 := by decide
theorem hpExp886979 : ¬ 886979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886981 : Nat.Prime 886981 := by norm_num
theorem hc1886981 : (K28Cubic.c1 : ZMod 886981) ≠ 0 := by decide
theorem hpExp886981 : ¬ 886981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886987 : Nat.Prime 886987 := by norm_num
theorem hc1886987 : (K28Cubic.c1 : ZMod 886987) ≠ 0 := by decide
theorem hpExp886987 : ¬ 886987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886993 : Nat.Prime 886993 := by norm_num
theorem hc1886993 : (K28Cubic.c1 : ZMod 886993) ≠ 0 := by decide
theorem hpExp886993 : ¬ 886993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp886999 : Nat.Prime 886999 := by norm_num
theorem hc1886999 : (K28Cubic.c1 : ZMod 886999) ≠ 0 := by decide
theorem hpExp886999 : ¬ 886999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 886999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887017 : Nat.Prime 887017 := by norm_num
theorem hc1887017 : (K28Cubic.c1 : ZMod 887017) ≠ 0 := by decide
theorem hpExp887017 : ¬ 887017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887057 : Nat.Prime 887057 := by norm_num
theorem hc1887057 : (K28Cubic.c1 : ZMod 887057) ≠ 0 := by decide
theorem hpExp887057 : ¬ 887057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887059 : Nat.Prime 887059 := by norm_num
theorem hc1887059 : (K28Cubic.c1 : ZMod 887059) ≠ 0 := by decide
theorem hpExp887059 : ¬ 887059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887069 : Nat.Prime 887069 := by norm_num
theorem hc1887069 : (K28Cubic.c1 : ZMod 887069) ≠ 0 := by decide
theorem hpExp887069 : ¬ 887069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887093 : Nat.Prime 887093 := by norm_num
theorem hc1887093 : (K28Cubic.c1 : ZMod 887093) ≠ 0 := by decide
theorem hpExp887093 : ¬ 887093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887101 : Nat.Prime 887101 := by norm_num
theorem hc1887101 : (K28Cubic.c1 : ZMod 887101) ≠ 0 := by decide
theorem hpExp887101 : ¬ 887101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887113 : Nat.Prime 887113 := by norm_num
theorem hc1887113 : (K28Cubic.c1 : ZMod 887113) ≠ 0 := by decide
theorem hpExp887113 : ¬ 887113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887143 : Nat.Prime 887143 := by norm_num
theorem hc1887143 : (K28Cubic.c1 : ZMod 887143) ≠ 0 := by decide
theorem hpExp887143 : ¬ 887143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887153 : Nat.Prime 887153 := by norm_num
theorem hc1887153 : (K28Cubic.c1 : ZMod 887153) ≠ 0 := by decide
theorem hpExp887153 : ¬ 887153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887177 : Nat.Prime 887177 := by norm_num
theorem hc1887177 : (K28Cubic.c1 : ZMod 887177) ≠ 0 := by decide
theorem hpExp887177 : ¬ 887177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887191 : Nat.Prime 887191 := by norm_num
theorem hc1887191 : (K28Cubic.c1 : ZMod 887191) ≠ 0 := by decide
theorem hpExp887191 : ¬ 887191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887203 : Nat.Prime 887203 := by norm_num
theorem hc1887203 : (K28Cubic.c1 : ZMod 887203) ≠ 0 := by decide
theorem hpExp887203 : ¬ 887203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887233 : Nat.Prime 887233 := by norm_num
theorem hc1887233 : (K28Cubic.c1 : ZMod 887233) ≠ 0 := by decide
theorem hpExp887233 : ¬ 887233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887261 : Nat.Prime 887261 := by norm_num
theorem hc1887261 : (K28Cubic.c1 : ZMod 887261) ≠ 0 := by decide
theorem hpExp887261 : ¬ 887261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887267 : Nat.Prime 887267 := by norm_num
theorem hc1887267 : (K28Cubic.c1 : ZMod 887267) ≠ 0 := by decide
theorem hpExp887267 : ¬ 887267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887269 : Nat.Prime 887269 := by norm_num
theorem hc1887269 : (K28Cubic.c1 : ZMod 887269) ≠ 0 := by decide
theorem hpExp887269 : ¬ 887269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887323 : Nat.Prime 887323 := by norm_num
theorem hc1887323 : (K28Cubic.c1 : ZMod 887323) ≠ 0 := by decide
theorem hpExp887323 : ¬ 887323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887377 : Nat.Prime 887377 := by norm_num
theorem hc1887377 : (K28Cubic.c1 : ZMod 887377) ≠ 0 := by decide
theorem hpExp887377 : ¬ 887377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887387 : Nat.Prime 887387 := by norm_num
theorem hc1887387 : (K28Cubic.c1 : ZMod 887387) ≠ 0 := by decide
theorem hpExp887387 : ¬ 887387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887401 : Nat.Prime 887401 := by norm_num
theorem hc1887401 : (K28Cubic.c1 : ZMod 887401) ≠ 0 := by decide
theorem hpExp887401 : ¬ 887401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887423 : Nat.Prime 887423 := by norm_num
theorem hc1887423 : (K28Cubic.c1 : ZMod 887423) ≠ 0 := by decide
theorem hpExp887423 : ¬ 887423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887449 : Nat.Prime 887449 := by norm_num
theorem hc1887449 : (K28Cubic.c1 : ZMod 887449) ≠ 0 := by decide
theorem hpExp887449 : ¬ 887449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887459 : Nat.Prime 887459 := by norm_num
theorem hc1887459 : (K28Cubic.c1 : ZMod 887459) ≠ 0 := by decide
theorem hpExp887459 : ¬ 887459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887479 : Nat.Prime 887479 := by norm_num
theorem hc1887479 : (K28Cubic.c1 : ZMod 887479) ≠ 0 := by decide
theorem hpExp887479 : ¬ 887479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887483 : Nat.Prime 887483 := by norm_num
theorem hc1887483 : (K28Cubic.c1 : ZMod 887483) ≠ 0 := by decide
theorem hpExp887483 : ¬ 887483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887503 : Nat.Prime 887503 := by norm_num
theorem hc1887503 : (K28Cubic.c1 : ZMod 887503) ≠ 0 := by decide
theorem hpExp887503 : ¬ 887503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887533 : Nat.Prime 887533 := by norm_num
theorem hc1887533 : (K28Cubic.c1 : ZMod 887533) ≠ 0 := by decide
theorem hpExp887533 : ¬ 887533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887543 : Nat.Prime 887543 := by norm_num
theorem hc1887543 : (K28Cubic.c1 : ZMod 887543) ≠ 0 := by decide
theorem hpExp887543 : ¬ 887543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887567 : Nat.Prime 887567 := by norm_num
theorem hc1887567 : (K28Cubic.c1 : ZMod 887567) ≠ 0 := by decide
theorem hpExp887567 : ¬ 887567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887569 : Nat.Prime 887569 := by norm_num
theorem hc1887569 : (K28Cubic.c1 : ZMod 887569) ≠ 0 := by decide
theorem hpExp887569 : ¬ 887569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887573 : Nat.Prime 887573 := by norm_num
theorem hc1887573 : (K28Cubic.c1 : ZMod 887573) ≠ 0 := by decide
theorem hpExp887573 : ¬ 887573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887617 : Nat.Prime 887617 := by norm_num
theorem hc1887617 : (K28Cubic.c1 : ZMod 887617) ≠ 0 := by decide
theorem hpExp887617 : ¬ 887617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887629 : Nat.Prime 887629 := by norm_num
theorem hc1887629 : (K28Cubic.c1 : ZMod 887629) ≠ 0 := by decide
theorem hpExp887629 : ¬ 887629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887633 : Nat.Prime 887633 := by norm_num
theorem hc1887633 : (K28Cubic.c1 : ZMod 887633) ≠ 0 := by decide
theorem hpExp887633 : ¬ 887633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887641 : Nat.Prime 887641 := by norm_num
theorem hc1887641 : (K28Cubic.c1 : ZMod 887641) ≠ 0 := by decide
theorem hpExp887641 : ¬ 887641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887657 : Nat.Prime 887657 := by norm_num
theorem hc1887657 : (K28Cubic.c1 : ZMod 887657) ≠ 0 := by decide
theorem hpExp887657 : ¬ 887657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887659 : Nat.Prime 887659 := by norm_num
theorem hc1887659 : (K28Cubic.c1 : ZMod 887659) ≠ 0 := by decide
theorem hpExp887659 : ¬ 887659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887671 : Nat.Prime 887671 := by norm_num
theorem hc1887671 : (K28Cubic.c1 : ZMod 887671) ≠ 0 := by decide
theorem hpExp887671 : ¬ 887671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887693 : Nat.Prime 887693 := by norm_num
theorem hc1887693 : (K28Cubic.c1 : ZMod 887693) ≠ 0 := by decide
theorem hpExp887693 : ¬ 887693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887701 : Nat.Prime 887701 := by norm_num
theorem hc1887701 : (K28Cubic.c1 : ZMod 887701) ≠ 0 := by decide
theorem hpExp887701 : ¬ 887701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887707 : Nat.Prime 887707 := by norm_num
theorem hc1887707 : (K28Cubic.c1 : ZMod 887707) ≠ 0 := by decide
theorem hpExp887707 : ¬ 887707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887743 : Nat.Prime 887743 := by norm_num
theorem hc1887743 : (K28Cubic.c1 : ZMod 887743) ≠ 0 := by decide
theorem hpExp887743 : ¬ 887743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887759 : Nat.Prime 887759 := by norm_num
theorem hc1887759 : (K28Cubic.c1 : ZMod 887759) ≠ 0 := by decide
theorem hpExp887759 : ¬ 887759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887819 : Nat.Prime 887819 := by norm_num
theorem hc1887819 : (K28Cubic.c1 : ZMod 887819) ≠ 0 := by decide
theorem hpExp887819 : ¬ 887819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887827 : Nat.Prime 887827 := by norm_num
theorem hc1887827 : (K28Cubic.c1 : ZMod 887827) ≠ 0 := by decide
theorem hpExp887827 : ¬ 887827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887849 : Nat.Prime 887849 := by norm_num
theorem hc1887849 : (K28Cubic.c1 : ZMod 887849) ≠ 0 := by decide
theorem hpExp887849 : ¬ 887849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887903 : Nat.Prime 887903 := by norm_num
theorem hc1887903 : (K28Cubic.c1 : ZMod 887903) ≠ 0 := by decide
theorem hpExp887903 : ¬ 887903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887911 : Nat.Prime 887911 := by norm_num
theorem hc1887911 : (K28Cubic.c1 : ZMod 887911) ≠ 0 := by decide
theorem hpExp887911 : ¬ 887911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887923 : Nat.Prime 887923 := by norm_num
theorem hc1887923 : (K28Cubic.c1 : ZMod 887923) ≠ 0 := by decide
theorem hpExp887923 : ¬ 887923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887947 : Nat.Prime 887947 := by norm_num
theorem hc1887947 : (K28Cubic.c1 : ZMod 887947) ≠ 0 := by decide
theorem hpExp887947 : ¬ 887947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887987 : Nat.Prime 887987 := by norm_num
theorem hc1887987 : (K28Cubic.c1 : ZMod 887987) ≠ 0 := by decide
theorem hpExp887987 : ¬ 887987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp887989 : Nat.Prime 887989 := by norm_num
theorem hc1887989 : (K28Cubic.c1 : ZMod 887989) ≠ 0 := by decide
theorem hpExp887989 : ¬ 887989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888001 : Nat.Prime 888001 := by norm_num
theorem hc1888001 : (K28Cubic.c1 : ZMod 888001) ≠ 0 := by decide
theorem hpExp888001 : ¬ 888001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888011 : Nat.Prime 888011 := by norm_num
theorem hc1888011 : (K28Cubic.c1 : ZMod 888011) ≠ 0 := by decide
theorem hpExp888011 : ¬ 888011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888059 : Nat.Prime 888059 := by norm_num
theorem hc1888059 : (K28Cubic.c1 : ZMod 888059) ≠ 0 := by decide
theorem hpExp888059 : ¬ 888059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888061 : Nat.Prime 888061 := by norm_num
theorem hc1888061 : (K28Cubic.c1 : ZMod 888061) ≠ 0 := by decide
theorem hpExp888061 : ¬ 888061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888077 : Nat.Prime 888077 := by norm_num
theorem hc1888077 : (K28Cubic.c1 : ZMod 888077) ≠ 0 := by decide
theorem hpExp888077 : ¬ 888077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888091 : Nat.Prime 888091 := by norm_num
theorem hc1888091 : (K28Cubic.c1 : ZMod 888091) ≠ 0 := by decide
theorem hpExp888091 : ¬ 888091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888109 : Nat.Prime 888109 := by norm_num
theorem hc1888109 : (K28Cubic.c1 : ZMod 888109) ≠ 0 := by decide
theorem hpExp888109 : ¬ 888109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888133 : Nat.Prime 888133 := by norm_num
theorem hc1888133 : (K28Cubic.c1 : ZMod 888133) ≠ 0 := by decide
theorem hpExp888133 : ¬ 888133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888179 : Nat.Prime 888179 := by norm_num
theorem hc1888179 : (K28Cubic.c1 : ZMod 888179) ≠ 0 := by decide
theorem hpExp888179 : ¬ 888179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888211 : Nat.Prime 888211 := by norm_num
theorem hc1888211 : (K28Cubic.c1 : ZMod 888211) ≠ 0 := by decide
theorem hpExp888211 : ¬ 888211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888247 : Nat.Prime 888247 := by norm_num
theorem hc1888247 : (K28Cubic.c1 : ZMod 888247) ≠ 0 := by decide
theorem hpExp888247 : ¬ 888247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888257 : Nat.Prime 888257 := by norm_num
theorem hc1888257 : (K28Cubic.c1 : ZMod 888257) ≠ 0 := by decide
theorem hpExp888257 : ¬ 888257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888263 : Nat.Prime 888263 := by norm_num
theorem hc1888263 : (K28Cubic.c1 : ZMod 888263) ≠ 0 := by decide
theorem hpExp888263 : ¬ 888263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888287 : Nat.Prime 888287 := by norm_num
theorem hc1888287 : (K28Cubic.c1 : ZMod 888287) ≠ 0 := by decide
theorem hpExp888287 : ¬ 888287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888319 : Nat.Prime 888319 := by norm_num
theorem hc1888319 : (K28Cubic.c1 : ZMod 888319) ≠ 0 := by decide
theorem hpExp888319 : ¬ 888319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888323 : Nat.Prime 888323 := by norm_num
theorem hc1888323 : (K28Cubic.c1 : ZMod 888323) ≠ 0 := by decide
theorem hpExp888323 : ¬ 888323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888361 : Nat.Prime 888361 := by norm_num
theorem hc1888361 : (K28Cubic.c1 : ZMod 888361) ≠ 0 := by decide
theorem hpExp888361 : ¬ 888361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888373 : Nat.Prime 888373 := by norm_num
theorem hc1888373 : (K28Cubic.c1 : ZMod 888373) ≠ 0 := by decide
theorem hpExp888373 : ¬ 888373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888389 : Nat.Prime 888389 := by norm_num
theorem hc1888389 : (K28Cubic.c1 : ZMod 888389) ≠ 0 := by decide
theorem hpExp888389 : ¬ 888389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888397 : Nat.Prime 888397 := by norm_num
theorem hc1888397 : (K28Cubic.c1 : ZMod 888397) ≠ 0 := by decide
theorem hpExp888397 : ¬ 888397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888413 : Nat.Prime 888413 := by norm_num
theorem hc1888413 : (K28Cubic.c1 : ZMod 888413) ≠ 0 := by decide
theorem hpExp888413 : ¬ 888413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888427 : Nat.Prime 888427 := by norm_num
theorem hc1888427 : (K28Cubic.c1 : ZMod 888427) ≠ 0 := by decide
theorem hpExp888427 : ¬ 888427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888431 : Nat.Prime 888431 := by norm_num
theorem hc1888431 : (K28Cubic.c1 : ZMod 888431) ≠ 0 := by decide
theorem hpExp888431 : ¬ 888431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888443 : Nat.Prime 888443 := by norm_num
theorem hc1888443 : (K28Cubic.c1 : ZMod 888443) ≠ 0 := by decide
theorem hpExp888443 : ¬ 888443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888469 : Nat.Prime 888469 := by norm_num
theorem hc1888469 : (K28Cubic.c1 : ZMod 888469) ≠ 0 := by decide
theorem hpExp888469 : ¬ 888469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888479 : Nat.Prime 888479 := by norm_num
theorem hc1888479 : (K28Cubic.c1 : ZMod 888479) ≠ 0 := by decide
theorem hpExp888479 : ¬ 888479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888493 : Nat.Prime 888493 := by norm_num
theorem hc1888493 : (K28Cubic.c1 : ZMod 888493) ≠ 0 := by decide
theorem hpExp888493 : ¬ 888493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888499 : Nat.Prime 888499 := by norm_num
theorem hc1888499 : (K28Cubic.c1 : ZMod 888499) ≠ 0 := by decide
theorem hpExp888499 : ¬ 888499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888557 : Nat.Prime 888557 := by norm_num
theorem hc1888557 : (K28Cubic.c1 : ZMod 888557) ≠ 0 := by decide
theorem hpExp888557 : ¬ 888557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888631 : Nat.Prime 888631 := by norm_num
theorem hc1888631 : (K28Cubic.c1 : ZMod 888631) ≠ 0 := by decide
theorem hpExp888631 : ¬ 888631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888691 : Nat.Prime 888691 := by norm_num
theorem hc1888691 : (K28Cubic.c1 : ZMod 888691) ≠ 0 := by decide
theorem hpExp888691 : ¬ 888691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888721 : Nat.Prime 888721 := by norm_num
theorem hc1888721 : (K28Cubic.c1 : ZMod 888721) ≠ 0 := by decide
theorem hpExp888721 : ¬ 888721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888737 : Nat.Prime 888737 := by norm_num
theorem hc1888737 : (K28Cubic.c1 : ZMod 888737) ≠ 0 := by decide
theorem hpExp888737 : ¬ 888737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888761 : Nat.Prime 888761 := by norm_num
theorem hc1888761 : (K28Cubic.c1 : ZMod 888761) ≠ 0 := by decide
theorem hpExp888761 : ¬ 888761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888773 : Nat.Prime 888773 := by norm_num
theorem hc1888773 : (K28Cubic.c1 : ZMod 888773) ≠ 0 := by decide
theorem hpExp888773 : ¬ 888773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888779 : Nat.Prime 888779 := by norm_num
theorem hc1888779 : (K28Cubic.c1 : ZMod 888779) ≠ 0 := by decide
theorem hpExp888779 : ¬ 888779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888781 : Nat.Prime 888781 := by norm_num
theorem hc1888781 : (K28Cubic.c1 : ZMod 888781) ≠ 0 := by decide
theorem hpExp888781 : ¬ 888781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888793 : Nat.Prime 888793 := by norm_num
theorem hc1888793 : (K28Cubic.c1 : ZMod 888793) ≠ 0 := by decide
theorem hpExp888793 : ¬ 888793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888799 : Nat.Prime 888799 := by norm_num
theorem hc1888799 : (K28Cubic.c1 : ZMod 888799) ≠ 0 := by decide
theorem hpExp888799 : ¬ 888799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888809 : Nat.Prime 888809 := by norm_num
theorem hc1888809 : (K28Cubic.c1 : ZMod 888809) ≠ 0 := by decide
theorem hpExp888809 : ¬ 888809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888827 : Nat.Prime 888827 := by norm_num
theorem hc1888827 : (K28Cubic.c1 : ZMod 888827) ≠ 0 := by decide
theorem hpExp888827 : ¬ 888827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888857 : Nat.Prime 888857 := by norm_num
theorem hc1888857 : (K28Cubic.c1 : ZMod 888857) ≠ 0 := by decide
theorem hpExp888857 : ¬ 888857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888869 : Nat.Prime 888869 := by norm_num
theorem hc1888869 : (K28Cubic.c1 : ZMod 888869) ≠ 0 := by decide
theorem hpExp888869 : ¬ 888869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888917 : Nat.Prime 888917 := by norm_num
theorem hc1888917 : (K28Cubic.c1 : ZMod 888917) ≠ 0 := by decide
theorem hpExp888917 : ¬ 888917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888919 : Nat.Prime 888919 := by norm_num
theorem hc1888919 : (K28Cubic.c1 : ZMod 888919) ≠ 0 := by decide
theorem hpExp888919 : ¬ 888919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888959 : Nat.Prime 888959 := by norm_num
theorem hc1888959 : (K28Cubic.c1 : ZMod 888959) ≠ 0 := by decide
theorem hpExp888959 : ¬ 888959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888961 : Nat.Prime 888961 := by norm_num
theorem hc1888961 : (K28Cubic.c1 : ZMod 888961) ≠ 0 := by decide
theorem hpExp888961 : ¬ 888961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888967 : Nat.Prime 888967 := by norm_num
theorem hc1888967 : (K28Cubic.c1 : ZMod 888967) ≠ 0 := by decide
theorem hpExp888967 : ¬ 888967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp888983 : Nat.Prime 888983 := by norm_num
theorem hc1888983 : (K28Cubic.c1 : ZMod 888983) ≠ 0 := by decide
theorem hpExp888983 : ¬ 888983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 888983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889001 : Nat.Prime 889001 := by norm_num
theorem hc1889001 : (K28Cubic.c1 : ZMod 889001) ≠ 0 := by decide
theorem hpExp889001 : ¬ 889001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889027 : Nat.Prime 889027 := by norm_num
theorem hc1889027 : (K28Cubic.c1 : ZMod 889027) ≠ 0 := by decide
theorem hpExp889027 : ¬ 889027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889037 : Nat.Prime 889037 := by norm_num
theorem hc1889037 : (K28Cubic.c1 : ZMod 889037) ≠ 0 := by decide
theorem hpExp889037 : ¬ 889037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889043 : Nat.Prime 889043 := by norm_num
theorem hc1889043 : (K28Cubic.c1 : ZMod 889043) ≠ 0 := by decide
theorem hpExp889043 : ¬ 889043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889069 : Nat.Prime 889069 := by norm_num
theorem hc1889069 : (K28Cubic.c1 : ZMod 889069) ≠ 0 := by decide
theorem hpExp889069 : ¬ 889069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889139 : Nat.Prime 889139 := by norm_num
theorem hc1889139 : (K28Cubic.c1 : ZMod 889139) ≠ 0 := by decide
theorem hpExp889139 : ¬ 889139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889171 : Nat.Prime 889171 := by norm_num
theorem hc1889171 : (K28Cubic.c1 : ZMod 889171) ≠ 0 := by decide
theorem hpExp889171 : ¬ 889171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889177 : Nat.Prime 889177 := by norm_num
theorem hc1889177 : (K28Cubic.c1 : ZMod 889177) ≠ 0 := by decide
theorem hpExp889177 : ¬ 889177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889211 : Nat.Prime 889211 := by norm_num
theorem hc1889211 : (K28Cubic.c1 : ZMod 889211) ≠ 0 := by decide
theorem hpExp889211 : ¬ 889211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889237 : Nat.Prime 889237 := by norm_num
theorem hc1889237 : (K28Cubic.c1 : ZMod 889237) ≠ 0 := by decide
theorem hpExp889237 : ¬ 889237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889247 : Nat.Prime 889247 := by norm_num
theorem hc1889247 : (K28Cubic.c1 : ZMod 889247) ≠ 0 := by decide
theorem hpExp889247 : ¬ 889247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889261 : Nat.Prime 889261 := by norm_num
theorem hc1889261 : (K28Cubic.c1 : ZMod 889261) ≠ 0 := by decide
theorem hpExp889261 : ¬ 889261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889271 : Nat.Prime 889271 := by norm_num
theorem hc1889271 : (K28Cubic.c1 : ZMod 889271) ≠ 0 := by decide
theorem hpExp889271 : ¬ 889271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889289 : Nat.Prime 889289 := by norm_num
theorem hc1889289 : (K28Cubic.c1 : ZMod 889289) ≠ 0 := by decide
theorem hpExp889289 : ¬ 889289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889309 : Nat.Prime 889309 := by norm_num
theorem hc1889309 : (K28Cubic.c1 : ZMod 889309) ≠ 0 := by decide
theorem hpExp889309 : ¬ 889309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889313 : Nat.Prime 889313 := by norm_num
theorem hc1889313 : (K28Cubic.c1 : ZMod 889313) ≠ 0 := by decide
theorem hpExp889313 : ¬ 889313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889327 : Nat.Prime 889327 := by norm_num
theorem hc1889327 : (K28Cubic.c1 : ZMod 889327) ≠ 0 := by decide
theorem hpExp889327 : ¬ 889327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889337 : Nat.Prime 889337 := by norm_num
theorem hc1889337 : (K28Cubic.c1 : ZMod 889337) ≠ 0 := by decide
theorem hpExp889337 : ¬ 889337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889349 : Nat.Prime 889349 := by norm_num
theorem hc1889349 : (K28Cubic.c1 : ZMod 889349) ≠ 0 := by decide
theorem hpExp889349 : ¬ 889349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889351 : Nat.Prime 889351 := by norm_num
theorem hc1889351 : (K28Cubic.c1 : ZMod 889351) ≠ 0 := by decide
theorem hpExp889351 : ¬ 889351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889367 : Nat.Prime 889367 := by norm_num
theorem hc1889367 : (K28Cubic.c1 : ZMod 889367) ≠ 0 := by decide
theorem hpExp889367 : ¬ 889367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889391 : Nat.Prime 889391 := by norm_num
theorem hc1889391 : (K28Cubic.c1 : ZMod 889391) ≠ 0 := by decide
theorem hpExp889391 : ¬ 889391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889411 : Nat.Prime 889411 := by norm_num
theorem hc1889411 : (K28Cubic.c1 : ZMod 889411) ≠ 0 := by decide
theorem hpExp889411 : ¬ 889411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889439 : Nat.Prime 889439 := by norm_num
theorem hc1889439 : (K28Cubic.c1 : ZMod 889439) ≠ 0 := by decide
theorem hpExp889439 : ¬ 889439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889453 : Nat.Prime 889453 := by norm_num
theorem hc1889453 : (K28Cubic.c1 : ZMod 889453) ≠ 0 := by decide
theorem hpExp889453 : ¬ 889453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889481 : Nat.Prime 889481 := by norm_num
theorem hc1889481 : (K28Cubic.c1 : ZMod 889481) ≠ 0 := by decide
theorem hpExp889481 : ¬ 889481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889489 : Nat.Prime 889489 := by norm_num
theorem hc1889489 : (K28Cubic.c1 : ZMod 889489) ≠ 0 := by decide
theorem hpExp889489 : ¬ 889489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889501 : Nat.Prime 889501 := by norm_num
theorem hc1889501 : (K28Cubic.c1 : ZMod 889501) ≠ 0 := by decide
theorem hpExp889501 : ¬ 889501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889519 : Nat.Prime 889519 := by norm_num
theorem hc1889519 : (K28Cubic.c1 : ZMod 889519) ≠ 0 := by decide
theorem hpExp889519 : ¬ 889519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889579 : Nat.Prime 889579 := by norm_num
theorem hc1889579 : (K28Cubic.c1 : ZMod 889579) ≠ 0 := by decide
theorem hpExp889579 : ¬ 889579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889589 : Nat.Prime 889589 := by norm_num
theorem hc1889589 : (K28Cubic.c1 : ZMod 889589) ≠ 0 := by decide
theorem hpExp889589 : ¬ 889589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889597 : Nat.Prime 889597 := by norm_num
theorem hc1889597 : (K28Cubic.c1 : ZMod 889597) ≠ 0 := by decide
theorem hpExp889597 : ¬ 889597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889631 : Nat.Prime 889631 := by norm_num
theorem hc1889631 : (K28Cubic.c1 : ZMod 889631) ≠ 0 := by decide
theorem hpExp889631 : ¬ 889631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889639 : Nat.Prime 889639 := by norm_num
theorem hc1889639 : (K28Cubic.c1 : ZMod 889639) ≠ 0 := by decide
theorem hpExp889639 : ¬ 889639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889657 : Nat.Prime 889657 := by norm_num
theorem hc1889657 : (K28Cubic.c1 : ZMod 889657) ≠ 0 := by decide
theorem hpExp889657 : ¬ 889657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889673 : Nat.Prime 889673 := by norm_num
theorem hc1889673 : (K28Cubic.c1 : ZMod 889673) ≠ 0 := by decide
theorem hpExp889673 : ¬ 889673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889687 : Nat.Prime 889687 := by norm_num
theorem hc1889687 : (K28Cubic.c1 : ZMod 889687) ≠ 0 := by decide
theorem hpExp889687 : ¬ 889687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889697 : Nat.Prime 889697 := by norm_num
theorem hc1889697 : (K28Cubic.c1 : ZMod 889697) ≠ 0 := by decide
theorem hpExp889697 : ¬ 889697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889699 : Nat.Prime 889699 := by norm_num
theorem hc1889699 : (K28Cubic.c1 : ZMod 889699) ≠ 0 := by decide
theorem hpExp889699 : ¬ 889699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889703 : Nat.Prime 889703 := by norm_num
theorem hc1889703 : (K28Cubic.c1 : ZMod 889703) ≠ 0 := by decide
theorem hpExp889703 : ¬ 889703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889747 : Nat.Prime 889747 := by norm_num
theorem hc1889747 : (K28Cubic.c1 : ZMod 889747) ≠ 0 := by decide
theorem hpExp889747 : ¬ 889747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889769 : Nat.Prime 889769 := by norm_num
theorem hc1889769 : (K28Cubic.c1 : ZMod 889769) ≠ 0 := by decide
theorem hpExp889769 : ¬ 889769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889873 : Nat.Prime 889873 := by norm_num
theorem hc1889873 : (K28Cubic.c1 : ZMod 889873) ≠ 0 := by decide
theorem hpExp889873 : ¬ 889873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block70144

/-- Raw-root certificates 70144 through 70399; original columns are stored explicitly. -/
def cert70144 : Fin 256 → RootCert := ![
  { original := ⟨70161, by norm_num⟩, p := 886427, hp := Block70144.hp886427, r := 241557, t := 509900, hrt := by decide, hc1 := Block70144.hc1886427, hpExp := Block70144.hpExp886427, ht := by decide },
  { original := ⟨70162, by norm_num⟩, p := 886463, hp := Block70144.hp886463, r := 85762, t := 234582, hrt := by decide, hc1 := Block70144.hc1886463, hpExp := Block70144.hpExp886463, ht := by decide },
  { original := ⟨70163, by norm_num⟩, p := 886463, hp := Block70144.hp886463, r := 340924, t := 480004, hrt := by decide, hc1 := Block70144.hc1886463, hpExp := Block70144.hpExp886463, ht := by decide },
  { original := ⟨70164, by norm_num⟩, p := 886463, hp := Block70144.hp886463, r := 763079, t := 171877, hrt := by decide, hc1 := Block70144.hc1886463, hpExp := Block70144.hpExp886463, ht := by decide },
  { original := ⟨70165, by norm_num⟩, p := 886469, hp := Block70144.hp886469, r := 448846, t := 238822, hrt := by decide, hc1 := Block70144.hc1886469, hpExp := Block70144.hpExp886469, ht := by decide },
  { original := ⟨70166, by norm_num⟩, p := 886471, hp := Block70144.hp886471, r := 131733, t := 855784, hrt := by decide, hc1 := Block70144.hc1886471, hpExp := Block70144.hpExp886471, ht := by decide },
  { original := ⟨70167, by norm_num⟩, p := 886493, hp := Block70144.hp886493, r := 536780, t := 336229, hrt := by decide, hc1 := Block70144.hc1886493, hpExp := Block70144.hpExp886493, ht := by decide },
  { original := ⟨70168, by norm_num⟩, p := 886511, hp := Block70144.hp886511, r := 309217, t := 732362, hrt := by decide, hc1 := Block70144.hc1886511, hpExp := Block70144.hpExp886511, ht := by decide },
  { original := ⟨70169, by norm_num⟩, p := 886511, hp := Block70144.hp886511, r := 614760, t := 453517, hrt := by decide, hc1 := Block70144.hc1886511, hpExp := Block70144.hpExp886511, ht := by decide },
  { original := ⟨70170, by norm_num⟩, p := 886511, hp := Block70144.hp886511, r := 806476, t := 587143, hrt := by decide, hc1 := Block70144.hc1886511, hpExp := Block70144.hpExp886511, ht := by decide },
  { original := ⟨70171, by norm_num⟩, p := 886517, hp := Block70144.hp886517, r := 564872, t := 367806, hrt := by decide, hc1 := Block70144.hc1886517, hpExp := Block70144.hpExp886517, ht := by decide },
  { original := ⟨70172, by norm_num⟩, p := 886537, hp := Block70144.hp886537, r := 583705, t := 806847, hrt := by decide, hc1 := Block70144.hc1886537, hpExp := Block70144.hpExp886537, ht := by decide },
  { original := ⟨70173, by norm_num⟩, p := 886541, hp := Block70144.hp886541, r := 11985, t := 872652, hrt := by decide, hc1 := Block70144.hc1886541, hpExp := Block70144.hpExp886541, ht := by decide },
  { original := ⟨70174, by norm_num⟩, p := 886541, hp := Block70144.hp886541, r := 57245, t := 39941, hrt := by decide, hc1 := Block70144.hc1886541, hpExp := Block70144.hpExp886541, ht := by decide },
  { original := ⟨70175, by norm_num⟩, p := 886541, hp := Block70144.hp886541, r := 228705, t := 860489, hrt := by decide, hc1 := Block70144.hc1886541, hpExp := Block70144.hpExp886541, ht := by decide },
  { original := ⟨70176, by norm_num⟩, p := 886547, hp := Block70144.hp886547, r := 726360, t := 579349, hrt := by decide, hc1 := Block70144.hc1886547, hpExp := Block70144.hpExp886547, ht := by decide },
  { original := ⟨70177, by norm_num⟩, p := 886549, hp := Block70144.hp886549, r := 465594, t := 680253, hrt := by decide, hc1 := Block70144.hc1886549, hpExp := Block70144.hpExp886549, ht := by decide },
  { original := ⟨70178, by norm_num⟩, p := 886583, hp := Block70144.hp886583, r := 257885, t := 769936, hrt := by decide, hc1 := Block70144.hc1886583, hpExp := Block70144.hpExp886583, ht := by decide },
  { original := ⟨70179, by norm_num⟩, p := 886583, hp := Block70144.hp886583, r := 377911, t := 816580, hrt := by decide, hc1 := Block70144.hc1886583, hpExp := Block70144.hpExp886583, ht := by decide },
  { original := ⟨70180, by norm_num⟩, p := 886583, hp := Block70144.hp886583, r := 663703, t := 186650, hrt := by decide, hc1 := Block70144.hc1886583, hpExp := Block70144.hpExp886583, ht := by decide },
  { original := ⟨70181, by norm_num⟩, p := 886609, hp := Block70144.hp886609, r := 564549, t := 229287, hrt := by decide, hc1 := Block70144.hc1886609, hpExp := Block70144.hpExp886609, ht := by decide },
  { original := ⟨70182, by norm_num⟩, p := 886619, hp := Block70144.hp886619, r := 183511, t := 497634, hrt := by decide, hc1 := Block70144.hc1886619, hpExp := Block70144.hpExp886619, ht := by decide },
  { original := ⟨70183, by norm_num⟩, p := 886667, hp := Block70144.hp886667, r := 382785, t := 665270, hrt := by decide, hc1 := Block70144.hc1886667, hpExp := Block70144.hpExp886667, ht := by decide },
  { original := ⟨70184, by norm_num⟩, p := 886759, hp := Block70144.hp886759, r := 874702, t := 281917, hrt := by decide, hc1 := Block70144.hc1886759, hpExp := Block70144.hpExp886759, ht := by decide },
  { original := ⟨70185, by norm_num⟩, p := 886777, hp := Block70144.hp886777, r := 773658, t := 729417, hrt := by decide, hc1 := Block70144.hc1886777, hpExp := Block70144.hpExp886777, ht := by decide },
  { original := ⟨70186, by norm_num⟩, p := 886793, hp := Block70144.hp886793, r := 446705, t := 58189, hrt := by decide, hc1 := Block70144.hc1886793, hpExp := Block70144.hpExp886793, ht := by decide },
  { original := ⟨70187, by norm_num⟩, p := 886807, hp := Block70144.hp886807, r := 809416, t := 538620, hrt := by decide, hc1 := Block70144.hc1886807, hpExp := Block70144.hpExp886807, ht := by decide },
  { original := ⟨70188, by norm_num⟩, p := 886867, hp := Block70144.hp886867, r := 503760, t := 372521, hrt := by decide, hc1 := Block70144.hc1886867, hpExp := Block70144.hpExp886867, ht := by decide },
  { original := ⟨70189, by norm_num⟩, p := 886909, hp := Block70144.hp886909, r := 278464, t := 877998, hrt := by decide, hc1 := Block70144.hc1886909, hpExp := Block70144.hpExp886909, ht := by decide },
  { original := ⟨70190, by norm_num⟩, p := 886913, hp := Block70144.hp886913, r := 231166, t := 326075, hrt := by decide, hc1 := Block70144.hc1886913, hpExp := Block70144.hpExp886913, ht := by decide },
  { original := ⟨70191, by norm_num⟩, p := 886913, hp := Block70144.hp886913, r := 315285, t := 870110, hrt := by decide, hc1 := Block70144.hc1886913, hpExp := Block70144.hpExp886913, ht := by decide },
  { original := ⟨70192, by norm_num⟩, p := 886913, hp := Block70144.hp886913, r := 654724, t := 577641, hrt := by decide, hc1 := Block70144.hc1886913, hpExp := Block70144.hpExp886913, ht := by decide },
  { original := ⟨70193, by norm_num⟩, p := 886973, hp := Block70144.hp886973, r := 221832, t := 228033, hrt := by decide, hc1 := Block70144.hc1886973, hpExp := Block70144.hpExp886973, ht := by decide },
  { original := ⟨70194, by norm_num⟩, p := 886979, hp := Block70144.hp886979, r := 119559, t := 857653, hrt := by decide, hc1 := Block70144.hc1886979, hpExp := Block70144.hpExp886979, ht := by decide },
  { original := ⟨70195, by norm_num⟩, p := 886981, hp := Block70144.hp886981, r := 186683, t := 70608, hrt := by decide, hc1 := Block70144.hc1886981, hpExp := Block70144.hpExp886981, ht := by decide },
  { original := ⟨70196, by norm_num⟩, p := 886981, hp := Block70144.hp886981, r := 503395, t := 704286, hrt := by decide, hc1 := Block70144.hc1886981, hpExp := Block70144.hpExp886981, ht := by decide },
  { original := ⟨70197, by norm_num⟩, p := 886981, hp := Block70144.hp886981, r := 757885, t := 112087, hrt := by decide, hc1 := Block70144.hc1886981, hpExp := Block70144.hpExp886981, ht := by decide },
  { original := ⟨70198, by norm_num⟩, p := 886987, hp := Block70144.hp886987, r := 469942, t := 696135, hrt := by decide, hc1 := Block70144.hc1886987, hpExp := Block70144.hpExp886987, ht := by decide },
  { original := ⟨70199, by norm_num⟩, p := 886993, hp := Block70144.hp886993, r := 198831, t := 517724, hrt := by decide, hc1 := Block70144.hc1886993, hpExp := Block70144.hpExp886993, ht := by decide },
  { original := ⟨70200, by norm_num⟩, p := 886999, hp := Block70144.hp886999, r := 503828, t := 223926, hrt := by decide, hc1 := Block70144.hc1886999, hpExp := Block70144.hpExp886999, ht := by decide },
  { original := ⟨70201, by norm_num⟩, p := 887017, hp := Block70144.hp887017, r := 13250, t := 814493, hrt := by decide, hc1 := Block70144.hc1887017, hpExp := Block70144.hpExp887017, ht := by decide },
  { original := ⟨70202, by norm_num⟩, p := 887057, hp := Block70144.hp887057, r := 574680, t := 283839, hrt := by decide, hc1 := Block70144.hc1887057, hpExp := Block70144.hpExp887057, ht := by decide },
  { original := ⟨70203, by norm_num⟩, p := 887059, hp := Block70144.hp887059, r := 862762, t := 819218, hrt := by decide, hc1 := Block70144.hc1887059, hpExp := Block70144.hpExp887059, ht := by decide },
  { original := ⟨70204, by norm_num⟩, p := 887069, hp := Block70144.hp887069, r := 10798, t := 438434, hrt := by decide, hc1 := Block70144.hc1887069, hpExp := Block70144.hpExp887069, ht := by decide },
  { original := ⟨70205, by norm_num⟩, p := 887093, hp := Block70144.hp887093, r := 230888, t := 598214, hrt := by decide, hc1 := Block70144.hc1887093, hpExp := Block70144.hpExp887093, ht := by decide },
  { original := ⟨70206, by norm_num⟩, p := 887101, hp := Block70144.hp887101, r := 614943, t := 312644, hrt := by decide, hc1 := Block70144.hc1887101, hpExp := Block70144.hpExp887101, ht := by decide },
  { original := ⟨70207, by norm_num⟩, p := 887113, hp := Block70144.hp887113, r := 505028, t := 745416, hrt := by decide, hc1 := Block70144.hc1887113, hpExp := Block70144.hpExp887113, ht := by decide },
  { original := ⟨70208, by norm_num⟩, p := 887143, hp := Block70144.hp887143, r := 418273, t := 570625, hrt := by decide, hc1 := Block70144.hc1887143, hpExp := Block70144.hpExp887143, ht := by decide },
  { original := ⟨70209, by norm_num⟩, p := 887153, hp := Block70144.hp887153, r := 288101, t := 54900, hrt := by decide, hc1 := Block70144.hc1887153, hpExp := Block70144.hpExp887153, ht := by decide },
  { original := ⟨70210, by norm_num⟩, p := 887177, hp := Block70144.hp887177, r := 136135, t := 513379, hrt := by decide, hc1 := Block70144.hc1887177, hpExp := Block70144.hpExp887177, ht := by decide },
  { original := ⟨70211, by norm_num⟩, p := 887191, hp := Block70144.hp887191, r := 112354, t := 537371, hrt := by decide, hc1 := Block70144.hc1887191, hpExp := Block70144.hpExp887191, ht := by decide },
  { original := ⟨70212, by norm_num⟩, p := 887203, hp := Block70144.hp887203, r := 850720, t := 527012, hrt := by decide, hc1 := Block70144.hc1887203, hpExp := Block70144.hpExp887203, ht := by decide },
  { original := ⟨70213, by norm_num⟩, p := 887233, hp := Block70144.hp887233, r := 603200, t := 423658, hrt := by decide, hc1 := Block70144.hc1887233, hpExp := Block70144.hpExp887233, ht := by decide },
  { original := ⟨70214, by norm_num⟩, p := 887261, hp := Block70144.hp887261, r := 349474, t := 629370, hrt := by decide, hc1 := Block70144.hc1887261, hpExp := Block70144.hpExp887261, ht := by decide },
  { original := ⟨70215, by norm_num⟩, p := 887267, hp := Block70144.hp887267, r := 219444, t := 596513, hrt := by decide, hc1 := Block70144.hc1887267, hpExp := Block70144.hpExp887267, ht := by decide },
  { original := ⟨70216, by norm_num⟩, p := 887269, hp := Block70144.hp887269, r := 822288, t := 878870, hrt := by decide, hc1 := Block70144.hc1887269, hpExp := Block70144.hpExp887269, ht := by decide },
  { original := ⟨70217, by norm_num⟩, p := 887323, hp := Block70144.hp887323, r := 116862, t := 665123, hrt := by decide, hc1 := Block70144.hc1887323, hpExp := Block70144.hpExp887323, ht := by decide },
  { original := ⟨70218, by norm_num⟩, p := 887323, hp := Block70144.hp887323, r := 654580, t := 43221, hrt := by decide, hc1 := Block70144.hc1887323, hpExp := Block70144.hpExp887323, ht := by decide },
  { original := ⟨70219, by norm_num⟩, p := 887323, hp := Block70144.hp887323, r := 667402, t := 178979, hrt := by decide, hc1 := Block70144.hc1887323, hpExp := Block70144.hpExp887323, ht := by decide },
  { original := ⟨70220, by norm_num⟩, p := 887377, hp := Block70144.hp887377, r := 75566, t := 869239, hrt := by decide, hc1 := Block70144.hc1887377, hpExp := Block70144.hpExp887377, ht := by decide },
  { original := ⟨70221, by norm_num⟩, p := 887377, hp := Block70144.hp887377, r := 250260, t := 387334, hrt := by decide, hc1 := Block70144.hc1887377, hpExp := Block70144.hpExp887377, ht := by decide },
  { original := ⟨70222, by norm_num⟩, p := 887377, hp := Block70144.hp887377, r := 360292, t := 518181, hrt := by decide, hc1 := Block70144.hc1887377, hpExp := Block70144.hpExp887377, ht := by decide },
  { original := ⟨70223, by norm_num⟩, p := 887387, hp := Block70144.hp887387, r := 469029, t := 298256, hrt := by decide, hc1 := Block70144.hc1887387, hpExp := Block70144.hpExp887387, ht := by decide },
  { original := ⟨70224, by norm_num⟩, p := 887401, hp := Block70144.hp887401, r := 467839, t := 544930, hrt := by decide, hc1 := Block70144.hc1887401, hpExp := Block70144.hpExp887401, ht := by decide },
  { original := ⟨70225, by norm_num⟩, p := 887423, hp := Block70144.hp887423, r := 207179, t := 343171, hrt := by decide, hc1 := Block70144.hc1887423, hpExp := Block70144.hpExp887423, ht := by decide },
  { original := ⟨70226, by norm_num⟩, p := 887423, hp := Block70144.hp887423, r := 434939, t := 662450, hrt := by decide, hc1 := Block70144.hc1887423, hpExp := Block70144.hpExp887423, ht := by decide },
  { original := ⟨70227, by norm_num⟩, p := 887423, hp := Block70144.hp887423, r := 605412, t := 769225, hrt := by decide, hc1 := Block70144.hc1887423, hpExp := Block70144.hpExp887423, ht := by decide },
  { original := ⟨70228, by norm_num⟩, p := 887449, hp := Block70144.hp887449, r := 101364, t := 61143, hrt := by decide, hc1 := Block70144.hc1887449, hpExp := Block70144.hpExp887449, ht := by decide },
  { original := ⟨70229, by norm_num⟩, p := 887449, hp := Block70144.hp887449, r := 448893, t := 22340, hrt := by decide, hc1 := Block70144.hc1887449, hpExp := Block70144.hpExp887449, ht := by decide },
  { original := ⟨70230, by norm_num⟩, p := 887449, hp := Block70144.hp887449, r := 814566, t := 803966, hrt := by decide, hc1 := Block70144.hc1887449, hpExp := Block70144.hpExp887449, ht := by decide },
  { original := ⟨70231, by norm_num⟩, p := 887459, hp := Block70144.hp887459, r := 678404, t := 557523, hrt := by decide, hc1 := Block70144.hc1887459, hpExp := Block70144.hpExp887459, ht := by decide },
  { original := ⟨70232, by norm_num⟩, p := 887479, hp := Block70144.hp887479, r := 172304, t := 798764, hrt := by decide, hc1 := Block70144.hc1887479, hpExp := Block70144.hpExp887479, ht := by decide },
  { original := ⟨70233, by norm_num⟩, p := 887479, hp := Block70144.hp887479, r := 200158, t := 854886, hrt := by decide, hc1 := Block70144.hc1887479, hpExp := Block70144.hpExp887479, ht := by decide },
  { original := ⟨70234, by norm_num⟩, p := 887479, hp := Block70144.hp887479, r := 394825, t := 121308, hrt := by decide, hc1 := Block70144.hc1887479, hpExp := Block70144.hpExp887479, ht := by decide },
  { original := ⟨70235, by norm_num⟩, p := 887483, hp := Block70144.hp887483, r := 318787, t := 74421, hrt := by decide, hc1 := Block70144.hc1887483, hpExp := Block70144.hpExp887483, ht := by decide },
  { original := ⟨70236, by norm_num⟩, p := 887483, hp := Block70144.hp887483, r := 363268, t := 221182, hrt := by decide, hc1 := Block70144.hc1887483, hpExp := Block70144.hpExp887483, ht := by decide },
  { original := ⟨70237, by norm_num⟩, p := 887483, hp := Block70144.hp887483, r := 541716, t := 591880, hrt := by decide, hc1 := Block70144.hc1887483, hpExp := Block70144.hpExp887483, ht := by decide },
  { original := ⟨70238, by norm_num⟩, p := 887503, hp := Block70144.hp887503, r := 142611, t := 443974, hrt := by decide, hc1 := Block70144.hc1887503, hpExp := Block70144.hpExp887503, ht := by decide },
  { original := ⟨70239, by norm_num⟩, p := 887533, hp := Block70144.hp887533, r := 256885, t := 385593, hrt := by decide, hc1 := Block70144.hc1887533, hpExp := Block70144.hpExp887533, ht := by decide },
  { original := ⟨70240, by norm_num⟩, p := 887543, hp := Block70144.hp887543, r := 603961, t := 182209, hrt := by decide, hc1 := Block70144.hc1887543, hpExp := Block70144.hpExp887543, ht := by decide },
  { original := ⟨70241, by norm_num⟩, p := 887567, hp := Block70144.hp887567, r := 808638, t := 32329, hrt := by decide, hc1 := Block70144.hc1887567, hpExp := Block70144.hpExp887567, ht := by decide },
  { original := ⟨70242, by norm_num⟩, p := 887569, hp := Block70144.hp887569, r := 795541, t := 484574, hrt := by decide, hc1 := Block70144.hc1887569, hpExp := Block70144.hpExp887569, ht := by decide },
  { original := ⟨70243, by norm_num⟩, p := 887573, hp := Block70144.hp887573, r := 326651, t := 610425, hrt := by decide, hc1 := Block70144.hc1887573, hpExp := Block70144.hpExp887573, ht := by decide },
  { original := ⟨70244, by norm_num⟩, p := 887617, hp := Block70144.hp887617, r := 73786, t := 290678, hrt := by decide, hc1 := Block70144.hc1887617, hpExp := Block70144.hpExp887617, ht := by decide },
  { original := ⟨70245, by norm_num⟩, p := 887629, hp := Block70144.hp887629, r := 816244, t := 755232, hrt := by decide, hc1 := Block70144.hc1887629, hpExp := Block70144.hpExp887629, ht := by decide },
  { original := ⟨70246, by norm_num⟩, p := 887633, hp := Block70144.hp887633, r := 167071, t := 510126, hrt := by decide, hc1 := Block70144.hc1887633, hpExp := Block70144.hpExp887633, ht := by decide },
  { original := ⟨70247, by norm_num⟩, p := 887633, hp := Block70144.hp887633, r := 240943, t := 849450, hrt := by decide, hc1 := Block70144.hc1887633, hpExp := Block70144.hpExp887633, ht := by decide },
  { original := ⟨70248, by norm_num⟩, p := 887633, hp := Block70144.hp887633, r := 597564, t := 415690, hrt := by decide, hc1 := Block70144.hc1887633, hpExp := Block70144.hpExp887633, ht := by decide },
  { original := ⟨70249, by norm_num⟩, p := 887641, hp := Block70144.hp887641, r := 745083, t := 133818, hrt := by decide, hc1 := Block70144.hc1887641, hpExp := Block70144.hpExp887641, ht := by decide },
  { original := ⟨70250, by norm_num⟩, p := 887657, hp := Block70144.hp887657, r := 394762, t := 331716, hrt := by decide, hc1 := Block70144.hc1887657, hpExp := Block70144.hpExp887657, ht := by decide },
  { original := ⟨70251, by norm_num⟩, p := 887659, hp := Block70144.hp887659, r := 572173, t := 258678, hrt := by decide, hc1 := Block70144.hc1887659, hpExp := Block70144.hpExp887659, ht := by decide },
  { original := ⟨70252, by norm_num⟩, p := 887671, hp := Block70144.hp887671, r := 24433, t := 789920, hrt := by decide, hc1 := Block70144.hc1887671, hpExp := Block70144.hpExp887671, ht := by decide },
  { original := ⟨70253, by norm_num⟩, p := 887671, hp := Block70144.hp887671, r := 542234, t := 432193, hrt := by decide, hc1 := Block70144.hc1887671, hpExp := Block70144.hpExp887671, ht := by decide },
  { original := ⟨70254, by norm_num⟩, p := 887671, hp := Block70144.hp887671, r := 881674, t := 553229, hrt := by decide, hc1 := Block70144.hc1887671, hpExp := Block70144.hpExp887671, ht := by decide },
  { original := ⟨70255, by norm_num⟩, p := 887693, hp := Block70144.hp887693, r := 347723, t := 271235, hrt := by decide, hc1 := Block70144.hc1887693, hpExp := Block70144.hpExp887693, ht := by decide },
  { original := ⟨70256, by norm_num⟩, p := 887701, hp := Block70144.hp887701, r := 283654, t := 307711, hrt := by decide, hc1 := Block70144.hc1887701, hpExp := Block70144.hpExp887701, ht := by decide },
  { original := ⟨70257, by norm_num⟩, p := 887707, hp := Block70144.hp887707, r := 806757, t := 566716, hrt := by decide, hc1 := Block70144.hc1887707, hpExp := Block70144.hpExp887707, ht := by decide },
  { original := ⟨70258, by norm_num⟩, p := 887743, hp := Block70144.hp887743, r := 43799, t := 884909, hrt := by decide, hc1 := Block70144.hc1887743, hpExp := Block70144.hpExp887743, ht := by decide },
  { original := ⟨70259, by norm_num⟩, p := 887759, hp := Block70144.hp887759, r := 646540, t := 743986, hrt := by decide, hc1 := Block70144.hc1887759, hpExp := Block70144.hpExp887759, ht := by decide },
  { original := ⟨70260, by norm_num⟩, p := 887819, hp := Block70144.hp887819, r := 717271, t := 248075, hrt := by decide, hc1 := Block70144.hc1887819, hpExp := Block70144.hpExp887819, ht := by decide },
  { original := ⟨70261, by norm_num⟩, p := 887827, hp := Block70144.hp887827, r := 420492, t := 655365, hrt := by decide, hc1 := Block70144.hc1887827, hpExp := Block70144.hpExp887827, ht := by decide },
  { original := ⟨70262, by norm_num⟩, p := 887849, hp := Block70144.hp887849, r := 61680, t := 708535, hrt := by decide, hc1 := Block70144.hc1887849, hpExp := Block70144.hpExp887849, ht := by decide },
  { original := ⟨70263, by norm_num⟩, p := 887849, hp := Block70144.hp887849, r := 543031, t := 136907, hrt := by decide, hc1 := Block70144.hc1887849, hpExp := Block70144.hpExp887849, ht := by decide },
  { original := ⟨70264, by norm_num⟩, p := 887849, hp := Block70144.hp887849, r := 780057, t := 42407, hrt := by decide, hc1 := Block70144.hc1887849, hpExp := Block70144.hpExp887849, ht := by decide },
  { original := ⟨70265, by norm_num⟩, p := 887903, hp := Block70144.hp887903, r := 36378, t := 416990, hrt := by decide, hc1 := Block70144.hc1887903, hpExp := Block70144.hpExp887903, ht := by decide },
  { original := ⟨70266, by norm_num⟩, p := 887903, hp := Block70144.hp887903, r := 416068, t := 672849, hrt := by decide, hc1 := Block70144.hc1887903, hpExp := Block70144.hpExp887903, ht := by decide },
  { original := ⟨70267, by norm_num⟩, p := 887903, hp := Block70144.hp887903, r := 606946, t := 685967, hrt := by decide, hc1 := Block70144.hc1887903, hpExp := Block70144.hpExp887903, ht := by decide },
  { original := ⟨70268, by norm_num⟩, p := 887911, hp := Block70144.hp887911, r := 793066, t := 660039, hrt := by decide, hc1 := Block70144.hc1887911, hpExp := Block70144.hpExp887911, ht := by decide },
  { original := ⟨70269, by norm_num⟩, p := 887923, hp := Block70144.hp887923, r := 487745, t := 135533, hrt := by decide, hc1 := Block70144.hc1887923, hpExp := Block70144.hpExp887923, ht := by decide },
  { original := ⟨70270, by norm_num⟩, p := 887947, hp := Block70144.hp887947, r := 356601, t := 38489, hrt := by decide, hc1 := Block70144.hc1887947, hpExp := Block70144.hpExp887947, ht := by decide },
  { original := ⟨70271, by norm_num⟩, p := 887947, hp := Block70144.hp887947, r := 449736, t := 9445, hrt := by decide, hc1 := Block70144.hc1887947, hpExp := Block70144.hpExp887947, ht := by decide },
  { original := ⟨70272, by norm_num⟩, p := 887947, hp := Block70144.hp887947, r := 520278, t := 840013, hrt := by decide, hc1 := Block70144.hc1887947, hpExp := Block70144.hpExp887947, ht := by decide },
  { original := ⟨70273, by norm_num⟩, p := 887987, hp := Block70144.hp887987, r := 40945, t := 355257, hrt := by decide, hc1 := Block70144.hc1887987, hpExp := Block70144.hpExp887987, ht := by decide },
  { original := ⟨70274, by norm_num⟩, p := 887987, hp := Block70144.hp887987, r := 202069, t := 655546, hrt := by decide, hc1 := Block70144.hc1887987, hpExp := Block70144.hpExp887987, ht := by decide },
  { original := ⟨70275, by norm_num⟩, p := 887987, hp := Block70144.hp887987, r := 222332, t := 765171, hrt := by decide, hc1 := Block70144.hc1887987, hpExp := Block70144.hpExp887987, ht := by decide },
  { original := ⟨70276, by norm_num⟩, p := 887989, hp := Block70144.hp887989, r := 633612, t := 480790, hrt := by decide, hc1 := Block70144.hc1887989, hpExp := Block70144.hpExp887989, ht := by decide },
  { original := ⟨70277, by norm_num⟩, p := 888001, hp := Block70144.hp888001, r := 532606, t := 214699, hrt := by decide, hc1 := Block70144.hc1888001, hpExp := Block70144.hpExp888001, ht := by decide },
  { original := ⟨70278, by norm_num⟩, p := 888011, hp := Block70144.hp888011, r := 68910, t := 798547, hrt := by decide, hc1 := Block70144.hc1888011, hpExp := Block70144.hpExp888011, ht := by decide },
  { original := ⟨70279, by norm_num⟩, p := 888059, hp := Block70144.hp888059, r := 146958, t := 797729, hrt := by decide, hc1 := Block70144.hc1888059, hpExp := Block70144.hpExp888059, ht := by decide },
  { original := ⟨70280, by norm_num⟩, p := 888059, hp := Block70144.hp888059, r := 342539, t := 599554, hrt := by decide, hc1 := Block70144.hc1888059, hpExp := Block70144.hpExp888059, ht := by decide },
  { original := ⟨70281, by norm_num⟩, p := 888059, hp := Block70144.hp888059, r := 878439, t := 378835, hrt := by decide, hc1 := Block70144.hc1888059, hpExp := Block70144.hpExp888059, ht := by decide },
  { original := ⟨70282, by norm_num⟩, p := 888061, hp := Block70144.hp888061, r := 742775, t := 843169, hrt := by decide, hc1 := Block70144.hc1888061, hpExp := Block70144.hpExp888061, ht := by decide },
  { original := ⟨70283, by norm_num⟩, p := 888077, hp := Block70144.hp888077, r := 51214, t := 277899, hrt := by decide, hc1 := Block70144.hc1888077, hpExp := Block70144.hpExp888077, ht := by decide },
  { original := ⟨70284, by norm_num⟩, p := 888077, hp := Block70144.hp888077, r := 281925, t := 144850, hrt := by decide, hc1 := Block70144.hc1888077, hpExp := Block70144.hpExp888077, ht := by decide },
  { original := ⟨70285, by norm_num⟩, p := 888077, hp := Block70144.hp888077, r := 878359, t := 465328, hrt := by decide, hc1 := Block70144.hc1888077, hpExp := Block70144.hpExp888077, ht := by decide },
  { original := ⟨70286, by norm_num⟩, p := 888091, hp := Block70144.hp888091, r := 516268, t := 516098, hrt := by decide, hc1 := Block70144.hc1888091, hpExp := Block70144.hpExp888091, ht := by decide },
  { original := ⟨70287, by norm_num⟩, p := 888109, hp := Block70144.hp888109, r := 214231, t := 664178, hrt := by decide, hc1 := Block70144.hc1888109, hpExp := Block70144.hpExp888109, ht := by decide },
  { original := ⟨70288, by norm_num⟩, p := 888133, hp := Block70144.hp888133, r := 256401, t := 859943, hrt := by decide, hc1 := Block70144.hc1888133, hpExp := Block70144.hpExp888133, ht := by decide },
  { original := ⟨70289, by norm_num⟩, p := 888179, hp := Block70144.hp888179, r := 79454, t := 790087, hrt := by decide, hc1 := Block70144.hc1888179, hpExp := Block70144.hpExp888179, ht := by decide },
  { original := ⟨70290, by norm_num⟩, p := 888179, hp := Block70144.hp888179, r := 127659, t := 461484, hrt := by decide, hc1 := Block70144.hc1888179, hpExp := Block70144.hpExp888179, ht := by decide },
  { original := ⟨70291, by norm_num⟩, p := 888179, hp := Block70144.hp888179, r := 217704, t := 524787, hrt := by decide, hc1 := Block70144.hc1888179, hpExp := Block70144.hpExp888179, ht := by decide },
  { original := ⟨70292, by norm_num⟩, p := 888211, hp := Block70144.hp888211, r := 264802, t := 489690, hrt := by decide, hc1 := Block70144.hc1888211, hpExp := Block70144.hpExp888211, ht := by decide },
  { original := ⟨70293, by norm_num⟩, p := 888247, hp := Block70144.hp888247, r := 676024, t := 180541, hrt := by decide, hc1 := Block70144.hc1888247, hpExp := Block70144.hpExp888247, ht := by decide },
  { original := ⟨70294, by norm_num⟩, p := 888257, hp := Block70144.hp888257, r := 106975, t := 602793, hrt := by decide, hc1 := Block70144.hc1888257, hpExp := Block70144.hpExp888257, ht := by decide },
  { original := ⟨70295, by norm_num⟩, p := 888263, hp := Block70144.hp888263, r := 518903, t := 758645, hrt := by decide, hc1 := Block70144.hc1888263, hpExp := Block70144.hpExp888263, ht := by decide },
  { original := ⟨70296, by norm_num⟩, p := 888287, hp := Block70144.hp888287, r := 149110, t := 252288, hrt := by decide, hc1 := Block70144.hc1888287, hpExp := Block70144.hpExp888287, ht := by decide },
  { original := ⟨70297, by norm_num⟩, p := 888287, hp := Block70144.hp888287, r := 249345, t := 43552, hrt := by decide, hc1 := Block70144.hc1888287, hpExp := Block70144.hpExp888287, ht := by decide },
  { original := ⟨70298, by norm_num⟩, p := 888287, hp := Block70144.hp888287, r := 863750, t := 592447, hrt := by decide, hc1 := Block70144.hc1888287, hpExp := Block70144.hpExp888287, ht := by decide },
  { original := ⟨70299, by norm_num⟩, p := 888319, hp := Block70144.hp888319, r := 224657, t := 35710, hrt := by decide, hc1 := Block70144.hc1888319, hpExp := Block70144.hpExp888319, ht := by decide },
  { original := ⟨70300, by norm_num⟩, p := 888319, hp := Block70144.hp888319, r := 271527, t := 38402, hrt := by decide, hc1 := Block70144.hc1888319, hpExp := Block70144.hpExp888319, ht := by decide },
  { original := ⟨70301, by norm_num⟩, p := 888319, hp := Block70144.hp888319, r := 326790, t := 814207, hrt := by decide, hc1 := Block70144.hc1888319, hpExp := Block70144.hpExp888319, ht := by decide },
  { original := ⟨70302, by norm_num⟩, p := 888323, hp := Block70144.hp888323, r := 373301, t := 198459, hrt := by decide, hc1 := Block70144.hc1888323, hpExp := Block70144.hpExp888323, ht := by decide },
  { original := ⟨70303, by norm_num⟩, p := 888361, hp := Block70144.hp888361, r := 232753, t := 323668, hrt := by decide, hc1 := Block70144.hc1888361, hpExp := Block70144.hpExp888361, ht := by decide },
  { original := ⟨70304, by norm_num⟩, p := 888373, hp := Block70144.hp888373, r := 233108, t := 300972, hrt := by decide, hc1 := Block70144.hc1888373, hpExp := Block70144.hpExp888373, ht := by decide },
  { original := ⟨70305, by norm_num⟩, p := 888389, hp := Block70144.hp888389, r := 59247, t := 500959, hrt := by decide, hc1 := Block70144.hc1888389, hpExp := Block70144.hpExp888389, ht := by decide },
  { original := ⟨70306, by norm_num⟩, p := 888397, hp := Block70144.hp888397, r := 59030, t := 235128, hrt := by decide, hc1 := Block70144.hc1888397, hpExp := Block70144.hpExp888397, ht := by decide },
  { original := ⟨70307, by norm_num⟩, p := 888397, hp := Block70144.hp888397, r := 126539, t := 364460, hrt := by decide, hc1 := Block70144.hc1888397, hpExp := Block70144.hpExp888397, ht := by decide },
  { original := ⟨70308, by norm_num⟩, p := 888397, hp := Block70144.hp888397, r := 718041, t := 288809, hrt := by decide, hc1 := Block70144.hc1888397, hpExp := Block70144.hpExp888397, ht := by decide },
  { original := ⟨70309, by norm_num⟩, p := 888413, hp := Block70144.hp888413, r := 442618, t := 742530, hrt := by decide, hc1 := Block70144.hc1888413, hpExp := Block70144.hpExp888413, ht := by decide },
  { original := ⟨70310, by norm_num⟩, p := 888413, hp := Block70144.hp888413, r := 530058, t := 27973, hrt := by decide, hc1 := Block70144.hc1888413, hpExp := Block70144.hpExp888413, ht := by decide },
  { original := ⟨70311, by norm_num⟩, p := 888413, hp := Block70144.hp888413, r := 880668, t := 117910, hrt := by decide, hc1 := Block70144.hc1888413, hpExp := Block70144.hpExp888413, ht := by decide },
  { original := ⟨70312, by norm_num⟩, p := 888427, hp := Block70144.hp888427, r := 456207, t := 220299, hrt := by decide, hc1 := Block70144.hc1888427, hpExp := Block70144.hpExp888427, ht := by decide },
  { original := ⟨70313, by norm_num⟩, p := 888427, hp := Block70144.hp888427, r := 668156, t := 729090, hrt := by decide, hc1 := Block70144.hc1888427, hpExp := Block70144.hpExp888427, ht := by decide },
  { original := ⟨70314, by norm_num⟩, p := 888427, hp := Block70144.hp888427, r := 882622, t := 827465, hrt := by decide, hc1 := Block70144.hc1888427, hpExp := Block70144.hpExp888427, ht := by decide },
  { original := ⟨70315, by norm_num⟩, p := 888431, hp := Block70144.hp888431, r := 634846, t := 602833, hrt := by decide, hc1 := Block70144.hc1888431, hpExp := Block70144.hpExp888431, ht := by decide },
  { original := ⟨70316, by norm_num⟩, p := 888443, hp := Block70144.hp888443, r := 218423, t := 293338, hrt := by decide, hc1 := Block70144.hc1888443, hpExp := Block70144.hpExp888443, ht := by decide },
  { original := ⟨70317, by norm_num⟩, p := 888469, hp := Block70144.hp888469, r := 158574, t := 423093, hrt := by decide, hc1 := Block70144.hc1888469, hpExp := Block70144.hpExp888469, ht := by decide },
  { original := ⟨70318, by norm_num⟩, p := 888479, hp := Block70144.hp888479, r := 234265, t := 342066, hrt := by decide, hc1 := Block70144.hc1888479, hpExp := Block70144.hpExp888479, ht := by decide },
  { original := ⟨70319, by norm_num⟩, p := 888493, hp := Block70144.hp888493, r := 515600, t := 359887, hrt := by decide, hc1 := Block70144.hc1888493, hpExp := Block70144.hpExp888493, ht := by decide },
  { original := ⟨70320, by norm_num⟩, p := 888499, hp := Block70144.hp888499, r := 659740, t := 855490, hrt := by decide, hc1 := Block70144.hc1888499, hpExp := Block70144.hpExp888499, ht := by decide },
  { original := ⟨70321, by norm_num⟩, p := 888557, hp := Block70144.hp888557, r := 274388, t := 657060, hrt := by decide, hc1 := Block70144.hc1888557, hpExp := Block70144.hpExp888557, ht := by decide },
  { original := ⟨70322, by norm_num⟩, p := 888631, hp := Block70144.hp888631, r := 658545, t := 166702, hrt := by decide, hc1 := Block70144.hc1888631, hpExp := Block70144.hpExp888631, ht := by decide },
  { original := ⟨70323, by norm_num⟩, p := 888691, hp := Block70144.hp888691, r := 827224, t := 728715, hrt := by decide, hc1 := Block70144.hc1888691, hpExp := Block70144.hpExp888691, ht := by decide },
  { original := ⟨70324, by norm_num⟩, p := 888721, hp := Block70144.hp888721, r := 859078, t := 441687, hrt := by decide, hc1 := Block70144.hc1888721, hpExp := Block70144.hpExp888721, ht := by decide },
  { original := ⟨70325, by norm_num⟩, p := 888737, hp := Block70144.hp888737, r := 421806, t := 597914, hrt := by decide, hc1 := Block70144.hc1888737, hpExp := Block70144.hpExp888737, ht := by decide },
  { original := ⟨70326, by norm_num⟩, p := 888761, hp := Block70144.hp888761, r := 10511, t := 451756, hrt := by decide, hc1 := Block70144.hc1888761, hpExp := Block70144.hpExp888761, ht := by decide },
  { original := ⟨70327, by norm_num⟩, p := 888773, hp := Block70144.hp888773, r := 250126, t := 369564, hrt := by decide, hc1 := Block70144.hc1888773, hpExp := Block70144.hpExp888773, ht := by decide },
  { original := ⟨70328, by norm_num⟩, p := 888773, hp := Block70144.hp888773, r := 700460, t := 374539, hrt := by decide, hc1 := Block70144.hc1888773, hpExp := Block70144.hpExp888773, ht := by decide },
  { original := ⟨70329, by norm_num⟩, p := 888773, hp := Block70144.hp888773, r := 812876, t := 144670, hrt := by decide, hc1 := Block70144.hc1888773, hpExp := Block70144.hpExp888773, ht := by decide },
  { original := ⟨70330, by norm_num⟩, p := 888779, hp := Block70144.hp888779, r := 290850, t := 323761, hrt := by decide, hc1 := Block70144.hc1888779, hpExp := Block70144.hpExp888779, ht := by decide },
  { original := ⟨70331, by norm_num⟩, p := 888781, hp := Block70144.hp888781, r := 104155, t := 750809, hrt := by decide, hc1 := Block70144.hc1888781, hpExp := Block70144.hpExp888781, ht := by decide },
  { original := ⟨70332, by norm_num⟩, p := 888781, hp := Block70144.hp888781, r := 303756, t := 598527, hrt := by decide, hc1 := Block70144.hc1888781, hpExp := Block70144.hpExp888781, ht := by decide },
  { original := ⟨70333, by norm_num⟩, p := 888781, hp := Block70144.hp888781, r := 612963, t := 428226, hrt := by decide, hc1 := Block70144.hc1888781, hpExp := Block70144.hpExp888781, ht := by decide },
  { original := ⟨70334, by norm_num⟩, p := 888793, hp := Block70144.hp888793, r := 473285, t := 597566, hrt := by decide, hc1 := Block70144.hc1888793, hpExp := Block70144.hpExp888793, ht := by decide },
  { original := ⟨70335, by norm_num⟩, p := 888793, hp := Block70144.hp888793, r := 716929, t := 496131, hrt := by decide, hc1 := Block70144.hc1888793, hpExp := Block70144.hpExp888793, ht := by decide },
  { original := ⟨70336, by norm_num⟩, p := 888793, hp := Block70144.hp888793, r := 758147, t := 683889, hrt := by decide, hc1 := Block70144.hc1888793, hpExp := Block70144.hpExp888793, ht := by decide },
  { original := ⟨70337, by norm_num⟩, p := 888799, hp := Block70144.hp888799, r := 556283, t := 106035, hrt := by decide, hc1 := Block70144.hc1888799, hpExp := Block70144.hpExp888799, ht := by decide },
  { original := ⟨70338, by norm_num⟩, p := 888799, hp := Block70144.hp888799, r := 634771, t := 168775, hrt := by decide, hc1 := Block70144.hc1888799, hpExp := Block70144.hpExp888799, ht := by decide },
  { original := ⟨70339, by norm_num⟩, p := 888799, hp := Block70144.hp888799, r := 716765, t := 613989, hrt := by decide, hc1 := Block70144.hc1888799, hpExp := Block70144.hpExp888799, ht := by decide },
  { original := ⟨70340, by norm_num⟩, p := 888809, hp := Block70144.hp888809, r := 613691, t := 753378, hrt := by decide, hc1 := Block70144.hc1888809, hpExp := Block70144.hpExp888809, ht := by decide },
  { original := ⟨70341, by norm_num⟩, p := 888827, hp := Block70144.hp888827, r := 312670, t := 468694, hrt := by decide, hc1 := Block70144.hc1888827, hpExp := Block70144.hpExp888827, ht := by decide },
  { original := ⟨70342, by norm_num⟩, p := 888857, hp := Block70144.hp888857, r := 152255, t := 840672, hrt := by decide, hc1 := Block70144.hc1888857, hpExp := Block70144.hpExp888857, ht := by decide },
  { original := ⟨70343, by norm_num⟩, p := 888869, hp := Block70144.hp888869, r := 252783, t := 700438, hrt := by decide, hc1 := Block70144.hc1888869, hpExp := Block70144.hpExp888869, ht := by decide },
  { original := ⟨70344, by norm_num⟩, p := 888917, hp := Block70144.hp888917, r := 705030, t := 346945, hrt := by decide, hc1 := Block70144.hc1888917, hpExp := Block70144.hpExp888917, ht := by decide },
  { original := ⟨70345, by norm_num⟩, p := 888919, hp := Block70144.hp888919, r := 417827, t := 760317, hrt := by decide, hc1 := Block70144.hc1888919, hpExp := Block70144.hpExp888919, ht := by decide },
  { original := ⟨70346, by norm_num⟩, p := 888959, hp := Block70144.hp888959, r := 533895, t := 508845, hrt := by decide, hc1 := Block70144.hc1888959, hpExp := Block70144.hpExp888959, ht := by decide },
  { original := ⟨70347, by norm_num⟩, p := 888959, hp := Block70144.hp888959, r := 706537, t := 424136, hrt := by decide, hc1 := Block70144.hc1888959, hpExp := Block70144.hpExp888959, ht := by decide },
  { original := ⟨70348, by norm_num⟩, p := 888959, hp := Block70144.hp888959, r := 845791, t := 844937, hrt := by decide, hc1 := Block70144.hc1888959, hpExp := Block70144.hpExp888959, ht := by decide },
  { original := ⟨70349, by norm_num⟩, p := 888961, hp := Block70144.hp888961, r := 385260, t := 88230, hrt := by decide, hc1 := Block70144.hc1888961, hpExp := Block70144.hpExp888961, ht := by decide },
  { original := ⟨70350, by norm_num⟩, p := 888961, hp := Block70144.hp888961, r := 612825, t := 668057, hrt := by decide, hc1 := Block70144.hc1888961, hpExp := Block70144.hpExp888961, ht := by decide },
  { original := ⟨70351, by norm_num⟩, p := 888961, hp := Block70144.hp888961, r := 759390, t := 132674, hrt := by decide, hc1 := Block70144.hc1888961, hpExp := Block70144.hpExp888961, ht := by decide },
  { original := ⟨70352, by norm_num⟩, p := 888967, hp := Block70144.hp888967, r := 7154, t := 772816, hrt := by decide, hc1 := Block70144.hc1888967, hpExp := Block70144.hpExp888967, ht := by decide },
  { original := ⟨70353, by norm_num⟩, p := 888967, hp := Block70144.hp888967, r := 276861, t := 647833, hrt := by decide, hc1 := Block70144.hc1888967, hpExp := Block70144.hpExp888967, ht := by decide },
  { original := ⟨70354, by norm_num⟩, p := 888967, hp := Block70144.hp888967, r := 803510, t := 357285, hrt := by decide, hc1 := Block70144.hc1888967, hpExp := Block70144.hpExp888967, ht := by decide },
  { original := ⟨70355, by norm_num⟩, p := 888983, hp := Block70144.hp888983, r := 3197, t := 537453, hrt := by decide, hc1 := Block70144.hc1888983, hpExp := Block70144.hpExp888983, ht := by decide },
  { original := ⟨70356, by norm_num⟩, p := 888983, hp := Block70144.hp888983, r := 626436, t := 2015, hrt := by decide, hc1 := Block70144.hc1888983, hpExp := Block70144.hpExp888983, ht := by decide },
  { original := ⟨70357, by norm_num⟩, p := 888983, hp := Block70144.hp888983, r := 850091, t := 349515, hrt := by decide, hc1 := Block70144.hc1888983, hpExp := Block70144.hpExp888983, ht := by decide },
  { original := ⟨70358, by norm_num⟩, p := 889001, hp := Block70144.hp889001, r := 481000, t := 620563, hrt := by decide, hc1 := Block70144.hc1889001, hpExp := Block70144.hpExp889001, ht := by decide },
  { original := ⟨70359, by norm_num⟩, p := 889001, hp := Block70144.hp889001, r := 690870, t := 77919, hrt := by decide, hc1 := Block70144.hc1889001, hpExp := Block70144.hpExp889001, ht := by decide },
  { original := ⟨70360, by norm_num⟩, p := 889001, hp := Block70144.hp889001, r := 704707, t := 190519, hrt := by decide, hc1 := Block70144.hc1889001, hpExp := Block70144.hpExp889001, ht := by decide },
  { original := ⟨70361, by norm_num⟩, p := 889027, hp := Block70144.hp889027, r := 621394, t := 168289, hrt := by decide, hc1 := Block70144.hc1889027, hpExp := Block70144.hpExp889027, ht := by decide },
  { original := ⟨70362, by norm_num⟩, p := 889037, hp := Block70144.hp889037, r := 729215, t := 885295, hrt := by decide, hc1 := Block70144.hc1889037, hpExp := Block70144.hpExp889037, ht := by decide },
  { original := ⟨70363, by norm_num⟩, p := 889043, hp := Block70144.hp889043, r := 624235, t := 688443, hrt := by decide, hc1 := Block70144.hc1889043, hpExp := Block70144.hpExp889043, ht := by decide },
  { original := ⟨70364, by norm_num⟩, p := 889069, hp := Block70144.hp889069, r := 76356, t := 35056, hrt := by decide, hc1 := Block70144.hc1889069, hpExp := Block70144.hpExp889069, ht := by decide },
  { original := ⟨70365, by norm_num⟩, p := 889139, hp := Block70144.hp889139, r := 775887, t := 876679, hrt := by decide, hc1 := Block70144.hc1889139, hpExp := Block70144.hpExp889139, ht := by decide },
  { original := ⟨70366, by norm_num⟩, p := 889171, hp := Block70144.hp889171, r := 167290, t := 665688, hrt := by decide, hc1 := Block70144.hc1889171, hpExp := Block70144.hpExp889171, ht := by decide },
  { original := ⟨70367, by norm_num⟩, p := 889177, hp := Block70144.hp889177, r := 679099, t := 381259, hrt := by decide, hc1 := Block70144.hc1889177, hpExp := Block70144.hpExp889177, ht := by decide },
  { original := ⟨70368, by norm_num⟩, p := 889211, hp := Block70144.hp889211, r := 15567, t := 184324, hrt := by decide, hc1 := Block70144.hc1889211, hpExp := Block70144.hpExp889211, ht := by decide },
  { original := ⟨70369, by norm_num⟩, p := 889237, hp := Block70144.hp889237, r := 831054, t := 662885, hrt := by decide, hc1 := Block70144.hc1889237, hpExp := Block70144.hpExp889237, ht := by decide },
  { original := ⟨70370, by norm_num⟩, p := 889247, hp := Block70144.hp889247, r := 25619, t := 825730, hrt := by decide, hc1 := Block70144.hc1889247, hpExp := Block70144.hpExp889247, ht := by decide },
  { original := ⟨70371, by norm_num⟩, p := 889261, hp := Block70144.hp889261, r := 807734, t := 247013, hrt := by decide, hc1 := Block70144.hc1889261, hpExp := Block70144.hpExp889261, ht := by decide },
  { original := ⟨70372, by norm_num⟩, p := 889271, hp := Block70144.hp889271, r := 457727, t := 53765, hrt := by decide, hc1 := Block70144.hc1889271, hpExp := Block70144.hpExp889271, ht := by decide },
  { original := ⟨70373, by norm_num⟩, p := 889289, hp := Block70144.hp889289, r := 107209, t := 771175, hrt := by decide, hc1 := Block70144.hc1889289, hpExp := Block70144.hpExp889289, ht := by decide },
  { original := ⟨70374, by norm_num⟩, p := 889289, hp := Block70144.hp889289, r := 467703, t := 458074, hrt := by decide, hc1 := Block70144.hc1889289, hpExp := Block70144.hpExp889289, ht := by decide },
  { original := ⟨70375, by norm_num⟩, p := 889289, hp := Block70144.hp889289, r := 796772, t := 549329, hrt := by decide, hc1 := Block70144.hc1889289, hpExp := Block70144.hpExp889289, ht := by decide },
  { original := ⟨70376, by norm_num⟩, p := 889309, hp := Block70144.hp889309, r := 33340, t := 485745, hrt := by decide, hc1 := Block70144.hc1889309, hpExp := Block70144.hpExp889309, ht := by decide },
  { original := ⟨70377, by norm_num⟩, p := 889309, hp := Block70144.hp889309, r := 275273, t := 372928, hrt := by decide, hc1 := Block70144.hc1889309, hpExp := Block70144.hpExp889309, ht := by decide },
  { original := ⟨70378, by norm_num⟩, p := 889309, hp := Block70144.hp889309, r := 751527, t := 30636, hrt := by decide, hc1 := Block70144.hc1889309, hpExp := Block70144.hpExp889309, ht := by decide },
  { original := ⟨70379, by norm_num⟩, p := 889313, hp := Block70144.hp889313, r := 720509, t := 534309, hrt := by decide, hc1 := Block70144.hc1889313, hpExp := Block70144.hpExp889313, ht := by decide },
  { original := ⟨70380, by norm_num⟩, p := 889327, hp := Block70144.hp889327, r := 243049, t := 412676, hrt := by decide, hc1 := Block70144.hc1889327, hpExp := Block70144.hpExp889327, ht := by decide },
  { original := ⟨70381, by norm_num⟩, p := 889337, hp := Block70144.hp889337, r := 406468, t := 711250, hrt := by decide, hc1 := Block70144.hc1889337, hpExp := Block70144.hpExp889337, ht := by decide },
  { original := ⟨70382, by norm_num⟩, p := 889349, hp := Block70144.hp889349, r := 496173, t := 656912, hrt := by decide, hc1 := Block70144.hc1889349, hpExp := Block70144.hpExp889349, ht := by decide },
  { original := ⟨70383, by norm_num⟩, p := 889351, hp := Block70144.hp889351, r := 255595, t := 534536, hrt := by decide, hc1 := Block70144.hc1889351, hpExp := Block70144.hpExp889351, ht := by decide },
  { original := ⟨70384, by norm_num⟩, p := 889367, hp := Block70144.hp889367, r := 210814, t := 719943, hrt := by decide, hc1 := Block70144.hc1889367, hpExp := Block70144.hpExp889367, ht := by decide },
  { original := ⟨70385, by norm_num⟩, p := 889367, hp := Block70144.hp889367, r := 350800, t := 160006, hrt := by decide, hc1 := Block70144.hc1889367, hpExp := Block70144.hpExp889367, ht := by decide },
  { original := ⟨70386, by norm_num⟩, p := 889367, hp := Block70144.hp889367, r := 692156, t := 9418, hrt := by decide, hc1 := Block70144.hc1889367, hpExp := Block70144.hpExp889367, ht := by decide },
  { original := ⟨70387, by norm_num⟩, p := 889391, hp := Block70144.hp889391, r := 563675, t := 561442, hrt := by decide, hc1 := Block70144.hc1889391, hpExp := Block70144.hpExp889391, ht := by decide },
  { original := ⟨70388, by norm_num⟩, p := 889411, hp := Block70144.hp889411, r := 410652, t := 116303, hrt := by decide, hc1 := Block70144.hc1889411, hpExp := Block70144.hpExp889411, ht := by decide },
  { original := ⟨70389, by norm_num⟩, p := 889439, hp := Block70144.hp889439, r := 388008, t := 735800, hrt := by decide, hc1 := Block70144.hc1889439, hpExp := Block70144.hpExp889439, ht := by decide },
  { original := ⟨70390, by norm_num⟩, p := 889453, hp := Block70144.hp889453, r := 785783, t := 351101, hrt := by decide, hc1 := Block70144.hc1889453, hpExp := Block70144.hpExp889453, ht := by decide },
  { original := ⟨70391, by norm_num⟩, p := 889481, hp := Block70144.hp889481, r := 483874, t := 718027, hrt := by decide, hc1 := Block70144.hc1889481, hpExp := Block70144.hpExp889481, ht := by decide },
  { original := ⟨70392, by norm_num⟩, p := 889489, hp := Block70144.hp889489, r := 645461, t := 853153, hrt := by decide, hc1 := Block70144.hc1889489, hpExp := Block70144.hpExp889489, ht := by decide },
  { original := ⟨70393, by norm_num⟩, p := 889501, hp := Block70144.hp889501, r := 363497, t := 144184, hrt := by decide, hc1 := Block70144.hc1889501, hpExp := Block70144.hpExp889501, ht := by decide },
  { original := ⟨70394, by norm_num⟩, p := 889519, hp := Block70144.hp889519, r := 776712, t := 744496, hrt := by decide, hc1 := Block70144.hc1889519, hpExp := Block70144.hpExp889519, ht := by decide },
  { original := ⟨70395, by norm_num⟩, p := 889579, hp := Block70144.hp889579, r := 167792, t := 511653, hrt := by decide, hc1 := Block70144.hc1889579, hpExp := Block70144.hpExp889579, ht := by decide },
  { original := ⟨70396, by norm_num⟩, p := 889579, hp := Block70144.hp889579, r := 326249, t := 867426, hrt := by decide, hc1 := Block70144.hc1889579, hpExp := Block70144.hpExp889579, ht := by decide },
  { original := ⟨70397, by norm_num⟩, p := 889579, hp := Block70144.hp889579, r := 520157, t := 400079, hrt := by decide, hc1 := Block70144.hc1889579, hpExp := Block70144.hpExp889579, ht := by decide },
  { original := ⟨70398, by norm_num⟩, p := 889589, hp := Block70144.hp889589, r := 6446, t := 535632, hrt := by decide, hc1 := Block70144.hc1889589, hpExp := Block70144.hpExp889589, ht := by decide },
  { original := ⟨70399, by norm_num⟩, p := 889597, hp := Block70144.hp889597, r := 284912, t := 530072, hrt := by decide, hc1 := Block70144.hc1889597, hpExp := Block70144.hpExp889597, ht := by decide },
  { original := ⟨70400, by norm_num⟩, p := 889631, hp := Block70144.hp889631, r := 244316, t := 884327, hrt := by decide, hc1 := Block70144.hc1889631, hpExp := Block70144.hpExp889631, ht := by decide },
  { original := ⟨70401, by norm_num⟩, p := 889639, hp := Block70144.hp889639, r := 366053, t := 183699, hrt := by decide, hc1 := Block70144.hc1889639, hpExp := Block70144.hpExp889639, ht := by decide },
  { original := ⟨70402, by norm_num⟩, p := 889657, hp := Block70144.hp889657, r := 749346, t := 532889, hrt := by decide, hc1 := Block70144.hc1889657, hpExp := Block70144.hpExp889657, ht := by decide },
  { original := ⟨70403, by norm_num⟩, p := 889673, hp := Block70144.hp889673, r := 676805, t := 248871, hrt := by decide, hc1 := Block70144.hc1889673, hpExp := Block70144.hpExp889673, ht := by decide },
  { original := ⟨70404, by norm_num⟩, p := 889687, hp := Block70144.hp889687, r := 74499, t := 869196, hrt := by decide, hc1 := Block70144.hc1889687, hpExp := Block70144.hpExp889687, ht := by decide },
  { original := ⟨70405, by norm_num⟩, p := 889687, hp := Block70144.hp889687, r := 137125, t := 27110, hrt := by decide, hc1 := Block70144.hc1889687, hpExp := Block70144.hpExp889687, ht := by decide },
  { original := ⟨70406, by norm_num⟩, p := 889687, hp := Block70144.hp889687, r := 568068, t := 883068, hrt := by decide, hc1 := Block70144.hc1889687, hpExp := Block70144.hpExp889687, ht := by decide },
  { original := ⟨70407, by norm_num⟩, p := 889697, hp := Block70144.hp889697, r := 365822, t := 277812, hrt := by decide, hc1 := Block70144.hc1889697, hpExp := Block70144.hpExp889697, ht := by decide },
  { original := ⟨70408, by norm_num⟩, p := 889699, hp := Block70144.hp889699, r := 66571, t := 61273, hrt := by decide, hc1 := Block70144.hc1889699, hpExp := Block70144.hpExp889699, ht := by decide },
  { original := ⟨70409, by norm_num⟩, p := 889703, hp := Block70144.hp889703, r := 722493, t := 865570, hrt := by decide, hc1 := Block70144.hc1889703, hpExp := Block70144.hpExp889703, ht := by decide },
  { original := ⟨70410, by norm_num⟩, p := 889747, hp := Block70144.hp889747, r := 80764, t := 348405, hrt := by decide, hc1 := Block70144.hc1889747, hpExp := Block70144.hpExp889747, ht := by decide },
  { original := ⟨70411, by norm_num⟩, p := 889747, hp := Block70144.hp889747, r := 123172, t := 668187, hrt := by decide, hc1 := Block70144.hc1889747, hpExp := Block70144.hpExp889747, ht := by decide },
  { original := ⟨70412, by norm_num⟩, p := 889747, hp := Block70144.hp889747, r := 678175, t := 762902, hrt := by decide, hc1 := Block70144.hc1889747, hpExp := Block70144.hpExp889747, ht := by decide },
  { original := ⟨70413, by norm_num⟩, p := 889769, hp := Block70144.hp889769, r := 872169, t := 497057, hrt := by decide, hc1 := Block70144.hc1889769, hpExp := Block70144.hpExp889769, ht := by decide },
  { original := ⟨70414, by norm_num⟩, p := 889873, hp := Block70144.hp889873, r := 547731, t := 505409, hrt := by decide, hc1 := Block70144.hc1889873, hpExp := Block70144.hpExp889873, ht := by decide },
  { original := ⟨70415, by norm_num⟩, p := 889873, hp := Block70144.hp889873, r := 603305, t := 437922, hrt := by decide, hc1 := Block70144.hc1889873, hpExp := Block70144.hpExp889873, ht := by decide },
  { original := ⟨70416, by norm_num⟩, p := 889873, hp := Block70144.hp889873, r := 688083, t := 836415, hrt := by decide, hc1 := Block70144.hc1889873, hpExp := Block70144.hpExp889873, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime70144 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert70144 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert70144_original : CertSeq 70144 cert70144 := by intro i; fin_cases i <;> rfl

theorem cert70144_rawRoot (i : Fin 256) : rawEval (cert70144 i).p (cert70144 i).r = 0 := by
  exact cert_rawRoot (cert70144 i)

@[simp] theorem prime70144_absNorm (i : Fin 256) :
    (prime70144 i).asIdeal.absNorm = (cert70144 i).p := by
  simp [prime70144]

@[simp] theorem prime70144_inertiaDeg (i : Fin 256) :
    (prime70144 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime70144]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert70144_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert70144_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime70144_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime70144_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
